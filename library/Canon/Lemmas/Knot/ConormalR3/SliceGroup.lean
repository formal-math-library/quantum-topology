/-
Slices of a class of sheaves and the groups of the complements of the exceptional sets.
-/
import Canon.Lemmas.Covering.TwoSheets
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Taming.SubgroupCover
import Canon.Lemmas.Knot.ConormalR3.SliceOrbit
import Canon.Lemmas.Knot.ConormalR3.SliceSupport
import Canon.Lemmas.Topology.SectionSheaf.Capped
import Canon.Lemmas.Topology.SectionSheaf.CompactLift
import Canon.Lemmas.Topology.SectionSheaf.PermutationStalk
import Canon.Lemmas.Topology.SectionSheaf.SectionLoops

/-!
# Slices and the groups of the complements

Let a class of objects on a space-time have two slices, stratified by compact subsets `K` and `K'`
of a space.  Then the fundamental groups of the complements are isomorphic if they have unique
products, and the isomorphism matches the loops near `K` with those near `K'`.

## Main results

* `TopCat.Sheaf.Microlocal.IsSlice.exists_matchesLoopsNear`
-/

universe w w' u

open CategoryTheory Limits TopologicalSpace Topology Opposite MicrolocalSheaf FundamentalGroup

noncomputable section

namespace TopCat.Sheaf.Microlocal

/-- A covering has a section over a connected subset if the loops of the subset fix a point. -/
theorem exists_section_of_loopsIn {M : TopCat.{u}} [LocallyPathConnectedSpace M] {K T : Set M}
    (hK : IsClosed K) (hT : IsOpen T) (hTK : IsPathConnected (T \ K)) {Z : Type u}
    [TopologicalSpace Z] {q : Z → ↥Kᶜ} (hq : IsCoveringMap q) {m : ↥Kᶜ} (y₀ : q ⁻¹' {m})
    {x : ↥Kᶜ} (hx : x.1 ∈ T) (c : Path x m)
    (h : ∀ g ∈ loopsIn (Subtype.val ⁻¹' T) c, hq.monodromy g y₀ = y₀) :
    ∃ τ : C((T \ K : Set M), Z), ∀ u, coverMap hq (τ u) = u := by
  obtain ⟨z, rfl⟩ : ∃ z : q ⁻¹' {x}, hq.monodromy (.mk c) z = y₀ :=
    (hq.monodromy_bijective _).2 y₀
  have : PathConnectedSpace ↥(T \ K) := isPathConnected_iff_pathConnectedSpace.1 hTK
  have : LocallyPathConnectedSpace ↥(T \ K) :=
    (hT.sdiff hK).locallyPathConnectedSpace
  let f : C(↥(T \ K), ↥Kᶜ) := ⟨fun u => ⟨u, u.2.2⟩, by fun_prop⟩
  let a₀ : ↥(T \ K) := ⟨x, hx, x.2⟩
  obtain ⟨τ, ⟨-, hτ⟩, -⟩ := hq.existsUnique_continuousMap_lifts_of_range_le (f := f) (a₀ := a₀)
    (e₀ := z) z.2 (by
      rintro _ ⟨γ, rfl⟩
      refine (hq.mem_range_mapOfEq_iff z _).2 ?_
      induction γ using Path.Homotopic.Quotient.ind with | mk γ =>
      have h1 := h _ ⟨γ.map f.continuous, fun t => (γ t).2.1, rfl⟩
      change hq.monodromy ((Path.Homotopic.Quotient.mk c).symm.trans
        ((Path.Homotopic.Quotient.mk (γ.map f.continuous)).trans (.mk c)))
          (hq.monodromy (.mk c) z) = _ at h1
      rw [hq.monodromy_trans_apply, hq.monodromy_trans_apply, ← hq.monodromy_trans_apply (.mk c),
        Path.Homotopic.Quotient.trans_symm, hq.monodromy_refl, id] at h1
      exact (hq.monodromy_bijective _).1 h1)
  exact ⟨τ, fun u => congrArg Subtype.val (congrFun hτ u)⟩

/-- A sheaf with the stalks of a locally constant sheaf on an open set is locally constant there. -/
theorem IsLocallyConstantOn.of_bijective_stalk {k : Type u} [Ring k] {M : TopCat.{u}}
    [LocallyConnectedSpace M] {A B : TopCat.Sheaf (ModuleCat.{u} k) M} {X : Set M}
    (hA : IsLocallyConstantOn A X) (hX : IsOpen X) (φ : A ⟶ B)
    (hφ : ∀ x ∈ X, Function.Bijective ((moduleStalk k x).map φ)) : IsLocallyConstantOn B X := by
  intro x hx
  obtain ⟨U, hxU, hU⟩ := hA x hx
  obtain ⟨V, hVU, hV, hxV, hVc⟩ := locallyConnectedSpace_iff_subsets_isOpen_isConnected.1 ‹_› x
    (U ∩ X) ((U.isOpen.inter hX).mem_nhds ⟨hxU, hx⟩)
  refine ⟨⟨V, hV⟩, hxV, fun y hy => bijective_germ_of_family (V := ⟨V, hV⟩) hVc.isPreconnected
    (fun s => φ.hom.app (op ⟨V, hV⟩) (A.presheaf.map (homOfLE fun y hy => (hVU hy).1).op s))
    (fun z hz => ?_) hy⟩
  refine (congrArg Function.Bijective (funext fun s => ?_)).mp
    ((hφ z (hVU hz).2).comp (hU z (hVU hz).1))
  exact (congrArg ((moduleStalk k z).map φ) (A.presheaf.germ_res_apply _ z hz s).symm).trans
    (TopCat.Presheaf.stalkFunctor_map_germ_apply ⟨V, hV⟩ z hz φ.hom _)

section Section

variable {k : Type u} [Ring k]
  [∀ X : TopCat.{u}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} k) X)]
  [HasDerivedCategory.{w'} (ModuleCat.{u} k)] {M Y : TopCat.{u}} {K K' : Set M}

/-- A map of sheaves is invertible at the points where it is a bijection of the stalks. -/
theorem isIso_derivedStalk_singleFunctor {A B : TopCat.Sheaf (ModuleCat.{u} k) M} {φ : A ⟶ B}
    {x : M} (h : Function.Bijective ((moduleStalk k x).map φ)) :
    IsIso ((derivedStalk k x).map ((DerivedCategory.singleFunctor _ 0).map φ)) := by
  have := (ConcreteCategory.isIso_iff_bijective _).2 h
  exact (NatIso.isIso_map_iff ((moduleStalk k x).mapDerivedCategorySingleFunctor 0) φ).2
    (inferInstanceAs (IsIso ((DerivedCategory.singleFunctor _ 0).map ((moduleStalk k x).map φ))))

/-- A map that is invertible at a point is a bijection of the stalks of the cohomology. -/
theorem bijective_stalkHomology_map {F G : SheafDerived k M} {φ : F ⟶ G} {x : M}
    (h : IsIso ((derivedStalk k x).map φ)) (i : ℤ) :
    Function.Bijective ((stalkHomology k x i).map φ) := by
  refine (ConcreteCategory.isIso_iff_bijective _).1 ?_
  exact (NatIso.isIso_map_iff ((moduleStalk k x).mapDerivedHomologyIso i) φ).1
    (inferInstanceAs (IsIso ((DerivedCategory.homologyFunctor _ i).map ((derivedStalk k x).map φ))))

/-- A sheaf that is locally constant off `K` and the constant sheaf on `K` lifts to the space-time,
and the cohomology of the other slice of the lift has a section near `K'` without zeros. -/
theorem IsSlice.exists_section [Nontrivial k] [T2Space M] (hK : IsClosed K) (hK' : IsCompact K')
    (hc : _root_.IsPreconnected Kᶜ) {m : M} (hm : m ∉ K) (hm' : m ∉ K')
    {A : ObjectProperty (SheafDerived k Y)} {W : Opens Y} {f f' : M ⟶ Y}
    {C C' : ObjectProperty (SheafDerived k M)} (h : IsSlice A W f C m) (h' : IsSlice A W f' C' m)
    (hC : IsStratifiedClass K C) (hC' : IsStratifiedClass K' C')
    (hA : A ((DerivedCategory.singleFunctor _ 0).obj (constantSheafObj k Y (ModuleCat.of k k))))
    {E : TopCat.Sheaf (ModuleCat.{u} k) M} (ε : E ⟶ constantSheafObj k M (ModuleCat.of k k))
    (hE : IsLocallyConstantOn E Kᶜ) (hε : ∀ x ∈ K, Function.Bijective ((moduleStalk k x).map ε)) :
    ∃ G, A G ∧ Nonempty ((derivedPullback k f).obj G ≅ (DerivedCategory.singleFunctor _ 0).obj E) ∧
      ∃ (V : Opens M) (t : ((DerivedCategory.homologyFunctor _ 0).obj
        ((derivedPullback k f').obj G)).presheaf.obj (op V)), K' ⊆ V ∧ ∀ (x : M) (hx : x ∈ V),
          ((DerivedCategory.homologyFunctor _ 0).obj
            ((derivedPullback k f').obj G)).presheaf.germ V x hx t ≠ 0 := by
  obtain ⟨G, hG, ⟨ι⟩⟩ := h.isEquivalenceOn.exists_obj _ (hC.cap ε hE hε)
  let κ (g : M ⟶ Y) : (derivedPullback k g).obj ((DerivedCategory.singleFunctor _ 0).obj
      (constantSheafObj k Y (ModuleCat.of k k))) ≅
      (DerivedCategory.singleFunctor _ 0).obj (constantSheafObj k M (ModuleCat.of k k)) :=
    derivedInverseImageConstantIso k g _
  obtain ⟨η, hη⟩ := (h.isEquivalenceOn.isHomBijective G _ hG hA).map_bijective.2
    (ι.hom ≫ (DerivedCategory.singleFunctor _ 0).map ε ≫ (κ f).inv)
  have h1 := h.isIso_derivedStalk h' hC hC' hK hK'.isClosed hc hm hm' hG hA η fun x hx => by
    have := isIso_derivedStalk_singleFunctor (hε x hx)
    rw [hη, Functor.map_comp, Functor.map_comp]
    infer_instance
  let θ : (DerivedCategory.homologyFunctor _ 0).obj ((derivedPullback k f').obj G) ⟶
      constantSheafObj k M (ModuleCat.of k k) :=
    (DerivedCategory.homologyFunctor _ 0).map ((derivedPullback k f').map η) ≫
      (DerivedCategory.homologyFunctor _ 0).map (κ f').hom ≫
      (DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).hom.app _
  obtain ⟨V, t, hV, ht⟩ := exists_section_of_bijective_stalk θ hK' (fun x hx => by
    have := (ConcreteCategory.isIso_iff_bijective _).2 (bijective_stalkHomology_map (h1 x hx) 0)
    refine (ConcreteCategory.isIso_iff_bijective _).1 ?_
    rw [Functor.map_comp]
    exact IsIso.comp_isIso' this inferInstance) (constantSection M (A := ModuleCat.of k k) (1 : k))
  refine ⟨G, hG, ⟨ι⟩, V, t, hV, fun x hx h0 => germ_constantSection_ne_zero (M := M)
    (A := ModuleCat.of k k) (one_ne_zero (α := k)) x ?_⟩
  exact (ht x hx).symm.trans
    ((congrArg ((moduleStalk k x).map θ) h0).trans ((moduleStalk k x).map θ).hom.map_zero)

end Section

section Group

variable [∀ X : TopCat.{0}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{0} (ZMod 2)) X)]
  [HasDerivedCategory.{w'} (ModuleCat.{0} (ZMod 2))] {M Y : TopCat.{0}} {K K' : Set M}
  [T2Space M] [LocallyPathConnectedSpace M]

/-- **Two slices of one class of sheaves have isomorphic groups of the complements**, and the
isomorphism matches the loops near the exceptional sets. -/
theorem IsSlice.exists_matchesLoopsNear (hK : IsCompact K) (hK' : IsCompact K')
    (hc : IsPathConnected Kᶜ) (hc' : IsPathConnected K'ᶜ)
    (hs : SemilocallySimplyConnected ↥Kᶜ) (hs' : SemilocallySimplyConnected ↥K'ᶜ)
    {m : ↥Kᶜ} {m' : ↥K'ᶜ} (hm : m.1 = m'.1) [UniqueProds (FundamentalGroup ↥Kᶜ m)]
    [UniqueProds (FundamentalGroup ↥K'ᶜ m')] {A : ObjectProperty (SheafDerived (ZMod 2) Y)}
    {W : Opens Y} {f f' : M ⟶ Y} {C C' : ObjectProperty (SheafDerived (ZMod 2) M)}
    (h : IsSlice A W f C m.1) (h' : IsSlice A W f' C' m'.1) (hC : IsStratifiedClass K C)
    (hC' : IsStratifiedClass K' C')
    (hA : A ((DerivedCategory.singleFunctor _ 0).obj
      (constantSheafObj (ZMod 2) Y (ModuleCat.of (ZMod 2) (ZMod 2))))) :
    ∃ θ : FundamentalGroup ↥Kᶜ m ≃* FundamentalGroup ↥K'ᶜ m', MatchesLoopsNear θ := by
  have : PathConnectedSpace ↥Kᶜ := isPathConnected_iff_pathConnectedSpace.1 hc
  have : PathConnectedSpace ↥K'ᶜ := isPathConnected_iff_pathConnectedSpace.1 hc'
  have : LocallyPathConnectedSpace ↥Kᶜ := hK.isClosed.isOpen_compl.locallyPathConnectedSpace
  have : LocallyPathConnectedSpace ↥K'ᶜ := hK'.isClosed.isOpen_compl.locallyPathConnectedSpace
  obtain ⟨Z, _, p, hp, hps, _⟩ := hs.exists_isCoveringMap_simplyConnectedSpace
  obtain ⟨Z', _, p', hp', hps', _⟩ := hs'.exists_isCoveringMap_simplyConnectedSpace
  have : LocallyPathConnectedSpace Z := hp.locallyPathConnectedSpace
  have : LocallyPathConnectedSpace Z' := hp'.locallyPathConnectedSpace
  obtain ⟨z₀⟩ : Nonempty (p ⁻¹' {m}) := let ⟨z, hz⟩ := hps m; ⟨⟨z, hz⟩⟩
  obtain ⟨z₀'⟩ : Nonempty (p' ⁻¹' {m'}) := let ⟨z, hz⟩ := hps' m'; ⟨⟨z, hz⟩⟩
  -- the isomorphism
  obtain ⟨U, e, d, hU, act⟩ :=
    h.exists_isFreeOrbit hK.isClosed hp hc.isConnected.isPreconnected z₀ hC
  obtain ⟨U', e', d', hU', act'⟩ :=
    h'.exists_isFreeOrbit hK'.isClosed hp' hc'.isConnected.isPreconnected z₀' hC'
  obtain ⟨θ, hθ⟩ := hU.exists_mulEquiv hU'
  refine ⟨θ, fun P T x c hT hKT hTK hx hP => ?_⟩
  -- the sheaf of the covering of `P`, capped along `K`
  obtain ⟨Q, _, _, q, hq, y₀, hy₀⟩ :=
    FloerTheory.BorderedUniqueness.exists_pathConnectedSpace_isCoveringMap hs m P
  obtain ⟨τ, hτ⟩ := exists_section_of_loopsIn hK.isClosed hT hTK hq y₀ hx c
    fun g hg => (hy₀ g).2 (hP hg)
  obtain ⟨E, j, ε, hj, hε, -⟩ := exists_cappedSheaf (k := ZMod 2)
    (isLocalHomeomorph_coverMap hK.isClosed hq) hK.isClosed hT hKT (fun z => (q z).2) τ hτ
  have hE : IsLocallyConstantOn E Kᶜ :=
    (isLocallyConstantOn_coverMap hK.isClosed hq).of_bijective_stalk hK.isClosed.isOpen_compl j hj
  obtain ⟨G, hG, ⟨ι⟩, V, t, hV, ht⟩ := h.exists_section hK.isClosed hK'
    hc.isConnected.isPreconnected m.2 (hm ▸ m'.2) (hm ▸ h') hC hC' hA ε hE hε
  have hG₀ := h.degreeZero_of_iso hG ι
  refine ⟨V, V.isOpen, hV, fun y c' hy => ?_⟩
  have hlc := hC'.isLocallyConstantOn _ (h'.isEquivalenceOn.mapsTo _ hG) 0
  obtain ⟨ψ', hψ', hψ'l⟩ := exists_hom_of_section hK'.isClosed hp' hlc t z₀' hy (ht y.1 hy) c'
  -- the value of the section at the base point
  obtain ⟨a, ha⟩ := (h'.bijective_sliceGerm hG 0).2 ((moduleStalk (ZMod 2) m'.1).map ψ'
    (sectionGerm (isLocalHomeomorph_coverMap hK'.isClosed hp') m'.1 (coverFibre hp' z₀')))
  obtain ⟨φ, hφ⟩ := (hU.bijective G hG₀).2 a
  obtain ⟨φ', hφ'⟩ := (hU'.bijective G hG₀).2 a
  beta_reduce at hφ hφ'
  obtain ⟨ψ, hψ⟩ := act G φ
  obtain ⟨ψ₁, hψ₁⟩ := act' G φ'
  have hψ0 := hψ 1
  rw [hU.map_one, Category.id_comp, hφ, show hp.monodromy (1 : FundamentalGroup ↥Kᶜ m) z₀ = z₀ from
    congrFun hp.monodromy_refl z₀] at hψ0
  have h1 : ψ₁ = ψ' := by
    refine (bijective_coverMap_hom hK'.isClosed hp' hlc z₀').1 ?_
    have h2 := hψ₁ 1
    rw [hU'.map_one, Category.id_comp, hφ',
      show hp'.monodromy (1 : FundamentalGroup ↥K'ᶜ m') z₀' = z₀' from
        congrFun hp'.monodromy_refl z₀'] at h2
    exact h2.symm.trans ha
  have key (g) (hg : g ∈ loopsIn (Subtype.val ⁻¹' (V : Set M)) c') :
      (sectionHomology (ZMod 2) W 0).map (d (θ.symm g) ≫ φ) e = a := by
    rw [hθ G hG₀ φ φ' (hφ.trans hφ'.symm), θ.apply_symm_apply]
    exact (h'.bijective_sliceGerm hG 0).1 ((hψ₁ g).trans (h1 ▸ (hψ'l g hg).trans ha.symm))
  -- the loops near `K'` permute a finite set of points of the covering of `P`
  let κ := (DerivedCategory.homologyFunctor _ 0).mapIso ι ≪≫
    (DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).app E
  have hψκ : ψ ≫ κ.hom ≠ 0 := fun h0 => by
    rw [(cancel_mono κ.hom).1 (h0.trans zero_comp.symm), Functor.map_zero] at hψ0
    have ha0 : a = 0 := (h.bijective_sliceGerm hG 0).1
      (hψ0.trans ((sliceGerm f m.1 W h.mem 0).app G).hom.map_zero.symm)
    rw [ha0] at ha
    refine hψ' ((bijective_coverMap_hom hK'.isClosed hp' hlc z₀').1 (ha.symm.trans ?_))
    beta_reduce
    rw [Functor.map_zero]
    exact ((sliceGerm f' m'.1 W h'.mem 0).app G).hom.map_zero
  obtain ⟨g₀, n, hn, hg₀⟩ := exists_monodromy_pow_eq hK.isClosed hp hq hE j (hj m.1 m.2) z₀ y₀
    (ψ ≫ κ.hom) hψκ
  refine ⟨g₀, n, hn, fun g hg => (hy₀ _).1 (hg₀ (θ.symm g) ?_)⟩
  rw [Functor.map_comp, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, ← hψ, key g hg,
    hψ0]

end Group

end TopCat.Sheaf.Microlocal

end
