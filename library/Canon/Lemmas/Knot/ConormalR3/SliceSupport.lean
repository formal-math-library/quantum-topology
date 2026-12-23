/-
Isomorphisms along the exceptional set of one slice are isomorphisms along that of the other.
-/
import Canon.Lemmas.Knot.ConormalR3.StratifiedClass
import Canon.Lemmas.LanglandsSatake.DerivedCategory.ExactBifunctor

/-!
# Slices and morphisms that are invertible along the exceptional set

Let two slices of one class on a space-time carry it to classes stratified by closed sets `K` and
`K'`.  A morphism of the class on the space-time whose restriction to the first slice is invertible
along `K` has a restriction to the second slice that is invertible along `K'`.

## Main results

* `TopCat.Sheaf.Microlocal.IsLocallyConstantOn.isZero_stalk`: locally constant sheaves on connected
  sets vanish everywhere or nowhere.
* `TopCat.Sheaf.Microlocal.IsSlice.isIso_derivedStalk`: the statement above.
-/

universe w w' u

open CategoryTheory Limits TopologicalSpace Topology Opposite MicrolocalSheaf Pretriangulated

noncomputable section

namespace TopCat.Sheaf.Microlocal

variable {k : Type u} [Ring k] {M Y : TopCat.{u}}

/-- Over an open set to whose points the germs extend uniquely the stalks vanish together. -/
theorem isZero_stalk_iff_of_bijective_germ {A : TopCat.Sheaf (ModuleCat.{u} k) M} {U : Opens M}
    (h : ∀ (y : M) (hy : y ∈ U), Function.Bijective (A.presheaf.germ U y hy)) {x y : M}
    (hx : x ∈ U) (hy : y ∈ U) :
    IsZero ((moduleStalk k x).obj A) ↔ IsZero ((moduleStalk k y).obj A) := by
  have e : ∀ (z : M) (_ : z ∈ U), IsZero ((moduleStalk k z).obj A) ↔
      IsZero (A.presheaf.obj (op U)) := fun z hz =>
    have := (ConcreteCategory.isIso_iff_bijective (A.presheaf.germ U z hz)).2 (h z hz)
    (asIso (A.presheaf.germ U z hz)).symm.isZero_iff
  rw [e x hx, e y hy]

/-- **A locally constant sheaf on a connected set vanishes everywhere or nowhere.** -/
theorem IsLocallyConstantOn.isZero_stalk {A : TopCat.Sheaf (ModuleCat.{u} k) M} {X : Set M}
    (h : IsLocallyConstantOn A X) (hX : IsPreconnected X) {x y : M} (hx : x ∈ X) (hy : y ∈ X)
    (h0 : IsZero ((moduleStalk k x).obj A)) : IsZero ((moduleStalk k y).obj A) := by
  refine (hX.induction₂ (fun x y => IsZero ((moduleStalk k x).obj A) ↔
    IsZero ((moduleStalk k y).obj A)) (fun x hx => ?_) (fun _ _ _ _ _ _ => Iff.trans)
      (fun _ _ _ _ => Iff.symm) hx hy).1 h0
  obtain ⟨U, hxU, hU⟩ := h x hx
  filter_upwards [mem_nhdsWithin_of_mem_nhds (U.isOpen.mem_nhds hxU)] with y hyU
  exact isZero_stalk_iff_of_bijective_germ hU hxU hyU

variable [∀ X : TopCat.{u}, HasDerivedCategory.{w} (TopCat.Sheaf (ModuleCat.{u} k) X)]
  [HasDerivedCategory.{w'} (ModuleCat.{u} k)]

/-- A derived stalk vanishes exactly when the stalks of the cohomology do. -/
theorem isZero_derivedStalk_iff {F : SheafDerived k M} {x : M} :
    IsZero ((derivedStalk k x).obj F) ↔
      ∀ i, IsZero ((moduleStalk k x).obj ((DerivedCategory.homologyFunctor _ i).obj F)) :=
  ⟨fun h i => ((DerivedCategory.homologyFunctor _ i).map_isZero h).of_iso
    (((moduleStalk k x).mapDerivedHomologyIso i).app F).symm, fun h =>
      LanglandsSatake.isZero_of_isZero_homology fun i => (h i).of_iso
        (((moduleStalk k x).mapDerivedHomologyIso i).app F)⟩

/-- The inclusion of the complement of a closed set. -/
theorem range_complInclusion {K : Set M} (hK : IsClosed K) :
    Set.range (Opens.inclusion' ⟨Kᶜ, hK.isOpen_compl⟩) = Kᶜ := Subtype.range_coe

/-- Morphisms from an object that vanishes along a closed set to one that vanishes off it are
zero. -/
theorem eq_zero_of_hasStalksIn {K : Set M} (hK : IsClosed K) {D Q : SheafDerived k M}
    (hD : HasStalksIn Kᶜ D) (hQ : HasStalksIn K Q) (φ : D ⟶ Q) : φ = 0 := by
  let U : Opens M := ⟨Kᶜ, hK.isOpen_compl⟩
  have h0 : IsZero ((derivedPullback k U.inclusion').obj Q) :=
    (isZero_iff_derivedStalk _).2 fun x => hQ.derivedPullback U.inclusion' x x.2
  exact (derivedPullback_map_bijective U.isOpenEmbedding
    (by rwa [range_complInclusion hK])).1 (h0.eq_of_tgt _ _)

/-- Every object has a morphism to it that is invertible off a closed set, from an object that
vanishes along the set. -/
theorem exists_hasStalksIn_compl {K : Set M} (hK : IsClosed K) (F : SheafDerived k M) :
    ∃ (E : SheafDerived k M) (ε : E ⟶ F), HasStalksIn Kᶜ E ∧
      ∀ x ∉ K, IsIso ((derivedStalk k x).map ε) := by
  let U : Opens M := ⟨Kᶜ, hK.isOpen_compl⟩
  obtain ⟨E, hE, ⟨e⟩⟩ := exists_hasStalksIn_extension U.isOpenEmbedding
    ((derivedPullback k U.inclusion').obj F)
  obtain ⟨ε, hε⟩ := (derivedPullback_map_bijective (G := F) U.isOpenEmbedding hE).2 e.hom
  refine ⟨E, ε, range_complInclusion hK ▸ hE, fun x hx => ?_⟩
  exact (isIso_derivedPullback_map_iff (j := U.inclusion') ε).1 (hε ▸ inferInstance) ⟨x, hx⟩

/-- The third object of a triangle has a zero stalk exactly where the first morphism is
invertible. -/
theorem isZero_derivedStalk_obj₃_iff {T : Triangle (SheafDerived k M)}
    (hT : T ∈ distTriang (SheafDerived k M)) (x : M) :
    IsZero ((derivedStalk k x).obj T.obj₃) ↔ IsIso ((derivedStalk k x).map T.mor₁) :=
  Triangle.isZero₃_iff_isIso₁ _ ((derivedStalk k x).map_distinguished _ hT)

/-- **A morphism of the class on the space-time that is invertible along the exceptional set of one
slice is invertible along that of the other.** -/
theorem IsSlice.isIso_derivedStalk {K K' : Set M} {C C' : ObjectProperty (SheafDerived k M)} {m : M}
    {A : ObjectProperty (SheafDerived k Y)} {W : Opens Y} {f f' : M ⟶ Y}
    (h : IsSlice A W f C m) (h' : IsSlice A W f' C' m) (hC : IsStratifiedClass K C)
    (hC' : IsStratifiedClass K' C') (hK : IsClosed K) (hK' : IsClosed K') (hc : IsPreconnected Kᶜ)
    (hm : m ∉ K) (hm' : m ∉ K') {F G : SheafDerived k Y} (hF : A F) (hG : A G) (ψ : F ⟶ G)
    (hψ : ∀ x ∈ K, IsIso ((derivedStalk k x).map ((derivedPullback k f).map ψ))) :
    ∀ x ∈ K', IsIso ((derivedStalk k x).map ((derivedPullback k f').map ψ)) := by
  obtain ⟨D, g, δ, hT⟩ := distinguished_cocone_triangle ψ
  have hTf := (derivedPullback k f).map_distinguished _ hT
  have hTf' := (derivedPullback k f').map_distinguished _ hT
  -- the quotient `Q` of the restriction of `D` to the second slice by the part off `K'`
  have hD' : C' ((derivedPullback k f').obj D) := hC'.cone _ hTf'
    (h'.isEquivalenceOn.mapsTo _ hF) (h'.isEquivalenceOn.mapsTo _ hG)
  obtain ⟨E, ε, hE, hε⟩ := exists_hasStalksIn_compl hK' ((derivedPullback k f').obj D)
  obtain ⟨Q, q, δ', hT'⟩ := distinguished_cocone_triangle ε
  have hQ : HasStalksIn K' Q := fun x hx => (isZero_derivedStalk_obj₃_iff hT' x).2 (hε x hx)
  obtain ⟨P, hP, ⟨e⟩⟩ := h'.isEquivalenceOn.exists_obj Q
    (hC'.cone _ hT' (hC'.restrict ε hD' hE hε) hD')
  -- the restriction of its lift to the first slice vanishes off `K`
  have hPm : IsZero ((derivedStalk k m).obj ((derivedPullback k f).obj P)) := by
    refine IsZero.of_iso (isZero_derivedStalk_iff.2 fun i => ?_)
      ((derivedPullbackStalkIso f m).app P)
    refine (isZero_stalk_iff_of_bijective_germ (h.bijective_germ P hP i) h.mem h'.mem).2 ?_
    exact isZero_derivedStalk_iff.1 (((hQ m hm').of_iso ((derivedStalk k m).mapIso e)).of_iso
      ((derivedPullbackStalkIso f' m).app P).symm) i
  have hPK : HasStalksIn K ((derivedPullback k f).obj P) := fun x hx =>
    isZero_derivedStalk_iff.2 fun i => (hC.isLocallyConstantOn _ (h.isEquivalenceOn.mapsTo P hP)
      i).isZero_stalk hc hm hx (isZero_derivedStalk_iff.1 hPm i)
  -- so there are no morphisms from `D` to the lift, and none from its restriction to `Q`
  have hDK : HasStalksIn Kᶜ ((derivedPullback k f).obj D) := fun x hx =>
    (isZero_derivedStalk_obj₃_iff hTf x).2 (hψ x (not_not.1 hx))
  have h0 : ∀ θ : D ⟶ P, θ = 0 := fun θ =>
    (Functor.IsHomBijective.obj₃ _ hT (h.isEquivalenceOn.isHomBijective F P hF hP)
      (h.isEquivalenceOn.isHomBijective G P hG hP)).map_bijective.1
        ((eq_zero_of_hasStalksIn hK hDK hPK _).trans (Functor.map_zero _ _ _).symm)
  have hq : q = 0 := by
    obtain ⟨θ, hθ⟩ : ∃ θ : D ⟶ P, (derivedPullback k f').map θ = q ≫ e.inv :=
      (Functor.IsHomBijective.obj₃ _ hT (h'.isEquivalenceOn.isHomBijective F P hF hP)
        (h'.isEquivalenceOn.isHomBijective G P hG hP)).map_bijective.2 _
    rw [h0 θ, Functor.map_zero] at hθ
    rw [← cancel_mono e.inv, ← hθ, zero_comp]
  intro x hx
  have hx' : IsIso ((derivedStalk k x).map q) := (Triangle.isZero₁_iff_isIso₂ _
    ((derivedStalk k x).map_distinguished _ hT')).1 (hE x (not_not.2 hx))
  rw [hq, Functor.map_zero] at hx'
  exact (isZero_derivedStalk_obj₃_iff hTf' x).1 (@IsZero.of_mono_zero _ _ _ _ _
    (@IsIso.mono_of_iso _ _ _ _ _ hx'))

end TopCat.Sheaf.Microlocal

end
