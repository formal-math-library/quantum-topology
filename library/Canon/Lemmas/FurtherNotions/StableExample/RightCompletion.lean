import Canon.Lemmas.FurtherTheory.DerivedInfinityCategory.Stable
import Canon.Lemmas.InfinityCat.RightComplete.TruncationEdge
import Canon.Lemmas.InfinityCat.TrivialFibrationEquivalence
import Canon.Lemmas.FurtherNotions.StableExample.PlaceComparison

/-!
# The right completion of the derived infinity-category

A tower of covers of complexes on the integers has a last term, a fibrant replacement of its
telescope: in each degree the later terms and the telescope have the same cohomology.  Every tower
of covers with a last term is a colimit cone, since an edge between two last terms is an
isomorphism on cohomology.  So forgetting the last term is an equivalence onto the right
completion.

## Main results

* `FurtherNotions.StableExample.exists_colimitTower`: the last term of a tower.
* `FurtherNotions.StableExample.isColimitOver_of_isCoverTower`: towers are colimit cones.
* `FurtherNotions.StableExample.exists_isEquivalence_rightCompletion`: the equivalence.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits SSet Simplicial Opposite InfinityCat InfinityCat.DGNerve
  InfinityCat.RightCompleteness FurtherTheory.DerivedInfinityCategory CochainComplex.HomComplex

noncomputable section

namespace FurtherNotions.StableExample

open EnrichedDGCategory Simplex

variable {A : Type u} [Category.{v} A] [Abelian A]

/-- The edge of a cocone at a vertex, read through a chain map out of the apex. -/
theorem eq_chainEdge_of_isThrough {K : SSet.{max u v}} {q : K ⟶ dgNerve ℤ (ChainComplex A ℤ)}
    {M T R : ChainComplex A ℤ} {c : TopCocone q T} {κ : K _⦋0⦌}
    (hM : (q.app _ κ : Simplex ℤ _ 0).obj 0 = M) {i : reindexUp A T ⟶ reindexUp A R}
    {z : Simplex ℤ (ChainComplex A ℤ) 1}
    (h : IsThrough (a := 0) (n := 0) (c.simplex κ) (chainEdge i) z)
    {φ : reindexUp A M ⟶ reindexUp A T}
    (hφ : HEq (c.leg κ) (Cochain.ofHom φ : Cochain _ _ 0)) : z = chainEdge (φ ≫ i) := by
  subst hM
  have hz₀ : z.obj 0 = (q.app _ κ : Simplex ℤ _ 0).obj 0 :=
    congrFun (congrArg Simplex.obj (h.map_left.trans (c.map_castSucc κ))) 0
  have hz₁ : z.obj 1 = R := congrFun (congrArg Simplex.obj h.map_right) 0
  obtain ⟨ψ, rfl⟩ := exists_eq_chainEdge z hz₀ hz₁
  refine congrArg chainEdge ?_
  have hi : (chainEdge ψ).obj (joinLeft 0 0 0) = (c.simplex κ).obj 0 :=
    (congrFun (congrArg Simplex.obj (c.map_castSucc κ)) 0).symm
  have hval := TopCocone.valueAt_of_isThrough (c := c) h rfl (m := 0) 0 Fin.elim0
    ⟨Fin.succ_pos _, fun t => t.elim0, fun t => t.elim0, fun t => t.elim0⟩ (V := R) rfl hi hz₁
  have hraw : ∀ {a b : ChainComplex A ℤ} (χ : reindexUp A a ⟶ reindexUp A b),
      HEq ((chainEdge χ).rawValue 0 0 1 Fin.elim0) (Cochain.ofHom χ : Cochain _ _ 0) := fun χ =>
    heq_of_eq ((chainEdge χ).rawValue_eq DerivedRectification.isChain_zero_one)
  have hu : Cochain.ofHom ψ = (Cochain.ofHom φ).comp (Cochain.ofHom i) (zero_add 0) := by
    refine eq_of_heq (HEq.trans ?_
      (((valueAt_heq (chainEdge ψ) hi hz₁ _).symm.trans (heq_of_eq hval)).trans ?_))
    · exact (hraw ψ).symm.trans (rawValue_heq rfl rfl rfl rfl fun t => t.elim0)
    · rw [show (chainEdge i).valueAt 0 (U := T) (V := R) (i := 0) (j := (0 : Fin 1).succ) rfl rfl
          (Fin.succ ∘ Fin.elim0) = (Cochain.ofHom i : Cochain _ _ 0) from eq_of_heq
          (((valueAt_heq (chainEdge i) rfl rfl _).trans
            (rawValue_heq rfl rfl rfl rfl fun t => t.elim0)).trans (hraw i))]
      generalize c.leg κ = l at hφ ⊢
      revert l
      rw [← hi]
      intro l hl
      obtain rfl := eq_of_heq hl
      exact HEq.refl _
  rw [← Cochain.ofHom_comp] at hu
  exact (Cocycle.equivHom _ _).injective (Cocycle.ext hu)

/-- The chain map of the edge of a chain map is that map. -/
theorem edgeChainMap_of_eq {x : Simplex ℤ (ChainComplex A ℤ) 1} {M N : ChainComplex A ℤ}
    (φ : reindexUp A M ⟶ reindexUp A N) (h : x = chainEdge φ) (h₀ : M = x.obj 0)
    (h₁ : x.obj 1 = N) :
    eqToHom (congrArg (reindexUp A) h₀) ≫ edgeChainMap x ≫
      eqToHom (congrArg (reindexUp A) h₁) = φ := by
  subst h
  refine (Category.id_comp _).trans ((Category.comp_id _).trans ?_)
  exact Cocycle.homOf_ofHom_eq_self φ

/-- An edge is invertible on cohomology when its chain map is. -/
theorem isIso_homologyAt_of_edge {a b : (derivedInfinityCategory A) _⦋0⦌} (e : Edge a b)
    {M N : ChainComplex A ℤ} (φ : reindexUp A M ⟶ reindexUp A N)
    (he : e.edge.1 = chainEdge φ) (i : ℤ)
    (h : IsIso (HomologicalComplex.homologyMap φ i)) :
    IsIso ((homologyAt A i).map (Truncated.HomotopyCategory.homMk e.toTruncated)) := by
  obtain rfl : M = derivedUnderlying A a :=
    ((congrArg (derivedUnderlying A) e.src_eq.symm).trans
      (show derivedUnderlying A ((derivedInfinityCategory A).δ 1 e.edge) = M from
        congrArg (fun z : Simplex ℤ (ChainComplex A ℤ) 1 => z.obj 0) he)).symm
  obtain rfl : N = derivedUnderlying A b :=
    ((congrArg (derivedUnderlying A) e.tgt_eq.symm).trans
      (show derivedUnderlying A ((derivedInfinityCategory A).δ 0 e.edge) = N from
        congrArg (fun z : Simplex ℤ (ChainComplex A ℤ) 1 => z.obj 1) he)).symm
  exact (isIso_homologyAt_iff e he i).2 h

/-- The vertices of a tower on the integers are connective in their degrees. -/
theorem connective_of_isLevelTower {G₀ : nerve Level.{max u v} ⟶ derivedInfinityCategory A}
    (hG₀ : IsLevelTower (Cover A) G₀) (j : ℤ) :
    G₀.app (op ⦋0⦌) (nerveEquiv.symm (⟨j⟩ : Level.{max u v})) ∈ connectiveTo A j := by
  refine Eq.mpr (congrArg (· ∈ connectiveTo A j) ?_) (hG₀ j j le_rfl).1
  have h : (nerve Level.{max u v}).δ 1
      (ComposableArrows.mk₁ (homOfLE (le_refl (⟨j⟩ : Level.{max u v})))) =
        nerveEquiv.symm (⟨j⟩ : Level.{max u v}) := ComposableArrows.ext₀ rfl
  rw [← h]
  exact NatTrans.naturality_apply G₀ _ _

variable [IsGrothendieckAbelian.{w} A]

/-- **A tower of covers extends by its colimit.** -/
theorem exists_colimitTower (G₀ : nerve Level.{max u v} ⟶ derivedInfinityCategory A)
    (hG₀ : IsLevelTower (Cover A) G₀) :
    ∃ (T : ChainComplex A ℤ) (c : TopCocone ((adjacentChains.ι ≫ G₀) ≫
        (objectsIn ℤ {M | IsFibrantComplex A M}).ι) T)
      (s : (apexSlice ℤ {M | IsFibrantComplex A M} T) _⦋0⦌)
      (g : nerve (Places.{max u v} 0) ⟶ derivedInfinityCategory A),
      c.IsUniversal {M | IsFibrantComplex A M} ∧ IsStronglyInitial s ∧ Places.lows 0 ≫ g = G₀ ∧
        (∀ (a : ℕ) (κ : (adjacentChains.{max u v} : SSet.{max u v}) _⦋a⦌),
          IsThrough (c.simplex κ) s.1
            (g.app (op ⦋a + 0 + 1⦌) (Places.joinChain κ.1 OrderHom.id)).1) ∧
        IsCoverTower (Cover A) (nerveMap Places.ofIndex ≫ g) := by
  let p : (adjacentChains.{max u v} : SSet.{max u v}) ⟶ derivedInfinityCategory A :=
    adjacentChains.ι ≫ G₀
  let q := p ≫ (objectsIn ℤ {M | IsFibrantComplex A M}).ι
  obtain ⟨c, hc, hleg⟩ := exists_telescopeCocone.{w} q {M | IsFibrantComplex A M}
  obtain ⟨R, η, hη⟩ := exists_functorial_fibrant_replacement.{w} (A := A)
  have := (hη (apexComplex.{w} q)).1
  have := (hη (apexComplex.{w} q)).2
  let i := (ChainComplex.cochainComplexEquivalence A).functor.map (η.app (apexComplex.{w} q))
  let s : (apexSlice ℤ {M | IsFibrantComplex A M} (apexComplex.{w} q)) _⦋0⦌ :=
    ⟨chainEdge i, rfl, fun j => by
      obtain rfl := Fin.fin_one_eq_zero j
      exact (R.obj (apexComplex.{w} q)).2⟩
  have hs : IsStronglyInitial s := apexSlice.isStronglyInitial_of_isExtensionEdge
    (fun V hV => isExtensionEdge_of_mono_quasiIso (η.app (apexComplex.{w} q)) hV) s rfl
      (heq_of_eq ((chainEdge i).rawValue_eq DerivedRectification.isChain_zero_one))
  obtain ⟨g, hg, hgs⟩ := Places.exists_tower (k := ℤ) (C := ChainComplex A ℤ)
    (P := {M | IsFibrantComplex A M}) (p := p) G₀ rfl c s
  refine ⟨_, c, s, g, hc, hs, hg, hgs, fun k l hkl => ?_, fun k => ?_⟩
  · refine Eq.mpr (congrArg (Cover A k) ?_) (hG₀ k l hkl)
    rw [← hg]
    exact congrArg (g.app (op ⦋1⦌)) (ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _))
  -- the terms and steps
  have hzero : ∀ j i : ℤ, j < i → IsZero ((reindexUp A (termAt q j)).homology i) := fun j i hi => by
    have h := connective_of_isLevelTower hG₀ j
    exact (HomologicalComplex.exactAt_iff_isZero_homology _ _).1
      ((CochainComplex.isLE_iff _ _).1 h i hi)
  have hstep : ∀ j i : ℤ, i ≤ j →
      IsIso (HomologicalComplex.homologyMap (sequenceStep q j) i) := fun j i hi => by
    let e : Edge (p.app _ (levelVertex j)) (p.app _ (levelVertex (j + 1))) :=
      Edge.mk (p.app _ (levelEdge j))
        ((NatTrans.naturality_apply p _ _).symm.trans
          (congrArg (p.app _) (Subtype.ext (ComposableArrows.ext₀ rfl))))
        ((NatTrans.naturality_apply p _ _).symm.trans
          (congrArg (p.app _) (Subtype.ext (ComposableArrows.ext₀ rfl))))
    obtain ⟨φ, hφ⟩ := DerivedHo.exists_eq_chainEdge e
    rw [show sequenceStep q j = φ from
      edgeChainMap_of_eq (x := q.app (op ⦋1⦌) (levelEdge j)) φ hφ (obj_app q (levelEdge j) 0).symm
        (obj_app q (levelEdge j) 1)]
    refine (isIso_homologyAt_iff e hφ i).1 (((cover_iff j e).1 ?_).2 i hi)
    exact hG₀ j (j + 1) (by omega)
  have hiso : ∀ l ≤ k, IsIso (HomologicalComplex.homologyMap (vertexLeg.{w} q k ≫ i) l) :=
      fun l hl => by
    have := isIso_homologyMap_toTelescope.{w} (sequenceStep q) (fun i' _ j hj => hzero j i' hj)
      (fun i' _ j hj => hstep j i' hj) hl
    have := (quasiIso_cochainComplexEquivalence_functor_map_iff
      (η.app (apexComplex.{w} q))).2 inferInstance
    rw [vertexLeg, HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp]
    infer_instance
  let x : (nerve (Places.{max u v} 0)) _⦋1⦌ := Places.joinChain (levelVertex k).1 OrderHom.id
  let e : Edge (G₀.app (op ⦋0⦌) (nerveEquiv.symm (⟨k⟩ : Level.{max u v})))
      (g.app (op ⦋0⦌) (nerveEquiv.symm (Places.high 0))) :=
    Edge.mk (g.app (op ⦋1⦌) x)
      ((NatTrans.naturality_apply g _ _).symm.trans (by
        rw [← hg]
        exact congrArg (g.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)))
      ((NatTrans.naturality_apply g _ _).symm.trans
        (congrArg (g.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)))
  have he : edgeValue (nerveMap Places.ofIndex ≫ g) (show idx k ≤ top from ULift.up_le.2 le_top) =
      e.edge :=
    congrArg (g.app (op ⦋1⦌)) (ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _))
  exact Eq.mpr (congrArg (Cover A k) he) ((cover_iff k e).2
    ⟨connective_of_isLevelTower hG₀ k, fun l hl => isIso_homologyAt_of_edge e _
      (eq_chainEdge_of_isThrough (obj_app q (levelVertex k) 0) (hgs 0 (levelVertex k)) (hleg k)) l
        (hiso l hl)⟩)

omit [IsGrothendieckAbelian.{w} A] in
/-- An edge invertible on all cohomology is invertible. -/
theorem nonempty_invStruct_of_homologyAt {x y : (derivedInfinityCategory A) _⦋0⦌} (e : Edge x y)
    (h : ∀ i, IsIso ((homologyAt A i).map (Truncated.HomotopyCategory.homMk e.toTruncated))) :
    Nonempty e.InvStruct := by
  let _ : HasDerivedCategory.{max u v} A := HasDerivedCategory.standard A
  have := isKInjective_derivedUnderlying x
  have := isKInjective_derivedUnderlying y
  obtain ⟨φ, hφ⟩ := DerivedHo.exists_eq_chainEdge e
  have : QuasiIso φ := (quasiIso_iff φ).2 fun i =>
    (quasiIsoAt_iff_isIso_homologyMap φ i).2 ((isIso_homologyAt_iff e hφ i).1 (h i))
  have : IsIso ((DerivedHo.toHomotopy A).map (Truncated.HomotopyCategory.homMk e.toTruncated)) := by
    rw [DerivedHo.toHomotopy_map e hφ]
    obtain ⟨q, hq⟩ := (CochainComplex.IsKInjective.quasiIso_iff φ).1 inferInstance
    rw [← hq]
    exact (HomotopyCategory.isoOfHomotopyEquiv q).isIso_hom
  exact SSet.nonempty_invStruct_of_isIso_homMk e (isIso_of_reflects_iso _ (DerivedHo.toHomotopy A))

omit [IsGrothendieckAbelian.{w} A] in
/-- An edge between the targets of covers in every degree is invertible. -/
theorem nonempty_invStruct_of_covers {s : (derivedInfinityCategory A) _⦋1⦌}
    (h : ∀ i : ℤ, ∃ t : (derivedInfinityCategory A) _⦋2⦌,
      Cover A i ((derivedInfinityCategory A).δ 2 t) ∧
        Cover A i ((derivedInfinityCategory A).δ 1 t) ∧ (derivedInfinityCategory A).δ 0 t = s) :
    Nonempty (Edge.mk' s).InvStruct := by
  refine nonempty_invStruct_of_homologyAt _ fun i => ?_
  obtain ⟨t, h₂, h₁, h₀⟩ := h i
  obtain ⟨x₀, x₁, x₂, e₀₁, e₁₂, e₀₂, c, rfl⟩ :=
    Edge.CompStruct.exists_of_simplex (X := derivedInfinityCategory A) t
  rw [c.d₂, cover_iff] at h₂
  rw [c.d₁, cover_iff] at h₁
  have := h₁.2 i le_rfl
  have := h₂.2 i le_rfl
  have hc := congrArg (homologyAt A i).map
    (Truncated.HomotopyCategory.homMk_comp_homMk c.toTruncated)
  rw [Functor.map_comp] at hc
  have h₁₂ : IsIso ((homologyAt A i).map (Truncated.HomotopyCategory.homMk e₁₂.toTruncated)) :=
    IsIso.of_isIso_fac_left hc
  have key : ∀ (z : (derivedInfinityCategory A) _⦋1⦌) (a b : (derivedInfinityCategory A) _⦋0⦌)
      (e : Edge a b), e.edge = z →
        IsIso ((homologyAt A i).map (Truncated.HomotopyCategory.homMk e.toTruncated)) →
          IsIso ((homologyAt A i).map
            (Truncated.HomotopyCategory.homMk (Edge.mk' z).toTruncated)) := by
    rintro z a b ⟨z', rfl, rfl⟩ rfl h
    exact h
  exact key s _ _ e₁₂ (c.d₀.symm.trans h₀) h₁₂

/-- **A tower of covers with a last term is a colimit cone.** -/
theorem isColimitOver_of_isCoverTower {G : nerve Index.{max u v} ⟶ derivedInfinityCategory A}
    (hG : IsCoverTower (Cover A) G) :
    NerveCone.IsColimitOver (Limits.terminal.from (derivedInfinityCategory A))
      (nerveMap topCone ≫ G) := by
  obtain ⟨T, c, s, g, hc, hs, hg, hgs, hcov⟩ := exists_colimitTower.{w} (nerveMap levelIncl ≫ G)
    (isLevelTower_restrict hG)
  have hG' : nerveMap Places.ofIndex ≫ nerveMap Places.toIndex ≫ G = G := by
    rw [← Category.assoc, show nerveMap Places.ofIndex.{max u v} ≫ nerveMap Places.toIndex =
      nerveMap (Places.ofIndex ⋙ Places.toIndex) from rfl, Places.ofIndex_toIndex]
    rfl
  refine Eq.mp (congrArg (fun F => NerveCone.IsColimitOver
    (Limits.terminal.from (derivedInfinityCategory A)) (nerveMap topCone ≫ F)) hG')
    (Places.isColimitOver_of_lows_eq (g' := nerveMap Places.toIndex ≫ G) hc hs
      (congrArg (adjacentChains.ι ≫ ·) hg) hgs hg fun h h₀ h₁ => ?_)
  have hcov' := Eq.mpr (congrArg (IsCoverTower (Cover A))
    ((congrArg (nerveMap Places.ofIndex ≫ ·) h₁).trans hG')) hG
  rw [← h₀] at hcov
  refine nonempty_invStruct_of_covers fun i => ⟨h.app (op ⦋2⦌) (ComposableArrows.mk₂
    (homOfLE (Places.low_le_high i 0)) (homOfLE (Places.high_le_high.2 (Fin.zero_le 1)))),
      Eq.mpr (congrArg (Cover A i) ?_) (hcov.2 i), Eq.mpr (congrArg (Cover A i) ?_) (hcov'.2 i), ?_⟩
  all_goals
    exact (NatTrans.naturality_apply h _ _).symm.trans
      (congrArg (h.app (op ⦋1⦌)) (ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _)))

/-- **Forgetting the last term is an equivalence onto the right completion** of the derived
infinity-category (Lurie, *Higher algebra*, Proposition 1.3.5.21). -/
theorem exists_isEquivalence_rightCompletion (A : Type u) [Category.{v} A] [Abelian A]
    [IsGrothendieckAbelian.{w} A] :
    ∃ R : (coverTowers (derivedInfinityCategory A) (derivedGE A 0) (derivedLE A 0) :
        SSet.{max u v}) ⟶
          (rightCompletion (derivedInfinityCategory A) (derivedGE A 0) (derivedLE A 0) :
            SSet.{max u v}),
      R ≫ Subcomplex.ι _ = Subcomplex.ι _ ≫
          (MonoidalClosed.pre integersToTop).app (derivedInfinityCategory A) ∧
        IsEquivalence R := by
  rw [coverTowers_eq (hasConeCofibres_derived A) (isStableCategory_derivedInfinityCategory A),
    rightCompletion_eq (hasConeCofibres_derived A) (isStableCategory_derivedInfinityCategory A)]
  have := quasicategory_fullSubcomplex (X := (ihom (nerve Index.{max u v})).obj
    (derivedInfinityCategory A)) {G | IsCoverTower (Cover A) (homOfVertex G)}
  have := quasicategory_fullSubcomplex (X := (ihom (nerve Level.{max u v})).obj
    (derivedInfinityCategory A)) {G | IsLevelTower (Cover A) (homOfVertex G)}
  obtain ⟨R, hR, hlift⟩ := exists_restriction
    (fun _ hG => isColimitOver_of_isCoverTower.{w} (A := A) hG) fun G₀ hG₀ => by
      obtain ⟨-, -, -, g, -, -, hg, -, hcov⟩ := exists_colimitTower.{w} G₀ hG₀
      exact ⟨_, hg, hcov⟩
  exact ⟨R, hR, isEquivalence_of_trivialFibration R hlift⟩

end FurtherNotions.StableExample
