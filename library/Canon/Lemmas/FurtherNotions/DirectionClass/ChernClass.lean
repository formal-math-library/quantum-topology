/-
Half the first Chern class of a spin-c structure and the difference class of a field and its
opposite.
-/
import Canon.AlgebraicTopology.CapProduct
import Canon.Lemmas.FurtherNotions.DirectionClass.Closed
import Canon.Lemmas.SeibergWitten.Chambers.HalfChernUnique
import Canon.Lemmas.SeibergWitten.OppositeField
import Canon.Lemmas.SingularHomology.SurfaceClass

/-!
# Half the first Chern class

Let `M` be a closed oriented three-manifold with a positive frame, and let `μ` be the generator of
the second cohomology of the sphere.  The difference class of two fields without zeros is the
difference of the pull-backs of `μ` by their directions.  The first Chern class of the spin-c
structure of a field `u` is the difference class of `u` and `-u`.

## Main results

* `FurtherNotions.DirectionClass.isHalfChernClass_iff_dual`: an element of the first homology of `M`
  modulo torsion is half the first Chern class of the structure of `u` exactly when twice it is the
  dual of the difference class of `u` and `-u`.
-/

open AlgebraicTopology Manifold Module Set SpinorCocycle
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.DirectionClass

/-- The finitely supported chain of a cycle of the singular chain complex has boundary zero. -/
theorem singularChainBoundary_iCycles {X : Type} [TopologicalSpace X] {n : ℕ}
    (c : (singularChainComplexB ℤ X).cycles n) :
    singularChainBoundary X n (singularChainLinearEquivFinsupp ℤ X n
      (((singularChainComplexB ℤ X).iCycles n).hom c)) = 0 := by
  cases n with
  | zero => rfl
  | succ n =>
    refine (LinearMap.congr_fun
      (singularChainBoundary_comp_singularChainLinearEquivFinsupp (X := X) n) _).trans ?_
    show singularChainLinearEquivFinsupp ℤ X n _ = 0
    refine (congrArg _ ?_).trans (map_zero _)
    exact congrArg (fun f => f.hom c) ((singularChainComplexB ℤ X).iCycles_d (n + 1) n)

/-- The cap product of the class of a cocycle and the class of a cycle is the class of their cap
product. -/
theorem isCapProduct_mk_iff {X : Type} [TopologicalSpace X] {p q : ℕ}
    (α : singularCocyclesB ℤ X ℤ q) {z : singularChain X (p + q)}
    (hz : singularChainBoundary X (p + q) z = 0) {y : (singularHomologyB ℤ p).obj (TopCat.of X)} :
    IsCapProduct (Submodule.Quotient.mk α) (cycleClass ℤ (singularChainComplexB ℤ X) (p + q)
        ((singularChainLinearEquivFinsupp ℤ X (p + q)).symm z)) y ↔
      y = cycleClass ℤ (singularChainComplexB ℤ X) p ((singularChainLinearEquivFinsupp ℤ X p).symm
        (capChain p q (p + q) (α : singularCochain X ℤ q) z)) := by
  constructor
  · rintro ⟨α', c, hα, hc, rfl⟩
    have hc0 := singularChainBoundary_iCycles c
    rw [← (cycleClass_iCycles _ _ c).2,
      ← LinearEquiv.symm_apply_apply (singularChainLinearEquivFinsupp ℤ X (p + q))
        (((singularChainComplexB ℤ X).iCycles (p + q)).hom c)] at hc
    exact cycleClass_capChain_eq (mem_singularCocycles.1 α'.2) (mem_singularCocycles.1 α.2)
      (singularCohomologyB.mk_eq_mk_iff.1 hα) hc0 hz ((cycleClass_symm_eq_iff _ _ hc0 hz).1 hc)
  · rintro rfl
    obtain ⟨c, hc, hcl⟩ := exists_cycles_iCycles_eq_symm z hz
    refine ⟨α, c, rfl, hcl, ?_⟩
    rw [hc, LinearEquiv.apply_symm_apply]

variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [SigmaCompactSpace M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M} {z : singularChain M 3}
  {e : Fin 3 → (x : M) → TangentSpace I x}
  (he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {u : (x : M) → TangentSpace I x}
  (hu : ContMDiff I (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    fun x => (⟨x, u x⟩ : TangentBundle I M)) (hu0 : ∀ x, u x ≠ 0)

include hu hu0 in
/-- **The dual of the class of the direction** is the class of the field in first homology. -/
theorem isTuraevClass_of_isCapProduct [CompactSpace M] [BoundarylessManifold I M]
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    (hz : HasSmoothCycle o z) (hz0 : singularChainBoundary M 3 z = 0)
    {μ : singularCohomologyB ℤ S2 ℤ 2} (hμ : IsSphereGenerator μ)
    {y : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)}
    (hy : IsCapProduct (p := 1) (q := 2)
      (singularCohomologyB.map ℤ ℤ 2 (directionMap he hu.continuous hu0) μ)
      (cycleClass ℤ (singularChainComplexB ℤ M) 3 ((singularChainLinearEquivFinsupp ℤ M 3).symm z))
      y) : SeibergWitten.IsTuraevClass o he u y := by
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ μ
  refine ⟨inferInstance, inferInstance, ho, hu, hu0, fun θ α hθ hα => ?_⟩
  rw [degree_eq_capChain he hu hu0 hz hz0 hμ hθ hα]
  exact congrArg (fun y => (α y : ℝ)) ((isCapProduct_mk_iff (p := 1) (q := 2)
    (singularCocycleMap ℤ ℤ 2 (directionMap he hu.continuous hu0) φ) hz0).1 hy).symm

variable {v : (x : M) → TangentSpace I x}

/-- The **difference class** of two fields without zeros in a frame: the difference of the
pull-backs of a class of the sphere by their directions. -/
def differenceClass (hu : Continuous fun x => (⟨x, u x⟩ : TangentBundle I M)) (hu0 : ∀ x, u x ≠ 0)
    (hv : Continuous fun x => (⟨x, v x⟩ : TangentBundle I M)) (hv0 : ∀ x, v x ≠ 0)
    (μ : singularCohomologyB ℤ S2 ℤ 2) : singularCohomologyB ℤ M ℤ 2 :=
  singularCohomologyB.map ℤ ℤ 2 (directionMap he hu hu0) μ -
    singularCohomologyB.map ℤ ℤ 2 (directionMap he hv hv0) μ

/-- Elements of a commutative group modulo torsion with the same double are equal. -/
theorem eq_of_two_nsmul_eq {G : Type*} [AddCommGroup G] {c d : G ⧸ AddCommGroup.torsion G}
    (h : 2 • c = 2 • d) : c = d := by
  induction c using QuotientAddGroup.induction_on with | _ x
  induction d using QuotientAddGroup.induction_on with | _ y
  have h1 := (AddCommGroup.mem_torsion _).1 (QuotientAddGroup.eq.1 h)
  obtain ⟨n, hn, hn0⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 h1
  refine QuotientAddGroup.eq.2 ((AddCommGroup.mem_torsion _).2
    (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨n * 2, by positivity, ?_⟩))
  rw [mul_comm, mul_nsmul, smul_add (2 : ℕ), smul_neg]
  exact hn0

/-- The cap product of a class with the class of a cycle exists. -/
theorem exists_isCapProduct {X : Type} [TopologicalSpace X] {p q : ℕ}
    (γ : singularCohomologyB ℤ X ℤ q) {z : singularChain X (p + q)}
    (hz : singularChainBoundary X (p + q) z = 0) :
    ∃ y, IsCapProduct γ (cycleClass ℤ (singularChainComplexB ℤ X) (p + q)
      ((singularChainLinearEquivFinsupp ℤ X (p + q)).symm z)) y := by
  obtain ⟨α, rfl⟩ := Submodule.Quotient.mk_surjective _ γ
  exact ⟨_, (isCapProduct_mk_iff α hz).2 rfl⟩

/-- The cap product of a class with the class of a cycle is unique. -/
theorem eq_of_isCapProduct {X : Type} [TopologicalSpace X] {p q : ℕ}
    {γ : singularCohomologyB ℤ X ℤ q} {z : singularChain X (p + q)}
    (hz : singularChainBoundary X (p + q) z = 0) {y y' : (singularHomologyB ℤ p).obj (TopCat.of X)}
    (h : IsCapProduct γ (cycleClass ℤ (singularChainComplexB ℤ X) (p + q)
      ((singularChainLinearEquivFinsupp ℤ X (p + q)).symm z)) y)
    (h' : IsCapProduct γ (cycleClass ℤ (singularChainComplexB ℤ X) (p + q)
      ((singularChainLinearEquivFinsupp ℤ X (p + q)).symm z)) y') : y = y' := by
  obtain ⟨α, rfl⟩ := Submodule.Quotient.mk_surjective _ γ
  exact ((isCapProduct_mk_iff α hz).1 h).trans ((isCapProduct_mk_iff α hz).1 h').symm

/-- The cap product of a difference of classes. -/
theorem isCapProduct_sub {X : Type} [TopologicalSpace X] {p q : ℕ}
    {γ γ' : singularCohomologyB ℤ X ℤ q} {z : singularChain X (p + q)}
    (hz : singularChainBoundary X (p + q) z = 0)
    {y y' : (singularHomologyB ℤ p).obj (TopCat.of X)}
    (h : IsCapProduct γ (cycleClass ℤ (singularChainComplexB ℤ X) (p + q)
      ((singularChainLinearEquivFinsupp ℤ X (p + q)).symm z)) y)
    (h' : IsCapProduct γ' (cycleClass ℤ (singularChainComplexB ℤ X) (p + q)
      ((singularChainLinearEquivFinsupp ℤ X (p + q)).symm z)) y') :
    IsCapProduct (γ - γ') (cycleClass ℤ (singularChainComplexB ℤ X) (p + q)
      ((singularChainLinearEquivFinsupp ℤ X (p + q)).symm z)) (y - y') := by
  obtain ⟨α, rfl⟩ := Submodule.Quotient.mk_surjective _ γ
  obtain ⟨α', rfl⟩ := Submodule.Quotient.mk_surjective _ γ'
  rw [isCapProduct_mk_iff α hz] at h
  rw [isCapProduct_mk_iff α' hz] at h'
  refine (isCapProduct_mk_iff (α - α') hz).2 ?_
  have hc (β : singularCocyclesB ℤ X ℤ q) := isCycle_singularChainLinearEquivFinsupp_symm _
    (singularChainBoundary_capChain_eq_zero p q (p + q) rfl _ (mem_singularCocycles.1 β.2) z hz)
  rw [h, h']
  refine (cycleClass_sub ℤ p _ _ (hc α) (hc α')).symm.trans ?_
  rw [← map_sub, ← capChain_sub_left]
  rfl

/-- The difference of the classes of a field and its opposite is twice the class of the field,
modulo torsion. -/
theorem mk_sub_eq_two_nsmul {he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {g g' : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)}
    (h : SeibergWitten.IsTuraevClass o he u g) (h' : SeibergWitten.IsTuraevClass o he (-u) g') :
    (QuotientAddGroup.mk (g - g') : _ ⧸ AddCommGroup.torsion _) = 2 • QuotientAddGroup.mk g := by
  obtain ⟨hc, hb, -, -, -, h⟩ := h
  have : LocallyConnectedSpace M := CircleLattice.locallyConnectedSpace_of_boundaryless (I := I)
  refine QuotientAddGroup.eq.2 ((AddCommGroup.mem_torsion _).2 ?_)
  by_contra hne
  obtain ⟨F, α, hF, hα, hα0⟩ := Manifold.exists_isWindingHom_apply_ne_zero I hne
  have e₁ : (α g' : ℝ) = -α g := by
    rw [← h F α hF hα, ← h'.2.2.2.2.2 F α hF hα]
    exact SeibergWitten.degree_neg_field o he F u
  have e₂ : α g' = -α g := by exact_mod_cast e₁
  refine hα0 ?_
  simp only [map_add, map_neg, map_sub, map_nsmul, e₂]
  abel

/-- **Half the first Chern class.**  Let `u` be a smooth vector field without zeros on a closed
oriented three-manifold with a positive frame, let `S` be its spin-c structure, and let `y` be the
Poincaré dual of the difference class of `u` and `-u`.  Then `c` is half the first Chern class of
`S` exactly when `2 c = y`, modulo torsion. -/
theorem isHalfChernClass_iff_dual {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [BoundarylessManifold (𝓡∂ 3) M]
    {o : Manifold.Orientation (𝓡∂ 3) M} {e : Fin 3 → (x : M) → TangentSpace (𝓡∂ 3) x}
    (he : IsLocalFrameOn (𝓡∂ 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    {u : (x : M) → TangentSpace (𝓡∂ 3) x}
    (hu : ContMDiff (𝓡∂ 3) ((𝓡∂ 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      fun x => (⟨x, u x⟩ : TangentBundle (𝓡∂ 3) M))
    (hr : SmoothEulerStructure.IsRelativeVectorField (𝓡∂ 3) u) (hu0 : ∀ x, u x ≠ 0)
    {μ : singularCohomologyB ℤ S2 ℤ 2} (hμ : IsSphereGenerator μ)
    {z : singularChain M 3} (hz : IsFundamentalCycle o z)
    {y : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)}
    (hy : IsCapProduct (p := 1) (q := 2) (differenceClass he hu.continuous hu0
        hu.neg_section.continuous (fun x => neg_ne_zero.2 (hu0 x)) μ)
      (cycleClass ℤ (singularChainComplexB ℤ M) 3 ((singularChainLinearEquivFinsupp ℤ M 3).symm z))
      y)
    (c : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)) ⧸
      AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M))) :
    SeibergWitten.IsHalfChernClass o (SmoothEulerStructure.mk u hr) c ↔
      2 • c = QuotientAddGroup.mk y := by
  have hz0 : singularChainBoundary M 3 z = 0 := hz.boundary_eq_zero
  have hs := hasSmoothCycle hz
  have hv0 : ∀ x, (-u) x ≠ 0 := fun x => neg_ne_zero.2 (hu0 x)
  obtain ⟨y₀, hy₀⟩ := exists_isCapProduct (p := 1) (q := 2)
    (singularCohomologyB.map ℤ ℤ 2 (directionMap he hu.continuous hu0) μ) hz0
  obtain ⟨y₁, hy₁⟩ := exists_isCapProduct (p := 1) (q := 2)
    (singularCohomologyB.map ℤ ℤ 2 (directionMap he hu.neg_section.continuous hv0) μ) hz0
  obtain rfl : y = y₀ - y₁ := eq_of_isCapProduct (p := 1) (q := 2) hz0 hy
    (isCapProduct_sub (p := 1) (q := 2) hz0 hy₀ hy₁)
  have h₀ := isTuraevClass_of_isCapProduct he hu hu0 ho hs hz0 hμ hy₀
  have h₁ := isTuraevClass_of_isCapProduct he hu.neg_section hv0 ho hs hz0 hμ hy₁
  have hc₀ : SeibergWitten.IsHalfChernClass o (SmoothEulerStructure.mk u hr)
      (QuotientAddGroup.mk y₀) := ⟨e, he, u, hr, y₀, rfl, h₀, rfl⟩
  have h2 := mk_sub_eq_two_nsmul h₀ h₁
  refine ⟨fun h => (congrArg (2 • ·) (h.eq hc₀)).trans h2.symm, fun h => ?_⟩
  rw [eq_of_two_nsmul_eq (h.trans h2)]
  exact hc₀

end FurtherNotions.DirectionClass
