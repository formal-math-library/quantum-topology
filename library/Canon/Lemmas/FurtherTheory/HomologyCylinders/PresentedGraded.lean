/-
The rationalised graded Lie ring of a congruence filtration, by generators and relations.
-/
import Canon.GroupTheory.Congruence.Filtration
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# The graded vector space that a sequence of relations presents

A sequence of relations on a monoid presents a rational vector space: one generator `{x}` of degree
`k ≥ 1` for every `x` that is related to `1` in the place `k`, and the relation `{x} + {y} = {z}`
whenever `x y` and `z` are related in the place `k + 1`.  When the relations are those of a
congruence filtration `T`, this is the rationalisation of the graded Lie ring of `T`, with its
classes.  So the latter depends on the relations alone, and for the Y-filtration of homology
cylinders on the `Y_k`-equivalences.

## Main definitions

* `CongruenceFiltration.PresentedGraded r`: the vector space that the relations `r` present.

## Main results

* `CongruenceFiltration.exists_presentedEquiv`: its isomorphism onto `ℚ ⊗ T.AssociatedGraded`.
-/

noncomputable section

open scoped TensorProduct

namespace CongruenceFiltration

variable {M : Type*} [Monoid M]

/-- The relations `{x} + {y} = {z}` of degree `k ≥ 1`, for `x`, `y`, `z` related to `1` in the place
`k` and `x y` related to `z` in the place `k + 1`. -/
def presentedRelations (r : ℕ → M → M → Prop) :
    Submodule ℚ ((Σ k : ℕ+, {x : M // r k x 1}) →₀ ℚ) :=
  Submodule.span ℚ {v | ∃ (k : ℕ+) (x y z : {x : M // r k x 1}), r (k + 1) (x * y) z ∧
    v = Finsupp.single ⟨k, x⟩ 1 + Finsupp.single ⟨k, y⟩ 1 - Finsupp.single ⟨k, z⟩ 1}

/-- The rational vector space that a sequence `r` of relations presents. -/
def PresentedGraded (r : ℕ → M → M → Prop) : Type _ :=
  ((Σ k : ℕ+, {x : M // r k x 1}) →₀ ℚ) ⧸ presentedRelations r
deriving AddCommGroup, Module ℚ

namespace PresentedGraded

variable {r : ℕ → M → M → Prop}

/-- The generator `{x}` of degree `k`. -/
def of (k : ℕ+) (x : M) (hx : r k x 1) : PresentedGraded r :=
  (presentedRelations r).mkQ (Finsupp.single ⟨k, x, hx⟩ 1)

/-- The relations hold. -/
theorem of_add (k : ℕ+) {x y z : M} (hx : r k x 1) (hy : r k y 1) (hz : r k z 1)
    (h : r (k + 1) (x * y) z) : of k x hx + of k y hy = of k z hz :=
  (Submodule.Quotient.eq _).2 (Submodule.subset_span ⟨k, ⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩, h, rfl⟩)

/-- Linear maps that agree on the generators are equal. -/
theorem hom_ext {V : Type*} [AddCommGroup V] [Module ℚ V] {φ ψ : PresentedGraded r →ₗ[ℚ] V}
    (h : ∀ (k : ℕ+) x (hx : r k x 1), φ (of k x hx) = ψ (of k x hx)) : φ = ψ :=
  Submodule.linearMap_qext _ (Finsupp.lhom_ext' fun p => LinearMap.ext_ring (h p.1 p.2.1 p.2.2))

/-- A family of functions that satisfies the relations extends to a linear map. -/
theorem exists_linearMap {V : Type*} [AddCommGroup V] [Module ℚ V]
    (f : ∀ (k : ℕ+) (x : M), r k x 1 → V)
    (hf : ∀ (k : ℕ+) {x y z : M} (hx : r k x 1) (hy : r k y 1) (hz : r k z 1),
      r (k + 1) (x * y) z → f k x hx + f k y hy = f k z hz) :
    ∃ φ : PresentedGraded r →ₗ[ℚ] V, ∀ (k : ℕ+) x (hx : r k x 1), φ (of k x hx) = f k x hx := by
  refine ⟨(presentedRelations r).liftQ (Finsupp.linearCombination ℚ fun p => f p.1 p.2.1 p.2.2)
    (Submodule.span_le.2 ?_), fun k x hx =>
      (Finsupp.linearCombination_single ..).trans (one_smul ..)⟩
  rintro _ ⟨k, x, y, z, h, rfl⟩
  simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_add,
    Finsupp.linearCombination_single, one_smul, sub_eq_zero]
  exact hf k x.2 y.2 z.2 h

end PresentedGraded

variable (T : CongruenceFiltration M)

/-- Every element of degree `k` of the graded Lie ring is a class. -/
theorem ofMul_unitsMk_surjective (k : ℕ+) (a : Additive (T.gradedPiece k)) :
    ∃ (x : M) (hx : T.rel k x 1), Additive.ofMul ⟨T.unitsMk k x, x, rfl, hx⟩ = a := by
  obtain ⟨x, hxa, hx⟩ := (Additive.toMul a).2
  exact ⟨x, hx, Additive.toMul.injective (Subtype.ext hxa)⟩

/-- A family of functions that takes products to sums and agrees on congruent elements extends to
the rationalisation of the graded Lie ring. -/
theorem exists_linearMap_tensorProduct {V : Type*} [AddCommGroup V] [Module ℚ V]
    (f : ∀ (k : ℕ+) (x : M), T.rel k x 1 → V)
    (hf : ∀ (k : ℕ+) {x y z : M} (hx : T.rel k x 1) (hy : T.rel k y 1) (hz : T.rel k z 1),
      T.rel ((k : ℕ) + 1) (x * y) z → f k x hx + f k y hy = f k z hz) :
    ∃ φ : ℚ ⊗[ℤ] T.AssociatedGraded →ₗ[ℚ] V, ∀ (k : ℕ+) x (hx : T.rel k x 1),
      φ (1 ⊗ₜ DirectSum.of (fun n => Additive (T.gradedPiece n)) k
        (Additive.ofMul ⟨T.unitsMk k x, x, rfl, hx⟩)) = f k x hx := by
  have hone : ∀ k : ℕ+, f k 1 ((T.rel k).refl 1) = 0 := fun k => by
    have h := hf k ((T.rel k).refl 1) ((T.rel k).refl 1) ((T.rel k).refl 1)
      (by rw [mul_one]; exact (T.rel _).refl 1)
    simpa using h
  have hwell : ∀ (k : ℕ+) (x y : M) (hx : T.rel k x 1) (hy : T.rel k y 1),
      T.unitsMk k x = T.unitsMk k y → f k x hx = f k y hy := fun k x y hx hy h => by
    have h' := hf k hx ((T.rel k).refl 1) hy (by rw [mul_one]; exact Aux.unitsMk_eq_iff.1 h)
    rwa [hone, add_zero] at h'
  let p : ∀ k : ℕ+, Additive (T.gradedPiece k) →+ V := fun k =>
    AddMonoidHom.mk' (fun a => f k a.toMul.2.choose a.toMul.2.choose_spec.2) fun a b => by
      obtain ⟨ha, ha'⟩ := a.toMul.2.choose_spec
      obtain ⟨hb, hb'⟩ := b.toMul.2.choose_spec
      obtain ⟨hab, hab'⟩ := (a + b).toMul.2.choose_spec
      refine (hf k ha' hb' hab' (Aux.unitsMk_eq_iff.1 ?_)).symm
      rw [hab, map_mul, ha, hb]
      rfl
  refine ⟨LinearMap.liftBaseChange ℚ (DirectSum.toAddMonoid p).toIntLinearMap, fun k x hx => ?_⟩
  rw [LinearMap.liftBaseChange_tmul, one_smul]
  change DirectSum.toAddMonoid p (DirectSum.of _ k _) = _
  rw [DirectSum.toAddMonoid_of]
  obtain ⟨hc, hc'⟩ := (⟨T.unitsMk k x, x, rfl, hx⟩ : T.gradedPiece k).2.choose_spec
  exact hwell k _ _ hc' hx hc

/-- Linear maps on the rationalisation of the graded Lie ring that agree on the classes are
equal. -/
theorem tensorProduct_hom_ext {V : Type*} [AddCommGroup V] [Module ℚ V]
    {φ ψ : ℚ ⊗[ℤ] T.AssociatedGraded →ₗ[ℚ] V}
    (h : ∀ (k : ℕ+) x (hx : T.rel k x 1),
      φ (1 ⊗ₜ DirectSum.of (fun n => Additive (T.gradedPiece n)) k
        (Additive.ofMul ⟨T.unitsMk k x, x, rfl, hx⟩)) =
      ψ (1 ⊗ₜ DirectSum.of (fun n => Additive (T.gradedPiece n)) k
        (Additive.ofMul ⟨T.unitsMk k x, x, rfl, hx⟩))) : φ = ψ := by
  refine LinearMap.ext fun z => ?_
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero]
  | add z w hz hw => rw [map_add, map_add, hz, hw]
  | tmul q u =>
    rw [← mul_one q, ← smul_eq_mul, ← TensorProduct.smul_tmul', map_smul, map_smul]
    congr 1
    induction u using DirectSum.induction_on with
    | zero => rw [TensorProduct.tmul_zero, map_zero, map_zero]
    | add u v hu hv => rw [TensorProduct.tmul_add, map_add, map_add, hu, hv]
    | of k a =>
      obtain ⟨x, hx, rfl⟩ := T.ofMul_unitsMk_surjective k a
      exact h k x hx

/-- **The rationalised graded Lie ring by generators and relations**: when `r` are the relations of
`T`, the vector space that they present is `ℚ ⊗ T.AssociatedGraded`, and the generators are the
classes. -/
theorem exists_presentedEquiv {r : ℕ → M → M → Prop} (h : ∀ (k : ℕ+) x y, T.rel k x y ↔ r k x y) :
    ∃ e : PresentedGraded r ≃ₗ[ℚ] ℚ ⊗[ℤ] T.AssociatedGraded, ∀ (k : ℕ+) x (hx : r k x 1),
      e (PresentedGraded.of k x hx) =
        1 ⊗ₜ DirectSum.of (fun n => Additive (T.gradedPiece n)) k
          (Additive.ofMul ⟨T.unitsMk k x, x, rfl, (h k x 1).2 hx⟩) := by
  obtain ⟨φ, hφ⟩ := PresentedGraded.exists_linearMap (r := r)
    (fun k x hx => (1 : ℚ) ⊗ₜ[ℤ] DirectSum.of (fun n => Additive (T.gradedPiece n)) k
          (Additive.ofMul ⟨T.unitsMk k x, x, rfl, (h k x 1).2 hx⟩)) fun k x y z hx hy hz hxy => by
    rw [← TensorProduct.tmul_add, ← map_add, ← ofMul_mul]
    congr 3
    exact Subtype.ext ((map_mul (T.unitsMk k) x y).symm.trans
      (Aux.unitsMk_eq_iff.2 ((h (k + 1) _ _).2 hxy)))
  obtain ⟨ψ, hψ⟩ := T.exists_linearMap_tensorProduct
    (fun k x hx => PresentedGraded.of (r := r) k x ((h k x 1).1 hx)) fun k x y z hx hy hz hxy =>
      PresentedGraded.of_add k _ _ _ ((h (k + 1) _ _).1 hxy)
  refine ⟨.ofLinearMap φ ψ (T.tensorProduct_hom_ext fun k x hx => ?_)
    (PresentedGraded.hom_ext fun k x hx => ?_), hφ⟩
  · rw [LinearMap.comp_apply, hψ k x hx, hφ, LinearMap.id_apply]
  · rw [LinearMap.comp_apply, hφ, hψ k x ((h k x 1).2 hx), LinearMap.id_apply]

end CongruenceFiltration

end
