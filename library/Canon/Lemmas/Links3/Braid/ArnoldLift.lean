import Canon.Published3.Braid.ArnoldRelations

/-!
# The universal property of Arnold's algebra

Ring homomorphisms out of Arnold's algebra are families of elements that satisfy Arnold's
relations.

## Main results

* `Published3.IsArnoldFamily.lift`: the homomorphism that a family gives.
* `Published3.arnoldAlgebra_algHom_ext`: homomorphisms that agree on the generators are equal.
-/

open Braid

noncomputable section

namespace Published3

variable {n : ℕ} {A : Type*} [Ring A] {ω : Fin n → Fin n → A}

/-- Homomorphisms from Arnold's algebra that agree on the generators are equal. -/
theorem arnoldAlgebra_algHom_ext {Φ Ψ : ArnoldAlgebra n →ₐ[ℤ] A}
    (h : ∀ i j : Fin n, i ≠ j → Φ (ArnoldAlgebra.gen i j) = Ψ (ArnoldAlgebra.gen i j)) :
    Φ = Ψ := by
  refine RingQuot.ringQuot_ext' ℤ _ _ (ExteriorAlgebra.hom_ext (Finsupp.lhom_ext' fun p =>
    LinearMap.ext_ring ?_))
  obtain ⟨p, hp⟩ := p
  induction p using Sym2.ind with
  | _ i j =>
    have hij : i ≠ j := fun e => hp (Sym2.mk_isDiag_iff.2 e)
    have h' := h i j hij
    rw [ArnoldAlgebra.gen, arnoldExterior, dif_neg hij] at h'
    exact h'

namespace IsArnoldFamily

/-- The values of a family on the combinations of unordered pairs. -/
def pairMap (hω : IsArnoldFamily ω) : ({p : Sym2 (Fin n) // ¬ p.IsDiag} →₀ ℤ) →ₗ[ℤ] A :=
  Finsupp.linearCombination ℤ fun p => Sym2.lift ⟨ω, hω.symm⟩ p.1

/-- The value on one pair. -/
theorem pairMap_single (hω : IsArnoldFamily ω) {i j : Fin n} (h : ¬ s(i, j).IsDiag) :
    hω.pairMap (Finsupp.single ⟨s(i, j), h⟩ 1) = ω i j := by
  simp [pairMap]

/-- The values on combinations have square zero. -/
theorem pairMap_mul_self (hω : IsArnoldFamily ω) (v : {p : Sym2 (Fin n) // ¬ p.IsDiag} →₀ ℤ) :
    hω.pairMap v * hω.pairMap v = 0 := by
  have hanti : ∀ v w, hω.pairMap v * hω.pairMap w + hω.pairMap w * hω.pairMap v = 0 := by
    intro v w
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy =>
      rw [map_add, add_mul, mul_add, add_add_add_comm, hx, hy, add_zero]
    | single p c =>
      induction w using Finsupp.induction_linear with
      | zero => simp
      | add x y hx hy =>
        rw [map_add, add_mul, mul_add, add_add_add_comm, hx, hy, add_zero]
      | single q d =>
        obtain ⟨p, hp⟩ := p
        obtain ⟨q, hq⟩ := q
        induction p using Sym2.ind with
        | _ i j =>
          induction q using Sym2.ind with
          | _ k l =>
            simp only [pairMap, Finsupp.linearCombination_single, Sym2.lift_mk, smul_mul_smul_comm]
            rw [hω.anticomm i j k l, smul_neg, mul_comm d c, neg_add_cancel]
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [map_add, add_mul, mul_add, mul_add, hx, hy, zero_add, add_zero, hanti]
  | single p c =>
    obtain ⟨p, hp⟩ := p
    induction p using Sym2.ind with
    | _ i j =>
      simp only [pairMap, Finsupp.linearCombination_single, Sym2.lift_mk, smul_mul_smul_comm,
        hω.sq, smul_zero]

/-- The homomorphism from the exterior algebra takes the element of a pair to the given one. -/
theorem lift_arnoldExterior (hω : IsArnoldFamily ω) (i j : Fin n) :
    ExteriorAlgebra.lift ℤ ⟨hω.pairMap, hω.pairMap_mul_self⟩ (arnoldExterior i j) = ω i j := by
  by_cases h : i = j
  · rw [arnoldExterior, dif_pos h, map_zero, h, hω.diag]
  · rw [arnoldExterior, dif_neg h, ExteriorAlgebra.lift_ι_apply]
    exact hω.pairMap_single _

/-- The homomorphism from Arnold's algebra that sends the generator of each pair to the element
that a family with Arnold's relations gives to it. -/
def lift (hω : IsArnoldFamily ω) : ArnoldAlgebra n →ₐ[ℤ] A :=
  RingQuot.liftAlgHom ℤ ⟨ExteriorAlgebra.lift ℤ ⟨hω.pairMap, hω.pairMap_mul_self⟩, fun x y h => by
    obtain ⟨i, j, k, hij, hjk, hki⟩ := h
    simp only [map_add, map_mul, map_zero, hω.lift_arnoldExterior]
    exact hω.threeTerm i j k hij hjk hki⟩

/-- The homomorphism takes the generator of a pair to the given element. -/
theorem lift_gen (hω : IsArnoldFamily ω) (i j : Fin n) :
    hω.lift (ArnoldAlgebra.gen i j) = ω i j := by
  rw [lift, ArnoldAlgebra.gen, RingQuot.liftAlgHom_mkAlgHom_apply, hω.lift_arnoldExterior]

end IsArnoldFamily

end Published3
