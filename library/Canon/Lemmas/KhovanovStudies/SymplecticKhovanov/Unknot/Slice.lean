/-
The slice of one arc is the space of traceless two-by-two matrices.
-/
import Canon.Lemmas.KhovanovStudies.SymplecticKhovanov.Unknot.RealSphere
import Canon.SymplecticKhovanov.Slice
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# The slice of one arc

For one arc the slice is the space of traceless two-by-two matrices, and its fibres are the
quadrics of the conjugate transpose.

## Main definitions and results

* `KhovanovStudies.SymplecticKhovanov.adjointMap`: the conjugate transpose.
* `KhovanovStudies.SymplecticKhovanov.fibre_one`: the fibres.
* `KhovanovStudies.SymplecticKhovanov.doubleLocus_zero`: the locus of a double eigenvalue.
-/

open Set EmbeddedKahler SymplecticKhovanov Polynomial
open scoped InnerProductSpace ComplexConjugate

noncomputable section

namespace KhovanovStudies.SymplecticKhovanov

/-- Conjugate transposition of the matrices of the slice of one arc. -/
def adjointMap : Slice 1 →L[ℝ] Slice 1 :=
  haveI : FiniteDimensional ℝ (Slice 1) := FiniteDimensional.trans ℝ ℂ (Slice 1)
  LinearMap.toContinuousLinearMap
    { toFun := fun v => ⟨WithLp.toLp 2 fun p => conj (v.1 (p.1, p.2.2, p.2.1)), fun i hi => by
        have h := congrArg (starRingEnd ℂ) (v.2 i hi)
        rw [map_add, map_zero] at h
        simpa using h⟩
      map_add' := fun v w => by ext p; simp
      map_smul' := fun c v => by ext p; simp [← Complex.coe_smul] }

/-- The entries of the conjugate transpose. -/
@[simp] theorem adjointMap_apply (v : Slice 1) (p : Fin 1 × Fin 2 × Fin 2) :
    (adjointMap v).1 p = conj (v.1 (p.1, p.2.2, p.2.1)) := rfl

/-- The conjugate transpose is a conjugation. -/
theorem isConjugation_adjointMap : IsConjugation (E := Slice 1) adjointMap where
  apply_apply v := by ext p; simp
  map_smul c v := by ext p; simp
  inner_map v w := by
    simp only [Submodule.coe_inner, PiLp.inner_apply, RCLike.inner_apply, adjointMap_apply,
      RCLike.conj_conj]
    refine Fintype.sum_equiv ((Equiv.refl _).prodCongr (Equiv.prodComm _ _)) _ _ fun p => ?_
    obtain ⟨i, a, b⟩ := p
    simp [mul_comm]

/-- The determinant of a matrix of the slice of one arc, up to sign, is half its square. -/
theorem quad_adjointMap (y : Slice 1) : quad (E := Slice 1) adjointMap y =
    2 * (y.1 (0, 0, 0) ^ 2 + y.1 (0, 0, 1) * y.1 (0, 1, 0)) := by
  have h := eq_neg_of_add_eq_zero_right (y.2 0 rfl)
  simp [quad, PiLp.inner_apply, Fintype.sum_prod_type, Fin.sum_univ_two, h]
  ring

/-- The characteristic polynomial of a matrix of the slice of one arc. -/
theorem charpoly_sliceMatrix (y : Slice 1) :
    (sliceMatrix y).charpoly = X ^ 2 - C (quad (E := Slice 1) adjointMap y / 2) := by
  have hM : Matrix.reindex (Equiv.uniqueProd (Fin 2) (Fin 1)) (Equiv.uniqueProd (Fin 2) (Fin 1))
      (sliceMatrix y) = !![y.1 (0, 0, 0), y.1 (0, 0, 1); y.1 (0, 1, 0), -y.1 (0, 0, 0)] := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [sliceMatrix, eq_neg_of_add_eq_zero_right (y.2 0 rfl)]
  rw [← Matrix.charpoly_reindex (Equiv.uniqueProd (Fin 2) (Fin 1)), hM, Matrix.charpoly_fin_two]
  simp [Matrix.trace_fin_two, Matrix.det_fin_two, quad_adjointMap]
  ring

/-- The fibres of the slice of one arc are quadrics. -/
theorem fibre_one (μ : Fin (2 * 1) → ℂ) :
    fibre 1 μ = quadric (E := Slice 1) adjointMap ((μ 0 - μ 1) ^ 2 / 2) := by
  have hp : ∏ k : Fin (2 * 1), (X - C (μ k - (∑ j, μ j) / (2 * (1 : ℕ)))) =
      X ^ 2 - C ((μ 0 - μ 1) ^ 2 / 2 / 2) := by
    rw [show ∏ k : Fin (2 * 1), (X - C (μ k - (∑ j, μ j) / (2 * (1 : ℕ)))) =
      (X - C ((μ 0 - μ 1) / 2)) * (X + C ((μ 0 - μ 1) / 2)) by
        rw [Fin.prod_univ_two, Fin.sum_univ_two, sub_eq_add_neg X (C _), ← C_neg]
        rw [sub_eq_add_neg X (C _), ← C_neg, sub_eq_add_neg X (C _), ← C_neg]
        congr 3 <;> push_cast <;> ring]
    rw [show (μ 0 - μ 1) ^ 2 / 2 / 2 = ((μ 0 - μ 1) / 2) ^ 2 by ring, C_pow]
    ring
  ext y
  change (sliceMatrix y).charpoly = _ ↔ quad (E := Slice 1) adjointMap y = _
  rw [charpoly_sliceMatrix, hp, sub_right_inj, C_inj, div_left_inj' two_ne_zero]

/-- The locus of a double eigenvalue zero is the origin. -/
theorem doubleLocus_zero (others : Fin (2 * 0) → ℂ) : doubleLocus 0 0 others = {0} := by
  have : IsEmpty (Fin (2 * 0)) := Fin.isEmpty'
  ext y
  rw [doubleLocus, mem_ofPred_eq, charpoly_sliceMatrix, Fintype.prod_empty, mul_one, C_0, sub_zero,
    zero_smul, zero_sub, mem_singleton_iff]
  constructor
  · rintro ⟨-, h⟩
    have htop : LinearMap.ker (Matrix.toLin' (-sliceMatrix y)) = ⊤ := by
      refine Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) ?_)
      simpa [Module.finrank_pi] using h
    rw [LinearMap.ker_eq_top, map_eq_zero_iff _ Matrix.toLin'.injective, neg_eq_zero] at htop
    ext ⟨i, a, b⟩
    obtain rfl : i = 0 := Fin.fin_one_eq_zero i
    simpa [sliceMatrix] using congrFun (congrFun htop (0, a)) (0, b)
  · rintro rfl
    have h0 : sliceMatrix (0 : Slice 1) = 0 := by
      ext p q
      simp [sliceMatrix, Fin.fin_one_eq_zero p.1, Fin.fin_one_eq_zero q.1]
    rw [h0, neg_zero, map_zero, LinearMap.ker_zero, finrank_top]
    simp [quad]

end KhovanovStudies.SymplecticKhovanov
