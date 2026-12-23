import Canon.Knot.AlgebraicConcordance
import Canon.Published2.AlgebraicConcordance.Admissible
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.BilinearForm.TensorProduct
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.RingTheory.TensorProduct.Free

/-!
# Lemmas on admissible forms

Over a field the negatives and the orthogonal sums of admissible forms are admissible.  The form of
the trefoil is admissible and negative definite.
-/

open Matrix Module TensorProduct

namespace Published2.AlgebraicConcordance

variable {F U W : Type*} [Field F] [AddCommGroup U] [Module F U] [AddCommGroup W] [Module F W]
  {B : LinearMap.BilinForm F U} {B' : LinearMap.BilinForm F W}

/-- An admissible form over a field lives on a space of finite dimension. -/
theorem IsAdmissible.finiteDimensional (hB : IsAdmissible B) : FiniteDimensional F U := by
  have := hB.1
  have := Module.IsReflexive.of_isPerfPair (B - B.flip)
  infer_instance

/-- A nonsingular form is nondegenerate. -/
theorem nondegenerate_of_isPerfPair (hB : B.IsPerfPair) : B.Nondegenerate :=
  ⟨fun _ hu => hB.bijective_left.1 ((LinearMap.ext hu).trans (map_zero _).symm),
    fun _ hu => hB.bijective_right.1 ((LinearMap.ext hu).trans (map_zero _).symm)⟩

/-- A nondegenerate form on a space of finite dimension is nonsingular. -/
theorem isPerfPair_of_nondegenerate [FiniteDimensional F U] (hB : B.Nondegenerate) :
    B.IsPerfPair :=
  .of_injective ((injective_iff_map_eq_zero _).2 fun u hu => hB.1 u (LinearMap.congr_fun hu))
    ((injective_iff_map_eq_zero _).2 fun u hu => hB.2 u (LinearMap.congr_fun hu))

/-- Admissible forms on spaces of finite dimension. -/
theorem isAdmissible_iff_forall [FiniteDimensional F U] : IsAdmissible B ↔
    (∀ u, (∀ v, B u v = B v u) → u = 0) ∧ ∀ u, (∀ v, B u v = -B v u) → u = 0 := by
  constructor
  · rintro ⟨h, h'⟩
    exact ⟨fun u hu => (nondegenerate_of_isPerfPair h).1 u fun v => sub_eq_zero.2 (hu v),
      fun u hu => (nondegenerate_of_isPerfPair h').1 u fun v => add_eq_zero_iff_eq_neg.2 (hu v)⟩
  · rintro ⟨h, h'⟩
    exact ⟨isPerfPair_of_nondegenerate ⟨fun u hu => h u fun v => sub_eq_zero.1 (hu v),
        fun u hu => h u fun v => (sub_eq_zero.1 (hu v)).symm⟩,
      isPerfPair_of_nondegenerate ⟨fun u hu => h' u fun v => add_eq_zero_iff_eq_neg.1 (hu v),
        fun u hu => h' u fun v => eq_neg_of_add_eq_zero_right (hu v)⟩⟩

/-- The negative of an admissible form. -/
theorem IsAdmissible.neg (hB : IsAdmissible B) : IsAdmissible (-B) := by
  have := hB.finiteDimensional
  rw [isAdmissible_iff_forall] at hB ⊢
  exact ⟨fun u hu => hB.1 u fun v => neg_injective (hu v),
    fun u hu => hB.2 u fun v => neg_injective (hu v)⟩

/-- The sum of two admissible forms. -/
theorem IsAdmissible.orthogonalSum (hB : IsAdmissible B) (hB' : IsAdmissible B') :
    IsAdmissible (B.orthogonalSum B') := by
  have := hB.finiteDimensional
  have := hB'.finiteDimensional
  have h1 (u : U × W) (v : U) : B.orthogonalSum B' u (v, 0) = B u.1 v := by
    simp [LinearMap.BilinForm.orthogonalSum]
  have h1' (u : U × W) (v : U) : B.orthogonalSum B' (v, 0) u = B v u.1 := by
    simp [LinearMap.BilinForm.orthogonalSum]
  have h2 (u : U × W) (v : W) : B.orthogonalSum B' u (0, v) = B' u.2 v := by
    simp [LinearMap.BilinForm.orthogonalSum]
  have h2' (u : U × W) (v : W) : B.orthogonalSum B' (0, v) u = B' v u.2 := by
    simp [LinearMap.BilinForm.orthogonalSum]
  rw [isAdmissible_iff_forall] at hB hB' ⊢
  refine ⟨fun u hu => Prod.ext (hB.1 _ fun v => ?_) (hB'.1 _ fun v => ?_),
    fun u hu => Prod.ext (hB.2 _ fun v => ?_) (hB'.2 _ fun v => ?_)⟩
  · rw [← h1, hu, h1']
  · rw [← h2, hu, h2']
  · rw [← h1, hu, h1']
  · rw [← h2, hu, h2']

/-- The form of the trefoil is admissible. -/
theorem isAdmissible_trefoil :
    IsAdmissible (!![-1, 1; 0, -1] : Matrix (Fin 2) (Fin 2) ℚ).toBilin' := by
  refine isAdmissible_iff_forall.2 ⟨fun u h => ?_, fun u h => ?_⟩ <;>
  · have h0 := h ![1, 0]
    have h1 := h ![0, 1]
    simp [toBilin'_apply, Fin.sum_univ_two] at h0 h1
    ext i
    fin_cases i <;> simp <;> linarith

/-- The form of the trefoil is negative definite. -/
theorem baseChange_trefoil_neg {u : ℝ ⊗[ℚ] (Fin 2 → ℚ)} (hu : u ≠ 0) :
    (!![-1, 1; 0, -1] : Matrix (Fin 2) (Fin 2) ℚ).toBilin'.baseChange ℝ u u < 0 := by
  let b := Algebra.TensorProduct.basis ℝ (Pi.basisFun ℚ (Fin 2))
  have h := b.sum_repr u
  set r := b.repr u 0 with hr
  set s := b.repr u 1 with hs
  have h' : u = r • b 0 + s • b 1 := by rw [← h, Fin.sum_univ_two]
  have h0 : r ≠ 0 ∨ s ≠ 0 := by
    by_contra! h0
    exact hu (by rw [h', h0.1, h0.2, zero_smul, zero_smul, add_zero])
  have hb (i : Fin 2) : b i = 1 ⊗ₜ Pi.single i 1 := by simp [b]
  have hv : (!![-1, 1; 0, -1] : Matrix (Fin 2) (Fin 2) ℚ).toBilin'.baseChange ℝ u u =
      -r ^ 2 + r * s - s ^ 2 := by
    rw [h', hb, hb]
    simp [toBilin'_apply, Fin.sum_univ_two]
    ring
  rw [hv]
  rcases h0 with h0 | h0 <;>
    nlinarith [sq_nonneg (r - s), sq_pos_of_ne_zero h0, sq_nonneg r, sq_nonneg s]

end Published2.AlgebraicConcordance
