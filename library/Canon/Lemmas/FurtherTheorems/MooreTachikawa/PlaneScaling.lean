/-
Weights of the coordinates of the symplectic plane.
-/
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.Holonomic.Symplectic
import Canon.Lemmas.Hamiltonian.Plane
import Mathlib.RingTheory.Nullstellensatz

/-!
# Weights of the coordinates of the plane

## Main definitions

* `FurtherTheorems.MooreTachikawa.scalingPoint t`: the point `t` of `ℂ^×`.

## Main results

* `FurtherTheorems.MooreTachikawa.not_isomorphic_planeVariety`: the scalings tell symplectic planes
  apart.
* `FurtherTheorems.MooreTachikawa.weights_add_eq`: the weight of the bracket of the plane is the sum of
  the weights of the coordinates.
* `FurtherTheorems.MooreTachikawa.sub_mem_radical_of_planeAct`: a function that the torus fixes is
  constant where the moment map vanishes.
-/

noncomputable section

open TensorProduct HopfAlgebra MvPolynomial HamiltonianWitness GarsideBaxter.MooreTachikawa
open LaurentPolynomial (T)

namespace FurtherTheorems.MooreTachikawa

/-- The point of `ℂ^×` with parameter `t`. -/
def scalingPoint (t : ℂˣ) : LaurentPolynomial ℂ →ₐ[ℂ] ℂ :=
  AddMonoidAlgebra.lift ℂ ℂ ℤ ((Units.coeHom ℂ).comp (zpowersHom ℂˣ t))

/-- The value of a point at a power of the variable. -/
theorem scalingPoint_T (t : ℂˣ) (n : ℤ) : scalingPoint t (T n) = (t : ℂ) ^ n :=
  (AddMonoidAlgebra.lift_single ..).trans (by simp)

/-- The planes scaled with weights `(1, 1)` and `(2, 0)` are not isomorphic: the point `-1` fixes all
functions on the second. -/
theorem not_isomorphic_planeVariety : ¬ (planeVariety 1 1 rfl).Isomorphic (planeVariety 2 0 rfl) := by
  rintro ⟨e, -, -, -, hs⟩
  let f : PoissonPlane.Plane ℂ ≃ₐ[ℂ] PoissonPlane.Plane ℂ := e
  have h1 : (planeScaling 1 1 rfl).act (scalingPoint (-1)) (X 0) = -X 0 :=
    (planeScaling_act rfl _ _).trans (by simp [weightAct_X, scalingPoint_T])
  have h2 : ∀ p, (planeScaling 2 0 rfl).act (scalingPoint (-1)) p = p := fun p ↦
    (planeScaling_act rfl _ _).trans <|
      DFunLike.congr_fun (g := AlgHom.id ℂ (PoissonPlane.Plane ℂ)) (MvPolynomial.algHom_ext fun u ↦ by
        fin_cases u <;> simp [weightAct_X, scalingPoint_T]) p
  have h : f (-X 0) = f (X 0) :=
    ((congrArg f h1).symm.trans (hs ⟨⟩ (scalingPoint (-1)) (X 0 : PoissonPlane.Plane ℂ))).trans (h2 _)
  exact X_ne_zero (R := ℂ) (0 : Fin 2) (neg_eq_self.1 (f.injective h))

/-- Weights of the coordinates that scale the bracket of the plane as a form of weight `n` add up
to `n`. -/
theorem weights_add_eq {a b n : ℤ}
    (h : ∀ t : LaurentPolynomial ℂ →ₐ[ℂ] ℂ,
      t (T n) • weightAct (planeWeight a b) t (planePoisson.bracket (X 0) (X 1)) =
        planePoisson.bracket (weightAct (planeWeight a b) t (X 0))
          (weightAct (planeWeight a b) t (X 1))) : a + b = n := by
  have h2 := congrArg (MvPolynomial.eval fun _ : Fin 2 ↦ (0 : ℂ))
    (h (scalingPoint (Units.mk0 2 two_ne_zero)))
  simp only [weightAct_X, map_smul, LinearMap.smul_apply, scalingPoint_T,
    show planePoisson.bracket (X 0) (X 1) = 1 from PoissonPlane.planeBracket_X_X 1, map_one,
    MvPolynomial.smul_eval, mul_one, Units.val_mk0, planeWeight, Matrix.cons_val_zero,
    Matrix.cons_val_one] at h2
  rw [← zpow_add₀ two_ne_zero] at h2
  have h3 : (2 : ℝ) ^ n = 2 ^ (b + a) :=
    Complex.ofReal_injective (by push_cast; exact h2)
  rw [add_comm]
  exact (zpow_right_injective₀ two_pos (by norm_num) h3).symm

/-- A polynomial in the coordinates of the plane fixed by the torus is constant where `x y = 0`. -/
theorem sub_mem_radical_of_planeAct {p : PoissonPlane.Plane ℂ} (hp : ∀ g, planeAct g p = p) :
    p - C (eval 0 p) ∈ (Ideal.span {(X 0 * X 1 : PoissonPlane.Plane ℂ)}).radical := by
  have hev : ∀ (t : ℂˣ) (v : Fin 2 → ℂ), eval ![((t⁻¹ : ℂˣ) : ℂ) * v 0, t * v 1] p = eval v p :=
    fun t v ↦ by
      conv_rhs => rw [← hp (point t)]
      rw [planeAct, ← coe_aeval_eq_eval, ← coe_aeval_eq_eval, RingHom.coe_coe, RingHom.coe_coe,
        ← AlgHom.comp_apply]
      refine DFunLike.congr_fun (MvPolynomial.algHom_ext fun i ↦ ?_) p
      fin_cases i <;> simp [point_character]
  have hline : ∀ v : Fin 2 → ℂ, (∀ t : ℂˣ, eval ((t : ℂ) • v) p = eval v p) →
      eval v p = eval 0 p := fun v hv ↦ by
    let q : Polynomial ℂ := aeval (fun i ↦ Polynomial.C (v i) * Polynomial.X) p
    have hq : ∀ s, q.eval s = eval (s • v) p := fun s ↦ by
      rw [← Polynomial.coe_aeval_eq_eval, ← coe_aeval_eq_eval, RingHom.coe_coe,
        ← AlgHom.comp_apply]
      exact DFunLike.congr_fun (MvPolynomial.algHom_ext fun i ↦ by simp [mul_comm s]) p
    have h := Polynomial.eq_of_infinite_eval_eq q (Polynomial.C (eval v p))
      ((Set.infinite_of_finite_compl (s := {s : ℂ | s ≠ 0}) (by simp)).mono fun s hs ↦ by
        simpa [hq] using hv (Units.mk0 s hs))
    simpa [hq] using (congrArg (Polynomial.eval 0) h).symm
  rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ), mem_vanishingIdeal_iff]
  intro v hv
  have h0 : v 0 * v 1 = 0 := by simpa using hv _ (Ideal.subset_span rfl)
  rw [map_sub, aeval_C, sub_eq_zero]
  refine hline v fun t ↦ ?_
  rcases mul_eq_zero.1 h0 with h | h
  · exact (congrArg (eval · p) (funext fun i ↦ by fin_cases i <;> simp [h])).trans (hev t v)
  · exact (congrArg (eval · p) (funext fun i ↦ by fin_cases i <;> simp [h])).trans (hev t⁻¹ v)

end FurtherTheorems.MooreTachikawa
