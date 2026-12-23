/-
The sign of a border without unknowns from conditions on the solutions.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.MovedSigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SeveralEquations
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.WithForms

/-!
# Signs from conditions on the solutions

A border without unknowns for an operator has a sign.  If linear forms give coordinates on the
solutions, then the operator together with these forms is invertible, and it has a sign, too.  The
two differ by the sign of the equations of the border on the solutions.

## Main results

* `FurtherProofs.InstantonKnot.WeakSpaces.HasSign.eq_sign_det_mul`: **the two signs**.
-/

open SingularInstanton (Border)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {X E F : Type*} [AddCommGroup X] [Module ℝ X] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace E] [CompleteSpace F]
  {𝒟 : Set (E →L[ℝ] F)} {σ : BorderFunction E F} {U : Submodule ℝ X} {W : WeakSpaces U E F}
  {f : Border X X} {L : E →L[ℝ] F} {s : ℤ} {k : ℕ} {ℓ : E →L[ℝ] Fin k → ℝ}

/-- **The sign of a border without unknowns** and that of the operator with conditions which are
positive on solutions `x` differ by the sign of the equations of the border on these solutions. -/
theorem WeakSpaces.HasSign.eq_sign_det_mul (h : W.HasSign L σ f s) (hσ : Orients 𝒟 σ)
    (h𝒟 : IsOperatorClass 𝒟) (hL : L ∈ 𝒟) (hm : f.m = 0) (hn : f.n = k)
    (hi : (withForms L ℓ).IsInvertible) {w : Fin k → U} {x : Fin k → E}
    (hx : ∀ j, W.incl (x j) = W.value (w j)) (hx0 : ∀ j, L (x j) = 0)
    (hpos : 0 < (Matrix.of fun i j => ℓ (x j) i).det) :
    s = SignType.sign (Matrix.of fun i j => f.Q (w j) (Fin.cast hn.symm i)).det *
      σ (withForms L ℓ) := by
  obtain ⟨R, hR, rfl⟩ := h
  obtain ⟨m, n, ψ, Q, M⟩ := f
  obtain rfl : m = 0 := hm
  obtain rfl : n = k := hn
  obtain ⟨A, hA, hQ⟩ := hR.exists_lastMap
  have h1 := (hσ.orientation h𝒟).sign_eq_sign_det_mul (z := ⟨L, hL⟩) rfl rfl
    (corner_withForms L ℓ) hi hR.toHasVectors.corner_eq hR.isInvertible hx0 hpos
  refine h1.trans (congrArg (· * _) ?_)
  have h2 (j : Fin n) : Q (w j) = A (R (x j, 0)).2 := by
    have h3 := hQ (x j, 0) (w j) (R (x j, 0)).2 (hx j) (Prod.ext ?_ rfl)
    · rw [Matrix.mulVec_zero, add_zero] at h3
      exact h3
    · exact (hR.fst_eq (x j) 0).trans (by simp [hx0])
  have h3 : (Matrix.of fun i j => Q (w j) i) =
      LinearMap.toMatrix' (A : (Fin n → ℝ) →ₗ[ℝ] Fin n → ℝ) *
        Matrix.of fun i j => (R (x j, 0)).2 i := by
    ext i j
    exact (congrFun (h2 j) i).trans
      (congrFun (LinearMap.toMatrix'_mulVec (A : (Fin n → ℝ) →ₗ[ℝ] Fin n → ℝ) _) i).symm
  change _ = ((SignType.sign (Matrix.of fun i j => Q (w j) i).det : SignType) : ℤ)
  rw [h3, Matrix.det_mul, LinearMap.det_toMatrix', sign_mul, sign_pos hA, one_mul]
  rfl

end FurtherProofs.InstantonKnot
