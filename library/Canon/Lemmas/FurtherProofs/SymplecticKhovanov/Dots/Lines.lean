/-
Conditions on the lines that are the images of singular matrices.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Dots.Condition
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Fold.RootValues

/-!
# Conditions on lines

A map to the singular matrices gives a line at every point, the image of the matrix.  The points at
which the line has a given slope satisfy a condition of codimension two.

## Main definitions

* `SeidelSmith.slope A`: the slope of the image of the matrix `A`.
* `SeidelSmith.lineCondition v hv`: the condition on the slope.

## Main results

* `SeidelSmith.isClosed_graph_lineCondition`: the graph of the slope is closed.
* `SeidelSmith.isClosed_fibre_lineCondition`: the lines of one slope are a closed subset.
-/

open Set Matrix
open scoped Manifold ContDiff

noncomputable section

namespace SeidelSmith

/-- The slope of the line onto which the singular matrix maps; zero for the vertical line. -/
def slope (A : Matrix (Fin 2) (Fin 2) ℂ) : ℂ := (A * Aᴴ) 1 0 / (A * Aᴴ) 0 0

theorem mul_conjTranspose_apply_self (A : Matrix (Fin 2) (Fin 2) ℂ) (i : Fin 2) :
    (A * Aᴴ) i i = ((‖A i 0‖ ^ 2 + ‖A i 1‖ ^ 2 : ℝ) : ℂ) := by
  simp [mul_apply, Fin.sum_univ_two, Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem mul_conjTranspose_apply_ne_zero_iff {A : Matrix (Fin 2) (Fin 2) ℂ} :
    (A * Aᴴ) 0 0 ≠ 0 ↔ A 0 ≠ 0 := by
  rw [mul_conjTranspose_apply_self, Ne, Complex.ofReal_eq_zero, not_iff_not]
  constructor
  · intro h
    have h0 := sq_nonneg ‖A 0 0‖
    have h1 := sq_nonneg ‖A 0 1‖
    funext j
    fin_cases j
    · simpa using (by linarith : ‖A 0 0‖ ^ 2 = 0)
    · simpa using (by linarith : ‖A 0 1‖ ^ 2 = 0)
  · intro h
    simp [h]

/-- The lower row is the slope times the upper one. -/
theorem slope_mul {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : A.det = 0) (h : A 0 ≠ 0) (j : Fin 2) :
    slope A * A 0 j = A 1 j := by
  rw [det_fin_two] at hA
  rw [slope, div_mul_eq_mul_div, div_eq_iff (mul_conjTranspose_apply_ne_zero_iff.2 h)]
  simp only [mul_apply, Fin.sum_univ_two, conjTranspose_apply, RCLike.star_def]
  revert j
  exact Fin.forall_fin_two.2 ⟨by linear_combination (starRingEnd ℂ) (A 0 1) * hA,
    by linear_combination -(starRingEnd ℂ) (A 0 0) * hA⟩

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- The condition on the slope of the image of a singular matrix. -/
def lineCondition (v : X → Matrix (Fin 2) (Fin 2) ℂ)
    (hv : ∀ i j, ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) ∞ fun x => v x i j) : PointCondition d X where
  source := {x | v x 0 ≠ 0}
  toFun x := slope (v x)
  isOpen_source := isOpen_ne.preimage (continuous_pi fun j => (hv 0 j).continuous)
  contMDiffOn := by
    have h : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin 2 → Fin 2 → ℂ) ∞ fun x i j => v x i j :=
      contMDiff_pi_space.2 fun i => contMDiff_pi_space.2 fun j => hv i j
    have h1 : ContDiff ℝ ∞ fun w : Fin 2 → Fin 2 → ℂ => fun i : Fin 2 =>
        ∑ j, w i j * (starRingEnd ℂ) (w 0 j) :=
      contDiff_pi.2 fun i => ContDiff.sum fun j _ => (contDiff_apply_apply ℝ ℂ i j).mul
        (Complex.conjCLE.contDiff.comp (contDiff_apply_apply ℝ ℂ 0 j))
    have h2 : ContDiffOn ℝ ∞ (fun w : Fin 2 → Fin 2 → ℂ =>
        (∑ j, w 1 j * (starRingEnd ℂ) (w 0 j)) / ∑ j, w 0 j * (starRingEnd ℂ) (w 0 j))
        {w | ∑ j, w 0 j * (starRingEnd ℂ) (w 0 j) ≠ 0} := by
      simp only [div_eq_mul_inv]
      exact (contDiff_pi.1 h1 1).contDiffOn.mul ((contDiff_pi.1 h1 0).contDiffOn.inv fun w hw => hw)
    exact h2.contMDiffOn.comp h.contMDiffOn fun x hx => mul_conjTranspose_apply_ne_zero_iff.2 hx

/-- The graph of the slope is closed. -/
theorem isClosed_graph_lineCondition {v : X → Matrix (Fin 2) (Fin 2) ℂ}
    (hv : ∀ i j, ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) ∞ fun x => v x i j)
    (hS : ∀ x, v x ∈ singularMatrices) :
    IsClosed {p : X × ℂ | p.1 ∈ (lineCondition v hv).fibre p.2} := by
  have h : {p : X × ℂ | p.1 ∈ (lineCondition v hv).fibre p.2} =
      {p | ∀ j, v p.1 1 j = p.2 * v p.1 0 j} := by
    ext ⟨x, c⟩
    refine ⟨fun h j => ?_, fun h => ?_⟩
    · rw [← slope_mul (hS x).2 h.1]
      exact congrArg (· * _) h.2
    · have h0 : v x 0 ≠ 0 := fun h0 => (hS x).1 (by
        ext i j
        fin_cases i
        · exact congrFun h0 j
        · simpa [h0] using h j)
      obtain ⟨j, hj⟩ := Function.ne_iff.1 h0
      exact ⟨h0, mul_right_cancel₀ hj ((slope_mul (hS x).2 h0 j).trans (h j))⟩
  rw [h]
  simp only [ofPred_forall]
  exact isClosed_iInter fun j => isClosed_eq ((hv 1 j).continuous.comp continuous_fst)
    (continuous_snd.mul ((hv 0 j).continuous.comp continuous_fst))

/-- The points at which the line has a given slope are a closed subset. -/
theorem isClosed_fibre_lineCondition {v : X → Matrix (Fin 2) (Fin 2) ℂ}
    (hv : ∀ i j, ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℂ) ∞ fun x => v x i j)
    (hS : ∀ x, v x ∈ singularMatrices) (c : ℂ) : IsClosed ((lineCondition v hv).fibre c) :=
  (isClosed_graph_lineCondition hv hS).preimage (.prodMk_left c)

end SeidelSmith
