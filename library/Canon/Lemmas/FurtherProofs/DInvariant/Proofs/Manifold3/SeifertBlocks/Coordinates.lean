import Canon.Lemmas.Manifold3.SeifertBlocks.Flattening
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Manifold3.SeifertBlocks.CuspModel
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Coordinates over the plane without two points

Seifert blocks with positive multiplicities `β i` give a positive map of `ℝ × (ℂ ∖ {0, 1})` into
the manifold, of period `2π` in the fibre coordinate `φ`, in whose second coordinate the orbifold
structure of the base is standard: at the point `w = e^(u + θ I)`, `u ≤ 0`, of the `i`-th solid
torus the coordinate is `cusp i` of `conj w ^ β i e^(-b i t I)`, where `cusp i` is a multiple of
the inverse coordinate at `∞`, `0` or `1` for `i = 0`, `1`, `2`.
-/

open Set Function Filter Metric Manifold

open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.DInvariant.Manifold3.SeifertBlocks

open _root_.Manifold3 _root_.Manifold3.SeifertBlocks

variable {α β a b : Fin 3 → ℤ}

/-- The flattened circles with nonpositive parameter are those of the coordinate at the end. -/
theorem flatCircle_of_nonpos (hβ : ∀ i, 0 < β i) (i : Fin 3) {u : ℝ} (hu : u ≤ 0) (χ : ℝ) :
    flatCircle β i u χ = cusp i (Complex.exp (((β i * u : ℝ) : ℂ) - (χ : ℂ) * Complex.I)) := by
  have hk : ∀ j, (0 : ℝ) < β j := fun j => by exact_mod_cast hβ j
  revert i
  simp only [flatCircle, cusp, Fin.forall_fin_succ, Fin.forall_fin_zero, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, Matrix.cons_val, and_true]
  refine ⟨?_, ?_, ?_⟩
  · rw [outerProfile_of_nonpos (hk 0) hu, div_eq_mul_inv (4 : ℂ), ← Complex.exp_neg,
      Complex.ofReal_mul,
      Complex.ofReal_mul, Complex.ofReal_exp, neg_sub, sub_eq_add_neg, Complex.exp_add,
      ← Complex.ofReal_neg]
    push_cast
    ring
  · rw [innerProfile_of_nonpos (hk 1) hu, Complex.ofReal_mul, Complex.ofReal_mul,
      Complex.ofReal_exp, sub_eq_add_neg, Complex.exp_add, neg_mul]
    push_cast
    ring
  · rw [innerProfile_of_nonpos (hk 2) hu, Complex.ofReal_mul, Complex.ofReal_mul,
      Complex.ofReal_exp, sub_eq_add_neg, Complex.exp_add, neg_mul]
    push_cast
    ring

end FurtherProofs.DInvariant.Manifold3.SeifertBlocks
