/-
Straight lines of Riemannian metrics on an orbifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Line
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.Family

/-!
# Straight lines of metrics on orbifolds

In the frames of a Riemannian metric another metric is given by a field of invertible matrices.  The
two metrics are joined by a straight line if the matrices between `1` and the given ones are
invertible.  This holds for positive symmetric matrices, and also for frames which differ from the
given ones only along one field of lines.

## Main definitions

* `FurtherProofs.Orbifold.IsStraight A`: the matrices between `1` and `A` have positive
  determinants.
* `FurtherProofs.Orbifold.MetricFrame.Stretch.line`: the straight line between two metrics.

## Main results

* `Matrix.PosDef.isStraight`: positive symmetric matrices.
* `FurtherProofs.Orbifold.isStraight_one_add_vecMulVec`: frames which change along one line.
* `FurtherProofs.Orbifold.MetricFrame.IsSmoothFamily.line`: lines between the metrics of two
  families.
-/

open scoped Manifold ContDiff Matrix
open Set

noncomputable section

namespace FurtherProofs.Orbifold

variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}

/-- The matrices on the segment from `1` to `A` have positive determinants. -/
def IsStraight (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ c ∈ Icc (0 : ℝ) 1, 0 < ((1 - c) • (1 : Matrix (Fin n) (Fin n) ℝ) + c • A).det

/-- Positive symmetric matrices. -/
theorem _root_.Matrix.PosDef.isStraight (h : A.PosDef) : IsStraight A := fun _ hc =>
  (InstantonKnot.convex_posDef n Matrix.PosDef.one h (sub_nonneg.2 hc.2) hc.1
    (sub_add_cancel 1 _)).det_pos

theorem IsStraight.one : IsStraight (1 : Matrix (Fin n) (Fin n) ℝ) := Matrix.PosDef.one.isStraight

theorem IsStraight.det_pos (h : IsStraight A) : 0 < A.det := by
  simpa using h 1 (right_mem_Icc.2 zero_le_one)

/-- The matrices on the segment. -/
theorem IsStraight.shrink (h : IsStraight A) {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    IsStraight ((1 - c) • (1 : Matrix (Fin n) (Fin n) ℝ) + c • A) := fun b hb => by
  have h1 := h (b * c) ⟨mul_nonneg hb.1 hc.1, mul_le_one₀ hb.2 hc.1 hc.2⟩
  convert h1 using 2
  module

/-- **Frames which change along one line.** -/
theorem isStraight_one_add_vecMulVec {a v : Fin n → ℝ} (h : 0 < 1 + v ⬝ᵥ a) :
    IsStraight (1 + Matrix.vecMulVec a v) := fun c hc => by
  have h1 : (1 - c) • (1 : Matrix (Fin n) (Fin n) ℝ) + c • (1 + Matrix.vecMulVec a v) =
      1 + Matrix.vecMulVec (c • a) v := by
    rw [Matrix.smul_vecMulVec]
    module
  rw [h1, Matrix.vecMulVec_eq Unit, Matrix.det_one_add_replicateCol_mul_replicateRow,
    dotProduct_smul, smul_eq_mul]
  rcases le_total 0 (v ⬝ᵥ a) with h2 | h2
  · exact add_pos_of_pos_of_nonneg one_pos (mul_nonneg hc.1 h2)
  · exact h.trans_le (add_le_add_right (le_mul_of_le_one_left h2 hc.2) 1)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {T : MetricFrame I X n}

namespace MetricFrame.Stretch

theorem ext {G G' : T.Stretch} (h : G.toFun = G'.toFun) : G = G' := by
  cases G
  cases h
  rfl

/-- The straight line between two metrics, where the matrices are invertible. -/
@[simps]
def line (G G' : T.Stretch) (c : ℝ)
    (h : ∀ x, 0 < ((1 - c) • G.toFun x + c • G'.toFun x).det) : T.Stretch where
  toFun x := (1 - c) • G.toFun x + c • G'.toFun x
  det_pos := h
  contMDiffOn k i j := by
    have h (a : ℝ) : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun _ => a) (T.cover.source k) := contMDiffOn_const
    refine (((h (1 - c)).smul (G.contMDiffOn k i j)).add
      ((h c).smul (G'.contMDiffOn k i j))).congr fun y _ => ?_
    exact InstantonKnot.MetricFrame.Stretch.turned_add_smul G.cover G'.cover _ _ k y i j

end MetricFrame.Stretch

/-- **Lines between the metrics of two families** are a family. -/
theorem MetricFrame.IsSmoothFamily.line {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    {G G' : Λ → T.Stretch} (hG : IsSmoothFamily G) (hG' : IsSmoothFamily G') {ψ : Λ → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (h : ∀ l x, 0 < ((1 - ψ l) • (G l).toFun x + ψ l • (G' l).toFun x).det) :
    IsSmoothFamily fun l => (G l).line (G' l) (ψ l) (h l) := fun k i j => by
  have h1 : ContMDiff (𝓘(ℝ, Λ).prod I) 𝓘(ℝ, ℝ) ∞ fun z : Λ × OrbifoldSpace.Cover I X => ψ z.1 :=
    hψ.contMDiff.comp contMDiff_fst
  have h2 : ContMDiff (𝓘(ℝ, Λ).prod I) 𝓘(ℝ, ℝ) ∞ fun z : Λ × OrbifoldSpace.Cover I X => 1 - ψ z.1 :=
    contMDiff_const.sub h1
  refine ((h2.contMDiffOn.smul (hG k i j)).add (h1.contMDiffOn.smul (hG' k i j))).congr
    fun z _ => ?_
  exact InstantonKnot.MetricFrame.Stretch.turned_add_smul (G z.1).cover (G' z.1).cover _ _ k z.2 i j

end FurtherProofs.Orbifold
