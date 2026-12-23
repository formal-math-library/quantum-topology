/-
Straight lines of Riemannian metrics.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Family
import Mathlib.Analysis.Matrix.PosDef

/-!
# Straight lines of metrics

Positive symmetric matrices are convex, so two metrics which are given by such matrices are joined
by a straight line.

## Main definition

* `FurtherProofs.InstantonKnot.MetricFrame.Stretch.line`: the straight line between two metrics.

## Main result

* `FurtherProofs.InstantonKnot.MetricFrame.IsSmoothFamily.line`: lines between the metrics of two
  families.
-/

open scoped Manifold ContDiff Matrix
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The positive symmetric matrices are convex. -/
theorem convex_posDef (n : ℕ) : Convex ℝ {A : Matrix (Fin n) (Fin n) ℝ | A.PosDef} := by
  intro A hA B hB a b ha hb hab
  rcases ha.eq_or_lt with rfl | ha
  · obtain rfl : b = 1 := by linarith
    simpa using hB
  · exact (hA.smul ha).add_posSemidef (hB.posSemidef.smul hb)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n}

namespace MetricFrame.Stretch

theorem ext {G G' : T.Stretch} (h : G.toFun = G'.toFun) : G = G' := by
  cases G
  cases h
  rfl

theorem turned_add_smul (G G' : T.Stretch) (a b : ℝ) (k : T.Index) (x : M) (i j : Fin n) :
    (T.turn k x * (a • G.toFun x + b • G'.toFun x) * (T.turn k x)ᵀ) i j =
      a * G.turned k x i j + b * G'.turned k x i j := by
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul, turned]

/-- The straight line between two metrics which are given by positive symmetric matrices. -/
@[simps]
def line (G G' : T.Stretch) (hG : ∀ x, (G.toFun x).PosDef) (hG' : ∀ x, (G'.toFun x).PosDef)
    (c : Icc (0 : ℝ) 1) : T.Stretch where
  toFun x := (1 - c : ℝ) • G.toFun x + (c : ℝ) • G'.toFun x
  det_pos x := Matrix.PosDef.det_pos (convex_posDef n (hG x) (hG' x) (sub_nonneg.2 c.2.2) c.2.1
    (sub_add_cancel 1 _))
  contMDiffOn k i j := by
    have h (a : ℝ) : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (fun _ : M => a) (T.source k) := contMDiffOn_const
    simp only [turned_add_smul]
    exact ((h _).smul (G.contMDiffOn_turned k i j)).add ((h _).smul (G'.contMDiffOn_turned k i j))

end MetricFrame.Stretch

/-- **Lines between the metrics of two families** are a family. -/
theorem MetricFrame.IsSmoothFamily.line {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    {G G' : Λ → T.Stretch} (hG : IsSmoothFamily G) (hG' : IsSmoothFamily G')
    (h : ∀ l x, ((G l).toFun x).PosDef) (h' : ∀ l x, ((G' l).toFun x).PosDef) {ψ : Λ → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (h01 : ∀ l, ψ l ∈ Icc (0 : ℝ) 1) :
    IsSmoothFamily fun l => Stretch.line (G l) (G' l) (h l) (h' l) ⟨ψ l, h01 l⟩ := fun k i j => by
  have h1 : ContMDiff (𝓘(ℝ, Λ).prod I) 𝓘(ℝ, ℝ) ∞ fun z : Λ × M => ψ z.1 :=
    hψ.contMDiff.comp contMDiff_fst
  have h2 (z : Λ × M) : (Stretch.line (G z.1) (G' z.1) (h z.1) (h' z.1) ⟨ψ z.1, h01 z.1⟩).turned
      k z.2 i j = (1 - ψ z.1) * (G z.1).turned k z.2 i j + ψ z.1 * (G' z.1).turned k z.2 i j :=
    Stretch.turned_add_smul _ _ _ _ _ _ _ _
  simp only [h2]
  exact ((contMDiff_const.sub h1).contMDiffOn.smul (hG k i j)).add
    (h1.contMDiffOn.smul (hG' k i j))

end FurtherProofs.InstantonKnot
