/-
Metrics over orbifolds which are changed with a function.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.Line
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.One

/-!
# Metrics which are changed with a function

A metric on an orbifold moves along a line to the given metric, at each point as far as a function
says.

## Main result

* `FurtherProofs.Orbifold.MetricFrame.Stretch.exists_blended`
-/

open scoped Manifold ContDiff Matrix
open Set Manifold

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n}

/-- **A metric which is changed with the function `φ`.**  It is the given metric where `φ` is zero,
and `G` where `φ` is one. -/
theorem MetricFrame.Stretch.exists_blended {G : T.Stretch} {φ : X → ℝ} (hφ : IsSmoothFunction I φ)
    (hG : ∀ x, 0 < ((1 - φ x) • (1 : Matrix (Fin n) (Fin n) ℝ) + φ x • G.toFun x).det) :
    ∃ G' : T.Stretch, ∀ x, G'.toFun x = (1 - φ x) • 1 + φ x • G.toFun x := by
  have h1 : ContMDiff I 𝓘(ℝ, ℝ) ∞ fun y : Cover I X => φ (proj y) := hφ
  have h2 : ContMDiff I 𝓘(ℝ, ℝ) ∞ fun y : Cover I X => 1 - φ (proj y) := contMDiff_const.sub h1
  refine ⟨⟨fun x => (1 - φ x) • 1 + φ x • G.toFun x, hG, fun k i j => ?_⟩, fun x => rfl⟩
  refine ((h2.contMDiffOn.smul ((1 : T.Stretch).contMDiffOn k i j)).add
    (h1.contMDiffOn.smul (G.contMDiffOn k i j))).congr fun y _ => ?_
  exact InstantonKnot.MetricFrame.Stretch.turned_add_smul (1 : T.Stretch).cover G.cover _ _ k y i j

end FurtherProofs.Orbifold
