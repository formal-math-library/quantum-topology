/-
Sums of glued connections and of glued forms.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Invariance.LevelNumber
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.GluedJets

/-!
# Sums of glued connections and of glued forms

Connections on the halves of a manifold with a long neck and forms on the halves are glued.  The sum
of the glued ones is glued from the sums.

## Main result

* `FurtherProofs.InstantonKnot.LongNeck.isTranslate_glue`.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal Topology
open Set Manifold Filter MeasureTheory
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M]

/-- The difference of two sums. -/
theorem Theory.IsTranslate.sub {T : MetricFrame I M 4} {V D : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
    {𝒯 : Theory T V D} {Λ : Type*} [NormedAddCommGroup Λ] {z y y' : Λ × (M → V)}
    {x x' : Λ × 𝒯.bundle.jets} (h : 𝒯.IsTranslate z x y) (h' : 𝒯.IsTranslate z x' y') :
    𝒯.IsTranslate y (x' - x) y' := by
  obtain ⟨w, hw, rfl⟩ := h
  obtain ⟨w', hw', rfl⟩ := h'
  refine ⟨w' - w, hw'.sub hw, Prod.ext ?_ (funext fun p => ?_)⟩
  · simp
  · simp

variable [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {L : Type*} [TopologicalSpace L] [ChartedSpace H₁ L]
  [IsManifold I₁ ∞ L] [MeasurableSpace L] [BorelSpace L] [BoundarylessManifold I₁ L]
  [SigmaCompactSpace L] [T2Space L]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [MeasurableSpace E₂] [BorelSpace E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} {R : Type*} [TopologicalSpace R] [ChartedSpace H₂ R]
  [IsManifold I₂ ∞ R] [MeasurableSpace R] [BorelSpace R] [BoundarylessManifold I₂ R]
  [SigmaCompactSpace R] [T2Space R]
  {T' : MetricFrame I₁ L 4} {T'' : MetricFrame I₂ R 4} {s : L → ℝ} {s' : R → ℝ}
  {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''} {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {r : ℝ}

/-- **Sums of glued connections and of glued forms** are glued from the sums. -/
theorem LongNeck.isTranslate_glue (X : LongNeck T' s T'' s' T r)
    (hF' : F'.imaginaryForms.IsIdentification F.imaginaryForms X.left)
    (hF'' : F''.imaginaryForms.IsIdentification F.imaginaryForms X.right)
    {a a₁ : L → FormSpace} {b b₁ : R → FormSpace} {x' : F'.imaginaryForms.jets}
    {x'' : F''.imaginaryForms.jets} (h' : F'.theory.IsTranslate ((), a) ((), x') ((), a₁))
    (h'' : F''.theory.IsTranslate ((), b) ((), x'') ((), b₁)) :
    F.theory.IsTranslate ((), X.glue a b) ((), X.glueLeft hF' x' + X.swap.glueLeft hF'' x'')
      ((), X.glue a₁ b₁) := by
  obtain ⟨w', hw', h1⟩ := h'
  obtain ⟨w'', hw'', h2⟩ := h''
  obtain rfl : a₁ = a + fun x => toForm (w' x) := congrArg Prod.snd h1
  obtain rfl : b₁ = b + fun x => toForm (w'' x) := congrArg Prod.snd h2
  refine ⟨_, (X.isJet_glueLeft hF' hw').add (X.swap.isJet_glueLeft hF'' hw''),
    Prod.ext rfl (funext fun p => ?_)⟩
  show X.glue _ _ p = X.glue a b p + toForm (X.weight p • w' (X.left.symm p) +
    X.swap.weight p • w'' (X.right.symm p))
  simp only [LongNeck.glue, Pi.add_apply, map_add, map_smul]
  module

end FurtherProofs.InstantonKnot
