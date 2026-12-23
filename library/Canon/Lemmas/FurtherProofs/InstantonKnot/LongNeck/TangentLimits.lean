/-
Kernels of operators on manifolds with long necks.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.CutLimits
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.GluedKernel

/-!
# Kernels on long necks

Operators on manifolds with longer and longer necks split in the limit, into two operators on the
halves.  If these are onto, with kernels of finite dimension, then so are the operators on the long
necks in the end, and pairs of coordinates on the two kernels are coordinates of their kernels.

## Main result

* `FurtherProofs.InstantonKnot.LongNeck.exists_kernel`
-/

open scoped Manifold ContDiff Topology
open MeasureTheory Filter Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- Errors which are arbitrarily small multiples of the norm tend to zero. -/
private theorem tendsto_of_le_mul {ι W : Type*} [NormedAddCommGroup W] {l : Filter ι}
    {f : ι → W → ℝ} (hf0 : ∀ i w, 0 ≤ f i w)
    (hf : ∀ ε > 0, ∀ᶠ i in l, ∀ w, f i w ≤ ε * ‖w‖) (w : W) :
    Tendsto (fun i => f i w) l (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha => .of_forall fun i => ha.trans_le (hf0 i w), fun a ha => ?_⟩
  filter_upwards [hf (a / (‖w‖ + 1)) (by positivity)] with i hi
  refine (hi w).trans_lt ?_
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
  nlinarith [norm_nonneg w]

namespace LongNeck

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {L : Type*} [TopologicalSpace L] [ChartedSpace H' L]
  [IsManifold I' ∞ L] [MeasurableSpace L] [BorelSpace L] [BoundarylessManifold I' L]
  [SigmaCompactSpace L] [T2Space L]
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  [MeasurableSpace E''] [BorelSpace E''] {H'' : Type*} [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} {R : Type*} [TopologicalSpace R] [ChartedSpace H'' R]
  [IsManifold I'' ∞ R] [MeasurableSpace R] [BorelSpace R] [BoundarylessManifold I'' R]
  [SigmaCompactSpace R] [T2Space R] {n : ℕ} {T' : MetricFrame I' L n} {T'' : MetricFrame I'' R n}
  {s : L → ℝ} {s' : R → ℝ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  {F' : MetricBundle T' V} {F'' : MetricBundle T'' V}
  {ι : Type*} {l : Filter ι} {M : ι → Type*} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace H (M i)] [∀ i, IsManifold I ∞ (M i)] [∀ i, MeasurableSpace (M i)]
  [∀ i, BorelSpace (M i)] [∀ i, BoundarylessManifold I (M i)] [∀ i, SigmaCompactSpace (M i)]
  [∀ i, T2Space (M i)] {T : ∀ i, MetricFrame I (M i) n} {F : ∀ i, MetricBundle (T i) V}
  {r : ι → ℝ} {X : ∀ i, LongNeck T' s T'' s' (T i) (r i)}
  {hF' : ∀ i, F'.IsIdentification (F i) (X i).left}
  {hF'' : ∀ i, F''.IsIdentification (F i) (X i).right}
  {Θ' Θ'' : Type*} [NormedAddCommGroup Θ'] [NormedSpace ℝ Θ'] [FiniteDimensional ℝ Θ']
  [NormedAddCommGroup Θ''] [NormedSpace ℝ Θ''] [FiniteDimensional ℝ Θ'']

/-- **Kernels on long necks.** -/
theorem exists_kernel (hr : Tendsto r l atTop) (hs : Measurable s) (hs' : Measurable s')
    {D : ∀ i, (F i).jets →L[ℝ] Lp W 2 (T i).volume} {S' : F'.jets →L[ℝ] Lp W 2 T'.volume}
    {S'' : F''.jets →L[ℝ] Lp W 2 T''.volume} {φ' : F'.jets →L[ℝ] Θ'} {φ'' : F''.jets →L[ℝ] Θ''}
    (h : IsSplitting l (fun i => (X i).pieces W (hF' i) (hF'' i)) D (S'.prodMap S''))
    (h' : (S'.prod φ').IsInvertible) (h'' : (S''.prod φ'').IsInvertible) :
    ∃ u : ∀ i, Θ' × Θ'' →L[ℝ] (F i).jets,
      (∀ᶠ i in l, ((D i).prod (φ'.prodMap φ'' ∘L
          ((X i).pieces W (hF' i) (hF'' i)).cut)).IsInvertible ∧
        ∀ w, D i (u i w) = 0 ∧
          φ'.prodMap φ'' (((X i).pieces W (hF' i) (hF'' i)).cut (u i w)) = w) ∧
      ∀ w, Tendsto (fun i => ((X i).pieces W (hF' i) (hF'' i)).cut (u i w)) l
        (𝓝 ((S'.prod φ').inverse (0, w.1), (S''.prod φ'').inverse (0, w.2))) := by
  obtain ⟨u, hu, hu'⟩ := (isExhausting_pieces W X hr hs hs' hF' hF'').exists_kernel_prodMap h h' h''
  refine ⟨u, hu, fun w => tendsto_cut_of_norm_sub_glue hr (tendsto_of_le_mul
    (fun _ _ => norm_nonneg _) hu' w)⟩

end LongNeck

end FurtherProofs.InstantonKnot
