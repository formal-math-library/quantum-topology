/-
The index of operators of Dirac type on manifolds with long necks.
-/
import Canon.Lemmas.FloerAnalysis.CR.FredholmLocalisation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Operator
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Exhausting
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.SplitIndex
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.TwoCuts

/-!
# The index on long necks

Let operators of Dirac type on manifolds with longer and longer necks agree on the halves with two
Fredholm operators on manifolds with infinite ends.  Then they are Fredholm operators in the end,
and their indices are the sum of those on the halves.

## Main result

* `FurtherProofs.InstantonKnot.LongNeck.eventually_isFredholm_index_eq_add`: the theorem.
-/

open scoped Manifold ContDiff Topology ENNReal
open MeasureTheory Set Filter Manifold
open ContinuousLinearMap (IsFredholm)

noncomputable section

namespace FurtherProofs.InstantonKnot.LongNeck

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [MeasurableSpace E₁] [BorelSpace E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {L : Type*} [TopologicalSpace L] [ChartedSpace H₁ L]
  [IsManifold I₁ ∞ L] [MeasurableSpace L] [BorelSpace L] [BoundarylessManifold I₁ L]
  [SigmaCompactSpace L] [T2Space L]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [FiniteDimensional ℝ E₂]
  [MeasurableSpace E₂] [BorelSpace E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} {R : Type*} [TopologicalSpace R] [ChartedSpace H₂ R]
  [IsManifold I₂ ∞ R] [MeasurableSpace R] [BorelSpace R] [BoundarylessManifold I₂ R]
  [SigmaCompactSpace R] [T2Space R] {n : ℕ} {T₁ : MetricFrame I₁ L n} {T₂ : MetricFrame I₂ R n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {F₁ : MetricBundle T₁ V} {F₂ : MetricBundle T₂ V} {s₁ : L → ℝ} {s₂ : R → ℝ}
  {γ : Fin n → V →L[ℝ] W}

section One

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {T : MetricFrame I M n} {F : MetricBundle T V} {r : ℝ}

omit [FiniteDimensional ℝ E₂] [MeasurableSpace E₂] [BorelSpace E₂] [MeasurableSpace R]
  [BorelSpace R] [BoundarylessManifold I₂ R] [SigmaCompactSpace R] [T2Space R]
  [FiniteDimensional ℝ W] in
/-- Operators of Dirac type on a half agree up to the slope of the cut-off. -/
private theorem intertwines (X : LongNeck T₁ s₁ T₂ s₂ T r) (hF : F₁.IsIdentification F X.left)
    {β : M → V →L[ℝ] W} {β₁ : L → V →L[ℝ] W} (hβ : MemLp β ∞ T.volume) (hβ₁ : MemLp β₁ ∞ T₁.volume)
    (h : ∀ x ∈ X.left.source, β (X.left x) = β₁ x) :
    X.isSharedCutoff.Intertwines hF (F.diracOperator γ (fieldMulL T.volume β hβ))
      (F₁.diracOperator γ (fieldMulL T₁.volume β₁ hβ₁)) (‖symbolMap γ‖ * (neckSlope / r) + 0) :=
  (X.isSharedCutoff.intertwines_symbol hF (symbolMap γ)).add
    (X.isSharedCutoff.intertwines_field hF hβ hβ₁ le_rfl fun x hx _ => by simp [h x hx])

end One

variable {ι : Type*} {l : Filter ι} {M : ι → Type*} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace H (M i)] [∀ i, IsManifold I ∞ (M i)] [∀ i, MeasurableSpace (M i)]
  [∀ i, BorelSpace (M i)] [∀ i, BoundarylessManifold I (M i)] [∀ i, SigmaCompactSpace (M i)]
  [∀ i, T2Space (M i)] {T : ∀ i, MetricFrame I (M i) n} {F : ∀ i, MetricBundle (T i) V} {r : ι → ℝ}
  {β : ∀ i, M i → V →L[ℝ] W} {β₁ : L → V →L[ℝ] W} {β₂ : R → V →L[ℝ] W}

/-- **The index on a long neck** is the sum of those on the halves. -/
theorem eventually_isFredholm_index_eq_add (X : ∀ i, LongNeck T₁ s₁ T₂ s₂ (T i) (r i))
    (hr : Tendsto r l atTop) (hF₁ : ∀ i, F₁.IsIdentification (F i) (X i).left)
    (hF₂ : ∀ i, F₂.IsIdentification (F i) (X i).right) (hβ : ∀ i, MemLp (β i) ∞ (T i).volume)
    (hβ₁ : MemLp β₁ ∞ T₁.volume) (hβ₂ : MemLp β₂ ∞ T₂.volume)
    (h₁ : ∀ i, ∀ x ∈ (X i).left.source, β i ((X i).left x) = β₁ x)
    (h₂ : ∀ i, ∀ x ∈ (X i).right.source, β i ((X i).right x) = β₂ x)
    (hD₁ : IsFredholm (F₁.diracOperator γ (fieldMulL T₁.volume β₁ hβ₁)))
    (hD₂ : IsFredholm (F₂.diracOperator γ (fieldMulL T₂.volume β₂ hβ₂))) :
    ∀ᶠ i in l, IsFredholm ((F i).diracOperator γ (fieldMulL (T i).volume (β i) (hβ i))) ∧
      ((F i).diracOperator γ (fieldMulL (T i).volume (β i) (hβ i))).toLinearMap.index =
        (F₁.diracOperator γ (fieldMulL T₁.volume β₁ hβ₁)).toLinearMap.index +
          (F₂.diracOperator γ (fieldMulL T₂.volume β₂ hβ₂)).toLinearMap.index := by
  rcases l.eq_or_neBot with rfl | hl
  · exact eventually_bot
  obtain ⟨i₀⟩ := hl.nonempty
  obtain ⟨hF, hi⟩ := FloerAnalysis.isFredholm_prodMap hD₁ hD₂
  rw [← hi]
  refine (isExhausting_pieces W X hr (X i₀).isNeckTime_left.contMDiff.continuous.measurable
    (X i₀).isNeckTime_right.contMDiff.continuous.measurable hF₁ hF₂).eventually_isFredholm_index_eq
      (fun ε hε => ?_) hF
  have h3 : Tendsto (fun i => 2 * (‖symbolMap γ‖ * (neckSlope / r i) + 0)) l (𝓝 0) := by
    simpa using ((hr.const_div_atTop neckSlope).const_mul ‖symbolMap γ‖).const_mul 2
  filter_upwards [h3.eventually (ge_mem_nhds hε)] with i hi
  exact (isSplit (intertwines (X i) (hF₁ i) (hβ i) hβ₁ (h₁ i))
    (intertwines (X i).swap (hF₂ i) (hβ i) hβ₂ (h₂ i)) (add_nonneg (mul_nonneg
      (symbolMap γ).opNorm_nonneg (div_nonneg neckSlope_nonneg (X i).pos.le)) le_rfl)).mono hi

end FurtherProofs.InstantonKnot.LongNeck
