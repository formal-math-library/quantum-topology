/-
Sections cut off late.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.GluedJets

/-!
# Sections cut off late

* `FurtherProofs.InstantonKnot.LongNeck.tendsto_cutJets_self`: sections over the left half, cut
  off late, tend to the given ones.
-/

open scoped ContDiff Topology
open Set Filter

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {L : Type*} [TopologicalSpace L] [ChartedSpace H' L]
  [IsManifold I' ∞ L] [MeasurableSpace L] [BorelSpace L] [BoundarylessManifold I' L]
  [SigmaCompactSpace L] {n : ℕ} {T' : MetricFrame I' L n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  [MeasurableSpace E''] [BorelSpace E''] {H'' : Type*} [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} {R : Type*} [TopologicalSpace R] [ChartedSpace H'' R]
  [IsManifold I'' ∞ R] [MeasurableSpace R] [BorelSpace R] [BoundarylessManifold I'' R]
  [SigmaCompactSpace R] {T'' : MetricFrame I'' R n} {s : L → ℝ} {s' : R → ℝ}

namespace LongNeck

variable [T2Space L] [T2Space R] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {F' : MetricBundle T' V} {F'' : MetricBundle T'' V}
  {ι : Type*} {l : Filter ι} {M : ι → Type*} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace H (M i)] [∀ i, IsManifold I ∞ (M i)] [∀ i, MeasurableSpace (M i)]
  [∀ i, BorelSpace (M i)] [∀ i, BoundarylessManifold I (M i)] [∀ i, SigmaCompactSpace (M i)]
  [∀ i, T2Space (M i)] {T : ∀ i, MetricFrame I (M i) n} {F : ∀ i, MetricBundle (T i) V}
  {r : ι → ℝ} {X : ∀ i, LongNeck T' s T'' s' (T i) (r i)}
  {hF' : ∀ i, F'.IsIdentification (F i) (X i).left}
  {hF'' : ∀ i, F''.IsIdentification (F i) (X i).right} {p q : F'.jets × F''.jets}

section Trim

variable {ι : Type*} {l : Filter ι} {M : ι → Type*} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace H (M i)] [∀ i, IsManifold I ∞ (M i)] {T : ∀ i, MetricFrame I (M i) n}
  {r : ι → ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E'']
  [MeasurableSpace E''] [BorelSpace E''] [MeasurableSpace R] [BorelSpace R]
  [BoundarylessManifold I'' R] [SigmaCompactSpace R] [T2Space R] in
/-- Sections over the left half, cut off late, tend to the given ones. -/
theorem tendsto_cutJets_self (X : ∀ i, LongNeck T' s T'' s' (T i) (r i)) (hr : Tendsto r l atTop)
    (J : F'.jets) : Tendsto
      (fun i => (X i).isSharedCutoff_self.cutJets F'.isIdentification_refl J) l (𝓝 J) := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · exact tendsto_of_isEmpty
  let A (i : ι) : F'.jets →L[ℝ] F'.jets :=
    (X i).isSharedCutoff_self.cutJets F'.isIdentification_refl - .id ℝ F'.jets
  have hA (i : ι) (J : F'.jets) : A i J =
      (X i).isSharedCutoff_self.cutJets F'.isIdentification_refl J - J := rfl
  refine tendsto_iff_norm_sub_tendsto_zero.2 ((tendsto_norm_of_compact (A := A) (C := 3) ?_
    (fun J w hw hJ => ?_) J).congr fun i => congrArg norm (hA i J))
  · filter_upwards [hr.eventually_ge_atTop neckSlope] with i hi J
    have h1 : neckSlope / r i ≤ 1 := (div_le_one (X i).pos).2 hi
    have h2 := ((X i).isSharedCutoff_self.norm_cutJets_le F'.isIdentification_refl J).trans
      (mul_le_mul_of_nonneg_right (add_le_add_right h1 1) (norm_nonneg J))
    rw [hA]
    exact (norm_sub_le _ J).trans (by linarith)
  · obtain ⟨C, hC⟩ := (hw.isCompact.image
      (X i₀).isNeckTime_left.contMDiff.continuous).bddAbove
    filter_upwards [(hr.atTop_div_const two_pos).eventually_ge_atTop C] with i hi
    have h1 := (X i).isSharedCutoff_self.isJet_cutJets F'.isIdentification_refl hJ
    have h2 : (fun x => PropertyP.neckLeft (s x / r i - 1) • w (OpenPartialHomeomorph.refl L x)) =
        w := by
      funext x
      by_cases hx : x ∈ tsupport w
      · have h3 : s x ≤ r i / 2 := (hC (mem_image_of_mem s hx)).trans hi
        have h4 : s x / r i ≤ 1 / 2 := (div_le_iff₀ (X i).pos).2 (by linarith)
        rw [PropertyP.neckLeft_eq_one (by linarith), one_smul]
        rfl
      · have h3 : w x = 0 := image_eq_zero_of_notMem_tsupport hx
        show PropertyP.neckLeft _ • w x = w x
        rw [h3, smul_zero]
    rw [h2] at h1
    exact (hA i J).trans (sub_eq_zero.2 (Subtype.ext (h1.eq hJ)))

end Trim

end LongNeck

end FurtherProofs.InstantonKnot
