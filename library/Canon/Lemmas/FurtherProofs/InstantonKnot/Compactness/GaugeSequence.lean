/-
Sequences of transforms in families which are Cauchy modulo gauge transformations.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Compactness.Close
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Measurable
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Transform
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-!
# Families which are Cauchy modulo gauge transformations

If the connections of a family are close to each other modulo gauge transformations along a filter,
then there is a sequence of transforms which is a Cauchy sequence.  It has a limit, a form which
need not be continuous.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.exists_seq_isClose`: the sequence.
* `FurtherProofs.InstantonKnot.QuaternionBundle.exists_limit_of_isClose`: its limit.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {n : ℕ} {T : MetricFrame I M n}

namespace QuaternionBundle

variable {F : QuaternionBundle T}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] in
/-- **Gauge transformations preserve the distance** of two connections at each point. -/
theorem norm_gaugeTransform_sub_gaugeTransform {u : M → ℍ[ℝ]} {x : M} (hu : ‖u x‖ = 1)
    (A B : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) :
    ‖F.gaugeTransform u A x - F.gaugeTransform u B x‖ = ‖A x - B x‖ := by
  have h (i : Fin n) :
      ‖(F.gaugeTransform u A x - F.gaugeTransform u B x) i‖ = ‖(A x - B x) i‖ := by
    rw [PiLp.sub_apply, gaugeTransform_apply, gaugeTransform_apply, add_sub_add_right_eq_sub,
      ← sub_mul, ← mul_sub, norm_mul, norm_mul, norm_inv, hu, inv_one, one_mul, mul_one,
      PiLp.sub_apply]
  simp only [PiLp.norm_eq_of_L2, h]

omit [MeasurableSpace E] [BorelSpace E] in
/-- Transforms of measurable forms are measurable. -/
theorem stronglyMeasurable_gaugeTransform {u : M → ℍ[ℝ]} (hu : F.IsSmooth u)
    {A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (hA : StronglyMeasurable A) :
    StronglyMeasurable (F.gaugeTransform u A) := by
  have h (i : Fin n) : StronglyMeasurable fun x => F.gaugeTransform u A x i := by
    have h1 := hu.stronglyMeasurable.inv₀
    exact ((h1.mul ((PiLp.continuous_apply 2 _ i).comp_stronglyMeasurable hA)).mul
      hu.stronglyMeasurable).add (h1.mul (hu.stronglyMeasurable_deriv i))
  borelize ℍ[ℝ]
  exact (PiLp.continuous_toLp 2 _).comp_stronglyMeasurable
    (measurable_pi_iff.2 fun i => (h i).measurable).stronglyMeasurable

/-- **Sequences of transforms**: a family which is Cauchy modulo gauge transformations contains a
sequence with transforms which are close to each other. -/
theorem exists_seq_isClose {κ : Type*} {l : Filter κ} [l.NeBot]
    {A : κ → M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (hA : ∀ n, StronglyMeasurable (A n))
    (h : ∀ ε : ℝ≥0∞, 0 < ε → ∃ K, IsCompact K ∧ ∃ s ∈ l, ∀ m ∈ s, ∀ n ∈ s, ∃ g ∈ F.gaugeGroup,
      T.IsClose K (F.gaugeTransform g (A m)) (A n) ε)
    (hb : ∀ᶠ n in l, ∃ B, F.IsGaugeEquivalent (A n) B ∧ ∃ K : ℝ, ∀ x, ‖B x‖ ≤ K)
    {t : ℕ → Set κ} (ht : ∀ i, t i ∈ l) :
    ∃ B : ℕ → M → PiLp 2 fun _ : Fin n => ℍ[ℝ],
      (∀ i, ∃ n ∈ t i, F.IsGaugeEquivalent (A n) (B i)) ∧ (∀ i, ∃ K : ℝ, ∀ x, ‖B i x‖ ≤ K) ∧
        (∀ i j, i ≤ j → T.IsClose univ (B j) (B i) (2⁻¹ ^ i)) ∧
        ∀ i, ∃ K, IsCompact K ∧ ∀ᶠ n in l, ∃ g ∈ F.gaugeGroup,
          T.IsClose K (F.gaugeTransform g (A n)) (B i) (2⁻¹ ^ i) := by
  have hpos : ∀ i : ℕ, (0 : ℝ≥0∞) < 2⁻¹ ^ i := fun i => ENNReal.pow_pos (by simp) i
  choose K hK s hs hs' using fun i : ℕ => h (2⁻¹ ^ (i + 1)) (hpos _)
  have hT : ∀ i, (⋂ j ∈ Iic i, s j) ∩ t i ∩ {n | ∃ B, F.IsGaugeEquivalent (A n) B ∧
      ∃ K : ℝ, ∀ x, ‖B x‖ ≤ K} ∈ l := fun i =>
    inter_mem (inter_mem ((biInter_mem (finite_Iic i)).2 fun j _ => hs j) (ht i)) hb
  choose c hn using fun i => Filter.nonempty_of_mem (hT i)
  have hns : ∀ i j, i ≤ j → c j ∈ s i := fun i j hij => mem_iInter₂.1 (hn j).1.1 i hij
  obtain ⟨_, ⟨h₀, hh₀, rfl⟩, K₀, hK₀⟩ := (hn 0).2
  choose g hg hgc using fun i => hs' i (c (i + 1)) (hns i (i + 1) (Nat.le_succ i)) (c i)
    (hns i i le_rfl)
  set u : ℕ → M → ℍ[ℝ] := fun i => Nat.rec h₀ (fun i v => g i * v) i with hu
  have hug : ∀ i, u i ∈ F.gaugeGroup := fun i => by
    induction i with
    | zero => exact hh₀
    | succ i ih => exact F.gaugeGroup.mul_mem (hg i) ih
  have hclose {K : Set M} {A B : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {ε : ℝ≥0∞} {v : M → ℍ[ℝ]}
      (hv : v ∈ F.gaugeGroup) (h : T.IsClose K A B ε) :
      T.IsClose K (F.gaugeTransform v A) (F.gaugeTransform v B) ε :=
    h.of_norm_eq fun x => norm_gaugeTransform_sub_gaugeTransform (hv.2 x) A B
  set B := fun i => F.gaugeTransform (u i) (A (c i)) with hB
  have hBm : ∀ i, StronglyMeasurable (B i) := fun i =>
    stronglyMeasurable_gaugeTransform (hug i).1 (hA _)
  have hBs (i j : ℕ) : AEStronglyMeasurable (fun x => B i x - B j x) T.volume :=
    ((hBm i).sub (hBm j)).aestronglyMeasurable
  have hstep : ∀ i, T.IsClose univ (B (i + 1)) (B i) (2⁻¹ ^ (i + 1)) := fun i => by
    have h1 := hclose (hug i) (hgc i)
    rw [← gaugeTransform_mul (hg i) (hug i)] at h1
    exact h1.mono (subset_univ _) le_rfl
  have hclose' : ∀ i j, i ≤ j → T.IsClose univ (B j) (B i) (2⁻¹ ^ i) := fun i j hij => by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
    exact MetricFrame.IsClose.of_succ hBs hstep d i
  refine ⟨B, fun i => ⟨c i, (hn i).1.2, u i, hug i, rfl⟩, fun i => ?_, hclose', fun i => ?_⟩
  · obtain ⟨C, hC⟩ := (hclose' 0 i (Nat.zero_le i)).exists_norm_le
    refine ⟨C + K₀, fun x => ?_⟩
    rw [← sub_add_cancel (B i x) (B 0 x)]
    exact norm_add_le_of_le (hC x) (hK₀ x)
  · refine ⟨K i, hK i, ?_⟩
    filter_upwards [hs i] with m hm
    obtain ⟨v, hv, hvc⟩ := hs' i m hm (c i) (hns i i le_rfl)
    refine ⟨v * u i, F.gaugeGroup.mul_mem hv (hug i), ?_⟩
    rw [gaugeTransform_mul hv (hug i)]
    exact (hclose (hug i) hvc).mono subset_rfl
      (pow_le_pow_right_of_le_one' (by simp) (Nat.le_succ i))

end QuaternionBundle

/-- **The limit** of a Cauchy sequence of sections is the sum of the first one and a section which
need not be continuous. -/
theorem MetricFrame.exists_limit_of_isClose {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] {B : ℕ → M → V}
    (hB : ∀ i, StronglyMeasurable (B i))
    (h : ∀ i j, i ≤ j → T.IsClose univ (B j) (B i) (2⁻¹ ^ i)) :
    ∃ b : M → V, StronglyMeasurable b ∧ ∀ i, ∀ p ∈ ({2, 4} : Set ℝ≥0∞),
      eLpNorm (fun x => b x - (B i x - B 0 x)) p T.volume ≤ 2⁻¹ ^ i := by
  have hm : ∀ i, MemLp (fun x => B i x - B 0 x) 2 T.volume := fun i =>
    ⟨((hB i).sub (hB 0)).aestronglyMeasurable,
      ((h 0 i (Nat.zero_le i)).eLpNorm_le 2 (by simp)).trans_lt (by simp)⟩
  have hc : CauchySeq fun i => (hm i).toLp _ := by
    refine cauchySeq_of_edist_le_geometric_two 1 ENNReal.one_ne_top fun i => ?_
    rw [Lp.edist_toLp_toLp, one_div, ENNReal.inv_pow]
    refine (eLpNorm_congr_norm_ae (ae_of_all _ fun x => ?_)).trans_le
      ((h i (i + 1) (Nat.le_succ i)).symm.eLpNorm_le 2 (by simp))
    simp
  obtain ⟨S, hS⟩ := cauchySeq_tendsto_of_complete hc
  have hlim : Tendsto (fun j => eLpNorm ((fun x => B j x - B 0 x) - (S : M → V)) 2 T.volume)
      atTop (𝓝 0) := by
    refine ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 hS).congr fun j => eLpNorm_congr_ae ?_
    exact (hm j).coeFn_toLp.sub (ae_eq_refl _)
  refine ⟨S, Lp.stronglyMeasurable S, fun i p hp => ?_⟩
  refine eLpNorm_le_of_tendstoInMeasure (f := fun j x => (B j x - B 0 x) - (B i x - B 0 x)) ?_
    (tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (l := atTop) two_ne_zero
      (fun j => (hm j).1.sub (hm i).1) ((Lp.aestronglyMeasurable S).sub (hm i).1) ?_)
      fun j => (hm j).1.sub (hm i).1
  · filter_upwards [eventually_ge_atTop i] with j hj
    simp only [sub_sub_sub_cancel_right]
    exact (h i j hj).eLpNorm_le p hp
  · refine hlim.congr fun j => congrArg (eLpNorm · 2 T.volume) ?_
    funext x
    exact (sub_sub_sub_cancel_right _ _ _).symm

end FurtherProofs.InstantonKnot
