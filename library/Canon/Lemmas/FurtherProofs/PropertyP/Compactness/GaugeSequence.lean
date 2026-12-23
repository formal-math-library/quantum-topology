/-
Sequences of transforms in families which are Cauchy modulo gauge transformations.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.Close
import Canon.Lemmas.FurtherProofs.PropertyP.Equation.Forms
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Solution

/-!
# Families which are Cauchy modulo gauge transformations

If the connections of a family are close to each other modulo gauge transformations along a filter,
then there is a sequence of transforms which is a Cauchy sequence.  It has a limit, a form which
need not be continuous.

## Main results

* `FurtherProofs.PropertyP.exists_seq_isClose`: the sequence.
* `FurtherProofs.PropertyP.exists_isCarried_limit`: its limit.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] {e : Fin 4 → (x : M) → TangentSpace I x}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}

/-- **Sequences of transforms**: a family which is Cauchy modulo gauge transformations contains a
sequence with transforms which are close to each other. -/
theorem exists_seq_isClose (he : IsLocalFrameOn I E ∞ e univ) (ht : IsTwist e q) {κ : Type*}
    {l : Filter κ} [l.NeBot] {A : κ → Fin 4 → M → ℍ[ℝ]} (hA : ∀ n, IsConnection I q (A n))
    (h : ∀ ε : ℝ≥0∞, 0 < ε → ∃ K, IsCompact K ∧ ∃ s ∈ l, ∀ m ∈ s, ∀ n ∈ s, ∃ g ∈ gaugeGroup I q,
      IsClose e K (gaugeTransform e g (A m)) (A n) ε)
    (hb : ∀ᶠ n in l, ∃ B, IsGaugeEquivalent e q (A n) B ∧ ∃ K : ℝ, ∀ i x, ‖B i x‖ ≤ K)
    {t : ℕ → Set κ} (ht' : ∀ i, t i ∈ l) :
    ∃ B : ℕ → Fin 4 → M → ℍ[ℝ], (∀ i, ∃ n ∈ t i, IsGaugeEquivalent e q (A n) (B i)) ∧
      (∀ i, ∃ K : ℝ, ∀ k x, ‖B i k x‖ ≤ K) ∧ (∀ i j, i ≤ j → IsClose e univ (B j) (B i) (2⁻¹ ^ i)) ∧
        ∀ i, ∃ K, IsCompact K ∧ ∀ᶠ n in l, ∃ g ∈ gaugeGroup I q,
          IsClose e K (gaugeTransform e g (A n)) (B i) (2⁻¹ ^ i) := by
  have hpos : ∀ i : ℕ, (0 : ℝ≥0∞) < 2⁻¹ ^ i := fun i => ENNReal.pow_pos (by simp) i
  choose F hF s hs hs' using fun i : ℕ => h (2⁻¹ ^ (i + 1)) (hpos _)
  have hT : ∀ i, (⋂ j ∈ Iic i, s j) ∩ t i ∩ {n | ∃ B, IsGaugeEquivalent e q (A n) B ∧
      ∃ K : ℝ, ∀ i x, ‖B i x‖ ≤ K} ∈ l := fun i =>
    inter_mem (inter_mem ((biInter_mem (finite_Iic i)).2 fun j _ => hs j) (ht' i)) hb
  choose n hn using fun i => Filter.nonempty_of_mem (hT i)
  have hns : ∀ i j, i ≤ j → n j ∈ s i := fun i j hij => mem_iInter₂.1 (hn j).1.1 i hij
  obtain ⟨_, ⟨h₀, hh₀, rfl⟩, K₀, hK₀⟩ := (hn 0).2
  choose g hg hgc using fun i => hs' i (n (i + 1)) (hns i (i + 1) (Nat.le_succ i)) (n i)
    (hns i i le_rfl)
  set u : ℕ → M → ℍ[ℝ] := fun i => Nat.rec h₀ (fun i v => g i * v) i with hu
  have hu0 : u 0 = h₀ := rfl
  have hu1 : ∀ i, u (i + 1) = g i * u i := fun i => rfl
  have hug : ∀ i, u i ∈ gaugeGroup I q := fun i => by
    induction i with
    | zero => exact hh₀
    | succ i ih => exact (gaugeGroup I q).mul_mem (hg i) ih
  have hmul : ∀ {v w : M → ℍ[ℝ]} (B : Fin 4 → M → ℍ[ℝ]), v ∈ gaugeGroup I q → w ∈ gaugeGroup I q →
      gaugeTransform e (v * w) B = gaugeTransform e w (gaugeTransform e v B) := fun B hv hw =>
    gaugeTransform_mul (hv.1.mdifferentiable (by simp)) (hw.1.mdifferentiable (by simp))
      (ne_zero_of_mem_gaugeGroup hv) B
  set B := fun i => gaugeTransform e (u i) (A (n i)) with hB
  have hBc : ∀ i, IsConnection I q (B i) := fun i => (hA _).gaugeTransform ht he (hug i)
  have hstep : ∀ i, IsClose e univ (B (i + 1)) (B i) (2⁻¹ ^ (i + 1)) := fun i => by
    have h1 := (hgc i).gaugeTransform (hug i).2.1
    rw [← hmul _ (hg i) (hug i)] at h1
    exact h1.mono (subset_univ _) le_rfl
  have hclose' : ∀ i j, i ≤ j → IsClose e univ (B j) (B i) (2⁻¹ ^ i) := fun i j hij => by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
    exact IsClose.of_succ hBc hstep d i
  refine ⟨B, fun i => ⟨n i, (hn i).1.2, u i, hug i, rfl⟩, fun i => ?_, hclose', fun i => ?_⟩
  · obtain ⟨K, hK⟩ := (hclose' 0 i (Nat.zero_le i)).exists_norm_le
    refine ⟨K + K₀, fun k x => ?_⟩
    have h1 : B i k x = toForm (B i - B 0) x k + B 0 k x := (sub_add_cancel _ _).symm
    rw [h1]
    exact norm_add_le_of_le ((PiLp.norm_apply_le _ k).trans (hK x)) (hK₀ k x)
  · refine ⟨F i, hF i, ?_⟩
    filter_upwards [hs i] with m hm
    obtain ⟨v, hv, hvc⟩ := hs' i m hm (n i) (hns i i le_rfl)
    refine ⟨v * u i, (gaugeGroup I q).mul_mem hv (hug i), ?_⟩
    rw [hmul _ hv (hug i)]
    exact (hvc.gaugeTransform (hug i).2.1).mono subset_rfl
      (pow_le_pow_right_of_le_one' (by simp) (Nat.le_succ i))

omit [BoundarylessManifold I M] in
/-- **The limit** of a Cauchy sequence of connections is the sum of the first one and a twisted form
which need not be continuous. -/
theorem exists_isCarried_limit {B : ℕ → Fin 4 → M → ℍ[ℝ]} (hB : ∀ i, IsConnection I q (B i))
    (h : ∀ i j, i ≤ j → IsClose e univ (B j) (B i) (2⁻¹ ^ i)) :
    ∃ b : M → FormSpace, IsCarried (twistForm q) imaginaryForms b ∧
      AEStronglyMeasurable b (frameVolume e) ∧ ∀ i, ∀ p ∈ ({2, 4} : Set ℝ≥0∞),
        eLpNorm (fun x => b x - toForm (B i - B 0) x) p (frameVolume e) ≤ 2⁻¹ ^ i := by
  set μ := frameVolume e
  set f := fun i => toForm (B i - B 0) with hf
  have hsub : ∀ i j, f j - f i = toForm (B j - B i) := fun i j => by
    simp only [hf, toForm_sub, sub_sub_sub_cancel_right]
  have hm : ∀ i, MemLp (f i) 2 μ := fun i =>
    ⟨((hB i).continuous_toForm_sub (hB 0)).aestronglyMeasurable,
      ((h 0 i (Nat.zero_le i)).eLpNorm_le 2 (by simp)).trans_lt (by simp)⟩
  have hc : CauchySeq fun i => (hm i).toLp (f i) := by
    refine cauchySeq_of_edist_le_geometric_two 1 ENNReal.one_ne_top fun i => ?_
    rw [Lp.edist_toLp_toLp, hsub, one_div, ENNReal.inv_pow]
    exact (h i (i + 1) (Nat.le_succ i)).symm.eLpNorm_le 2 (by simp)
  obtain ⟨T, hT⟩ := cauchySeq_tendsto_of_complete hc
  obtain ⟨b, hTb, hb⟩ : T ∈ twistedLp (twistForm q) imaginaryForms 2 μ := by
    refine (isClosed_twistedLp imaginaryForms.closed_of_finiteDimensional).mem_of_tendsto hT
      (Eventually.of_forall fun i => ⟨f i, (hm i).coeFn_toLp, fun x k => ?_, fun g x => ?_⟩)
    · exact ((hB i).sub (hB 0) k).2.1 x
    · ext k : 1
      exact ((hB i).sub (hB 0) k).2.2 g x
  have hbm : AEStronglyMeasurable b μ := (Lp.aestronglyMeasurable T).congr hTb
  have hlim : Tendsto (fun j => eLpNorm (f j - b) 2 μ) atTop (𝓝 0) := by
    refine ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 hT).congr fun j => eLpNorm_congr_ae ?_
    exact (hm j).coeFn_toLp.sub hTb
  refine ⟨b, hb, hbm, fun i p hp => ?_⟩
  refine eLpNorm_le_of_tendstoInMeasure (f := fun j => f j - f i) ?_
    (tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (l := atTop) two_ne_zero
      (fun j => (hm j).1.sub (hm i).1) (hbm.sub (hm i).1) ?_) fun j => (hm j).1.sub (hm i).1
  · filter_upwards [eventually_ge_atTop i] with j hj
    rw [hsub]
    exact (h i j hj).eLpNorm_le p hp
  · refine hlim.congr fun j => congrArg (eLpNorm · 2 μ) ?_
    exact (sub_sub_sub_cancel_right _ _ _).symm

end FurtherProofs.PropertyP
