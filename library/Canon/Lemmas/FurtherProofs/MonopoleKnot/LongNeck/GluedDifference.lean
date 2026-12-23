/-
Sections and pairs glued over long necks tend to those on the halves, with two derivatives.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.SecondOrder.TestJets
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Ends.Decaying
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.MatchedPairs
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.SecondHalves

/-!
# Glued pairs and the pairs on the halves

Two pairs over the halves of longer and longer necks, with the same limits on the necks, are glued.
On each half the glued pairs tend to the pair there, with two derivatives.

## Main results

* `FurtherProofs.InstantonKnot.LongNeck.eventually_exists_glue_sub`: sections of class `L²_2`.
* `FurtherProofs.MonopoleKnot.SpincBundle.IsAsymptotic.tendsToConstants`: fields with limits.
* `FurtherProofs.MonopoleKnot.TendsToConstants.eventually_exists_glue_sub`: glued pairs.
-/

open scoped Manifold ContDiff Topology
open MeasureTheory Set Filter Manifold
open FurtherProofs.PropertyP (neckLeft)

noncomputable section

namespace FurtherProofs.InstantonKnot

open MetricFrame

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {L : Type*} [TopologicalSpace L] [ChartedSpace H' L]
  [IsManifold I' ∞ L] [MeasurableSpace L] [BorelSpace L]
  {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  [MeasurableSpace E''] [BorelSpace E''] {H'' : Type*} [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} {R : Type*} [TopologicalSpace R] [ChartedSpace H'' R]
  [IsManifold I'' ∞ R] [MeasurableSpace R] [BorelSpace R] {n : ℕ} {T' : MetricFrame I' L n}
  {T'' : MetricFrame I'' R n} {s : L → ℝ} {s' : R → ℝ} {c a : ℝ}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {F' : MetricBundle T' V} {F'' : MetricBundle T'' V} {u : L → V} {v : R → V}

/-- Bounded linear maps on sections of class `L²_2` tend to zero if they do on sections with compact
support. -/
private theorem eventually_norm_le_of_compact {ι : Type*} {l : Filter ι} {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {A : ι → F'.secondJets →L[ℝ] X} {C : ℝ}
    (hC : ∀ᶠ i in l, ∀ J, ‖A i J‖ ≤ C * ‖J‖)
    (h : ∀ (J : F'.secondJets) w, HasCompactSupport w → F'.IsSecondJet J.1 w →
      ∀ᶠ i in l, A i J = 0)
    (J : F'.secondJets) : ∀ ε > 0, ∀ᶠ i in l, ‖A i J‖ ≤ ε := by
  refine MetricBundle.secondJets_induction (P := fun J => ∀ ε > 0, ∀ᶠ i in l, ‖A i J‖ ≤ ε)
    (isClosed_of_closure_subset fun J hJ ε hε => ?_) (fun J w hw hJ ε hε => ?_) J
  · obtain ⟨K, hK, hJK⟩ := Metric.mem_closure_iff.1 hJ (ε / 2 / (|C| + 1)) (by positivity)
    filter_upwards [hC, hK (ε / 2) (half_pos hε)] with i h1 h2
    rw [dist_eq_norm, lt_div_iff₀ (by positivity)] at hJK
    have h3 := h1 (J - K)
    rw [map_sub] at h3
    nlinarith [norm_nonneg (J - K), le_abs_self C, norm_sub_norm_le (A i J) (A i K)]
  · filter_upwards [h J w hw hJ] with i hi
    rw [hi, norm_zero]
    exact hε.le

/-- Sections with compact support vanish far out. -/
private theorem eventually_eq_zero {X W ι : Type*} [TopologicalSpace X] [Zero W] {s : X → ℝ}
    {u : X → W} {l : Filter ι} {r : ι → ℝ} (hs : Continuous s) (hr : Tendsto r l atTop) {q : ℝ}
    (hq : 0 < q) (hu : HasCompactSupport u) : ∀ᶠ i in l, ∀ x, q * r i ≤ s x → u x = 0 := by
  obtain ⟨C, hC⟩ := (hu.isCompact.image hs).bddAbove
  filter_upwards [(hr.const_mul_atTop hq).eventually_gt_atTop C] with i hi x hx
  exact image_eq_zero_of_notMem_tsupport fun h =>
    (hi.trans_le hx).not_ge (hC (mem_image_of_mem s h))

variable [BoundarylessManifold I' L] [SigmaCompactSpace L] [T2Space L] [BoundarylessManifold I'' R]
  [SigmaCompactSpace R] [T2Space R]

namespace LongNeck

section One

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {T : MetricFrame I M n} {F : MetricBundle T V} {r : ℝ} (X : LongNeck T' s T'' s' T r)
  (hc : T.HasHessianBound X.time c) (hF' : F'.IsIdentification F X.left)
  (hF'' : F''.IsIdentification F X.right)

/-- The part of a glued section of class `L²_2` which comes from the left half. -/
private def glueSecondLeft : F'.secondJets →L[ℝ] F.secondJets :=
  X.isSharedCutoff.symm.cutSecondJets (X.isSharedCutoff.hasHessianBound (X.hasHessianBound hc))
      hF'.symm ∘L X.isSharedCutoff_self.cutSecondJets (X.isSharedCutoff.hasHessianBound
    (X.hasHessianBound hc)) F'.isIdentification_refl

omit [FiniteDimensional ℝ E''] [MeasurableSpace E''] [BorelSpace E''] [MeasurableSpace R]
  [BorelSpace R] [BoundarylessManifold I'' R] [SigmaCompactSpace R] [T2Space R] in
private theorem isSecondJet_glueSecondLeft {J : F'.secondJets} (hJ : F'.IsSecondJet J.1 u) :
    F.IsSecondJet (X.glueSecondLeft hc hF' J).1 fun y => X.weight y • u (X.left.symm y) := by
  have h := X.isSharedCutoff.symm.isSecondJet_cutSecondJets
    (X.isSharedCutoff.hasHessianBound (X.hasHessianBound hc)) hF'.symm
    (X.isSharedCutoff_self.isSecondJet_cutSecondJets (X.isSharedCutoff.hasHessianBound
      (X.hasHessianBound hc)) F'.isIdentification_refl hJ)
  refine (congrArg (F.IsSecondJet _) (funext fun y => ?_)).mp h
  rw [weight, sq, mul_smul, OpenPartialHomeomorph.refl_apply]
  by_cases hy : y ∈ X.left.target
  · have h1 := X.isSharedCutoff.apply_eq _ (X.left.map_target hy)
    rw [X.left.right_inv hy] at h1
    rw [← h1]
    rfl
  · rw [X.isSharedCutoff.symm.eq_zero hy, zero_smul, zero_smul]

/-- The part of the difference of a glued section from the one on the left half, cut off at the
place `a`, which comes from this half. -/
private def defectLeft (ha : a < 15 / 16) : F'.secondJets →L[ℝ] F'.secondJets :=
  (X.isSharedCutoff_edge ha).cutSecondJets (X.hasHessianBound_edge hc a) hF' ∘L
    X.glueSecondLeft hc hF' - (X.isSharedCutoff_edge_self a).cutSecondJets
      ((X.isSharedCutoff_edge ha).hasHessianBound (X.hasHessianBound_edge hc a))
        F'.isIdentification_refl

/-- The part which comes from the right half. -/
private def defectRight (ha : a < 15 / 16) : F''.secondJets →L[ℝ] F'.secondJets :=
  (X.isSharedCutoff_edge ha).cutSecondJets (X.hasHessianBound_edge hc a) hF' ∘L
    X.swap.glueSecondLeft hc.neg hF''

omit [FiniteDimensional ℝ E''] [MeasurableSpace E''] [BorelSpace E''] [MeasurableSpace R]
  [BorelSpace R] [BoundarylessManifold I'' R] [SigmaCompactSpace R] [T2Space R] in
private theorem isSecondJet_defectLeft (ha : a < 15 / 16) {J : F'.secondJets}
    (hJ : F'.IsSecondJet J.1 u) : F'.IsSecondJet (X.defectLeft hc hF' ha J).1 fun x =>
      edge a (s x / r - 1) • (X.glue u (0 : R → V) (X.left x) - u x) := by
  have h := ((X.isSharedCutoff_edge ha).isSecondJet_cutSecondJets (X.hasHessianBound_edge hc a) hF'
    (X.isSecondJet_glueSecondLeft hc hF' hJ)).add (((X.isSharedCutoff_edge_self
      a).isSecondJet_cutSecondJets ((X.isSharedCutoff_edge ha).hasHessianBound
        (X.hasHessianBound_edge hc a)) F'.isIdentification_refl hJ).smul (-1))
  rw [neg_one_smul, ← sub_eq_add_neg] at h
  refine (congrArg (F'.IsSecondJet _) (funext fun x => ?_)).mp h
  rw [neg_one_smul, ← sub_eq_add_neg, smul_sub, glue, Pi.zero_apply, smul_zero, add_zero]
  rfl

private theorem isSecondJet_defectRight (ha : a < 15 / 16) {K : F''.secondJets}
    (hK : F''.IsSecondJet K.1 v) : F'.IsSecondJet (X.defectRight hc hF' hF'' ha K).1 fun x =>
      edge a (s x / r - 1) • (X.glue (0 : L → V) v (X.left x) - (0 : L → V) x) := by
  have h := (X.isSharedCutoff_edge ha).isSecondJet_cutSecondJets (X.hasHessianBound_edge hc a) hF'
    (X.swap.isSecondJet_glueSecondLeft hc.neg hF'' hK)
  refine (congrArg (F'.IsSecondJet _) (funext fun x => ?_)).mp h
  rw [glue, Pi.zero_apply, Pi.zero_apply, smul_zero, zero_add, sub_zero]
  rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace L] [BorelSpace L]
  [BoundarylessManifold I' L] [SigmaCompactSpace L] [T2Space L] [FiniteDimensional ℝ E'']
  [MeasurableSpace E''] [BorelSpace E''] [MeasurableSpace R] [BorelSpace R]
  [BoundarylessManifold I'' R] [SigmaCompactSpace R] [T2Space R] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] [FiniteDimensional ℝ V] in
/-- If two sections agree on the neck, the glued section is the given one on the left half. -/
private theorem edge_smul_glue_sub (ha : a < 15 / 16) (h : ∀ x, r / 2 < s x →
    s x < (17 / 16 + a) * r → v (X.right.symm (X.left x)) = u x) (x : L) :
    edge a (s x / r - 1) • (X.glue u v (X.left x) - u x) = 0 := by
  have hr := X.pos
  by_cases hx : a + 1 / 16 ≤ s x / r - 1
  · rw [edge_eq_zero hx, zero_smul]
  have h1 : s x < (17 / 16 + a) * r := (div_lt_iff₀ hr).1 (by linarith)
  have h2 : s x < 2 * r := h1.trans_le (by gcongr; linarith)
  have h3 := X.glue_sub u v (X.left x)
  rw [X.left_symm_left h2] at h3
  rw [h3]
  rcases le_or_gt (s x) (r / 2) with h4 | h4
  · have h5 : X.time (X.left x) = s x - r := X.isNeckHalf_left.apply_eq x h2
    rw [X.swap.weight_eq_zero (by rw [swap_time, h5]; linarith), zero_smul, smul_zero]
  · rw [h x h4 h1, sub_self, smul_zero, smul_zero]

omit [FiniteDimensional ℝ E''] [MeasurableSpace E''] [BorelSpace E''] [MeasurableSpace R]
  [BorelSpace R] [BoundarylessManifold I'' R] [SigmaCompactSpace R] [T2Space R] in
private theorem defectLeft_eq_zero (ha : a < 15 / 16) {J : F'.secondJets}
    (hJ : F'.IsSecondJet J.1 u) (hu : ∀ x, 1 / 2 * r ≤ s x → u x = 0) :
    X.defectLeft hc hF' ha J = 0 := by
  have h1 := X.isSecondJet_defectLeft hc hF' ha hJ
  simp only [X.edge_smul_glue_sub (v := 0) ha fun x hx _ => (hu x (by linarith)).symm] at h1
  exact h1.eq .zero

private theorem defectRight_eq_zero (ha : a < 15 / 16) {K : F''.secondJets}
    (hK : F''.IsSecondJet K.1 v) (hv : ∀ x, (15 / 16 - a) * r ≤ s' x → v x = 0) :
    X.defectRight hc hF' hF'' ha K = 0 := by
  have h1 := X.isSecondJet_defectRight hc hF' hF'' ha hK
  have hr := X.pos
  simp only [X.edge_smul_glue_sub (u := 0) ha fun x hx hx' => hv _ (by
    have h2 : (17 / 16 + a) * r ≤ 2 * r := by gcongr; linarith
    rw [X.time_right_symm_left (by linarith) (by linarith)]
    linarith)] at h1
  exact h1.eq .zero

variable (hr : 8 * neckSlope / r ≤ 1) (hr' : 64 * neckBend / r ^ 2 + 8 * neckSlope * c / r ≤ 1)
include hr hr'

omit [FiniteDimensional ℝ E''] [MeasurableSpace E''] [BorelSpace E''] [MeasurableSpace R]
  [BorelSpace R] [BoundarylessManifold I'' R] [SigmaCompactSpace R] [T2Space R] in
private theorem norm_glueSecondLeft_le (J : F'.secondJets) :
    ‖X.glueSecondLeft hc hF' J‖ ≤ 64 * ‖J‖ := by
  have h0 := X.pos
  have h1 : neckSlope / r ≤ 1 := by
    refine le_trans ?_ hr
    have := neckSlope_nonneg
    gcongr
    linarith
  have h2 : neckBend / r ^ 2 + neckSlope * c / r ≤ 1 := by
    refine le_trans ?_ hr'
    have h3 := neckSlope_nonneg
    have h4 : 0 ≤ neckBend := Real.iSup_nonneg fun t => abs_nonneg _
    have h5 := hc.nonneg
    gcongr <;> linarith
  have h3 := (X.isSharedCutoff_self.norm_cutSecondJets_le (X.isSharedCutoff.hasHessianBound
    (X.hasHessianBound hc)) F'.isIdentification_refl J).trans (mul_le_mul_of_nonneg_right
      (show _ ≤ (8 : ℝ) by linarith) (norm_nonneg J))
  have h4 := (X.isSharedCutoff.symm.norm_cutSecondJets_le (X.isSharedCutoff.hasHessianBound
    (X.hasHessianBound hc)) hF'.symm (X.isSharedCutoff_self.cutSecondJets
      (X.isSharedCutoff.hasHessianBound (X.hasHessianBound hc)) F'.isIdentification_refl J)).trans
    (mul_le_mul_of_nonneg_right (show _ ≤ (8 : ℝ) by linarith) (norm_nonneg _))
  exact h4.trans (by linarith)

omit [FiniteDimensional ℝ E''] [MeasurableSpace E''] [BorelSpace E''] [MeasurableSpace R]
  [BorelSpace R] [BoundarylessManifold I'' R] [SigmaCompactSpace R] [T2Space R] in
private theorem norm_defectLeft_le (ha : a < 15 / 16) (J : F'.secondJets) :
    ‖X.defectLeft hc hF' ha J‖ ≤ 520 * ‖J‖ := by
  have h1 := X.norm_glueSecondLeft_le hc hF' hr hr' J
  have h2 := ((X.isSharedCutoff_edge ha).norm_cutSecondJets_le (X.hasHessianBound_edge hc a) hF'
    (X.glueSecondLeft hc hF' J)).trans
      (mul_le_mul_of_nonneg_right (show _ ≤ (8 : ℝ) by linarith) (norm_nonneg _))
  have h3 := ((X.isSharedCutoff_edge_self a).norm_cutSecondJets_le ((X.isSharedCutoff_edge
    ha).hasHessianBound (X.hasHessianBound_edge hc a)) F'.isIdentification_refl J).trans
      (mul_le_mul_of_nonneg_right (show _ ≤ (8 : ℝ) by linarith) (norm_nonneg _))
  exact (norm_sub_le _ _).trans ((add_le_add h2 h3).trans (by linarith))

private theorem norm_defectRight_le (ha : a < 15 / 16) (K : F''.secondJets) :
    ‖X.defectRight hc hF' hF'' ha K‖ ≤ 520 * ‖K‖ := by
  have h1 := X.swap.norm_glueSecondLeft_le hc.neg hF'' hr hr' K
  have h2 := ((X.isSharedCutoff_edge ha).norm_cutSecondJets_le (X.hasHessianBound_edge hc a) hF'
    (X.swap.glueSecondLeft hc.neg hF'' K)).trans
      (mul_le_mul_of_nonneg_right (show _ ≤ (8 : ℝ) by linarith) (norm_nonneg _))
  exact h2.trans (by linarith [norm_nonneg K])

end One

variable {ι : Type*} {l : Filter ι} {M : ι → Type*} [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace H (M i)] [∀ i, IsManifold I ∞ (M i)] [∀ i, MeasurableSpace (M i)]
  [∀ i, BorelSpace (M i)] [∀ i, BoundarylessManifold I (M i)] [∀ i, SigmaCompactSpace (M i)]
  [∀ i, T2Space (M i)] {T : ∀ i, MetricFrame I (M i) n} {F : ∀ i, MetricBundle (T i) V}
  {r : ι → ℝ}

/-- Cut-offs in long necks have small derivatives. -/
theorem eventually_slope_le {ι : Type*} {l : Filter ι} {r : ι → ℝ} (hr : Tendsto r l atTop)
    (c : ℝ) : ∀ᶠ i in l,
      8 * neckSlope / r i ≤ 1 ∧ 64 * neckBend / r i ^ 2 + 8 * neckSlope * c / r i ≤ 1 := by
  have h1 := hr.const_div_atTop (8 * neckSlope)
  have h2 := (hr.const_div_atTop (8 * neckSlope * c)).add
    (((tendsto_pow_atTop two_ne_zero).comp hr).const_div_atTop (64 * neckBend))
  rw [add_zero] at h2
  filter_upwards [h1.eventually_le_const one_pos, h2.eventually_le_const one_pos] with i h3 h4
  exact ⟨h3, (add_comm _ _).trans_le h4⟩

section Limit

variable {X : ∀ i, LongNeck T' s T'' s' (T i) (r i)} (hr : Tendsto r l atTop)
  (hc : ∀ i, (T i).HasHessianBound (X i).time c) (hF' : ∀ i, F'.IsIdentification (F i) (X i).left)
  (hF'' : ∀ i, F''.IsIdentification (F i) (X i).right) (ha : a < 15 / 16)
include hr

omit [FiniteDimensional ℝ E''] [MeasurableSpace E''] [BorelSpace E''] [MeasurableSpace R]
  [BorelSpace R] [BoundarylessManifold I'' R] [SigmaCompactSpace R] [T2Space R] in
private theorem eventually_norm_defectLeft_le (J : F'.secondJets) :
    ∀ ε > 0, ∀ᶠ i in l, ‖(X i).defectLeft (hc i) (hF' i) ha J‖ ≤ ε := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · exact fun _ _ => .of_forall hι.elim
  refine eventually_norm_le_of_compact ((eventually_slope_le hr c).mono fun i hi =>
    (X i).norm_defectLeft_le (hc i) (hF' i) hi.1 hi.2 ha) (fun J w hw hJ => ?_) J
  filter_upwards [eventually_eq_zero (X i₀).isNeckTime_left.contMDiff.continuous hr one_half_pos
    hw] with i hi using (X i).defectLeft_eq_zero (hc i) (hF' i) ha hJ hi

private theorem eventually_norm_defectRight_le (K : F''.secondJets) :
    ∀ ε > 0, ∀ᶠ i in l, ‖(X i).defectRight (hc i) (hF' i) (hF'' i) ha K‖ ≤ ε := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · exact fun _ _ => .of_forall hι.elim
  refine eventually_norm_le_of_compact ((eventually_slope_le hr c).mono fun i hi =>
    (X i).norm_defectRight_le (hc i) (hF' i) (hF'' i) hi.1 hi.2 ha) (fun K w hw hK => ?_) K
  filter_upwards [eventually_eq_zero (X i₀).isNeckTime_right.contMDiff.continuous hr
    (sub_pos.2 ha) hw] with i hi
    using (X i).defectRight_eq_zero (hc i) (hF' i) (hF'' i) ha hK hi

include hc hF' hF'' ha

/-- **Glued sections of class `L²_2` tend to the given ones** on the halves. -/
theorem eventually_exists_glue_sub {J : F'.secondJets} {K : F''.secondJets}
    (hJ : F'.IsSecondJet J.1 u) (hK : F''.IsSecondJet K.1 v) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in l, ∃ e : F'.secondJets, ‖e‖ ≤ ε ∧ F'.IsSecondJet e.1 fun x =>
      edge a (s x / r i - 1) • ((X i).glue u v ((X i).left x) - u x) := by
  filter_upwards [eventually_norm_defectLeft_le hr hc hF' ha J _ (half_pos hε),
    eventually_norm_defectRight_le hr hc hF' hF'' ha K _ (half_pos hε)] with i h1 h2
  refine ⟨_, (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (add_halves ε)), ?_⟩
  refine (congrArg (F'.IsSecondJet _) (funext fun x => ?_)).mp
    (((X i).isSecondJet_defectLeft (hc i) (hF' i) ha hJ).add
      ((X i).isSecondJet_defectRight (hc i) (hF' i) (hF'' i) ha hK))
  rw [← smul_add]
  refine congrArg (_ • ·) ?_
  simp only [glue, Pi.zero_apply, smul_zero, add_zero, zero_add, sub_zero]
  abel

end Limit

end LongNeck

end FurtherProofs.InstantonKnot

namespace FurtherProofs.MonopoleKnot

open InstantonKnot MonopoleFloer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {L : Type*} [TopologicalSpace L] [ChartedSpace H' L]
  [IsManifold I' ∞ L] [MeasurableSpace L] [BorelSpace L] [BoundarylessManifold I' L]
  [SigmaCompactSpace L] [T2Space L]
  {E'' : Type} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [FiniteDimensional ℝ E'']
  [MeasurableSpace E''] [BorelSpace E''] {H'' : Type*} [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} {R : Type*} [TopologicalSpace R] [ChartedSpace H'' R]
  [IsManifold I'' ∞ R] [MeasurableSpace R] [BorelSpace R] [BoundarylessManifold I'' R]
  [SigmaCompactSpace R] [T2Space R] {T' : MetricFrame I' L 4} {T'' : MetricFrame I'' R 4}
  {S' : SpincBundle T'} {S'' : SpincBundle T''} {s : L → ℝ} {s' : R → ℝ} {K κ κ' : Type*}
  {N : K → SliceDatum} {N₁ : κ → SliceDatum} {N₂ : κ' → SliceDatum} {ε ε' : K → ℝ} {ε₁ : κ → ℝ}
  {ε₂ : κ' → ℝ} {W' : S'.Ends (Sum.elim N N₁) (Sum.elim ε ε₁)}
  {W'' : S''.Ends (Sum.elim N N₂) (Sum.elim ε' ε₂)} {ι : Type*} {l : Filter ι} {M : ι → Type*}
  [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)] [∀ i, IsManifold I ∞ (M i)]
  [∀ i, MeasurableSpace (M i)] [∀ i, BorelSpace (M i)] [∀ i, BoundarylessManifold I (M i)]
  [∀ i, SigmaCompactSpace (M i)] [∀ i, T2Space (M i)] {T : ∀ i, MetricFrame I (M i) 4}
  {S : ∀ i, SpincBundle (T i)} {r : ι → ℝ} {X : ∀ i, LongNeck T' s T'' s' (T i) (r i)}
  {x : ∀ k, MonopoleFloer.Field (N k).Slice} {a : L → PairSpace} {b : R → PairSpace} {c p : ℝ}

/-- **Fields with limits** tend to constant fields. -/
theorem SpincBundle.IsAsymptotic.tendsToConstants [Finite κ] {Φ : κ → S'.End}
    {y : ∀ k, MonopoleFloer.Field (Φ k).datum.Slice} (h : SpincBundle.IsAsymptotic Φ a y)
    {τ : L → ℝ} (hΦ : IsEndSystem τ fun k => (Φ k).toMetricEnd) (hy : ∀ k, IsSmoothField (y k)) :
    TendsToConstants Φ y a := by
  obtain ⟨v, t₀, hv, hvy⟩ := exists_isSmooth_eq hΦ hy
  obtain ⟨J, hJ⟩ := exists_isSecondJet_of_isAsymptotic (w := a - v) hΦ (h.1.sub hv) fun k =>
    let ⟨_, δ, hδ, h1⟩ := h.2 k
    ⟨_, δ, hδ, End.IsAsymptotic.sub_of_eq (u := v) (by rwa [add_sub_cancel]) (hvy k)⟩
  exact ⟨v, J, t₀, hv, hJ, hvy⟩

/-- A field on a cylinder at a time when it is in temporal gauge. -/
private theorem slicePair_eq {D : SliceDatum} {u : ℝ × D.Slice → PairSpace} {t : ℝ}
    {x : MonopoleFloer.Field D.Slice} (h : (D.pathEquiv.symm u).1 t = 0)
    (h' : (D.pathEquiv.symm u).2 t = x) (y : D.Slice) :
    slicePair (u (t, y)) = D.toSection (0, x) y := by
  rw [← h, ← h']
  exact congrArg slicePair (congrFun (D.pathEquiv.apply_symm_apply u) (t, y)).symm

/-- **Glued pairs tend to those on the halves**, with two derivatives. -/
theorem TendsToConstants.eventually_exists_glue_sub
    (ha : TendsToConstants (fun k => W'.toEnd (.inl k)) x a)
    (hb : TendsToConstants (fun k => W''.toEnd (.inl k)) x b)
    (hX : ∀ i, IsNeckOf (X i) (S i) W' W'') (hr : Tendsto r l atTop)
    (hc : ∀ i, (T i).HasHessianBound (X i).time c) (hp : p < 15 / 16) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ i in l, ∃ e : S'.pairs.secondJets, ‖e‖ ≤ δ ∧ S'.pairs.IsSecondJet e.1 fun y =>
      edge p (s y / r i - 1) • ((X i).glue a b ((X i).left y) - a y) := by
  obtain ⟨v, J, t₀, -, hJ, h1⟩ := ha
  obtain ⟨v', J', t₀', -, hJ', h1'⟩ := hb
  have h2 {k : K} {t : ℝ} (ht : t₀ < ε k * t) (y : (N k).Slice) :
      slicePair (v (W'.map (.inl k) (t, y))) = (N k).toSection (0, x k) y :=
    slicePair_eq (u := fun q => v (W'.map (.inl k) q)) (h1 k t ht).1 (h1 k t ht).2 y
  have h2' {k : K} {t : ℝ} (ht : t₀' < ε' k * t) (y : (N k).Slice) :
      slicePair (v' (W''.map (.inl k) (t, y))) = (N k).toSection (0, x k) y :=
    slicePair_eq (u := fun q => v' (W''.map (.inl k) q)) (h1' k t ht).1 (h1' k t ht).2 y
  filter_upwards [LongNeck.eventually_exists_glue_sub hr hc
    (fun i => SpincBundle.isIdentification_pairs (hX i).isIdentification_plus_left)
    (fun i => SpincBundle.isIdentification_pairs (hX i).isIdentification_plus_right) hp hJ hJ' hδ,
    hr.eventually_gt_atTop (2 * t₀), (hr.const_mul_atTop (sub_pos.2 hp)).eventually_gt_atTop t₀']
    with i h3 h4 h5
  obtain ⟨e, he, h6⟩ := h3
  refine ⟨e, he, (congrArg (S'.pairs.IsSecondJet e.1) (funext fun y => ?_)).mp h6⟩
  have h0 := (X i).pos
  have h7 := (X i).edge_smul_glue_sub (u := v) (v := v') hp (fun y h7 h8 => ?_) y
  · rw [← sub_eq_zero, ← neg_eq_zero, neg_sub, ← h7, ← smul_sub]
    refine congrArg (_ • ·) ?_
    simp only [LongNeck.glue, smul_sub]
    abel
  · obtain ⟨k, t, y, rfl, h9, h10⟩ := (hX i).exists_map_eq (x := y) (by linarith)
      (h8.trans_le (by gcongr; linarith))
    refine slicePair.injective ((congrArg (fun y => slicePair (v' y)) h10).trans
      ((h2' ?_ y).trans (h2 ?_ y).symm))
    · rw [← mul_assoc, show ε' k * ε' k = 1 from W''.sign_mul_self (.inl k), one_mul]
      linarith
    · rw [← mul_assoc, show ε k * ε k = 1 from W'.sign_mul_self (.inl k), one_mul]
      linarith

end FurtherProofs.MonopoleKnot
