/-
Broken limits of monopoles in longer and longer necks.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Breaking.Backwards
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.HalfLimits
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.NeckPath

/-!
# Broken limits in long necks

On both halves of four-manifolds with longer and longer necks let monopoles converge, in temporal
gauge on the neck.  If their energy in the neck is bounded, a subsequence tends to a broken
trajectory there, and the gauge transformations between the two halves converge.

## Main definition

* `FurtherProofs.MonopoleKnot.HasNeckLimit`: the limits of the paths in a neck.

## Main results

* `FurtherProofs.MonopoleKnot.HasNeckLimit.comp`: subsequences.
* `FurtherProofs.MonopoleKnot.exists_hasNeckLimit`: the limits exist.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter MeasureTheory MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

/-- The paths `z n` between the times `t₀` and `ℓ n - t₀` tend to a broken path, whose first and
last pieces are at these times and whose other pieces move, and the gauge transformations `h n`
converge. -/
def HasNeckLimit (N : SliceDatum) (t₀ : ℝ) (ℓ : ℕ → ℝ) (z : ℕ → ℝ → MonopoleFloer.Field N.Slice)
    (h : ℕ → N.Slice → ℂ) : Prop :=
  ∃ (m : ℕ) (τ : Fin (m + 2) → ℕ → ℝ) (w : Fin (m + 2) → ℝ → MonopoleFloer.Field N.Slice)
    (x : Fin (m + 3) → MonopoleFloer.Field N.Slice) (k : N.Slice → ℂ),
    TendsToBroken N.frame (fun n => Icc t₀ (ℓ n - t₀)) τ z w x ∧ (∀ i, IsSmoothFamily (w i)) ∧
      (∀ i, IsSmoothField (x i)) ∧ (∀ n, τ 0 n = t₀) ∧ (∀ n, τ (Fin.last _) n = ℓ n - t₀) ∧
      (∀ i, i ≠ 0 → i ≠ Fin.last _ → ∃ s, w i s ≠ w i 0) ∧ k ∈ gaugeGroup N.Slice ∧
      ∀ j, IsSupClose N.frame univ j atTop h fun _ => k

/-- **Subsequences** of limits in necks. -/
theorem HasNeckLimit.comp {N : SliceDatum} {t₀ : ℝ} {ℓ : ℕ → ℝ}
    {z : ℕ → ℝ → MonopoleFloer.Field N.Slice} {h : ℕ → N.Slice → ℂ}
    (hz : HasNeckLimit N t₀ ℓ z h) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    HasNeckLimit N t₀ (ℓ ∘ φ) (z ∘ φ) (h ∘ φ) := by
  obtain ⟨m, τ, w, x, k, h1, hw, hx, hfirst, hlast, hmoves, hk, hlim⟩ := hz
  refine ⟨m, _, w, x, k, h1.comp hφ.tendsto_atTop fun i s hs => ?_, hw, hx, fun n => hfirst _,
    fun n => hlast _, hmoves, hk, fun j => (hlim j).comp hφ.tendsto_atTop⟩
  obtain ⟨n, hn⟩ := hs.exists
  have h2 : ∀ᶠ n in atTop, t₀ ≤ τ i n + s := by
    rcases eq_or_ne i 0 with rfl | hi
    · rw [hfirst] at hn
      exact .of_forall fun n => (hfirst n).symm ▸ hn.1
    · filter_upwards [(h1.tendsto_sub 0 i (Fin.pos_of_ne_zero hi)).eventually_ge_atTop (-s)]
        with n hn
      linarith [hfirst n]
  have h3 : ∀ᶠ n in atTop, τ i n + s ≤ ℓ n - t₀ := by
    rcases eq_or_ne i (Fin.last _) with rfl | hi
    · rw [hlast] at hn
      have := hn.2
      exact .of_forall fun n => by linarith [hlast n]
    · filter_upwards [(h1.tendsto_sub i (Fin.last _)
        (Fin.lt_last_iff_ne_last.2 hi)).eventually_ge_atTop s] with n hn
      linarith [hlast n]
  exact h2.and h3

/-- The speed of a path which is a trajectory forwards or backwards in time. -/
private theorem fieldInner_timeDeriv_of_sign {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
    [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
    {u : (x : Y) → TangentSpace (𝓡 3) x} {q : MonopoleFloer.Field Y → MonopoleFloer.Field Y} {σ : ℝ}
    (hσ : σ * σ = 1) {J : Set ℝ} {z : ℝ → MonopoleFloer.Field Y}
    (hz : IsFlowOn he u (fun _ => q) {t | σ * t ∈ J} fun t => z (σ * t)) {t : ℝ} (ht : t ∈ J) :
    fieldInner e (timeDeriv 1 z t) (timeDeriv 1 z t) =
      fieldInner e (gradient he u q (z t)) (gradient he u q (z t)) := by
  have h1 := hz.2 (σ * t) (by rwa [mem_ofPred_eq, ← mul_assoc, hσ, one_mul])
  rcases mul_self_eq_one_iff.1 hσ with rfl | rfl
  · simp only [one_mul] at h1
    simp [h1, fieldInner]
  · have h2 : (fun t => z (-1 * t)) = fun t => z (0 - t) := funext fun t => congrArg z (by ring)
    have h3 : 0 - -1 * t = t := by ring
    rw [h2, timeDeriv_comp_sub, h3, neg_inj] at h1
    simp only [h1, h3]

/-- The energy of the slices of a monopole, which are a trajectory forwards or backwards in time. -/
private theorem SpincBundle.End.integral_speed_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T} (e : S.End) {v : M → PairSpace}
    (hv : S.pairs.IsSmooth v) {g : M → ℂ} (hg : ContMDiff I 𝓘(ℝ, ℂ) ∞ g) (hg1 : ∀ x, ‖g x‖ = 1)
    {a b B : ℝ} (ha : 0 < a) (hab : a ≤ b) {z : ℝ → MonopoleFloer.Field e.datum.Slice}
    (hzs : IsSmoothFamily z) (hz : IsFlowOn e.datum.isLocalFrameOn e.datum.field
      (fun _ => e.datum.perturbation) {t | e.sign * t ∈ Icc a b} fun t => z (e.sign * t))
    (hzv : ∀ t, a ≤ t → t ≤ b → e.slice (gauge T g v) (e.sign * t) = z t)
    (hB : ∫ t in a..b, fieldInner e.datum.frame (e.gradient v (e.sign * t))
      (e.gradient v (e.sign * t)) ≤ B) :
    ∫ t in a..b, fieldNorm e.datum.frame 0 (timeDeriv 1 z t) ^ 2 ≤ 4 * B := by
  have he := e.datum.isLocalFrameOn
  have hd := MonopoleFloer.isSmoothFamily_timeDeriv hzs 1
  have h1 : EqOn (fun t => fieldInner e.datum.frame (timeDeriv 1 z t) (timeDeriv 1 z t))
      (fun t => fieldInner e.datum.frame (e.gradient v (e.sign * t)) (e.gradient v (e.sign * t)))
        (uIcc a b) := fun t ht => by
    rw [uIcc_of_le hab] at ht
    refine (fieldInner_timeDeriv_of_sign e.sign_mul_self hz ht).trans ?_
    rw [← hzv t ht.1 ht.2]
    refine e.toNeck.fieldInner_gradient_slice_gauge hg hg1 hv ((e.mem_times _).2 ?_)
    rw [← mul_assoc, e.sign_mul_self, one_mul]
    exact ha.trans_le ht.1
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hB zero_le_four)
  rw [← intervalIntegral.integral_congr h1, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on hab
    (((continuous_fieldNorm_family he hd 0).pow 2).intervalIntegrable _ _)
    (((contDiff_fieldInner he hd hd).continuous.const_mul 4).intervalIntegrable _ _)
    fun t _ => fieldNorm_zero_sq_le_fieldInner he (isSmoothField_slice hd _)

/-- **The slices of convergent monopoles in temporal gauge on an end** converge. -/
private theorem SpincBundle.End.exists_tendsToPath {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T} (e : S.End)
    {v : ℕ → M → PairSpace} {g : ℕ → M → ℂ} {v₀ : M → PairSpace} (hv : ∀ n, S.pairs.IsSmooth (v n))
    (h : S.TendstoGauge v g v₀) {a b : ℝ} (ha : 0 < a)
    (ht : ∀ n t, a < t → e.time (gauge T (g n) (v n)) (e.sign * t) = 0)
    {z : ℕ → ℝ → MonopoleFloer.Field e.datum.Slice} (hz : ∀ n, IsSmoothFamily (z n))
    (hzv : ∀ᶠ n in atTop, ∀ t, a < t → t < b → e.slice (gauge T (g n) (v n)) (e.sign * t) = z n t)
    {c d : ℝ} (hc : a < c) (hd : d < b) :
    ∃ w, IsSmoothFamily w ∧ TendsToPath e.datum.frame (Icc c d) z w := by
  have hσσ (s : ℝ) : e.sign * (e.sign * s) = s := by rw [← mul_assoc, e.sign_mul_self, one_mul]
  have hmargin (t : ℝ) (ht : a < e.sign * t) : Icc (t - a / 2) (t + a / 2) ⊆ e.times := by
    intro s hs
    rw [e.mem_times]
    rcases mul_self_eq_one_iff.1 e.sign_mul_self with h | h <;>
      simp only [h, one_mul, neg_one_mul] at ht ⊢
    · linarith [hs.1]
    · linarith [hs.2]
  have h1 : Continuous fun t => e.sign * t := by fun_prop
  have hs (n : ℕ) : S.pairs.IsSmooth (gauge T (g n) (v n)) :=
    isSmooth_gauge (hv n) (h.contMDiff n) (h.norm_eq_one n)
  obtain ⟨y, hy, h2⟩ := e.toNeck.exists_tendsToPath h.isSmooth
    (J := {t | a < e.sign * t ∧ e.sign * t < b})
    ((isOpen_lt continuous_const h1).inter (isOpen_lt h1 continuous_const)) (half_pos ha)
    (fun t ht => hmargin t ht.1) (fun t _ x => (MetricBundle.convergesSmoothly_iff isOpen_univ
      (fun n x _ => (hs n).isSmoothAt x) fun x _ => h.isSmooth.isSmoothAt x).1 h.convergesSmoothly _
        trivial) (z := fun n t => z n (e.sign * t)) (fun n => isSmoothFamily_comp (hz n)
          (contDiff_const.mul contDiff_id)) (hzv.mono fun n hn t h3 => by
            have h4 := ht n (e.sign * t) h3.1
            have h5 := hn (e.sign * t) h3.1 h3.2
            rw [hσσ] at h4 h5
            exact ⟨h4, h5.symm⟩)
  rcases mul_self_eq_one_iff.1 e.sign_mul_self with h3 | h3
  · refine ⟨y, hy, ?_⟩
    simpa only [h3, one_mul] using h2 c d fun t ht => by
      simp only [h3, one_mul, mem_ofPred_eq]
      constructor <;> linarith [ht.1, ht.2]
  · refine ⟨_, isSmoothFamily_comp hy contDiff_neg, ?_⟩
    have h4 := (h2 (-d) (-c) fun t ht => by
      simp only [h3, neg_one_mul, mem_ofPred_eq]
      constructor <;> linarith [ht.1, ht.2]).neg e.datum.isLocalFrameOn
        (fun n => isSmoothFamily_comp (hz n) (contDiff_const.mul contDiff_id)) hy
    simp only [h3, neg_one_mul, neg_neg] at h4
    exact h4.mono fun t ht => ⟨neg_le_neg ht.2, neg_le_neg ht.1⟩

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless] {L : Type*}
  [TopologicalSpace L] [ChartedSpace H' L] [IsManifold I' ∞ L] {T' : MetricFrame I' L 4}
  {S' : SpincBundle T'} {E'' : Type} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
  [FiniteDimensional ℝ E''] {H'' : Type*} [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''}
  [I''.Boundaryless] {R : Type*} [TopologicalSpace R] [ChartedSpace H'' R] [IsManifold I'' ∞ R]
  {T'' : MetricFrame I'' R 4} {S'' : SpincBundle T''} {K κ κ' : Type*} {N : K → SliceDatum}
  {N₁ : κ → SliceDatum} {N₂ : κ' → SliceDatum} {ε ε' : K → ℝ} {ε₁ : κ → ℝ} {ε₂ : κ' → ℝ}
  {W' : S'.Ends (Sum.elim N N₁) (Sum.elim ε ε₁)} {W'' : S''.Ends (Sum.elim N N₂) (Sum.elim ε' ε₂)}

/-- **Broken limits in longer and longer necks.**  On both halves let monopoles converge, whose
slices in the neck are a path `z n`, on the right half up to the gauge transformation `h n`.  Then a
subsequence of the paths has a broken limit. -/
private theorem exists_hasNeckLimit_of_isFlowOn (k : K) (hN : (N k).IsRegular) (hσ : ε' k = -ε k)
    {r : ℕ → ℝ} (hr : Tendsto r atTop atTop) {t₁ : ℝ} (ht₁ : 0 < t₁) (hr₁ : ∀ n, t₁ + 3 ≤ r n)
    {v : ℕ → L → PairSpace} {v' : ℕ → R → PairSpace} {g : ℕ → L → ℂ} {g' : ℕ → R → ℂ}
    {a : L → PairSpace} {b : R → PairSpace} {B : ℝ} (ha : W'.IsHalfLimit r t₁ B v g a)
    (hb : W''.IsHalfLimit r t₁ B v' g' b) {h : ℕ → (N k).Slice → ℂ}
    (hh : ∀ n, h n ∈ gaugeGroup (N k).Slice) {z : ℕ → ℝ → MonopoleFloer.Field (N k).Slice}
    (hz : ∀ n, IsFlowOn (N k).isLocalFrameOn (N k).field (fun _ => (N k).perturbation)
      {t | ε k * t ∈ Icc t₁ (2 * r n + 6 - t₁)} fun t => z n (ε k * t))
    (hzv : ∀ n t, t₁ ≤ t → t ≤ r n + 3 →
      (W'.toEnd (.inl k)).slice (gauge T' (g n) (v n)) (ε k * t) = z n t)
    (hzv' : ∀ n t, t₁ ≤ t → t ≤ r n + 3 →
      (W''.toEnd (.inl k)).slice (gauge T'' (g' n) (v' n)) (ε' k * t) =
        gaugeField (N k).isLocalFrameOn (N k).field (h n) (z n (2 * r n + 6 - t))) :
    ∃ φ, StrictMono φ ∧ HasNeckLimit (N k) (t₁ + 3) (fun n => 2 * r (φ n) + 6) (z ∘ φ) (h ∘ φ) := by
  have hεε : ε k * ε k = 1 := W'.sign_mul_self (.inl k)
  set he := (N k).isLocalFrameOn
  have hf := (N k).contMDiff_field
  have h0 := (N k).field_ne_zero
  have hn := SeibergWitten.contMDiff_direction he (N k).field hf h0
  have hzs (n : ℕ) : IsSmoothFamily (z n) := by
    have h1 := isSmoothFamily_comp (hz n).1 (f := fun t : ℝ => ε k * t)
      (contDiff_const.mul contDiff_id)
    simpa only [← mul_assoc, hεε, one_mul] using h1
  -- the path run backwards
  set y : ℕ → ℝ → MonopoleFloer.Field (N k).Slice := fun n t =>
    gaugeField he (N k).field (h n) (z n (2 * r n + 6 - t)) with hy
  have hys (n : ℕ) : IsSmoothFamily (y n) := isSmoothFamily_gaugeField he hf h0
    (isSmoothFamily_comp (hzs n) (contDiff_const.sub contDiff_id)) (G := fun _ => h n)
      ((hh n).1.comp contMDiff_snd) fun _ => (hh n).2
  have hyf (n : ℕ) : IsFlowOn he (N k).field (fun _ => (N k).perturbation)
      {t | ε' k * t ∈ Icc t₁ (2 * r n + 6 - t₁)} fun t => y n (ε' k * t) := by
    have h1 (t : ℝ) : ε k * (t + ε k * (2 * r n + 6)) = 2 * r n + 6 - ε' k * t := by
      rw [hσ, mul_add, ← mul_assoc, hεε]
      ring
    have h2 := ((hz n).shift (ε k * (2 * r n + 6))).gaugeField hf h0 (hh n) fun t _ x hx =>
      apply_gaugeField_of_isTame (N k).isTame h0 hn (hh n) hx
    simp only [h1] at h2
    refine h2.mono fun t ht => ?_
    show ε k * (t + ε k * (2 * r n + 6)) ∈ Icc t₁ (2 * r n + 6 - t₁)
    rw [h1]
    constructor <;> linarith [ht.1, ht.2]
  obtain ⟨w, hw, hzw⟩ : ∃ w, IsSmoothFamily w ∧
      TendsToPath (N k).frame (Icc (t₁ + 3) (t₁ + 4)) z w :=
    (W'.toEnd (.inl k)).exists_tendsToPath ha.isSmooth_pair ha.toTendstoGauge ht₁ (b := t₁ + 5)
      (fun n t h1 => ha.time_eq_zero n (.inl k) t h1.le) hzs (.of_forall fun n t h1 h2 =>
        hzv n t h1.le (by linarith [hr₁ n])) (by linarith) (by linarith)
  obtain ⟨w', hw', hyw⟩ : ∃ w, IsSmoothFamily w ∧
      TendsToPath (N k).frame (Icc (t₁ + 3) (t₁ + 4)) y w :=
    (W''.toEnd (.inl k)).exists_tendsToPath hb.isSmooth_pair hb.toTendstoGauge ht₁ (b := t₁ + 5)
      (fun n t h1 => hb.time_eq_zero n (.inl k) t h1.le) hys (.of_forall fun n t h1 h2 =>
        hzv' n t h1.le (by linarith [hr₁ n])) (by linarith) (by linarith)
  -- the energy
  have hE (n : ℕ) : ∫ t in t₁..(2 * r n + 6 - t₁), fieldNorm (N k).frame 0 (timeDeriv 1 (z n) t) ^ 2
      ≤ 4 * B + 4 * B := by
    have h1 : ∫ t in t₁..(r n + 3), fieldNorm (N k).frame 0 (timeDeriv 1 (z n) t) ^ 2 ≤ 4 * B :=
      (W'.toEnd (.inl k)).integral_speed_le (ha.isSmooth_pair n) (ha.contMDiff n) (ha.norm_eq_one n)
        ht₁ (by linarith [hr₁ n]) (hzs n) ((hz n).mono fun t ht =>
          ⟨ht.1, ht.2.trans (by linarith [hr₁ n])⟩) (hzv n)
            (ha.integral_le n (.inl k) _ (by linarith [hr₁ n]) fun _ => rfl)
    have h2 : ∫ t in t₁..(r n + 3), fieldNorm (N k).frame 0 (timeDeriv 1 (y n) t) ^ 2 ≤ 4 * B :=
      (W''.toEnd (.inl k)).integral_speed_le (hb.isSmooth_pair n) (hb.contMDiff n)
        (hb.norm_eq_one n) ht₁ (by linarith [hr₁ n]) (hys n) ((hyf n).mono fun t ht =>
          ⟨ht.1, ht.2.trans (by linarith [hr₁ n])⟩) (hzv' n)
            (hb.integral_le n (.inl k) _ (by linarith [hr₁ n]) fun _ => rfl)
    simp only [hy, fieldNorm_timeDeriv_gaugeField_sub he h0 (hh n) (hzs n)] at h2
    rw [intervalIntegral.integral_comp_sub_left fun t =>
      fieldNorm (N k).frame 0 (timeDeriv 1 (z n) t) ^ 2, show 2 * r n + 6 - (r n + 3) = r n + 3 by
        ring] at h2
    have hi (a b : ℝ) : IntervalIntegrable
        (fun t => fieldNorm (N k).frame 0 (timeDeriv 1 (z n) t) ^ 2) volume a b :=
      ((continuous_fieldNorm_family he (MonopoleFloer.isSmoothFamily_timeDeriv (hzs n) 1)
        0).pow 2).intervalIntegrable _ _
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi (r n + 3) _)]
    exact add_le_add h1 h2
  -- the limits at both ends of the neck
  have h1 : TendsToPath (N k).frame (Icc 0 1) (fun n s => z n (t₁ + 3 + s))
      fun s => w (s + (t₁ + 3)) := by
    simpa only [add_comm (t₁ + 3)] using (hzw.shift he hzs hw (t₁ + 3)).mono (I := Icc 0 1)
      fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have h2 : TendsToPath (N k).frame (Icc (-1) 0) (fun n s => gaugeField he (N k).field (h n)
      (z n (2 * r n + 6 - (t₁ + 3) + s))) fun s => w' (-s + (t₁ + 3)) := by
    have h3 (n : ℕ) (s : ℝ) : 2 * r n + 6 - (t₁ + 3) + s = 2 * r n + 6 - (-s + (t₁ + 3)) := by ring
    simp only [h3]
    exact ((hyw.shift he hys hw' (t₁ + 3)).neg he (fun n => isSmoothFamily_shift (hys n) _)
      (isSmoothFamily_shift hw' _)).mono fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩
  obtain ⟨φ, m, τ, v, x, c, hφ, h3⟩ := hN.isMorse.exists_tendsToBroken_of_sign hf h0 (N k).isTame
    hεε (t₀ := t₁ + 3) (A := 4 * B + 4 * B) (ℓ := fun n => 2 * r n + 6)
    (tendsto_atTop_add_const_right _ _ (hr.const_mul_atTop two_pos)) (fun n => by linarith [hr₁ n])
    (fun n => ((hz n).mono fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩).isFlowIn)
    (fun n => by
      rw [add_sub_cancel_right, show 2 * r n + 6 - (t₁ + 3) + 3 = 2 * r n + 6 - t₁ by ring]
      exact hE n) (isSmoothFamily_shift hw _)
    (isSmoothFamily_comp hw' (contDiff_neg.add contDiff_const)) h1 hh h2
  exact ⟨φ, hφ, m, τ, v, x, c, h3⟩

/-- **Broken limits in longer and longer necks.**  On both halves let monopoles converge which agree
in the middle of the neck `k`.  Then their slices are a path `z n`, on the right half up to a gauge
transformation `h n`, and subsequences of the paths have broken limits. -/
theorem exists_hasNeckLimit (k : K) (hN : (N k).IsRegular) (hε : ε' k = -ε k) {r : ℕ → ℝ}
    (hr : Tendsto r atTop atTop) {t₁ : ℝ} (ht₁ : 0 < t₁) (hr₁ : ∀ n, 4 * t₁ + 3 ≤ r n)
    {v : ℕ → L → PairSpace} {v' : ℕ → R → PairSpace} {g : ℕ → L → ℂ} {g' : ℕ → R → ℂ}
    {a : L → PairSpace} {b : R → PairSpace} {B : ℝ} (ha : W'.IsHalfLimit r t₁ B v g a)
    (hb : W''.IsHalfLimit r t₁ B v' g' b) (hvv' : ∀ n t y, |t - (r n + 3)| ≤ 3 / 4 * r n →
      v' n (W''.map (.inl k) (ε k * (t - (2 * r n + 6)), y)) =
        v n (W'.map (.inl k) (ε k * t, y))) :
    ∃ (h : ℕ → (N k).Slice → ℂ) (z : ℕ → ℝ → MonopoleFloer.Field (N k).Slice),
      (∀ n, h n ∈ gaugeGroup (N k).Slice ∧ (∀ t y, |t - (r n + 3)| ≤ 3 / 4 * r n →
          g' n (W''.map (.inl k) (ε k * (t - (2 * r n + 6)), y)) =
            h n y * g n (W'.map (.inl k) (ε k * t, y))) ∧
        IsFlowOn (N k).isLocalFrameOn (N k).field (fun _ => (N k).perturbation)
          {t | ε k * t ∈ Icc t₁ (2 * r n + 6 - t₁)} (fun t => z n (ε k * t)) ∧
        (∀ t, t₁ ≤ t → t ≤ r n + 3 →
          (W'.toEnd (.inl k)).slice (gauge T' (g n) (v n)) (ε k * t) = z n t) ∧
        ∀ t, t₁ ≤ t → t ≤ r n + 3 →
          (W''.toEnd (.inl k)).slice (gauge T'' (g' n) (v' n)) (ε' k * t) =
            gaugeField (N k).isLocalFrameOn (N k).field (h n) (z n (2 * r n + 6 - t))) ∧
      ∀ χ : ℕ → ℕ, StrictMono χ → ∃ φ, StrictMono φ ∧ HasNeckLimit (N k) (t₁ + 3)
        (fun n => 2 * r (χ (φ n)) + 6) (z ∘ χ ∘ φ) (h ∘ χ ∘ φ) := by
  choose h hh hgh z hz hzv hzv' using fun n => exists_neck_path (W' := W') (W'' := W'') k hε ht₁
    (r := r n) (by linarith [hr₁ n]) (by linarith [hr₁ n]) (ha.isSmooth_pair n) (hb.isSmooth_pair n)
    (hvv' n) ⟨ha.contMDiff n, ha.norm_eq_one n⟩ ⟨hb.contMDiff n, hb.norm_eq_one n⟩
    (ha.time_eq_zero n (.inl k)) (hb.time_eq_zero n (.inl k))
    (fun t y h1 h2 => ha.equation_eq_zero n (.inl k) t y h1 fun _ => h2)
    fun t y h1 h2 => hb.equation_eq_zero n (.inl k) t y h1 fun _ => h2
  refine ⟨h, z, fun n => ⟨hh n, hgh n, hz n, hzv n, hzv' n⟩, fun χ hχ => ?_⟩
  exact exists_hasNeckLimit_of_isFlowOn k hN hε (hr.comp hχ.tendsto_atTop) ht₁
    (fun n => (by linarith [hr₁ (χ n)] : t₁ + 3 ≤ r (χ n))) (ha.comp hχ) (hb.comp hχ)
    (fun n => hh (χ n)) (fun n => hz (χ n)) (fun n => hzv (χ n)) fun n => hzv' (χ n)

end FurtherProofs.MonopoleKnot
