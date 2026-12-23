import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.SurgeryFrame.SquareLift
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# The phase of a closed curve

The vectors from a point `x` of space to a closed curve `K` form a closed curve of directions.  The
composite of the projections to the spinors along a fine subdivision of `K` has a trace, the phase
of `K` at `x`.  It is not zero unless `x` is near `K`, and along a loop `c` of points its square
roots take up the sign of the lifts of `K - c` to spinors.

## Main results

* `FurtherProofs.DInvariant.SurgeryFrame.phase_eq`: the trace in terms of spinors.
* `FurtherProofs.DInvariant.SurgeryFrame.IsSquareLift.hasRootSign_phase`: the sign along a loop.
* `FurtherProofs.DInvariant.SurgeryFrame.exists_phase`: the phase, made constant far away.
-/

open Set Function Filter PoleDegree EulerVect FloerAnalysis.SpinClass ComplexConjugate

open scoped Topology

noncomputable section

namespace FurtherProofs.DInvariant.SurgeryFrame

open FurtherProofs.DInvariant

/-! ### Projections along a sequence of vectors -/

/-- The projections to the spinors of the first vectors of a sequence, one after the other. -/
def transport (v : ℕ → ℝ × ℂ) : ℕ → ℂ × ℂ → ℂ × ℂ
  | 0, s => s
  | n + 1, s => project (v n) (transport v n s)

/-- The trace of the composite of the projections for `v 0, …, v m`. -/
def phase (v : ℕ → ℝ × ℂ) (m : ℕ) : ℂ :=
  (transport v (m + 1) (1, 0)).1 + (transport v (m + 1) (0, 1)).2

/-- The projection in terms of a spinor. -/
theorem project_eq {v : ℝ × ℂ} {w : ℂ × ℂ} (h : IsSpinor v w) (hw : w ≠ 0) (s : ℂ × ℂ) :
    project v s = (2 * len v * spinorFactor w s) • w := by
  have hN := sum_conj_ne_zero hw
  obtain ⟨h1, h2⟩ := h.eq
  have h2' := congrArg conj h2
  simp only [map_mul, map_add, Complex.conj_conj, Complex.conj_ofReal, map_ofNat] at h2'
  refine Prod.ext ?_ ?_ <;>
    simp only [project, spinorFactor, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_div_assoc',
      div_mul_eq_mul_div] <;> rw [eq_div_iff hN] <;> push_cast
  · linear_combination s.1 * h1 + s.2 * h2'
  · linear_combination s.1 * h2 - s.2 * h1

/-- The factor of a composite of projections. -/
theorem spinorFactor_transport {v : ℕ → ℝ × ℂ} {w : ℕ → ℂ × ℂ} {n : ℕ}
    (h : ∀ j < n, IsSpinor (v j) (w j) ∧ w j ≠ 0) (s : ℂ × ℂ) :
    spinorFactor (w n) (transport v n s) =
      (∏ j ∈ Finset.range n, 2 * len (v j) * spinorFactor (w (j + 1)) (w j)) *
        spinorFactor (w 0) s := by
  induction n with
  | zero => simp [transport]
  | succ n ih =>
    have hn := h n n.lt_succ_self
    rw [transport, project_eq hn.1 hn.2, ih fun j hj => h j (hj.trans n.lt_succ_self),
      Finset.prod_range_succ]
    simp only [spinorFactor, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring

/-- **The trace in terms of spinors.** -/
theorem phase_eq {v : ℕ → ℝ × ℂ} {w : ℕ → ℂ × ℂ} {m : ℕ}
    (h : ∀ j ≤ m, IsSpinor (v j) (w j) ∧ w j ≠ 0) {μ : ℂ} (hμ : w m = μ • w 0) :
    phase v m = 2 * len (v m) * μ *
      ∏ j ∈ Finset.range m, 2 * len (v j) * spinorFactor (w (j + 1)) (w j) := by
  have hN := sum_conj_ne_zero (h 0 m.zero_le).2
  have e := spinorFactor_transport fun j hj => h j (le_of_lt hj)
  rw [phase, transport, transport, project_eq (h m le_rfl).1 (h m le_rfl).2,
    project_eq (h m le_rfl).1 (h m le_rfl).2, e, e]
  generalize ∏ j ∈ Finset.range m, 2 * (len (v j) : ℂ) * spinorFactor (w (j + 1)) (w j) = P
  have h1 : spinorFactor (w 0) (1, 0) * (w 0).1 + spinorFactor (w 0) (0, 1) * (w 0).2 = 1 := by
    simp only [spinorFactor, div_mul_eq_mul_div, ← add_div]
    rw [div_eq_one_iff_eq hN]
    ring
  rw [hμ]
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  linear_combination 2 * len (v m) * μ * P * h1

/-- Spinors of near vectors are not orthogonal. -/
theorem spinorFactor_ne_zero {a b : ℝ × ℂ} {s s' : ℂ × ℂ} (h : IsSpinor a s) (hs : s ≠ 0)
    (h' : IsSpinor b s') (hs' : s' ≠ 0) (hab : ‖a - b‖ < ‖a‖) : spinorFactor s' s ≠ 0 := by
  intro h0
  have e : project b s = 0 := by rw [project_eq h' hs', h0, mul_zero, zero_smul]
  have e1 : ((len b + b.1 : ℝ) : ℂ) * s.1 + conj b.2 * s.2 = 0 := congrArg Prod.fst e
  have e2 : b.2 * s.1 + ((len b - b.1 : ℝ) : ℂ) * s.2 = 0 := congrArg Prod.snd e
  have hneg : IsSpinor (-b) s := by
    simp only [IsSpinor, show len (-b) = len b by simp [len], Prod.fst_neg, Prod.snd_neg, map_neg]
    push_cast at e1 e2 ⊢
    exact ⟨by linear_combination -e1, by linear_combination -e2⟩
  have hb : b ≠ 0 := fun h => by simp [h] at hab
  have ha : a = -((len a / len (-b)) • b) := by
    rw [← smul_neg]
    exact eq_smul_of_isSpinor (neg_ne_zero.2 hb) h hneg hs
  have hc : 0 ≤ len a / len (-b) := div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  generalize len a / len (-b) = c at ha hc
  rw [ha, ← neg_add', norm_neg, norm_neg, show c • b + b = (c + 1) • b by module, norm_smul,
    norm_smul, Real.norm_of_nonneg hc, Real.norm_of_nonneg (by positivity)] at hab
  nlinarith [norm_nonneg b]

/-- Composites of projections are continuous. -/
theorem continuous_transport {X : Type*} [TopologicalSpace X] {v : X → ℕ → ℝ × ℂ}
    (hv : ∀ j, Continuous fun x => v x j) (n : ℕ) (s : ℂ × ℂ) :
    Continuous fun x => transport (v x) n s := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    have hl : Continuous fun x => len (v x n) := continuous_len.comp (hv n)
    have := hv n
    simp only [transport, project]
    fun_prop

/-! ### Signs of square roots -/

/-- A square root on the unit interval is enough. -/
theorem hasRootSign_of_continuousOn {g r : ℝ → ℂ} {ε : ℂ} (hr : ContinuousOn r (Icc 0 1))
    (h : ∀ s ∈ Icc (0 : ℝ) 1, r s ≠ 0 ∧ r s ^ 2 = g s) (h1 : r 1 = ε * r 0) : HasRootSign g ε := by
  refine ⟨fun s => r (projIcc 0 1 zero_le_one s), hr.comp_continuous
    (continuous_subtype_val.comp (continuous_projIcc (h := zero_le_one)))
    fun s => (projIcc 0 1 zero_le_one s).2,
    fun s hs => ?_, ?_⟩
  · simpa only [projIcc_of_mem zero_le_one hs] using h s hs
  · simpa using h1

/-- Positive factors do not change the sign. -/
theorem HasRootSign.mul_pos {g g' : ℝ → ℂ} {ε : ℂ} (h : HasRootSign g ε) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 1)) (h0 : ∀ s ∈ Icc (0 : ℝ) 1, 0 < f s) (h1 : f 1 = f 0)
    (hg : ∀ s ∈ Icc (0 : ℝ) 1, g' s = f s * g s) : HasRootSign g' ε := by
  obtain ⟨r, hr, hrg, hr1⟩ := h
  refine hasRootSign_of_continuousOn (r := fun s => (√(f s) : ℂ) * r s)
    ((Complex.continuous_ofReal.comp_continuousOn hf.sqrt).mul hr.continuousOn) (fun s hs =>
      ⟨mul_ne_zero (Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (h0 s hs)).ne') (hrg s hs).1, ?_⟩) ?_
  · rw [mul_pow, (hrg s hs).2, hg s hs, ← Complex.ofReal_pow, Real.sq_sqrt (h0 s hs).le]
  · simp only [h1, hr1]
    ring

/-- Functions which are positive on a diagonal are positive at small steps. -/
theorem eventually_pos {Φ : ℝ × ℝ × ℝ → ℝ} (hΦ : ContinuousOn Φ (Icc 0 1 ×ˢ Icc 0 1 ×ˢ Icc 0 1))
    (h0 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, 0 < Φ (s, t, t)) :
    ∀ᶠ m : ℕ in atTop, ∀ j < m, ∀ s ∈ Icc (0 : ℝ) 1, 0 < Φ (s, j / m, (j + 1 : ℕ) / m) := by
  obtain ⟨p, hp, hmin⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMinOn
    (f := fun p : ℝ × ℝ => Φ (p.1, p.2, p.2)) ⟨(0, 0), by simp⟩
    (hΦ.comp (by fun_prop) fun p hp => ⟨hp.1, hp.2, hp.2⟩)
  obtain ⟨η, hη, hu⟩ := Metric.uniformContinuousOn_iff.1 ((isCompact_Icc.prod
    (isCompact_Icc.prod isCompact_Icc)).uniformContinuousOn_of_continuous hΦ) _ (h0 _ hp.1 _ hp.2)
  filter_upwards [tendsto_one_div_atTop_nhds_zero_nat.eventually_lt_const hη] with m hm j hj s hs
  have hm0 : (0 : ℝ) < m := by exact_mod_cast j.zero_le.trans_lt hj
  have h1 : (j / m : ℝ) ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one hm0).2 (by exact_mod_cast hj.le)⟩
  have h2 : ((j + 1 : ℕ) / m : ℝ) ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one hm0).2 (by exact_mod_cast hj)⟩
  have := hu (s, (j / m : ℝ), ((j + 1 : ℕ) / m : ℝ)) ⟨hs, h1, h2⟩ (s, (j / m : ℝ), (j / m : ℝ))
    ⟨hs, h1, h1⟩ (by
      rw [Prod.dist_eq, Prod.dist_eq, dist_self, dist_self, max_eq_right (by positivity),
        max_eq_right dist_nonneg, Real.dist_eq, ← sub_div, Nat.cast_succ, add_sub_cancel_left,
        abs_of_pos (by positivity)]
      exact hm)
  rw [Real.dist_eq, abs_lt] at this
  have : Φ (p.1, p.2, p.2) ≤ Φ (s, j / m, j / m) := hmin (a := (s, (j / m : ℝ))) ⟨hs, h1⟩
  linarith

/-- The principal square root of a number with positive real part. -/
theorem cpow_half_re {z : ℂ} (hz : 0 < z.re) :
    |(z ^ (2⁻¹ : ℂ)).im| < (z ^ (2⁻¹ : ℂ)).re := by
  have h0 : 0 ≤ (z ^ (2⁻¹ : ℂ)).re := by
    rw [Complex.cpow_inv_two_re]
    exact Real.sqrt_nonneg _
  have h1 := congrArg Complex.re (Complex.cpow_ofNat_inv_pow z 2)
  refine abs_lt_of_sq_lt_sq ?_ h0
  rw [pow_two, Complex.mul_re] at h1
  nlinarith

/-- **The sign of the phase along a loop.**  For small steps along the closed curve `K` a square
root of the phase of `K - c` takes up the sign of the lift of `K - c`. -/
theorem IsSquareLift.hasRootSign_phase {K c : ℝ → ℝ × ℂ} {S : ℝ × ℝ → ℂ × ℂ} {α β : ℝ → ℂ} {ν : ℂ}
    (h : IsSquareLift (fun p => K p.2 - c p.1) S α β ν) (hc : Continuous c) (hc1 : c 1 = c 0) :
    ∀ᶠ m : ℕ in atTop, HasRootSign (fun s => phase (fun j => K (j / m) - c s) m) ν := by
  have hI0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hI1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hF : ContinuousOn (fun p : ℝ × ℝ × ℝ => spinorFactor (S (p.1, p.2.2)) (S (p.1, p.2.1)))
      (Icc 0 1 ×ˢ Icc 0 1 ×ˢ Icc 0 1) :=
    continuousOn_spinorFactor (h.continuousOn.comp (by fun_prop) fun p hp => ⟨hp.1, hp.2.2⟩)
      (h.continuousOn.comp (by fun_prop) fun p hp => ⟨hp.1, hp.2.1⟩)
      fun p hp => (h.isSpinor (p.1, p.2.2) ⟨hp.1, hp.2.2⟩).2.2
  have hα : ContinuousOn (fun p : ℝ × ℝ × ℝ => α p.2.1 / α p.2.2)
      (Icc 0 1 ×ˢ Icc 0 1 ×ˢ Icc 0 1) :=
    (h.continuous_left.comp (by fun_prop)).continuousOn.div
      (h.continuous_left.comp (by fun_prop)).continuousOn fun p hp => (h.left _ hp.2.2).1
  filter_upwards [eventually_gt_atTop 0,
    eventually_pos (Complex.continuous_re.comp_continuousOn hF) fun s hs t ht => by
      have : spinorFactor (S (s, t)) (S (s, t)) = 1 := by
        simpa using spinorFactor_mul (h.isSpinor _ ⟨hs, ht⟩).2.2 1
      simp [this],
    eventually_pos ((Complex.continuous_re.comp_continuousOn hα).sub
      (Complex.continuous_im.comp_continuousOn hα).abs) fun s hs t ht => by
      simp [div_self (h.left t ht).1]] with m hm0 hmF hmα
  have hm : (0 : ℝ) < m := by exact_mod_cast hm0
  have hj : ∀ j ≤ m, (j / m : ℝ) ∈ Icc (0 : ℝ) 1 := fun j hj =>
    ⟨by positivity, (div_le_one hm).2 (by exact_mod_cast hj)⟩
  have hr : HasRootSign (fun s => β s ^ 2 * ∏ j ∈ Finset.range m,
      spinorFactor (S (s, (j + 1 : ℕ) / m)) (S (s, j / m))) ν := by
    refine hasRootSign_of_continuousOn (r := fun s => β s * ∏ j ∈ Finset.range m,
      spinorFactor (S (s, (j + 1 : ℕ) / m)) (S (s, j / m)) ^ (2⁻¹ : ℂ)) ?_ (fun s hs => ⟨?_, ?_⟩) ?_
    · refine h.continuous_right.continuousOn.mul (continuousOn_finsetProd _ fun j hjm => ?_)
      have hjm := Finset.mem_range.1 hjm
      exact ContinuousOn.cpow_const (hF.comp (f := fun s : ℝ => (s, (j / m : ℝ),
        ((j + 1 : ℕ) / m : ℝ))) (by fun_prop) fun s hs => ⟨hs, hj j hjm.le, hj (j + 1) hjm⟩)
        fun s hs => Or.inl (hmF j hjm s hs)
    · refine mul_ne_zero (h.right s hs).1 (Finset.prod_ne_zero_iff.2 fun j hjm e => ?_)
      have := cpow_half_re (hmF j (Finset.mem_range.1 hjm) s hs)
      rw [e] at this
      simp at this
    · rw [mul_pow, ← Finset.prod_pow]
      simp only [Complex.cpow_ofNat_inv_pow]
    · have ht : ∀ n ≤ m, α (n / m) * ∏ j ∈ Finset.range n,
          spinorFactor (S (1, (j + 1 : ℕ) / m)) (S (1, j / m)) ^ (2⁻¹ : ℂ) =
          α 0 * ∏ j ∈ Finset.range n,
            spinorFactor (S (0, (j + 1 : ℕ) / m)) (S (0, j / m)) ^ (2⁻¹ : ℂ) := by
        intro n
        induction n with
        | zero => simp
        | succ n ih =>
          intro hn
          have hα' := (h.left _ (hj (n + 1) hn)).1
          have e : spinorFactor (S (1, (n + 1 : ℕ) / m)) (S (1, n / m)) =
              (α (n / m) / α ((n + 1 : ℕ) / m)) ^ 2 *
                spinorFactor (S (0, (n + 1 : ℕ) / m)) (S (0, n / m)) := by
            have hN := sum_conj_ne_zero (h.isSpinor (0, (n + 1 : ℕ) / m) ⟨hI0, hj (n + 1) hn⟩).2.2
            rw [(h.left _ (hj (n + 1) hn)).2, (h.left _ (hj n (Nat.le_of_succ_le hn))).2]
            simp only [spinorFactor, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, map_mul, map_pow]
            have hα'' := (map_ne_zero (starRingEnd ℂ)).2 hα'
            rw [div_pow, div_mul_div_comm, div_eq_div_iff]
            · ring
            · convert mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hα') (pow_ne_zero 2 hα'')) hN using 1
              ring
            · exact mul_ne_zero (pow_ne_zero 2 hα') hN
          have h1 := cpow_half_re (hmF n hn 1 hI1)
          have h0 := cpow_half_re (hmF n hn 0 hI0)
          have hq := sub_pos.1 (hmα n hn 0 hI0)
          simp only [comp_apply] at h1 h0 hq
          rw [Finset.prod_range_succ, Finset.prod_range_succ, ← mul_assoc (α 0),
            ← ih (Nat.le_of_succ_le hn)]
          have hx := (Complex.cpow_ofNat_inv_pow
            (spinorFactor (S (1, (n + 1 : ℕ) / m)) (S (1, n / m))) 2).trans e
          rw [← Complex.cpow_ofNat_inv_pow
            (spinorFactor (S (0, (n + 1 : ℕ) / m)) (S (0, n / m))) 2, ← mul_pow] at hx
          generalize spinorFactor (S (1, (n + 1 : ℕ) / m)) (S (1, n / m)) ^ (2⁻¹ : ℂ) = x at *
          generalize spinorFactor (S (0, (n + 1 : ℕ) / m)) (S (0, n / m)) ^ (2⁻¹ : ℂ) = y at *
          have hxy := (sq_eq_sq_iff_eq_or_eq_neg.1 hx).resolve_right fun hn => by
            have h2 := mul_lt_mul'' hq h0 (abs_nonneg _) (abs_nonneg _)
            rw [← abs_mul, abs_lt] at h2
            have h3 := congrArg Complex.re hn
            rw [Complex.neg_re, Complex.mul_re] at h3
            linarith [abs_nonneg x.im]
          rw [hxy]
          field_simp
      refine mul_left_cancel₀ (h.left 1 hI1).1 ?_
      have := ht m le_rfl
      rw [div_self hm.ne'] at this
      linear_combination β 1 * this + h.corner * ∏ j ∈ Finset.range m,
        spinorFactor (S (0, (j + 1 : ℕ) / m)) (S (0, j / m)) ^ (2⁻¹ : ℂ)
  refine hr.mul_pos (f := fun s => 2 * len (K (m / m) - c s) *
    ∏ j ∈ Finset.range m, 2 * len (K (j / m) - c s)) ?_ (fun s hs => ?_) ?_ fun s hs => ?_
  · have hl : ∀ x : ℝ × ℂ, Continuous fun s => len (x - c s) := fun x =>
      continuous_len.comp (continuous_const.sub hc)
    exact ((continuous_const.mul (hl _)).mul (continuous_finsetProd _ fun j _ =>
      continuous_const.mul (hl _))).continuousOn
  · have hl : ∀ j ≤ m, 0 < 2 * len (K (j / m) - c s) := fun j hjm =>
      mul_pos two_pos (len_pos (h.isSpinor (s, j / m) ⟨hs, hj j hjm⟩).1)
    exact mul_pos (hl m le_rfl) (Finset.prod_pos fun j hjm => hl j (Finset.mem_range.1 hjm).le)
  · simp only [hc1]
  · rw [phase_eq (w := fun j => S (s, j / m)) (μ := β s ^ 2)
      (fun j hjm => (h.isSpinor (s, j / m) ⟨hs, hj j hjm⟩).2)
      (by simpa [div_self hm.ne'] using (h.right s hs).2), Finset.prod_mul_distrib]
    push_cast
    ring

/-- **The phase of a closed curve.**  Off a neighbourhood of a closed curve `K` there is a complex
function without zeros, equal to one far away, whose square root along a loop `c` takes up the sign
of the lifts of `K - c` to spinors. -/
theorem exists_phase {K : ℝ → ℝ × ℂ} (hK : Continuous K) (hp : ∀ t, K (t + 1) = K t) {δ : ℝ}
    (hδ : 0 < δ) {ι : Type*} [Finite ι] {c : ι → ℝ → ℝ × ℂ} {S : ι → ℝ × ℝ → ℂ × ℂ}
    {α β : ι → ℝ → ℂ} {ν : ι → ℂ} (hc : ∀ i, Continuous (c i))
    (hc1 : ∀ i, c i 1 = c i 0)
    (h : ∀ i, IsSquareLift (fun p => K p.2 - c i p.1) (S i) (α i) (β i) (ν i)) :
    ∃ g : ℝ × ℂ → ℂ, Continuous g ∧ (∀ x, (∀ t, δ ≤ ‖K t - x‖) → g x ≠ 0) ∧
      (∃ R : ℝ, ∀ x, R ≤ ‖x‖ → g x = 1) ∧ ∀ i, HasRootSign (fun s => g (c i s)) (ν i) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hK.continuousOn
  choose B hB using fun i => (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hc i).continuousOn
  obtain ⟨R, hR⟩ := (finite_range B).bddAbove.exists_ge (max 1 (M + δ))
  obtain ⟨m, hm, hmK, hmc⟩ := ((eventually_gt_atTop 0).and ((eventually_pos
    (Φ := fun p => δ - ‖K p.2.1 - K p.2.2‖) (by fun_prop) fun s _ t _ => by simpa using hδ).and
      (eventually_all.2 fun i => (h i).hasRootSign_phase (hc i) (hc1 i)))).exists
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hR1 : 1 ≤ R := (le_max_left _ _).trans hR.1
  have hRM : M + δ ≤ R := (le_max_right _ _).trans hR.1
  have hj : ∀ j ≤ m, (j / m : ℝ) ∈ Icc (0 : ℝ) 1 := fun j hj =>
    ⟨by positivity, (div_le_one (by positivity)).2 (by exact_mod_cast hj)⟩
  have hσ : ∀ x : ℝ × ℂ, ∃ s, x ≠ 0 → IsSpinor x s ∧ s ≠ 0 := fun x => by
    rcases eq_or_ne x 0 with hx | hx
    · exact ⟨0, fun h => (h hx).elim⟩
    · obtain ⟨s, -, hs⟩ := exists_spinor (fun _ => x) continuousOn_const fun _ _ => hx
      exact ⟨s 0, fun _ => hs 0 (by simp)⟩
  choose σ hσ using hσ
  set χ : ℝ × ℂ → ℝ := fun x => max 0 (min 1 (R + 1 - ‖x‖)) with hχ
  have hχ0 : ∀ x, 0 ≤ χ x := fun x => le_max_left _ _
  have hχ1 : ∀ x, χ x ≤ 1 := fun x => max_le zero_le_one (min_le_left _ _)
  set v : ℝ × ℂ → ℕ → ℝ × ℂ := fun x j => χ x • K (j / m) - x with hv
  have hvm : ∀ x, v x m = v x 0 := fun x => by
    simp only [hv, div_self hm0, Nat.cast_zero, zero_div]
    rw [← hp 0, zero_add]
  have hvc : ∀ j, Continuous fun x => v x j := fun j => by fun_prop
  have hphase : ∀ x, (∀ j ≤ m, v x j ≠ 0) → phase (v x) m = 2 * len (v x m) *
      ∏ j ∈ Finset.range m, 2 * len (v x j) * spinorFactor (σ (v x (j + 1))) (σ (v x j)) :=
    fun x hx => by
      rw [phase_eq (w := fun j => σ (v x j)) (fun j hj => hσ _ (hx j hj)) (μ := 1)
        (by rw [hvm, one_smul]), mul_one]
  refine ⟨fun x => ((max 1 (2 * len x) ^ (m + 1) : ℝ) : ℂ)⁻¹ * phase (v x) m, ?_, fun x hx => ?_,
    ⟨R + 1, fun x hx => ?_⟩, fun i => ?_⟩
  · exact (Continuous.inv₀ (Complex.continuous_ofReal.comp ((continuous_const.max
      (continuous_const.mul continuous_len)).pow _)) fun x => Complex.ofReal_ne_zero.2
        (pow_ne_zero _ (lt_max_of_lt_left one_pos).ne')).mul
      ((continuous_transport hvc _ _).fst.add (continuous_transport hvc _ _).snd)
  · have hvx : ∀ j ≤ m, δ ≤ ‖v x j‖ := fun j hjm => by
      rcases le_or_gt ‖x‖ R with hxR | hxR
      · have : χ x = 1 := by
          rw [hχ]
          simp only
          rw [min_eq_left (by linarith), max_eq_right zero_le_one]
        simpa only [hv, this, one_smul] using hx (j / m)
      · have h1 := norm_sub_norm_le x (χ x • K (j / m))
        have h2 : ‖χ x • K (j / m)‖ ≤ M := by
          rw [norm_smul, Real.norm_of_nonneg (hχ0 x)]
          exact (mul_le_of_le_one_left (norm_nonneg _) (hχ1 x)).trans (hM _ (hj j hjm))
        rw [norm_sub_rev] at h1
        linarith
    have hv0 : ∀ j ≤ m, v x j ≠ 0 := fun j hjm => norm_pos_iff.1 (hδ.trans_le (hvx j hjm))
    have hl : ∀ j ≤ m, (2 * len (v x j) : ℂ) ≠ 0 := fun j hjm =>
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 (len_pos (hv0 j hjm)).ne')
    refine mul_ne_zero (inv_ne_zero (Complex.ofReal_ne_zero.2
      (pow_ne_zero _ (lt_max_of_lt_left one_pos).ne'))) ?_
    rw [hphase x hv0]
    refine mul_ne_zero (hl m le_rfl) (Finset.prod_ne_zero_iff.2 fun j hjm => ?_)
    have hjm := Finset.mem_range.1 hjm
    have h1 := hσ _ (hv0 j hjm.le)
    have h2 := hσ _ (hv0 (j + 1) hjm)
    refine mul_ne_zero (hl j hjm.le) (spinorFactor_ne_zero h1.1 h1.2 h2.1 h2.2 ?_)
    refine lt_of_lt_of_le ?_ (hvx j hjm.le)
    rw [show v x j - v x (j + 1) = χ x • (K (j / m) - K ((j + 1 : ℕ) / m)) by
      simp only [hv, smul_sub, sub_sub_sub_cancel_right], norm_smul, Real.norm_of_nonneg (hχ0 x)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hχ1 x)).trans_lt
      (sub_pos.1 (hmK j hjm 0 (left_mem_Icc.2 zero_le_one)))
  · have hx1 : 1 ≤ 2 * len x := by
      have : ‖x‖ ≤ len x := by
        refine Real.le_sqrt_of_sq_le ?_
        rw [Prod.norm_def, ← sq_abs x.1, ← Real.norm_eq_abs]
        rcases max_choice ‖x.1‖ ‖x.2‖ with e | e <;> rw [e] <;> nlinarith [sq_nonneg ‖x.1‖]
      linarith
    have hvx : ∀ j, v x j = -x := fun j => by
      have : χ x = 0 := by
        rw [hχ]
        simp only
        rw [max_eq_left ((min_le_right _ _).trans (by linarith))]
      simp only [hv, this, zero_smul, zero_sub]
    have hx0 : -x ≠ 0 := by
      rw [← norm_pos_iff, norm_neg]
      linarith
    have hσ1 : spinorFactor (σ (-x)) (σ (-x)) = 1 := by
      simpa using spinorFactor_mul (hσ _ hx0).2 1
    simp only [hphase x fun j _ => by rwa [hvx], hvx, hσ1, show len (-x) = len x by simp [len],
      max_eq_right hx1, mul_one, Finset.prod_const, Finset.card_range]
    push_cast
    rw [← pow_succ']
    exact inv_mul_cancel₀ (pow_ne_zero _ (mul_ne_zero two_ne_zero
      (Complex.ofReal_ne_zero.2 (len_pos (neg_ne_zero.1 hx0)).ne')))
  · refine (hmc i).mul_pos (f := fun s => (max 1 (2 * len (c i s)) ^ (m + 1))⁻¹) ?_ (fun s hs => ?_)
      (by simp only [hc1]) fun s hs => ?_
    · have := continuous_len.comp (hc i)
      exact ((continuous_const.max (continuous_const.mul this)).pow _).inv₀ (fun s =>
        pow_ne_zero _ (lt_max_of_lt_left one_pos).ne') |>.continuousOn
    · exact inv_pos.2 (pow_pos (lt_max_of_lt_left one_pos) _)
    · have : χ (c i s) = 1 := by
        have := (hB i s hs).trans (hR.2 _ (mem_range_self i))
        rw [hχ]
        simp only
        rw [min_eq_left (by linarith), max_eq_right zero_le_one]
      simp only [hv, this, one_smul, Complex.ofReal_inv]

end FurtherProofs.DInvariant.SurgeryFrame
