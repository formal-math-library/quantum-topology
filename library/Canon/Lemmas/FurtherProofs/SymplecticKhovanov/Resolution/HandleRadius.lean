/-
The matrices of a handle in polar coordinates.
-/
import Canon.Lemmas.Analysis.FibrewiseInverse
import Canon.Lemmas.Analysis.SmoothTransition
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Resolution.HandleArea

/-!
# The matrices of a handle

The entry of the matrices of a handle turns by half a circle.  Its radius is such that the area does
not depend on the time.  The factor of the mixed blocks is a square root.

## Main definitions

* `SymplecticKhovanov.spanAngle`, `SymplecticKhovanov.spanTurn`: the angle and the direction.
* `SymplecticKhovanov.IsSpanRadius η F R M`: the radius.
* `SymplecticKhovanov.spanEntry R`: the entry.
* `SymplecticKhovanov.spanCap η F`: the height of the handle.

## Main results

* `SymplecticKhovanov.IsSpanPotential.exists_radius`: the radius exists.
* `SymplecticKhovanov.exists_spanBlock`: the square root exists.
-/

open Set Real Filter Topology
open scoped ContDiff

noncomputable section

namespace SymplecticKhovanov

/-! ### The angle -/

/-- The angle at the time `t` goes from zero to `π`. -/
def spanAngle (t : ℝ) : ℝ := π * smoothTransition ((1 + t) / 2)

variable {t : ℝ}

/-- The angle is smooth. -/
theorem contDiff_spanAngle : ContDiff ℝ ∞ spanAngle :=
  contDiff_const.mul (smoothTransition.contDiff.comp (by fun_prop))

/-- From the time one on the angle is `π`. -/
theorem spanAngle_of_one_le (ht : 1 ≤ t) : spanAngle t = π := by
  rw [spanAngle, smoothTransition.one_of_one_le (by linarith), mul_one]

/-- Up to the time minus one the angle is zero. -/
theorem spanAngle_of_le (ht : t ≤ -1) : spanAngle t = 0 := by
  rw [spanAngle, smoothTransition.zero_of_nonpos (by linarith), mul_zero]

/-- At the time zero the angle is right. -/
theorem spanAngle_zero : spanAngle 0 = π / 2 := by
  rw [spanAngle, add_zero, smoothTransition_half]
  ring

/-- The angle lies between zero and `π`. -/
theorem spanAngle_mem (t : ℝ) : spanAngle t ∈ Icc 0 π :=
  ⟨mul_nonneg pi_pos.le (smoothTransition.nonneg _),
    mul_le_of_le_one_right pi_pos.le (smoothTransition.le_one _)⟩

/-- The angle increases. -/
theorem monotone_spanAngle : Monotone spanAngle := fun x y h =>
  mul_le_mul_of_nonneg_left (smoothTransition.monotone (by linarith)) pi_pos.le

/-- The angle is differentiable. -/
theorem hasDerivAt_spanAngle (t : ℝ) : HasDerivAt spanAngle (deriv spanAngle t) t :=
  (contDiff_spanAngle.differentiable (by simp) t).hasDerivAt

/-- The angle increases strictly at the time zero. -/
theorem deriv_spanAngle_zero_pos : 0 < deriv spanAngle 0 := by
  have h1 : HasDerivAt (fun t : ℝ => (1 + t) / 2) (1 / 2) 0 :=
    ((hasDerivAt_id (0 : ℝ)).const_add 1).div_const 2
  have h2 : HasDerivAt smoothTransition 2 ((1 + 0) / 2) := by
    simpa using smoothTransition_hasDerivAt_half
  have h3 : HasDerivAt (fun t : ℝ => smoothTransition ((1 + t) / 2)) (2 * (1 / 2)) 0 :=
    HasDerivAt.comp (h₂ := smoothTransition) 0 h2 h1
  have h4 : HasDerivAt spanAngle (π * (2 * (1 / 2))) 0 := h3.const_mul π
  rw [h4.deriv]
  simpa using pi_pos

/-- The angle is stationary outside the interval from minus one to one. -/
theorem deriv_spanAngle_eq_zero (ht : 1 ≤ |t|) : deriv spanAngle t = 0 := by
  rcases le_abs.1 ht with h | h
  · refine IsLocalMax.deriv_eq_zero (.of_forall fun x => ?_)
    rw [spanAngle_of_one_le h]
    exact (spanAngle_mem x).2
  · refine IsLocalMin.deriv_eq_zero (.of_forall fun x => ?_)
    rw [spanAngle_of_le (by linarith)]
    exact (spanAngle_mem x).1

/-- At positive times the angle is obtuse. -/
theorem cos_spanAngle_neg (ht : 0 < t) : cos (spanAngle t) < 0 := by
  have h1 : 1 / 2 < smoothTransition ((1 + t) / 2) := half_lt_smoothTransition (by linarith)
  refine cos_neg_of_pi_div_two_lt_of_lt ?_ (by linarith [(spanAngle_mem t).2, pi_pos])
  rw [spanAngle]
  nlinarith [pi_pos]

/-- At negative times the angle is acute. -/
theorem cos_spanAngle_pos (ht : t < 0) : 0 < cos (spanAngle t) := by
  have h1 : smoothTransition ((1 + t) / 2) < 1 / 2 := smoothTransition_lt_half (by linarith)
  refine cos_pos_of_mem_Ioo ⟨by linarith [(spanAngle_mem t).1, pi_pos], ?_⟩
  rw [spanAngle]
  nlinarith [pi_pos]

/-! ### The radius -/

variable {η : ℝ} {F A G : ℝ × ℝ → ℝ}

/-- The area determines the radius. -/
theorem IsSpanPotential.exists_inverse (h : IsSpanPotential η F A) (hη : 0 < η) :
    ∃ G : ℝ × ℝ → ℝ, ContDiff ℝ ∞ G ∧ (∀ φ r, G (φ, F (φ, r)) = r) ∧
      ∀ φ x, F (φ, G (φ, x)) = x := by
  obtain ⟨K, hK, hFK, hKm, hKπ⟩ := h.exists_mean
  have hc : 0 < 3 / 2 * η ^ 2 := by positivity
  refine exists_contDiff_fibrewise_inverse h.contDiff (fun φ r => ?_) fun φ =>
    (h.contDiff.continuous.comp (f := fun r : ℝ => (φ, r)) (by fun_prop)).surjective ?_ ?_
  · rw [(hasDerivAt_snd_of_contDiff h.contDiff φ r).deriv]
    exact h.deriv_pos _
  · refine tendsto_atTop_mono' _ ?_ (tendsto_id.const_mul_atTop hc)
    filter_upwards [eventually_ge_atTop 0] with r hr
    change _ ≤ F (φ, r)
    rw [hFK, mul_comm]
    exact mul_le_mul_of_nonneg_left (hKm _).1 hr
  · refine tendsto_atBot_mono' _ ?_ (tendsto_id.const_mul_atBot hc)
    filter_upwards [eventually_le_atBot 0] with r hr
    change F (φ, r) ≤ _
    rw [hFK, mul_comm]
    exact mul_le_mul_of_nonpos_right (hKm _).1 hr

/-- **The radius** at the height `u` and the time `t`: the area is that of the radius at the time
one. -/
structure IsSpanRadius (η : ℝ) (F R M : ℝ × ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ R
  contDiff_quotient : ContDiff ℝ ∞ M
  area : ∀ u t, F (spanAngle t, R (u, t)) = F (0, η / 2 * (1 + u))
  eq_mul : ∀ u t, R (u, t) = (1 + u) * M (u, t)
  mem : ∀ p, M p ∈ Icc (3 / 10 * η) (5 / 6 * η)
  eq_of_le : ∀ u t, 1 ≤ |t| → M (u, t) = η / 2

/-- **The radius exists.** -/
theorem IsSpanPotential.exists_radius (h : IsSpanPotential η F A) (hη : 0 < η)
    (hG : ContDiff ℝ ∞ G) (hGF : ∀ φ r, G (φ, F (φ, r)) = r) (hFG : ∀ φ x, F (φ, G (φ, x)) = x) :
    ∃ M, IsSpanRadius η F (fun p => G (spanAngle p.2, F (0, η / 2 * (1 + p.1)))) M := by
  obtain ⟨K, hK, hFK, hKm, hKπ⟩ := h.exists_mean
  have hc : 0 < 3 / 2 * η ^ 2 := by positivity
  have hK0 : ∀ p, 0 < K p := fun p => hc.trans_le (hKm p).1
  have ha := contDiff_spanAngle
  have hF := h.contDiff
  have hR : ContDiff ℝ ∞ fun p : ℝ × ℝ => G (spanAngle p.2, F (0, η / 2 * (1 + p.1))) := by
    fun_prop
  have hRe : ∀ u t, 1 ≤ |t| → G (spanAngle t, F (0, η / 2 * (1 + u))) = η / 2 * (1 + u) :=
    fun u t ht => by
      rcases le_abs.1 ht with h1 | h1
      · rw [spanAngle_of_one_le h1, hFK, ← hKπ, ← hFK (π, _), hGF]
      · rw [spanAngle_of_le (by linarith), hGF]
  refine ⟨fun p => η / 2 * K (0, η / 2 * (1 + p.1)) /
    K (spanAngle p.2, G (spanAngle p.2, F (0, η / 2 * (1 + p.1)))), hR, ?_, fun u t => hFG _ _,
    fun u t => ?_, fun p => ⟨?_, ?_⟩, fun u t ht => ?_⟩
  · exact ContDiff.div (by fun_prop) (by fun_prop) fun p => (hK0 _).ne'
  · dsimp only
    generalize hg : G (spanAngle t, F (0, η / 2 * (1 + u))) = g
    have h1 := hFG (spanAngle t) (F (0, η / 2 * (1 + u)))
    rw [hg, hFK, hFK] at h1
    rw [mul_div_assoc', eq_div_iff (hK0 _).ne', h1]
    ring
  · rw [le_div_iff₀ (hK0 _)]
    nlinarith [(hKm (0, η / 2 * (1 + p.1))).1,
      (hKm (spanAngle p.2, G (spanAngle p.2, F (0, η / 2 * (1 + p.1))))).2]
  · rw [div_le_iff₀ (hK0 _)]
    nlinarith [(hKm (0, η / 2 * (1 + p.1))).2,
      (hKm (spanAngle p.2, G (spanAngle p.2, F (0, η / 2 * (1 + p.1))))).1]
  · dsimp only
    rw [hRe u t ht]
    rcases le_abs.1 ht with h1 | h1
    · rw [spanAngle_of_one_le h1, hKπ, mul_div_cancel_right₀ _ (hK0 _).ne']
    · rw [spanAngle_of_le (by linarith), mul_div_cancel_right₀ _ (hK0 _).ne']

/-- The height of the handle: the area, in a unit that is small against the whole area. -/
def spanCap (η : ℝ) (F : ℝ × ℝ → ℝ) (u : ℝ) : ℝ := F (0, η / 2 * (1 + u)) / (η ^ 4 / 64)

/-- The radius is small while the angle changes. -/
theorem IsSpanRadius.small {R M : ℝ × ℝ → ℝ} (hR : IsSpanRadius η F R M)
    (h : IsSpanPotential η F A) (hη : 0 < η) (hη' : η ≤ 1) {u : ℝ} (hu : -1 ≤ u) (ht : |t| ≤ 1)
    (hF : spanCap η F u ≤ t ^ 2 + 1) :
    R (u, t) ∈ Icc 0 (η ^ 2 / 32) ∧ u ≤ -1 / 2 := by
  obtain ⟨K, -, hFK, hKm, -⟩ := h.exists_mean
  have hη2 : 0 < η ^ 2 := by positivity
  have ht2 : t ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one t).2 ht
  have h1 : F (0, η / 2 * (1 + u)) ≤ η ^ 4 / 32 := by
    rw [spanCap, div_le_iff₀ (by positivity)] at hF
    nlinarith [pow_pos hη 4]
  have hR0 : 0 ≤ R (u, t) := by
    rw [hR.eq_mul]
    exact mul_nonneg (by linarith) ((by positivity : 0 ≤ 3 / 10 * η).trans (hR.mem _).1)
  refine ⟨⟨hR0, ?_⟩, ?_⟩
  · have h2 := hR.area u t
    rw [hFK] at h2
    have h3 : R (u, t) * (3 / 2 * η ^ 2) ≤ η ^ 4 / 32 :=
      (mul_le_mul_of_nonneg_left (hKm _).1 hR0).trans (h2.trans_le h1)
    nlinarith
  · have h4 : 0 ≤ η / 2 * (1 + u) := mul_nonneg (by positivity) (by linarith)
    rw [hFK] at h1
    have h3 : η / 2 * (1 + u) * (3 / 2 * η ^ 2) ≤ η ^ 4 / 32 :=
      (mul_le_mul_of_nonneg_left (hKm _).1 h4).trans h1
    have h5 : 0 < η ^ 3 := by positivity
    nlinarith

/-- Smooth functions near a closed set extend. -/
theorem exists_contDiff_eventuallyEq {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] {U K : Set V} (hU : IsOpen U)
    (hK : IsClosed K) (hKU : K ⊆ U) {f : V → W} (hf : ∀ x ∈ U, ContDiffAt ℝ ∞ f x) :
    ∃ g, ContDiff ℝ ∞ g ∧ ∀ x ∈ K, g =ᶠ[𝓝 x] f := by
  obtain ⟨χ, hχ, -, h0, O, hO, hKO, -, h1⟩ := SeidelSmith.Transport.exists_closed_cutoff hK hU hKU
  refine ⟨fun x => χ x • f x, SeidelSmith.Transport.contDiff_cutoff_smul hχ h0 hf, fun x hx => ?_⟩
  filter_upwards [hO.mem_nhds (hKO hx)] with y hy
  rw [h1 y hy, one_smul]

/-- The direction at the time `t`. -/
def spanTurn (t : ℝ) : ℂ := Complex.exp (spanAngle t * Complex.I)

/-- The direction is smooth. -/
theorem contDiff_spanTurn : ContDiff ℝ ∞ spanTurn :=
  ((Complex.ofRealCLM.contDiff.comp contDiff_spanAngle).mul contDiff_const).cexp

/-- The direction has norm one. -/
theorem norm_spanTurn (t : ℝ) : ‖spanTurn t‖ = 1 := Complex.norm_exp_ofReal_mul_I _

/-- From the time one on the direction is minus one. -/
theorem spanTurn_of_one_le (ht : 1 ≤ t) : spanTurn t = -1 := by
  rw [spanTurn, spanAngle_of_one_le ht, Complex.exp_pi_mul_I]

/-- Up to the time minus one the direction is one. -/
theorem spanTurn_of_le (ht : t ≤ -1) : spanTurn t = 1 := by
  rw [spanTurn, spanAngle_of_le ht, Complex.ofReal_zero, zero_mul, Complex.exp_zero]

/-- Outside the interval from minus one to one the direction is real. -/
theorem spanTurn_sq (ht : 1 ≤ |t|) : spanTurn t ^ 2 = 1 := by
  rcases le_abs.1 ht with h | h
  · rw [spanTurn_of_one_le h]
    norm_num
  · rw [spanTurn_of_le (by linarith), one_pow]

/-- The entry of the matrices in polar coordinates. -/
def spanEntry (R : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℂ := -(R p * spanTurn p.2)

/-- **The factor of the mixed blocks**: a square root. -/
theorem exists_spanBlock {R M : ℝ × ℝ → ℝ} (hR : IsSpanRadius η F R M) (h : IsSpanPotential η F A)
    (hη : 0 < η) (hη' : η ≤ 1) : ∃ B : ℝ × ℝ → ℂ, ContDiff ℝ ∞ B ∧ ∀ p : ℝ × ℝ, p.1 ∈ Icc (-1) 1 →
      spanCap η F p.1 ≤ p.2 ^ 2 + 1 → B p ≠ 0 ∧ ‖B p‖ ≤ η ∧
        B p ^ 2 * (1 - p.1 ^ 2) = spanEntry R p * (spanEntry R p ^ 2 - η ^ 2) ∧ (p.1 < 1 →
          ∀ᶠ q in 𝓝 p, B q ^ 2 * (1 - q.1 ^ 2) = spanEntry R q * (spanEntry R q ^ 2 - η ^ 2)) := by
  have hη2 : 0 < η ^ 2 := by positivity
  have hη2' : η ^ 2 ≤ 1 := pow_le_one₀ hη.le hη'
  have hFs := h.contDiff
  have he := contDiff_spanTurn
  have hRs : ContDiff ℝ ∞ fun p => (R p : ℂ) := Complex.ofRealCLM.contDiff.comp hR.contDiff
  have hMs : ContDiff ℝ ∞ fun p => (M p : ℂ) :=
    Complex.ofRealCLM.contDiff.comp hR.contDiff_quotient
  have hus : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.1 : ℂ) := Complex.ofRealCLM.contDiff.comp contDiff_fst
  let Q : ℝ × ℝ → ℂ := fun p => η ^ 2 * (3 + p.1) / 4 +
    ((η / 2 * (1 + p.1)) ^ 2 - (R p * spanTurn p.2) ^ 2) * (1 - p.1 : ℂ)⁻¹
  have h1u : ∀ {u : ℝ}, u ≠ 1 → (1 - u : ℂ) ≠ 0 := fun hu =>
    sub_ne_zero.2 fun h => hu (Complex.ofReal_injective h).symm
  have hQ1 : ∀ p : ℝ × ℝ, p.1 ≠ 1 → Q p = (η ^ 2 - (R p * spanTurn p.2) ^ 2) / (1 - p.1) :=
    fun p hp => by
      have h1 := h1u hp
      simp only [Q]
      field_simp
      ring
  have hQ2 : ∀ p : ℝ × ℝ, 1 ≤ |p.2| → Q p = η ^ 2 * (3 + p.1) / 4 := fun p hp => by
    have h1 : (R p * spanTurn p.2 : ℂ) ^ 2 = (η / 2 * (1 + p.1)) ^ 2 := by
      rw [mul_pow (R p : ℂ), spanTurn_sq hp, mul_one, hR.eq_mul, hR.eq_of_le p.1 p.2 hp]
      push_cast
      ring
    simp only [Q, h1, sub_self, zero_mul, add_zero]
  -- the region
  set K : Set (ℝ × ℝ) := {p | p.1 ∈ Icc (-1) 1 ∧ spanCap η F p.1 ≤ p.2 ^ 2 + 1}
  have hKc : IsClosed K := (isClosed_Icc.preimage continuous_fst).inter (isClosed_le
    ((hFs.continuous.comp (by fun_prop)).div_const _) (by fun_prop))
  have hQK : ∀ p ∈ K, 0 < (Q p).re ∧ ‖Q p‖ ≤ η ^ 2 := fun p hp => by
    rcases le_total 1 |p.2| with h1 | h1
    · have h2 : Q p = ((η ^ 2 * (3 + p.1) / 4 : ℝ) : ℂ) := by
        rw [hQ2 p h1]
        push_cast
        ring
      have h3 : 0 < η ^ 2 * (3 + p.1) / 4 := by nlinarith [hp.1.1]
      rw [h2, Complex.ofReal_re, Complex.norm_of_nonneg h3.le]
      exact ⟨h3, by nlinarith [hp.1.2]⟩
    · obtain ⟨h2, h3⟩ := hR.small h hη hη' hp.1.1 h1 hp.2
      have h4 : ‖(R p * spanTurn p.2 : ℂ) ^ 2‖ ≤ η ^ 2 / 2 := by
        rw [norm_pow, norm_mul, norm_spanTurn, mul_one, Complex.norm_of_nonneg h2.1]
        nlinarith [h2.1, h2.2]
      have h5 : Q p = (η ^ 2 - (R p * spanTurn p.2) ^ 2) / ((1 - p.1 : ℝ) : ℂ) := by
        rw [hQ1 p (by linarith), Complex.ofReal_sub, Complex.ofReal_one]
      have h6 : ((η : ℂ) ^ 2) = ((η ^ 2 : ℝ) : ℂ) := (Complex.ofReal_pow _ _).symm
      rw [h5, Complex.div_ofReal_re, norm_div, Complex.norm_of_nonneg (by linarith : 0 ≤ 1 - p.1)]
      refine ⟨div_pos ?_ (by linarith), ?_⟩
      · rw [Complex.sub_re, h6, Complex.ofReal_re]
        linarith [(Complex.re_le_norm _).trans h4]
      · rw [div_le_iff₀ (by linarith)]
        refine (norm_sub_le _ _).trans ?_
        rw [h6, Complex.norm_of_nonneg hη2.le]
        nlinarith
  have hMp : ∀ p, 0 < M p := fun p => (by positivity : 0 < 3 / 10 * η).trans_le (hR.mem p).1
  -- the domain of the root
  let Y : ℝ × ℝ → ℂ := fun p => M p * Q p
  have hV : IsOpen {p : ℝ × ℝ | p.1 < 1 ∨ 1 < |p.2|} :=
    (isOpen_lt continuous_fst continuous_const).union
      (isOpen_lt continuous_const continuous_snd.abs)
  have hYV : ∀ p ∈ {p : ℝ × ℝ | p.1 < 1 ∨ 1 < |p.2|}, ContDiffAt ℝ ∞ Y p := fun p hp => by
    have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => (η ^ 2 * (3 + p.1) / 4 : ℂ) :=
      (contDiff_const.mul (contDiff_const.add hus)).div_const _
    refine hMs.contDiffAt.mul ?_
    rcases hp with hp | hp
    · refine h1.contDiffAt.add (ContDiffAt.mul (ContDiff.contDiffAt ?_)
        ((contDiff_const.sub hus).contDiffAt.inv (h1u (ne_of_lt hp))))
      exact ((contDiff_const.mul (contDiff_const.add hus)).pow 2).sub
        ((hRs.mul (he.comp contDiff_snd)).pow 2)
    · refine h1.contDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [(continuous_snd.abs.tendsto p).eventually_const_lt hp] with q hq
      exact hQ2 q hq.le
  let f : ℝ × ℝ → ℂ := fun p =>
    Complex.exp (spanAngle p.2 * Complex.I / 2) * Complex.exp (Complex.log (Y p) / 2)
  have hf2 : ∀ p, Y p ≠ 0 → f p ^ 2 = spanTurn p.2 * Y p := fun p hp => by
    rw [mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, Nat.cast_ofNat,
      mul_div_cancel₀ _ two_ne_zero, mul_div_cancel₀ _ two_ne_zero, Complex.exp_log hp, spanTurn]
  have hfg : ∀ p : ℝ × ℝ, Y p ≠ 0 → p.1 ≠ 1 →
      f p ^ 2 * (1 - p.1 ^ 2) = spanEntry R p * (spanEntry R p ^ 2 - η ^ 2) := fun p hp hp1 => by
    have h1 := h1u hp1
    rw [hf2 p hp, spanEntry]
    simp only [Y]
    rw [hQ1 p hp1, hR.eq_mul]
    push_cast
    field_simp
    ring
  have hKU : K ⊆ {p | p.1 < 1 ∨ 1 < |p.2|} ∩ Y ⁻¹' Complex.slitPlane := fun p hp => by
    refine ⟨?_, .inl ?_⟩
    · by_contra h1
      obtain ⟨h2, h3⟩ := not_or.1 h1
      linarith [(hR.small h hη hη' hp.1.1 (not_lt.1 h3) hp.2).2, not_lt.1 h2]
    · rw [Complex.re_ofReal_mul]
      exact mul_pos (hMp p) (hQK p hp).1
  obtain ⟨B, hB, hBf⟩ := exists_contDiff_eventuallyEq (f := f)
    (ContinuousOn.isOpen_inter_preimage (fun p hp => (hYV p hp).continuousAt.continuousWithinAt) hV
      Complex.isOpen_slitPlane) hKc hKU fun p hp => by
      have h1 : ContDiffAt ℝ ∞ (fun p => Complex.log (Y p)) p :=
        ((Complex.contDiffAt_log hp.2).restrict_scalars ℝ).comp p (hYV p hp.1)
      have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => (spanAngle p.2 : ℂ) :=
        Complex.ofRealCLM.contDiff.comp (contDiff_spanAngle.comp contDiff_snd)
      exact (((h2.contDiffAt.mul contDiffAt_const).div_const _).cexp).mul (h1.div_const _).cexp
  refine ⟨B, hB, fun p hp hp' => ?_⟩
  have hpK : p ∈ K := ⟨hp, hp'⟩
  have hYp : Y p ≠ 0 := Complex.slitPlane_ne_zero (hKU hpK).2
  rw [(hBf p hpK).eq_of_nhds]
  refine ⟨mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _), ?_, ?_, fun hp1 => ?_⟩
  · refine (sq_le_sq₀ (norm_nonneg _) hη.le).1 ?_
    rw [← norm_pow, hf2 p hYp, norm_mul, norm_spanTurn, one_mul, norm_mul,
      Complex.norm_of_nonneg (hMp p).le]
    have h1 := hQK p hpK
    have h2 := hR.mem p
    nlinarith [hMp p, norm_nonneg (Q p), h1.2, h2.2]
  · rcases eq_or_ne p.1 1 with h1 | h1
    · have h2 : 1 ≤ |p.2| := ((hKU hpK).1.resolve_left (by simp [h1])).le
      have h3 : spanEntry R p ^ 2 = η ^ 2 := by
        rw [spanEntry, neg_sq, mul_pow (R p : ℂ), spanTurn_sq h2, mul_one, hR.eq_mul,
          hR.eq_of_le p.1 p.2 h2, h1]
        push_cast
        ring
      rw [h3, h1]
      simp
    · exact hfg p hYp h1
  · have h1 : ∀ᶠ q in 𝓝 p, Y q ∈ Complex.slitPlane :=
      (hYV p (hKU hpK).1).continuousAt.eventually (Complex.isOpen_slitPlane.mem_nhds (hKU hpK).2)
    filter_upwards [hBf p hpK, h1, (continuous_fst.tendsto p).eventually_lt_const hp1]
      with q h2 h3 h4
    rw [h2]
    exact hfg q (Complex.slitPlane_ne_zero h3) h4.ne

end SymplecticKhovanov
