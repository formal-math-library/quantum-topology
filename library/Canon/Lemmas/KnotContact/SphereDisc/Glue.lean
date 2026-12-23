/-
Functions on the punctured half plane with given boundary values and given germs at the ends.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Linear.MotionFields

/-!
# Functions with given germs at the ends

Complex functions that are smooth near the ends of the punctured half plane are there equal to one
function, whose imaginary part on the boundary may be given.
-/

open Set Filter Topology
open scoped ContDiff ComplexConjugate
open Complex (I)
open Bornology (cobounded)

noncomputable section

namespace KnotContact

open Gluing (bump contDiff_bump bump_eq_one bump_eq_zero eventually_bump_eq_zero)

variable {k : ℕ} {x : Fin k → ℝ} {e : Option (Fin k)} {F : Type*} [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- The neighbourhoods of an end of the punctured half plane; `none` is infinity. -/
def endNhds (x : Fin k → ℝ) (e : Option (Fin k)) : Filter ℂ :=
  e.elim (cobounded ℂ) fun i => 𝓝 (x i : ℂ)

theorem exists_forall_of_endNhds {p : ℂ → Prop} (h : ∀ᶠ z in endNhds x e, p z) :
    ∃ R, ∀ w : ℂ, R < endSign e * w.re → p (endPoint x e w) := by
  cases e with
  | none =>
    rw [endPoint_none]
    exact exists_forall_exp_top h
  | some i => exact exists_forall_exp h

/-- What holds far out in the coordinates of strips holds near the ends. -/
theorem eventually_endNhds {p : ℂ → Prop} {R : ℝ}
    (h : ∀ w ∈ endStrip, R ≤ endSign e * w.re → p (endPoint x e w)) :
    ∀ᶠ z in endNhds x e, z ∈ puncturedHalf x → p z := by
  have key {z : ℂ} (hz : z ∈ puncturedHalf x) (h0 : z - (e.elim 0 x : ℝ) ≠ 0)
      (hR : R ≤ endSign e * Real.log ‖z - (e.elim 0 x : ℝ)‖) : p z := by
    have h1 := h (Complex.log (z - (e.elim 0 x : ℝ))) ⟨?_, ?_⟩ (by rwa [Complex.log_re])
    · rwa [endPoint, Complex.exp_log h0, add_sub_cancel] at h1
    · rw [Complex.log_im, Complex.arg_nonneg_iff]
      simpa using hz.1
    · exact (Complex.log_im _).trans_le (Complex.arg_le_pi _)
  cases e with
  | none =>
    filter_upwards [Bornology.eventually_ne_cobounded 0,
      tendsto_norm_cobounded_atTop.eventually_ge_atTop (Real.exp R)] with z h0 hR hz
    refine key hz (by simpa using h0) ?_
    simpa [endSign] using (Real.le_log_iff_exp_le (norm_pos_iff.2 h0)).2 hR
  | some i =>
    filter_upwards [Metric.closedBall_mem_nhds (x i : ℂ) (Real.exp_pos (-R))] with z hR hz
    have h0 : z - x i ≠ 0 := sub_ne_zero.2 (hz.2 i)
    have h1 := (Real.log_le_iff_le_exp (norm_pos_iff.2 h0)).2 (mem_closedBall_iff_norm.1 hR)
    refine key hz h0 ?_
    simp only [endSign, Option.elim_some]
    linarith

/-- In the coordinates of strips smooth functions are smooth far out. -/
theorem exists_contDiffOn_comp_endPoint {f : ℂ → F} (hf : ContDiffOn ℝ ∞ f (puncturedHalf x))
    (e : Option (Fin k)) : ∃ R, ContDiffOn ℝ ∞ (fun w => f (endPoint x e w))
      {w ∈ endStrip | R ≤ endSign e * w.re} := by
  obtain ⟨R, hR⟩ := exists_mapsTo_endPoint x e
  exact ⟨R + 1, hf.comp (contDiff_const.add Complex.contDiff_exp).contDiffOn fun w hw =>
    hR ⟨hw.1, (lt_add_one R).trans_le hw.2⟩⟩

/-- Combinations of smooth functions that decay at an end. -/
theorem isExpDecaying_add_smul {f g : ℂ → F} (hf : ContDiffOn ℝ ∞ f (puncturedHalf x))
    (hg : ContDiffOn ℝ ∞ g (puncturedHalf x))
    (hfe : IsExpDecaying (endSign e) fun w => f (endPoint x e w))
    (hge : IsExpDecaying (endSign e) fun w => g (endPoint x e w)) (r : ℝ) :
    IsExpDecaying (endSign e) fun w => f (endPoint x e w) + r • g (endPoint x e w) := by
  obtain ⟨R, hR⟩ := exists_contDiffOn_comp_endPoint hf e
  obtain ⟨R', hR'⟩ := exists_contDiffOn_comp_endPoint hg e
  exact hfe.add (hge.const_smul hR' r) hR (hR'.const_smul r)

/-- **Cutoffs** near an end. -/
theorem exists_end_cutoff {N : Set ℂ} (hN : N ∈ endNhds x e) : ∃ χ : ℂ → ℝ, ContDiff ℝ ∞ χ ∧
    (∀ᶠ z in endNhds x e, χ z = 1) ∧ (∀ z ∉ N, ∀ᶠ y in 𝓝 z, χ y = 0) ∧
      (e ≠ none → ∀ᶠ z in cobounded ℂ, χ z = 0) := by
  cases e with
  | none =>
    obtain ⟨R, -, hR⟩ := hasBasis_cobounded_norm.mem_iff.1 hN
    have h0 : 0 < max R 0 + 1 := by positivity
    refine ⟨fun z => 1 - bump 0 (max R 0 + 1) z, contDiff_const.sub (contDiff_bump h0),
      (eventually_bump_eq_zero h0 0).mono fun z hz => sub_eq_self.2 hz, fun z hz => ?_,
      fun h => absurd rfl h⟩
    have h1 : ‖z‖ < max R 0 + 1 := by
      by_contra! h
      exact hz (hR ((le_max_left R 0).trans ((lt_add_one _).le.trans h)))
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds h1] with y hy
    rw [bump_eq_one h0 (by simpa using le_of_lt hy), sub_self]
  | some i =>
    obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.1 (show N ∈ 𝓝 (x i : ℂ) from hN)
    have h0 : 0 < r / 3 := by positivity
    refine ⟨bump (x i) (r / 3), contDiff_bump h0, ?_, fun z hz => ?_,
      fun _ => eventually_bump_eq_zero h0 _⟩
    · filter_upwards [Metric.ball_mem_nhds (x i : ℂ) h0] with z hz
      exact bump_eq_one h0 (mem_ball_iff_norm.1 hz).le
    · have h1 : 2 * (r / 3) < ‖z - x i‖ := by
        by_contra! h1
        exact hz (h (mem_ball_iff_norm.2 (by linarith)))
      filter_upwards [(isOpen_lt continuous_const (continuous_id.sub
        continuous_const).norm).mem_nhds h1] with y hy
      exact bump_eq_zero h0 (le_of_lt hy)

/-- **Cutoffs** near all ends. -/
theorem exists_end_cutoffs (hx : Function.Injective x) {N : Option (Fin k) → Set ℂ}
    (hN : ∀ e, N e ∈ endNhds x e) : ∃ χ : Option (Fin k) → ℂ → ℝ, (∀ e, ContDiff ℝ ∞ (χ e)) ∧
      (∀ e, ∀ᶠ z in endNhds x e, ∀ e', χ e' z = if e' = e then 1 else 0) ∧
        ∀ e, ∀ z ∉ N e, ∀ᶠ y in 𝓝 z, χ e y = 0 := by
  have h (e) : N e ∩ {z | ∀ i, some i ≠ e → z ≠ x i} ∈ endNhds x e := by
    refine inter_mem (hN e) ?_
    refine eventually_all.2 fun i => ?_
    cases e with
    | none =>
      exact Eventually.mono (Bornology.eventually_ne_cobounded (x i : ℂ)) fun z hz _ => hz
    | some j =>
      by_cases hi : i = j
      · exact Eventually.of_forall fun z h => absurd (congrArg some hi) h
      · exact Eventually.mono (isOpen_ne.mem_nhds fun h =>
          hi (hx (Complex.ofReal_injective h)).symm) fun z hz _ => hz
  choose χ hχ h1 h0 hc using fun e => exists_end_cutoff (h e)
  refine ⟨χ, hχ, fun e => eventually_all.2 fun e' => ?_, fun e z hz => h0 e z fun h => hz h.1⟩
  split_ifs with he
  · exact he ▸ h1 e'
  · cases e with
    | none => exact hc e' he
    | some i => exact h0 e' _ fun h => h.2 i (Ne.symm he) rfl

/-- **Fields with given germs** at the ends of the half plane. -/
theorem exists_field_eq (hx : Function.Injective x) {q : Option (Fin k) → ℂ → ℂ}
    (hq : ∀ e, ContDiff ℝ ∞ (q e)) (hr : ∀ e (s : ℝ), (q e s).im = 0) : ∃ C : ℂ → ℂ,
      ContDiff ℝ ∞ C ∧ (∀ s : ℝ, (C s).im = 0) ∧ ∀ e, ∀ᶠ z in endNhds x e, C z = q e z := by
  obtain ⟨χ, hχ, h1, -⟩ := exists_end_cutoffs hx fun e => univ_mem
  refine ⟨fun z => ∑ e, χ e z • q e z, ContDiff.sum fun e _ => (hχ e).smul (hq e), fun s => ?_,
    fun e => (h1 e).mono fun z hz => by simp [hz]⟩
  rw [Complex.im_sum]
  exact Finset.sum_eq_zero fun e _ => by rw [Complex.smul_im, hr, smul_zero]

/-- **Gluing**: functions near the ends are there equal to one function, whose imaginary part on the
boundary may be given. -/
theorem exists_eq_ends (hx : Function.Injective x) {ℓ : ℝ → ℝ} {E : Option (Fin k) → ℂ → ℂ}
    (hℓ : ∀ s, (∀ i, s ≠ x i) → ContDiffAt ℝ ∞ ℓ s)
    (hE : ∀ e, ∀ᶠ z in endNhds x e, z ∈ puncturedHalf x →
      ContDiffWithinAt ℝ ∞ (E e) upperHalf z ∧ (z.im = 0 → (E e z).im = ℓ z.re)) :
    ∃ H : ℂ → ℂ, ContDiffOn ℝ ∞ H (puncturedHalf x) ∧ (∀ s : ℝ, (∀ i, s ≠ x i) → (H s).im = ℓ s) ∧
      ∀ e, ∀ᶠ z in endNhds x e, H z = E e z := by
  obtain ⟨χ, hχ, h1, h0⟩ := exists_end_cutoffs hx hE
  have hS (e) : ∀ᶠ z in endNhds x e, ∑ e', χ e' z = 1 := (h1 e).mono fun z hz => by simp [hz]
  let b : ℝ → ℝ := fun s => (1 - ∑ e, χ e s) * ℓ s
  have hb0 (i) : b =ᶠ[𝓝 (x i)] 0 := by
    filter_upwards [Complex.continuous_ofReal.continuousAt.eventually (hS (some i))] with s hs
    show (1 - ∑ e, χ e s) * ℓ s = 0
    rw [hs, sub_self, zero_mul]
  have hb : ContDiff ℝ ∞ b := contDiff_iff_contDiffAt.2 fun s => by
    by_cases hs : ∀ i, s ≠ x i
    · exact (contDiffAt_const.sub (ContDiffAt.sum fun e _ => (hχ e).contDiffAt.comp s
        Complex.ofRealCLM.contDiff.contDiffAt)).mul (hℓ s hs)
    · push Not at hs
      obtain ⟨i, rfl⟩ := hs
      exact contDiffAt_const.congr_of_eventuallyEq (hb0 i)
  obtain ⟨R, -, hR⟩ := hasBasis_cobounded_norm.mem_iff.1 (hS none)
  have hR0 : 0 < max R 0 + 1 := by positivity
  refine ⟨fun z => ∑ e, χ e z • E e z + I * (bump 0 (max R 0 + 1) z * b z.re : ℝ),
    fun z hz => ?_, fun s hs => ?_, fun e => ?_⟩
  · refine ContDiffWithinAt.mono (.add (.sum fun e _ => ?_) ?_) fun z hz => hz.1
    · by_cases h : ContDiffWithinAt ℝ ∞ (E e) upperHalf z
      · exact (hχ e).contDiffWithinAt.smul h
      · have h2 : (fun z => χ e z • E e z) =ᶠ[𝓝 z] 0 :=
          (h0 e z fun h' => h (h' hz).1).mono fun y hy => smul_eq_zero_of_left hy _
        exact contDiffWithinAt_const.congr_of_eventuallyEq (mem_nhdsWithin_of_mem_nhds h2)
          h2.self_of_nhds
    · exact contDiffWithinAt_const.mul (Complex.ofRealCLM.contDiff.comp ((contDiff_bump hR0).mul
        (hb.comp Complex.reCLM.contDiff))).contDiffWithinAt
  · have h2 (e) : (χ e s • E e s).im = χ e s * ℓ s := by
      by_cases h : (E e s).im = ℓ s
      · rw [Complex.smul_im, smul_eq_mul, h]
      · rw [(h0 e s fun h' => h ((h' (by simpa [puncturedHalf, upperHalf] using hs)).2
          (Complex.ofReal_im s))).self_of_nhds, zero_smul, zero_mul, Complex.zero_im]
    have h3 : bump 0 (max R 0 + 1) s * b s = b s := by
      by_cases h : ‖(s : ℂ)‖ ≤ max R 0 + 1
      · rw [bump_eq_one hR0 (by simpa using h), one_mul]
      · have h4 : ∑ e, χ e s = 1 := hR ((le_max_left R 0).trans ((lt_add_one _).trans
          (not_le.1 h)).le)
        have h5 : b s = 0 := by
          show (1 - ∑ e, χ e s) * ℓ s = 0
          rw [h4, sub_self, zero_mul]
        rw [h5, mul_zero]
    rw [Complex.add_im, Complex.im_sum, Finset.sum_congr rfl fun e _ => h2 e, ← Finset.sum_mul,
      Complex.ofReal_re, h3, Complex.I_mul_im, Complex.ofReal_re]
    ring
  · have h2 : ∀ᶠ z in endNhds x e, bump 0 (max R 0 + 1) z * b z.re = 0 := by
      cases e with
      | none => exact (eventually_bump_eq_zero hR0 0).mono fun z hz => mul_eq_zero_of_left hz _
      | some i =>
        have h3 : Tendsto Complex.re (𝓝 (x i : ℂ)) (𝓝 (x i)) := Complex.continuous_re.continuousAt
        exact (h3.eventually (hb0 i)).mono fun z hz => mul_eq_zero_of_right _ hz
    filter_upwards [h1 e, h2] with z hz hz'
    rw [hz', Complex.ofReal_zero, mul_zero, add_zero]
    simp [hz]

end KnotContact

end
