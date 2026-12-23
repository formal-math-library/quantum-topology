/-
Zeros of a plane map that are crossings are divided out.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Topology.Algebra.Ring.Real

/-!
# Crossings of plane maps

A zero of a map to the complex plane is a crossing if near it the map stays in a sector about a
multiple of `z - z₀`, or about a multiple of its conjugate.  Changed near the zero, the map becomes
a map without this zero times the factor `(z - z₀) / (z - conj z₀)` or its conjugate.

## Main definitions

* `KnotContact.CrossesZero h z₀ b`: `z₀` is a crossing, positive if `b` is true.
* `KnotContact.crossingFactor b z₀ z`: the factor.

## Main results

* `KnotContact.exists_crossingFree`: finitely many crossings are divided out.
-/

open Set Filter Topology ComplexConjugate

noncomputable section

namespace KnotContact

/-- The number itself or its conjugate. -/
def conjIf (b : Bool) (z : ℂ) : ℂ := bif b then z else conj z

theorem continuous_conjIf (b : Bool) : Continuous (conjIf b) := by
  cases b
  exacts [Complex.continuous_conj, continuous_id]

theorem conjIf_ne_zero {b : Bool} {z : ℂ} : conjIf b z ≠ 0 ↔ z ≠ 0 := by
  cases b <;> simp [conjIf]

theorem norm_conjIf (b : Bool) (z : ℂ) : ‖conjIf b z‖ = ‖z‖ := by
  cases b
  exacts [Complex.norm_conj z, rfl]

theorem conjIf_div (b : Bool) (z w : ℂ) : conjIf b (z / w) = conjIf b z / conjIf b w := by
  cases b <;> simp [conjIf]

/-- Near the point `z₀` the map `h` stays in a sector about a multiple of `z - z₀`, or of its
conjugate if `b` is false. -/
def CrossesZero (h : ℂ → ℂ) (z₀ : ℂ) (b : Bool) : Prop :=
  ∃ c : ℂ, c ≠ 0 ∧ ∃ κ > 0, ∀ᶠ z in 𝓝[≠] z₀,
    κ * ‖h z / (c * conjIf b (z - z₀))‖ < (h z / (c * conjIf b (z - z₀))).re

theorem CrossesZero.congr {h h' : ℂ → ℂ} {z₀ : ℂ} {b : Bool} (hh : CrossesZero h z₀ b)
    (e : h' =ᶠ[𝓝[≠] z₀] h) : CrossesZero h' z₀ b := by
  obtain ⟨c, hc, κ, hκ, H⟩ := hh
  exact ⟨c, hc, κ, hκ, by filter_upwards [H, e] with z h1 h2 using by rwa [h2]⟩

/-- A crossing stays one when the map is multiplied by a map without zeros. -/
theorem CrossesZero.mul {h g : ℂ → ℂ} {z₀ : ℂ} {b : Bool} (hh : CrossesZero h z₀ b)
    (hg : ContinuousAt g z₀) (h0 : g z₀ ≠ 0) : CrossesZero (fun z => h z * g z) z₀ b := by
  obtain ⟨c, hc, κ, hκ, H⟩ := hh
  have hlim : Tendsto (fun z => g z / g z₀) (𝓝[≠] z₀) (𝓝 1) := by
    have := (hg.div_const (g z₀)).tendsto
    rw [div_self h0] at this
    exact this.mono_left nhdsWithin_le_nhds
  set δ := min (κ / 2) 1 with hδ
  have hδ0 : 0 < δ := lt_min (half_pos hκ) one_pos
  refine ⟨c * g z₀, mul_ne_zero hc h0, κ / 4, by positivity, ?_⟩
  filter_upwards [H, hlim.eventually (Metric.ball_mem_nhds _ hδ0)] with z h1 h2
  rw [dist_eq_norm] at h2
  have e : h z * g z / (c * g z₀ * conjIf b (z - z₀)) =
      h z / (c * conjIf b (z - z₀)) * (g z / g z₀) := by
    rw [div_mul_div_comm]
    congr 1
    ring
  rw [e]
  set q := h z / (c * conjIf b (z - z₀))
  set η := g z / g z₀
  have h3 : ‖η‖ ≤ 2 := by
    have := norm_le_norm_add_norm_sub' η 1
    rw [norm_one] at this
    linarith [h2.le.trans (min_le_right (κ / 2) 1)]
  have h4 : q * η = q + q * (η - 1) := by ring
  have h5 : |(q * (η - 1)).re| ≤ ‖q‖ * (κ / 2) :=
    (Complex.abs_re_le_norm _).trans ((norm_mul _ _).trans_le
      (mul_le_mul_of_nonneg_left (h2.le.trans (min_le_left _ _)) (norm_nonneg _)))
  have h6 : ‖q * η‖ ≤ ‖q‖ * 2 :=
    (norm_mul _ _).trans_le (mul_le_mul_of_nonneg_left h3 (norm_nonneg _))
  have h7 : (q * η).re = q.re + (q * (η - 1)).re := by rw [h4, Complex.add_re]
  have h8 := (abs_le.1 h5).1
  nlinarith

/-- The factor of a crossing: it is of norm one on the real line and tends to one far away. -/
def crossingFactor (b : Bool) (z₀ z : ℂ) : ℂ := conjIf b ((z - z₀) / (z - conj z₀))

theorem crossingFactor_ne_zero {b : Bool} {z₀ z : ℂ} (h₀ : 0 < z₀.im) (hz : 0 ≤ z.im)
    (h : z ≠ z₀) : crossingFactor b z₀ z ≠ 0 :=
  conjIf_ne_zero.2 (div_ne_zero (sub_ne_zero.2 h) fun h1 => by
    have := congrArg Complex.im h1
    simp at this
    linarith)

theorem continuousAt_crossingFactor {b : Bool} {z₀ z : ℂ} (h₀ : 0 < z₀.im) (hz : 0 ≤ z.im) :
    ContinuousAt (crossingFactor b z₀) z :=
  (continuous_conjIf b).continuousAt.comp ((continuousAt_id.sub continuousAt_const).div
    (continuousAt_id.sub continuousAt_const) fun h1 => by
      have := congrArg Complex.im h1
      simp at this
      linarith)

/-- **A crossing is divided out.** -/
theorem exists_crossingFree_single {h : ℂ → ℂ} {U : Set ℂ} {z₀ : ℂ} {b : Bool}
    (hU : ∀ z ∈ U, 0 ≤ z.im) (h₀ : 0 < z₀.im) (hh : ContinuousOn h U)
    (hc : CrossesZero h z₀ b) {r : ℝ} (hr : 0 < r) :
    ∃ h' : ℂ → ℂ, ContinuousOn h' U ∧ (∀ z ∈ U, h' z = 0 → h z = 0 ∧ z ≠ z₀) ∧
      ∀ z ∈ U, r ≤ ‖z - z₀‖ → h' z * crossingFactor b z₀ z = h z := by
  obtain ⟨c, hc0, κ, hκ, H⟩ := hc
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 H)
  obtain ⟨s, hs, hsr, hsδ⟩ : ∃ s > 0, s ≤ r ∧ s ≤ δ :=
    ⟨min r δ, lt_min hr hδ, min_le_left _ _, min_le_right _ _⟩
  let ρ : ℂ → ℝ := fun z => max 0 (min 1 (2 - 2 / s * ‖z - z₀‖))
  have hρ : Continuous ρ := by fun_prop
  have hρ0 : ∀ z, 0 ≤ ρ z := fun z => le_max_left _ _
  have hρ1 : ∀ z, ρ z ≤ 1 := fun z => max_le zero_le_one (min_le_left _ _)
  have hnear : ∀ z, ‖z - z₀‖ < s / 2 → ρ z = 1 := fun z hz => by
    have h1 : 2 / s * ‖z - z₀‖ ≤ 1 := by
      rw [div_mul_eq_mul_div, div_le_one hs]
      linarith
    simp only [ρ]
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  have hfar : ∀ z, s ≤ ‖z - z₀‖ → ρ z = 0 := fun z hz => by
    have h1 : 2 ≤ 2 / s * ‖z - z₀‖ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hs]
      linarith
    simp only [ρ]
    rw [max_eq_left ((min_le_right _ _).trans (by linarith))]
  have hbar : ∀ z ∈ U, conjIf b (z - conj z₀) ≠ 0 := fun z hz => conjIf_ne_zero.2 fun h1 => by
    have := congrArg Complex.im h1
    have := hU z hz
    simp at *
    linarith
  refine ⟨fun z => (1 - ρ z) * (h z / crossingFactor b z₀ z) + ρ z * (c * conjIf b (z - conj z₀)),
    fun z hz => ?_, fun z hz h1 => ?_, fun z hz hrz => ?_⟩
  · by_cases h1 : z = z₀
    · subst h1
      have h2 : (fun v => (1 - ρ v) * (h v / crossingFactor b z v) +
          ρ v * (c * conjIf b (v - conj z))) =ᶠ[𝓝 z] fun v => c * conjIf b (v - conj z) := by
        filter_upwards [Metric.ball_mem_nhds z (half_pos hs)] with v hv
        rw [hnear v (mem_ball_iff_norm.1 hv)]
        simp
      exact (((continuous_const.mul ((continuous_conjIf b).comp
        (continuous_id.sub continuous_const))).continuousAt).congr h2.symm).continuousWithinAt
    · have h2 := continuousAt_crossingFactor (b := b) h₀ (hU z hz)
      exact ((continuous_const.sub (Complex.continuous_ofReal.comp hρ)).continuousWithinAt.mul
        ((hh z hz).div h2.continuousWithinAt (crossingFactor_ne_zero h₀ (hU z hz) h1))).add
        ((Complex.continuous_ofReal.comp hρ).mul (continuous_const.mul
          ((continuous_conjIf b).comp (continuous_id.sub continuous_const)))).continuousWithinAt
  · beta_reduce at h1
    by_cases h2 : z = z₀
    · subst h2
      rw [hnear z (by rw [sub_self, norm_zero]; exact half_pos hs)] at h1
      simp [hc0, hbar z hz] at h1
    refine ⟨?_, h2⟩
    by_contra h3
    have h4 : conjIf b (z - z₀) ≠ 0 := conjIf_ne_zero.2 (sub_ne_zero.2 h2)
    by_cases h5 : s ≤ ‖z - z₀‖
    · rw [hfar z h5] at h1
      simp [h3, crossingFactor_ne_zero h₀ (hU z hz) h2] at h1
    · have h6 := hball (by rw [dist_eq_norm]; exact (not_le.1 h5).trans_le hsδ) h2
      set q := h z / (c * conjIf b (z - z₀)) with hq
      have h7 : h z / crossingFactor b z₀ z = c * conjIf b (z - conj z₀) * q := by
        rw [hq, crossingFactor, conjIf_div]
        field_simp
      have h8 : ((1 - ρ z : ℝ) * q + (ρ z : ℝ)) * (c * conjIf b (z - conj z₀)) = 0 := by
        rw [← h1, h7]
        push_cast
        ring
      have h9 := congrArg Complex.re ((mul_eq_zero.1 h8).resolve_right
        (mul_ne_zero hc0 (hbar z hz)))
      rw [Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re, Complex.zero_re] at h9
      have h10 : 0 < q.re := lt_of_le_of_lt (by positivity) h6
      rcases (hρ1 z).eq_or_lt with h11 | h11
      · rw [h11] at h9
        norm_num at h9
      · nlinarith [hρ0 z, mul_pos (sub_pos.2 h11) h10]
  · have h1 : z ≠ z₀ := fun e => by
      rw [e, sub_self, norm_zero] at hrz
      linarith
    simp only [hfar z (hsr.trans hrz)]
    have := crossingFactor_ne_zero (b := b) h₀ (hU z hz) h1
    field_simp
    simp

/-- **Crossings are divided out.** -/
theorem exists_crossingFree {U : Set ℂ} (hU : ∀ z ∈ U, 0 ≤ z.im) {b : ℂ → Bool} {r : ℝ}
    (hr : 0 < r) (Z : Finset ℂ) : ∀ {h : ℂ → ℂ}, ContinuousOn h U →
    (∀ z ∈ Z, 0 < z.im ∧ U ∈ 𝓝 z ∧ CrossesZero h z (b z)) → (∀ z ∈ U, h z = 0 → z ∈ Z) →
    ∃ h' : ℂ → ℂ, ContinuousOn h' U ∧ (∀ z ∈ U, h' z ≠ 0) ∧
      ∀ z ∈ U, (∀ z₀ ∈ Z, r ≤ ‖z - z₀‖) →
        h' z * ∏ z₀ ∈ Z, crossingFactor (b z₀) z₀ z = h z := by
  classical
  induction Z using Finset.induction_on with
  | empty => exact fun {h} hh _ h0 => ⟨h, hh, fun z hz e => by simpa using h0 z hz e, by simp⟩
  | insert a Z ha ih =>
    intro h hh hc h0
    obtain ⟨ha0, hUa, hca⟩ := hc a (Finset.mem_insert_self _ _)
    obtain ⟨s, hs, hsr, hsZ⟩ : ∃ s > 0, s ≤ r ∧ ∀ z ∈ Z, s < ‖z - a‖ := by
      have hfin : IsClosed (Z : Set ℂ) := Z.finite_toSet.isClosed
      obtain ⟨t, ht, htZ⟩ := Metric.mem_nhds_iff.1 (hfin.isOpen_compl.mem_nhds
        (show a ∈ (Z : Set ℂ)ᶜ from fun h => ha h))
      refine ⟨min r (t / 2), lt_min hr (half_pos ht), min_le_left _ _, fun z hz => ?_⟩
      refine (min_le_right _ _).trans_lt ((half_lt_self ht).trans_le (not_lt.1 fun h => ?_))
      exact htZ (mem_ball_iff_norm.2 h) hz
    obtain ⟨h₁, hh₁, h₁0, h₁e⟩ := exists_crossingFree_single hU ha0 hh hca hs
    obtain ⟨h', hh', h'0, h'e⟩ := ih hh₁ (fun z hz => by
      obtain ⟨h1, h2, h3⟩ := hc z (Finset.mem_insert_of_mem hz)
      have hza : z ≠ a := fun e => ha (e ▸ hz)
      have hzU := mem_of_mem_nhds h2
      refine ⟨h1, h2, (h3.mul ((continuousAt_crossingFactor (b := b a) ha0 h1.le).inv₀
        (crossingFactor_ne_zero ha0 h1.le hza)) (inv_ne_zero
          (crossingFactor_ne_zero ha0 h1.le hza))).congr ?_⟩
      have h4 : ∀ᶠ v in 𝓝 z, s < ‖v - a‖ :=
        (by fun_prop : Continuous fun v : ℂ => ‖v - a‖).continuousAt.eventually
          (lt_mem_nhds (hsZ z hz))
      refine (h4.and h2).filter_mono nhdsWithin_le_nhds |>.mono fun v hv => ?_
      have hva : v ≠ a := fun e => by
        have := hv.1
        rw [e, sub_self, norm_zero] at this
        linarith
      show h₁ v = h v * (crossingFactor (b a) a v)⁻¹
      rw [← h₁e v hv.2 hv.1.le, mul_assoc,
        mul_inv_cancel₀ (crossingFactor_ne_zero ha0 (hU v hv.2) hva), mul_one])
      fun z hz e => by
        obtain ⟨h1, h2⟩ := h₁0 z hz e
        exact (Finset.mem_insert.1 (h0 z hz h1)).resolve_left h2
    refine ⟨h', hh', h'0, fun z hz hzr => ?_⟩
    rw [Finset.prod_insert ha, mul_left_comm, h'e z hz fun z₀ h => hzr z₀
      (Finset.mem_insert_of_mem h), mul_comm, h₁e z hz
        (hsr.trans (hzr a (Finset.mem_insert_self _ _)))]

/-- A map whose linear part at a zero keeps the orientation has a positive crossing there, and
one whose linear part reverses it a negative one. -/
theorem crossesZero_of_isLittleO {h : ℂ → ℂ} {z₀ a c : ℂ} {b : Bool} (hac : ‖c‖ < ‖a‖)
    (H : (fun z => h z - (a * conjIf b (z - z₀) + c * conj (conjIf b (z - z₀)))) =o[𝓝 z₀]
      fun z => z - z₀) : CrossesZero h z₀ b := by
  have ha : 0 < ‖a‖ := (norm_nonneg c).trans_lt hac
  have ha0 : a ≠ 0 := norm_pos_iff.1 ha
  set μ := 1 - ‖c‖ / ‖a‖ with hμ
  have hμ0 : 0 < μ := sub_pos.2 ((div_lt_one ha).2 hac)
  have hμ1 : μ ≤ 1 := sub_le_self _ (by positivity)
  refine ⟨a, ha0, μ / 8, by positivity, ?_⟩
  have h1 := H.bound (show 0 < ‖a‖ * (μ / 2) by positivity)
  filter_upwards [h1.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hz hzz
  have hv : z - z₀ ≠ 0 := sub_ne_zero.2 hzz
  set v := conjIf b (z - z₀) with hvdef
  have hv0 : v ≠ 0 := conjIf_ne_zero.2 hv
  have hvn : ‖v‖ = ‖z - z₀‖ := norm_conjIf b _
  rw [← hvn] at hz
  set e := h z - (a * v + c * conj v) with he
  have h2 : h z / (a * v) = 1 + c * conj v / (a * v) + e / (a * v) := by
    field_simp
    rw [he]
    ring
  have h3 : ‖c * conj v / (a * v)‖ = 1 - μ := by
    rw [norm_div, norm_mul, norm_mul, Complex.norm_conj,
      mul_div_mul_right _ _ (norm_ne_zero_iff.2 hv0), hμ]
    ring
  have h4 : ‖e / (a * v)‖ ≤ μ / 2 := by
    rw [norm_div, norm_mul, div_le_iff₀ (by positivity)]
    calc ‖e‖ ≤ ‖a‖ * (μ / 2) * ‖v‖ := hz
      _ = _ := by ring
  have h5 := (abs_le.1 ((Complex.abs_re_le_norm _).trans h3.le)).1
  have h6 := (abs_le.1 ((Complex.abs_re_le_norm _).trans h4)).1
  have h7 : ‖h z / (a * v)‖ ≤ 3 := by
    rw [h2]
    refine (norm_add₃_le).trans ?_
    rw [h3, norm_one]
    linarith
  have h8 : (h z / (a * v)).re = 1 + (c * conj v / (a * v)).re + (e / (a * v)).re := by
    rw [h2]
    simp
  nlinarith

end KnotContact
