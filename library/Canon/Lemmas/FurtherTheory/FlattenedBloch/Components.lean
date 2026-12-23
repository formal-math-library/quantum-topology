/-
The four components of the cover of flattenings.
-/
import Canon.Lemmas.ExtendedBloch.Sheets
import Canon.Lemmas.FurtherTheory.FlattenedBloch.Cover
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Homotopy.Lifting

/-!
# The four components of the cover of flattenings

The flattenings, as the points `(w₀, w₁)` of `ℂ²` given by their first two log-parameters, form a
cover of `ℂ ∖ {0, 1}`. Two of them are joined by a path of flattenings exactly when the parities
agree, so the cover has four components.

The curve `exp a + exp b = 1` is path connected: a path in `ℂ ∖ {0, 1}` lifts to both logarithms,
and over `1 / 2` each logarithm can be turned once while the other comes back. The other
components are translates of it by half periods. The signs `±1` of `z` and of `1 - z` in the
exponentials of the log-parameters are continuous along a path.

## Main results

* `FurtherTheory.FlattenedBlochGroup.isPathConnected_curve`.
* `FurtherTheory.FlattenedBlochGroup.joinedIn_iff_parity`: the components are the parities.
-/

namespace FurtherTheory.FlattenedBlochGroup

open FlattenedBloch Complex RogersSheets Set

open scoped Real

/-- A path in `ℂ ∖ {0}` lifts to logarithms from any logarithm of its start. -/
theorem exists_log_path {g : unitInterval → ℂ} (hg : Continuous g) (h₀ : ∀ t, g t ≠ 0) {a : ℂ}
    (ha : exp a = g 0) : ∃ f : unitInterval → ℂ, Continuous f ∧ f 0 = a ∧ ∀ t, exp (f t) = g t := by
  obtain ⟨Γ, hΓ, hΓ₀⟩ := isCoveringMap_exp.exists_path_lifts
    ⟨fun t => (⟨g t, h₀ t⟩ : {z : ℂ // z ≠ 0}), by fun_prop⟩ a (Subtype.ext ha.symm)
  exact ⟨Γ, Γ.continuous, hΓ₀, fun t => congrArg Subtype.val (congrFun hΓ t)⟩

/-- Over `1 / 2` the first logarithm can be brought to the principal one along the curve. -/
theorem joinedIn_curve_half {a b : ℂ} (ha : exp a = 1 / 2) (hb : exp b = 1 / 2) :
    JoinedIn curve (a, b) (log (1 / 2), b) := by
  have hl : exp (log (1 / 2)) = 1 / 2 := exp_log (by norm_num)
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 (ha.trans hl.symm)
  obtain ⟨m, hm⟩ := exp_eq_exp_iff_exists_int.1 (hb.trans hl.symm)
  let u : ℝ → ℂ := fun t => a - t * (n * (2 * π * I))
  have hu : ∀ t, ‖exp (u t)‖ < 1 := fun t => by
    have h : ‖exp (u t)‖ = ‖exp a‖ := by
      rw [norm_exp, norm_exp]
      congr 1
      simp [u]
    rw [h, ha]
    norm_num
  have hs : ∀ t, 1 - exp (u t) ∈ slitPlane := fun t => by
    rw [sub_eq_add_neg]
    exact mem_slitPlane_of_norm_lt_one (by rw [norm_neg]; exact hu t)
  have hc : Continuous u := by fun_prop
  refine JoinedIn.ofLine (f := fun t => (u t, log (1 - exp (u t)) + m * (2 * π * I)))
    (Continuous.continuousOn (hc.prodMk ((Continuous.clog (by fun_prop) hs).add continuous_const)))
    ?_ ?_ ?_
  · have h₀ : u 0 = a := by simp [u]
    simp only [h₀, ha]
    rw [hm]
    norm_num
  · have h₁ : u 1 = log (1 / 2) := by
      simp only [u]
      rw [hn]
      push_cast
      ring
    simp only [h₁, hl]
    rw [hm]
    norm_num
  · rintro _ ⟨t, -, rfl⟩
    show exp (u t) + exp (log (1 - exp (u t)) + m * (2 * π * I)) = 1
    rw [exp_add, exp_int_mul_two_pi_mul_I, exp_log (slitPlane_ne_zero (hs t))]
    ring

/-- The curve is symmetric in the two logarithms. -/
theorem joinedIn_curve_swap {a b c d : ℂ} (h : JoinedIn curve (a, b) (c, d)) :
    JoinedIn curve (b, a) (d, c) := by
  obtain ⟨γ, hγ⟩ := h
  refine ⟨γ.map (f := Prod.swap) continuous_swap, fun t => ?_⟩
  show exp (γ t).2 + exp (γ t).1 = 1
  rw [add_comm]
  exact hγ t

/-- The curve `exp a + exp b = 1` is path connected. -/
theorem isPathConnected_curve : IsPathConnected curve := by
  have hl : exp (log (1 / 2)) = 1 / 2 := exp_log (by norm_num)
  refine ⟨(log (1 / 2), log (1 / 2)), ?_, fun {w} hw => JoinedIn.symm ?_⟩
  · show exp _ + exp _ = 1
    rw [hl]
    norm_num
  obtain ⟨a, b⟩ := w
  have hw : exp a + exp b = 1 := hw
  have hS : IsPathConnected ({0, 1} : Set ℂ)ᶜ := by
    refine Set.Countable.isPathConnected_compl_of_one_lt_rank ?_ (Set.toFinite _).countable
    rw [Complex.rank_real_complex]
    exact Nat.one_lt_ofNat
  obtain ⟨γ, hγ⟩ := hS.joinedIn (exp a) (by
    rintro (h | h)
    · exact exp_ne_zero a h
    · exact exp_ne_zero b (by linear_combination hw - mem_singleton_iff.1 h)) (1 / 2) (by norm_num)
  have h₀ : ∀ t, γ t ≠ 0 := fun t h => hγ t (Or.inl h)
  have h₁ : ∀ t, 1 - γ t ≠ 0 := fun t h => hγ t (Or.inr (sub_eq_zero.1 h).symm)
  obtain ⟨α, hα, hα₀, hαγ⟩ := exists_log_path γ.continuous h₀ (a := a) γ.source.symm
  obtain ⟨β, hβ, hβ₀, hβγ⟩ := exists_log_path (g := fun t => 1 - γ t)
    (continuous_const.sub γ.continuous) h₁ (a := b) (by
      rw [γ.source]
      linear_combination hw)
  have e₁ : exp (α 1) = 1 / 2 := by rw [hαγ, γ.target]
  have e₂ : exp (β 1) = 1 / 2 := by rw [hβγ, γ.target]; norm_num
  have k₁ : JoinedIn curve (a, b) (α 1, β 1) :=
    ⟨⟨⟨fun t => (α t, β t), hα.prodMk hβ⟩, Prod.ext hα₀ hβ₀, rfl⟩, fun t => by
      show exp (α t) + exp (β t) = 1
      rw [hαγ, hβγ]
      ring⟩
  exact (k₁.trans (joinedIn_curve_half e₁ e₂)).trans
    (joinedIn_curve_swap (joinedIn_curve_half e₂ hl))

/-- Half periods exponentiate to signs, which their parity determines. -/
theorem exp_half_period_eq_iff (m n : ℤ) :
    exp (m * π * I) = exp (n * π * I) ↔ (m : ZMod 2) = n := by
  rw [exp_eq_exp_iff_exists_int, ZMod.intCast_eq_intCast_iff_dvd_sub]
  have hπ : (π : ℂ) * I ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero) I_ne_zero
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨-k, ?_⟩
    have h := mul_right_cancel₀ hπ (show ((m : ℂ)) * (π * I) = (n + 2 * k) * (π * I) by
      linear_combination hk)
    have : m = n + 2 * k := by exact_mod_cast h
    rw [this]
    push_cast
    ring
  · rintro ⟨k, hk⟩
    refine ⟨-k, ?_⟩
    rw [show m = n - (2 : ℕ) * k by linear_combination -hk]
    push_cast
    ring

/-- A translate of the curve by half periods consists of flattenings. -/
theorem image_curve_subset (p q : ℤ) :
    (fun w : ℂ × ℂ => (w.1 + p * π * I, -w.2 + q * π * I)) '' curve ⊆
      range fun H : Flattening => (H.logParam 0, H.logParam 1) := by
  rintro _ ⟨⟨a, b⟩, hw, rfl⟩
  have hw : exp a + exp b = 1 := hw
  have h₁ : exp a ≠ 1 := fun h => exp_ne_zero b (by linear_combination hw - h)
  obtain ⟨k, hk⟩ := exp_eq_exp_iff_exists_int.1 (exp_log (exp_ne_zero a)).symm
  obtain ⟨l, hl⟩ := exp_eq_exp_iff_exists_int.1
    (show exp b = exp (log (1 - exp a)) by
      rw [exp_log (sub_ne_zero.2 h₁.symm)]
      linear_combination hw)
  refine ⟨⟨⟨exp a, exp_ne_zero a, h₁⟩, p + 2 * k, q - 2 * l⟩, Prod.ext ?_ ?_⟩
  · show log (exp a) + ((p + 2 * k : ℤ) : ℂ) * π * I = a + p * π * I
    push_cast
    linear_combination -hk
  · show -log (1 - exp a) + ((q - 2 * l : ℤ) : ℂ) * π * I = -b + q * π * I
    push_cast
    linear_combination hl

/-- The log-parameters of a flattening are a point of the translate of the curve by half periods
with the same parities. -/
theorem mem_image_curve (H : Flattening) (p q : ℤ) (hp : (p : ZMod 2) = H.p)
    (hq : (q : ZMod 2) = H.q) : (H.logParam 0, H.logParam 1) ∈
      (fun w : ℂ × ℂ => (w.1 + p * π * I, -w.2 + q * π * I)) '' curve := by
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 hp
  obtain ⟨l, hl⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 hq
  refine ⟨(log H.z.1 + k * (2 * π * I), log (1 - H.z.1) + (-l : ℤ) * (2 * π * I)), ?_,
    Prod.ext ?_ ?_⟩
  · show exp _ + exp _ = 1
    rw [exp_add, exp_add, exp_int_mul_two_pi_mul_I, exp_int_mul_two_pi_mul_I, exp_log H.z.2.1,
      exp_log (sub_ne_zero.2 H.z.2.2.symm)]
    ring
  · show log H.z.1 + k * (2 * π * I) + p * π * I = log H.z.1 + H.p * π * I
    rw [show H.p = p + (2 : ℕ) * k by linear_combination hk]
    push_cast
    ring
  · show -(log (1 - H.z.1) + (-l : ℤ) * (2 * π * I)) + q * π * I =
      -log (1 - H.z.1) + H.q * π * I
    rw [show H.q = q + (2 : ℕ) * l by linear_combination hl]
    push_cast
    ring

/-- A continuous function of the log-parameters whose values at flattenings are signs is constant
along a path of flattenings. -/
theorem eq_of_joinedIn {F G : Flattening}
    (h : JoinedIn (range fun H : Flattening => (H.logParam 0, H.logParam 1))
      (F.logParam 0, F.logParam 1) (G.logParam 0, G.logParam 1)) {g : ℂ × ℂ → ℂ}
    (hg : Continuous g) (hs : ∀ H : Flattening, ∃ n : ℤ,
      g (H.logParam 0, H.logParam 1) = exp (n * π * I)) :
    g (F.logParam 0, F.logParam 1) = g (G.logParam 0, G.logParam 1) := by
  obtain ⟨γ, hγ⟩ := h
  have hT : ∀ t, g (γ t) ∈ ({1, -1} : Set ℂ) := fun t => by
    obtain ⟨H, hH⟩ := hγ t
    obtain ⟨n, hn⟩ := hs H
    have h₁ := exp_two_mul_half_period 0 n
    rw [zero_add, exp_zero, one_pow, two_mul, exp_add, ← hn, ← sq] at h₁
    rw [← hH]
    exact sq_eq_one_iff.1 h₁
  have := isPreconnected_univ.constant_of_mapsTo (f := fun t => g (γ t))
    (Set.toFinite ({1, -1} : Set ℂ)).isDiscrete (hg.comp γ.continuous).continuousOn
    (fun t _ => hT t) (mem_univ 0) (mem_univ 1)
  simpa using this

/-- Two flattenings are joined by a path of flattenings, in the space of the first two
log-parameters, exactly when the parities agree: the cover has four components. -/
theorem joinedIn_iff_parity (F G : Flattening) :
    JoinedIn (range fun H : Flattening => (H.logParam 0, H.logParam 1))
      (F.logParam 0, F.logParam 1) (G.logParam 0, G.logParam 1) ↔
        (F.p : ZMod 2) = G.p ∧ (F.q : ZMod 2) = G.q := by
  constructor
  · intro h
    let s : ℂ × ℂ → ℂ := fun w => (1 + exp (2 * w.1) - exp (-(2 * w.2))) / 2
    have hs : ∀ H : Flattening, s (H.logParam 0, H.logParam 1) = H.z.1 := fun H => (shape_eq H).symm
    have h₀ : ∀ H : Flattening, s (H.logParam 0, H.logParam 1) * exp (-H.logParam 0) =
        exp ((-H.p : ℤ) * π * I) := fun H => by
      rw [hs]
      show _ * exp (-(log H.z.1 + H.p * π * I)) = _
      rw [neg_add, exp_add, exp_neg, exp_log H.z.2.1, ← mul_assoc, mul_inv_cancel₀ H.z.2.1, one_mul]
      congr 1
      push_cast
      ring
    have h₁ : ∀ H : Flattening, (1 - s (H.logParam 0, H.logParam 1)) * exp (H.logParam 1) =
        exp (H.q * π * I) := fun H => by
      rw [hs]
      show _ * exp (-log (1 - H.z.1) + H.q * π * I) = _
      have hz : (1 : ℂ) - H.z.1 ≠ 0 := sub_ne_zero.2 H.z.2.2.symm
      rw [exp_add, exp_neg, exp_log hz, ← mul_assoc, mul_inv_cancel₀ hz, one_mul]
    have k₀ := eq_of_joinedIn h (g := fun w => s w * exp (-w.1)) (by fun_prop) fun H => ⟨_, h₀ H⟩
    have k₁ := eq_of_joinedIn h (g := fun w => (1 - s w) * exp w.2) (by fun_prop) fun H => ⟨_, h₁ H⟩
    simp only [h₀, h₁, exp_half_period_eq_iff] at k₀ k₁
    exact ⟨by simpa using k₀, k₁⟩
  · rintro ⟨hp, hq⟩
    exact ((isPathConnected_curve.image (by fun_prop)).joinedIn _
      (mem_image_curve F F.p F.q rfl rfl) _ (mem_image_curve G F.p F.q hp hq)).mono
        (image_curve_subset F.p F.q)

end FurtherTheory.FlattenedBlochGroup
