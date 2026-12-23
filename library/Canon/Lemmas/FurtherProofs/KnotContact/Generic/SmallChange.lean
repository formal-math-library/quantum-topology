/-
Small changes of a family of knots by trigonometric polynomials are families of knots.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.Jet
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.Secants

/-!
# Small changes of families of knots

A closed curve is determined by its parameters in a compact set, and the members of a smooth family
of knots stay embedded under small changes on a compact set of times.

## Main results

* `KnotContact.exists_near_parameters`: two parameters of a closed curve have representatives in a
  compact set.
* `KnotContact.exists_forall_norm_lt_exists`: small changes of a family of knots by trigonometric
  polynomials are families of knots.
-/

open Set Filter Topology
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace KnotContact

/-- Two parameters of a curve of period `2π` have representatives at distance at most `π`, the first
in `[0, 2π]`. -/
theorem exists_near_parameters (s s' : ℝ) : ∃ k k' : ℤ,
    s + k * (2 * Real.pi) ∈ Icc 0 (2 * Real.pi) ∧
      |s + k * (2 * Real.pi) - (s' + k' * (2 * Real.pi))| ≤ Real.pi := by
  obtain ⟨k, hk, -⟩ := existsUnique_add_zsmul_mem_Ico Real.two_pi_pos s 0
  rw [zsmul_eq_mul, zero_add] at hk
  refine ⟨k, round ((s + k * (2 * Real.pi) - s') / (2 * Real.pi)), Ico_subset_Icc_self hk, ?_⟩
  have h := abs_sub_round ((s + k * (2 * Real.pi) - s') / (2 * Real.pi))
  have hpi := Real.two_pi_pos
  rw [div_sub' hpi.ne', abs_div, abs_of_pos hpi, div_le_iff₀ hpi] at h
  refine (congrArg abs ?_).trans_le (h.trans_eq ?_) <;> ring

/-- The pairs of parameters at distance at most `π`, the first in `[0, 2π]`, form a compact set. -/
theorem isCompact_nearParameters :
    IsCompact {x : ℝ × ℝ | x.1 ∈ Icc 0 (2 * Real.pi) ∧ |x.1 - x.2| ≤ Real.pi} := by
  refine (isCompact_Icc.prod (isCompact_Icc (a := -Real.pi) (b := 3 * Real.pi))).of_isClosed_subset
    ((isClosed_Icc.preimage continuous_fst).inter (isClosed_le
      (f := fun x : ℝ × ℝ => |x.1 - x.2|) (by fun_prop) continuous_const))
    fun x hx => ⟨hx.1, ?_⟩
  have h := abs_le.1 hx.2
  constructor <;> linarith [hx.1.1, hx.1.2]

/-- Parameters of one point of a knot at distance at most `π` are equal. -/
theorem eq_of_abs_sub_le {K : SpaceKnot} {s s' : ℝ} (h : K 0 s = K 0 s') (hs : |s - s'| ≤ Real.pi) :
    s = s' := by
  obtain ⟨-, k, hk⟩ := K.injective h
  have hpi := Real.pi_pos
  rw [hk, abs_mul, abs_of_pos Real.two_pi_pos] at hs
  have hk' : |(k : ℝ)| < 1 := by nlinarith
  have : k = 0 := by
    rw [← Int.cast_abs, ← Int.cast_one, Int.cast_lt, Int.abs_lt_one_iff] at hk'
    exact hk'
  rw [this, Int.cast_zero, zero_mul] at hk
  exact sub_eq_zero.1 hk

/-- **Small changes.** Small changes of a family of knots by trigonometric polynomials, at a compact
set of times, are families of knots. -/
theorem exists_forall_norm_lt_exists {F : ℝ → SpaceKnot}
    (hF : ContDiff ℝ ∞ fun x : ℝ × ℝ => F x.1 0 x.2) {β : ℝ → ℝ} (hβ : Continuous β)
    (hc : HasCompactSupport β) :
    ∃ ε > 0, ∀ c, ‖c‖ < ε → ∃ G : ℝ → SpaceKnot, ∀ t s, G t 0 s = F t 0 s + β t • wave c s := by
  let γ : ((Fin 9 → Fin 3 → ℂ) × ℝ × ℝ) × ℝ → Space := fun x =>
    F x.1.2.2 0 x.2 + x.1.2.1 • wave x.1.1 x.2
  have hγ : ContDiff ℝ ∞ γ := by
    have h₁ : ContDiff ℝ ∞ fun x : ((Fin 9 → Fin 3 → ℂ) × ℝ × ℝ) × ℝ => (x.1.2.2, x.2) := by
      fun_prop
    have h₂ : ContDiff ℝ ∞ fun x : ((Fin 9 → Fin 3 → ℂ) × ℝ × ℝ) × ℝ => (x.1.1, x.2) := by
      fun_prop
    have h₃ : ContDiff ℝ ∞ fun x : ((Fin 9 → Fin 3 → ℂ) × ℝ × ℝ) × ℝ => x.1.2.1 := by
      fun_prop
    exact (hF.comp h₁).add (h₃.smul (contDiff_wave.comp h₂))
  have h0 (t b s : ℝ) : γ ((0, b, t), s) = F t 0 s := by
    have h : wave 0 s = 0 := by simpa using wave_smul 0 0 s
    simp [γ, h]
  have hd (x : (Fin 9 → Fin 3 → ℂ) × ℝ × ℝ) (s : ℝ) :
      deriv (fun r => γ (x, r)) s = fderiv ℝ γ (x, s) (0, 1) := (hasDerivAt_partial hγ (x, s)).deriv
  have key : ∀ᶠ c in 𝓝 (0 : Fin 9 → Fin 3 → ℂ), ∀ y ∈ tsupport β ×ˢ
      {x : ℝ × ℝ | x.1 ∈ Icc 0 (2 * Real.pi) ∧ |x.1 - x.2| ≤ Real.pi},
      fderiv ℝ γ ((c, β y.1, y.1), y.2.1) (0, 1) ≠ 0 ∧ (y.2.1 ≠ y.2.2 →
        γ ((c, β y.1, y.1), y.2.1) ≠ γ ((c, β y.1, y.1), y.2.2)) := by
    refine (hc.prod isCompact_nearParameters).eventually_forall_of_forall_eventually ?_
    rintro ⟨t, s, s'⟩ ⟨-, -, hs⟩
    have hi : deriv (fun r => γ ((0, β t, t), r)) s ≠ 0 := by
      simpa only [h0] using (F t).deriv_ne_zero 0 s
    have hγ' := hγ.continuous
    have hγ'' := hγ.continuous_fderiv (by simp)
    refine Eventually.and (ContinuousAt.eventually_ne (Continuous.continuousAt (by fun_prop)) ?_) ?_
    · rwa [hd] at hi
    by_cases hss : s = s'
    · subst hss
      have h : Tendsto (fun z : (Fin 9 → Fin 3 → ℂ) × ℝ × ℝ × ℝ =>
          ((z.1, β z.2.1, z.2.1), z.2.2.1, z.2.2.2)) (𝓝 (0, t, s, s)) (𝓝 ((0, β t, t), s, s)) :=
        Continuous.tendsto (by fun_prop) _
      filter_upwards [h.eventually (eventually_inner_ne_zero hγ hi)] with z hz hne h'
      exact hz hne (by rw [h', sub_self, inner_zero_left])
    · have h : Continuous fun z : (Fin 9 → Fin 3 → ℂ) × ℝ × ℝ × ℝ =>
          γ ((z.1, β z.2.1, z.2.1), z.2.2.1) - γ ((z.1, β z.2.1, z.2.1), z.2.2.2) := by fun_prop
      refine ((h.tendsto (0, t, s, s')).eventually_ne ?_).mono fun z hz _ => sub_ne_zero.1 hz
      rw [h0, h0, sub_ne_zero]
      exact fun h => hss (eq_of_abs_sub_le h hs)
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1 key
  refine ⟨ε, hε, fun c hc' => ?_⟩
  suffices h : ∀ t, ∃ G : SpaceKnot, ∀ s, G 0 s = F t 0 s + β t • wave c s by
    choose G hG using h
    exact ⟨G, hG⟩
  intro t
  by_cases ht : t ∈ tsupport β
  · have hp : Function.Periodic (fun s => γ ((c, β t, t), s)) (2 * Real.pi) := fun s => by
      simp only [γ, (F t).periodic 0 s, wave_periodic c s]
    have hp' (k : ℤ) (s : ℝ) : γ ((c, β t, t), s + k * (2 * Real.pi)) = γ ((c, β t, t), s) :=
      hp.int_mul k s
    have hγt : ContDiff ℝ ∞ fun s => γ ((c, β t, t), s) := hγ.comp (by fun_prop)
    refine ⟨Knot.Link.ofContDiff (fun _ s => γ ((c, β t, t), s)) (fun _ => hγt) (fun _ => hp)
      (fun _ s => ?_) fun i j s s' hs => ⟨Subsingleton.elim i j, ?_⟩, fun s => rfl⟩
    · obtain ⟨k, -, hk, -⟩ := exists_near_parameters s s
      have := (h (by simpa using hc') (t, s + k * (2 * Real.pi), s + k * (2 * Real.pi))
        ⟨ht, hk, by simp [Real.pi_pos.le]⟩).1
      rw [← hd, ← deriv_comp_add_const] at this
      simpa only [hp'] using this
    · obtain ⟨k, k', hk, hk'⟩ := exists_near_parameters s s'
      have := not_imp_not.1 (h (by simpa using hc') (t, s + k * (2 * Real.pi),
        s' + k' * (2 * Real.pi)) ⟨ht, hk, hk'⟩).2 ((hp' k s).trans (hs.trans (hp' k' s').symm))
      refine ⟨k' - k, ?_⟩
      push_cast
      linear_combination this
  · exact ⟨F t, fun s => by simp [image_eq_zero_of_notMem_tsupport ht]⟩

end KnotContact

end
