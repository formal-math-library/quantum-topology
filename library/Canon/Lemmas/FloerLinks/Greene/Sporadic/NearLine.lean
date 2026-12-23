/-
Maps of the plane near a line on which they are periodic.
-/
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Compactness.Compact

/-!
# Strips about a periodic line

What holds near every point of the line `r = 0` and is periodic along it holds on a strip about
it; so a map that is periodic along the line, one to one on it up to periods and immersive along
it, is one to one up to periods on a strip.

## Main results

* `exists_strip`: periodic properties near the line hold on a strip.
* `exists_injective_strip`: the strip on which such a map is one to one up to periods.
-/

open Set Filter
open scoped Topology

namespace FloerLinks.Greene.Sporadic

variable {L : ℝ}

/-- A shift of the first coordinate by periods. -/
theorem periodic_shift {α : Type*} {F : ℝ × ℝ → α} (hper : ∀ p, F (p.1 + L, p.2) = F p)
    (p : ℝ × ℝ) (m : ℤ) : F (p.1 + L * m, p.2) = F p := by
  have h : Function.Periodic (fun t => F (t, p.2)) L := fun t => hper (t, p.2)
  simpa [mul_comm L] using h.int_mul m p.1

/-- **A periodic property that holds near the line holds on a strip.** -/
theorem exists_strip {Q : ℝ × ℝ → Prop} (hL : 0 < L) (hper : ∀ p, Q (p.1 + L, p.2) = Q p)
    (h : ∀ t, ∀ᶠ p in 𝓝 (t, (0 : ℝ)), Q p) : ∃ ε > 0, ∀ p : ℝ × ℝ, |p.2| < ε → Q p := by
  obtain ⟨ε, hε, hQ⟩ := Metric.eventually_nhds_iff.1
    ((isCompact_Icc (a := (0 : ℝ)) (b := L)).eventually_forall_of_forall_eventually
      (P := fun r t => Q (t, r)) fun t _ =>
        (continuous_swap.tendsto ((0 : ℝ), t)).eventually (h t))
  refine ⟨ε, hε, fun p hp => ?_⟩
  have hs := hQ (y := p.2) (by rwa [Real.dist_eq, sub_zero]) (toIcoMod hL 0 p.1)
    (by have := toIcoMod_mem_Ico' hL p.1; exact ⟨this.1, this.2.le⟩)
  have e := periodic_shift hper p (-toIcoDiv hL 0 p.1)
  rw [show p.1 + L * ((-toIcoDiv hL 0 p.1 : ℤ) : ℝ) = toIcoMod hL 0 p.1 by
    rw [← self_sub_toIcoDiv_zsmul hL 0 p.1, zsmul_eq_mul]; push_cast; ring] at e
  rwa [e] at hs

/-- **A map immersive and one to one along the line is one to one on a strip**, up to periods. -/
theorem exists_injective_strip {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ × ℝ → E} (hL : 0 < L) (hper : ∀ p, F (p.1 + L, p.2) = F p)
    (hs : ∀ t, ContDiffAt ℝ 1 F (t, 0)) (hd : ∀ t, Function.Injective (fderiv ℝ F (t, 0)))
    (hinj : ∀ s t, F (s, 0) = F (t, 0) → ∃ m : ℤ, s = t + L * m) :
    ∃ ε > 0, ∀ p q : ℝ × ℝ, |p.2| < ε → |q.2| < ε → F p = F q →
      p.2 = q.2 ∧ ∃ m : ℤ, p.1 = q.1 + L * m := by
  let P : ℝ × ℝ → ℝ × ℝ → Prop := fun r y => F (y.1, r.1) = F (y.2, r.2) →
    r.1 = r.2 ∧ ∃ m : ℤ, y.1 = y.2 + L * m
  have hP : ∀ y : ℝ × ℝ, ∀ᶠ z : (ℝ × ℝ) × ℝ × ℝ in 𝓝 ((0, 0), y), P z.1 z.2 := by
    rintro ⟨s, t⟩
    let u : (ℝ × ℝ) × ℝ × ℝ → (ℝ × ℝ) × ℝ × ℝ := fun z => ((z.2.1, z.1.1), z.2.2, z.1.2)
    have hu : Continuous u := by fun_prop
    by_cases he : F (s, 0) = F (t, 0)
    swap
    · have hc : ContinuousAt (fun z : (ℝ × ℝ) × ℝ × ℝ => (F (u z).1, F (u z).2)) ((0, 0), s, t) :=
        ((hs s).continuousAt.comp (f := fun z => (u z).1) (x := ((0, 0), s, t))
          (continuous_fst.comp hu).continuousAt).prodMk
          ((hs t).continuousAt.comp (f := fun z => (u z).2) (x := ((0, 0), s, t))
            (continuous_snd.comp hu).continuousAt)
      exact (hc.eventually (isOpen_ne_fun continuous_fst continuous_snd |>.mem_nhds he)).mono
        fun z hz h => absurd h hz
    obtain ⟨m, rfl⟩ := hinj s t he
    obtain ⟨K, hK, hanti⟩ := ((fderiv ℝ F (t, 0) : ℝ × ℝ →L[ℝ] E) :
      ℝ × ℝ →ₗ[ℝ] E).injective_iff_antilipschitz.1 (hd t)
    have hK0 : (0 : ℝ) < K := by exact_mod_cast hK
    have hf := (hasStrictFDerivAt_iff_isLittleO.1 ((hs t).hasStrictFDerivAt one_ne_zero)).def
      (show (0 : ℝ) < (2 * (K : ℝ))⁻¹ by positivity)
    have hv : Continuous fun z : (ℝ × ℝ) × ℝ × ℝ =>
        ((z.2.1 - L * m, z.1.1), (z.2.2, z.1.2)) := by fun_prop
    have hvt : Tendsto (fun z : (ℝ × ℝ) × ℝ × ℝ => ((z.2.1 - L * m, z.1.1), (z.2.2, z.1.2)))
        (𝓝 ((0, 0), t + L * m, t)) (𝓝 (((t, 0), (t, 0)) : (ℝ × ℝ) × ℝ × ℝ)) := by
      simpa using hv.tendsto ((0, 0), t + L * m, t)
    refine (hvt.eventually hf).mono fun z hz h => ?_
    have e : F (z.2.1 - L * m, z.1.1) = F (z.2.1, z.1.1) := by
      rw [← periodic_shift hper (z.2.1 - L * m, z.1.1) m]
      simp
    simp only at hz
    rw [e, h, sub_self, zero_sub, norm_neg] at hz
    set v : ℝ × ℝ := (z.2.1 - L * m, z.1.1) - (z.2.2, z.1.2) with hv'
    have hle : ‖v‖ ≤ K * ‖fderiv ℝ F (t, 0) v‖ := by
      simpa using hanti.le_mul_dist v 0
    have hle' : ‖v‖ ≤ ‖v‖ / 2 :=
      hle.trans ((mul_le_mul_of_nonneg_left hz hK0.le).trans_eq (by field_simp))
    have hv0 : v = 0 := norm_eq_zero.1 (le_antisymm (by linarith) (norm_nonneg _))
    rw [hv', sub_eq_zero, Prod.ext_iff] at hv0
    exact ⟨hv0.2, m, by linarith [hv0.1]⟩
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1
    ((isCompact_Icc (a := (0 : ℝ)) (b := L)).prod (isCompact_Icc (a := (0 : ℝ)) (b := L))
      |>.eventually_forall_of_forall_eventually (P := P) fun y _ => hP y)
  refine ⟨ε, hε, fun p q hp hq hpq => ?_⟩
  have red : ∀ x : ℝ, toIcoMod hL 0 x ∈ Icc 0 L ∧
      x = toIcoMod hL 0 x + L * toIcoDiv hL 0 x := fun x => by
    refine ⟨⟨(toIcoMod_mem_Ico' hL x).1, (toIcoMod_mem_Ico' hL x).2.le⟩, ?_⟩
    have := toIcoMod_add_toIcoDiv_zsmul hL 0 x
    rw [zsmul_eq_mul] at this
    linarith
  obtain ⟨ha, ha'⟩ := red p.1
  obtain ⟨hb, hb'⟩ := red q.1
  obtain ⟨h1, m, hm⟩ := h (y := (p.2, q.2))
    (by rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]; simpa using ⟨hp, hq⟩)
    (toIcoMod hL 0 p.1, toIcoMod hL 0 q.1) ⟨ha, hb⟩ (by
      rw [← periodic_shift hper (_, p.2) (toIcoDiv hL 0 p.1),
        ← periodic_shift hper (_, q.2) (toIcoDiv hL 0 q.1), ← ha', ← hb']
      exact hpq)
  refine ⟨h1, toIcoDiv hL 0 p.1 - toIcoDiv hL 0 q.1 + m, ?_⟩
  push_cast
  linarith

end FloerLinks.Greene.Sporadic
