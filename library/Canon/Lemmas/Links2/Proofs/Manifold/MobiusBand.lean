import Canon.Lemmas.FurtherTheory.VectorBundleCharts
import Canon.Lemmas.Manifold.MobiusBand
import Canon.Published2.MobiusBand

/-!
# The Möbius band as a bundle and as a glued square

The Möbius band of the proofs is the total space of a bundle of intervals over the circle, given by
two trivialisations; the official one is a square with two edges glued by a half turn. They are
homeomorphic over the circle, and the core circles correspond.

## Main definitions

* `Published2.Links.MobiusBand.homeomorph`: the homeomorphism.

## Main results

* `Published2.Links.MobiusBand.proj_homeomorph`: it respects the projections onto the circle.
* `Published2.Links.MobiusBand.homeomorph_core`: it takes core circle to core circle.
-/

open Real Bundle Topology
open Manifold (mobiusCore mobiusChange)

noncomputable section

namespace Published2.Links.MobiusBand

/-- The point of the bundle over `exp (2πis)` at the height `t`, turned over in the second half of
the circle. -/
def wind (p : unitInterval × unitInterval) : Manifold.MobiusBand :=
  ⟨Circle.exp (2 * π * p.1), if (p.1 : ℝ) ≤ 1 / 2 then p.2 else unitInterval.symm p.2⟩

theorem im_exp (s : ℝ) : (Circle.exp (2 * π * s) : ℂ).im = sin (2 * π * s) := by
  rw [Circle.coe_exp]
  exact Complex.exp_ofReal_mul_I_im _

theorem exp_eq_neg_one_iff (s : unitInterval) :
    (Circle.exp (2 * π * s) : ℂ) = -1 ↔ (s : ℝ) = 1 / 2 := by
  have h1 : (-1 : ℂ) = (Circle.exp π : ℂ) := by simp
  rw [h1, Circle.coe_inj, Circle.exp_eq_exp]
  constructor
  · rintro ⟨m, hm⟩
    have h : (s : ℝ) = 1 / 2 + m := by
      have := pi_ne_zero
      field_simp at hm ⊢
      linarith
    have h2 : m = 0 := by
      have h3 : (-1 : ℝ) < m := by linarith [s.2.1]
      have h4 : (m : ℝ) < 1 := by linarith [s.2.2]
      have h5 : -1 < m := by exact_mod_cast h3
      have h6 : m < 1 := by exact_mod_cast h4
      omega
    rw [h, h2, Int.cast_zero, add_zero]
  · intro h
    exact ⟨0, by rw [h]; push_cast; ring⟩

/-- The index of the trivialisation at a point of the circle. -/
theorem indexAt_exp (s : unitInterval) :
    mobiusCore.indexAt (Circle.exp (2 * π * s)) = decide ((s : ℝ) = 1 / 2) :=
  decide_eq_decide.2 (exp_eq_neg_one_iff s)

theorem continuous_wind : Continuous wind := by
  refine continuous_iff_continuousAt.2 fun p₀ => ?_
  refine (FiberBundle.continuousAt_totalSpace unitInterval wind).2 ⟨?_, ?_⟩
  · exact (Circle.exp.continuous.comp
      (continuous_const.mul (continuous_subtype_val.comp continuous_fst))).continuousAt
  · show ContinuousAt (fun p : unitInterval × unitInterval => mobiusChange
      (mobiusCore.indexAt (Circle.exp (2 * π * p.1)))
      (mobiusCore.indexAt (Circle.exp (2 * π * p₀.1))) (Circle.exp (2 * π * p.1))
      (if (p.1 : ℝ) ≤ 1 / 2 then p.2 else unitInterval.symm p.2)) p₀
    simp only [indexAt_exp]
    have hc : Continuous fun p : unitInterval × unitInterval => (p.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    rcases lt_trichotomy (p₀.1 : ℝ) (1 / 2) with h | h | h
    · refine continuous_snd.continuousAt.congr ?_
      filter_upwards [(isOpen_lt hc continuous_const).mem_nhds h] with p (hp : (p.1 : ℝ) < 1 / 2)
      rw [decide_eq_false hp.ne, decide_eq_false h.ne, if_pos hp.le, mobiusChange,
        if_pos (.inl rfl)]
    · refine continuous_snd.continuousAt.congr ?_
      have h0 : (0 : ℝ) < p₀.1 := by rw [h]; norm_num
      have h1 : (p₀.1 : ℝ) < 1 := by rw [h]; norm_num
      filter_upwards [(isOpen_lt continuous_const hc).mem_nhds h0,
        (isOpen_lt hc continuous_const).mem_nhds h1] with p (hp0 : (0 : ℝ) < p.1)
          (hp1 : (p.1 : ℝ) < 1)
      have hπ := pi_pos
      rw [decide_eq_true h, mobiusChange]
      rcases lt_trichotomy (p.1 : ℝ) (1 / 2) with hp | hp | hp
      · rw [if_pos hp.le, if_pos (.inr (im_exp _ ▸ sin_pos_of_pos_of_lt_pi (by positivity)
          (by nlinarith)))]
      · rw [if_pos hp.le, if_pos (.inl (decide_eq_true hp))]
      · have hs : ¬ (0 : ℝ) < (Circle.exp (2 * π * p.1) : ℂ).im := by
          rw [im_exp, ← sin_sub_two_pi]
          exact (sin_neg_of_neg_of_neg_pi_lt (by nlinarith) (by nlinarith)).not_gt
        rw [if_neg hp.not_ge, if_neg (not_or.2 ⟨by simpa using hp.ne', hs⟩),
          unitInterval.symm_symm]
    · refine (unitInterval.continuous_symm.comp continuous_snd).continuousAt.congr ?_
      filter_upwards [(isOpen_lt continuous_const hc).mem_nhds h] with p (hp : 1 / 2 < (p.1 : ℝ))
      rw [decide_eq_false hp.ne', decide_eq_false h.ne', if_neg hp.not_ge, mobiusChange,
        if_pos (.inl rfl)]
      rfl

theorem wind_eq_iff (p q : unitInterval × unitInterval) : wind p = wind q ↔
    Circle.exp (2 * π * p.1) = Circle.exp (2 * π * q.1) ∧
      (if (p.1 : ℝ) ≤ 1 / 2 then p.2 else unitInterval.symm p.2) =
        if (q.1 : ℝ) ≤ 1 / 2 then q.2 else unitInterval.symm q.2 := by
  have hi : Function.Injective fun x : Manifold.MobiusBand => (x.proj, (x.2 : unitInterval)) := by
    rintro ⟨x, v⟩ ⟨y, w⟩ h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    rfl
  exact hi.eq_iff.symm.trans Prod.mk_inj

theorem exp_eq_exp_iff (s t : unitInterval) :
    Circle.exp (2 * π * s) = Circle.exp (2 * π * t) ↔ s = t ∨ s = 0 ∧ t = 1 ∨ s = 1 ∧ t = 0 := by
  rw [Circle.exp_eq_exp]
  constructor
  · rintro ⟨m, hm⟩
    have h : (s : ℝ) = t + m := by
      have := pi_ne_zero
      field_simp at hm
      linarith
    have h1 := s.2.1; have h2 := s.2.2; have h3 := t.2.1; have h4 := t.2.2
    have h5 : (-1 : ℝ) ≤ m := by linarith
    have h6 : (m : ℝ) ≤ 1 := by linarith
    have h7 : -1 ≤ m := by exact_mod_cast h5
    have h8 : m ≤ 1 := by exact_mod_cast h6
    obtain rfl | rfl | rfl : m = -1 ∨ m = 0 ∨ m = 1 := by omega
    · push_cast at h
      exact .inr (.inl ⟨Subtype.ext (le_antisymm (by simp; linarith) h1),
        Subtype.ext (le_antisymm h4 (by simp; linarith))⟩)
    · exact .inl (Subtype.ext (by simpa using h))
    · push_cast at h
      exact .inr (.inr ⟨Subtype.ext (le_antisymm h2 (by simp; linarith)),
        Subtype.ext (le_antisymm (by simp; linarith) h3)⟩)
  · rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨0, by simp⟩
    · exact ⟨-1, by simp⟩
    · exact ⟨1, by simp⟩

theorem wind_zero (t : unitInterval) : wind (0, t) = wind (1, unitInterval.symm t) :=
  (wind_eq_iff _ _).2 ⟨(exp_eq_exp_iff _ _).2 (.inr (.inl ⟨rfl, rfl⟩)), by
    rw [if_pos (by simp), if_neg (by norm_num), unitInterval.symm_symm]⟩

theorem mk_eq_of_wind_eq {p q : unitInterval × unitInterval} (h : wind p = wind q) :
    MobiusBand.mk p = MobiusBand.mk q := by
  obtain ⟨s, t⟩ := p
  obtain ⟨s', t'⟩ := q
  obtain ⟨h1, h2⟩ := (wind_eq_iff _ _).1 h
  rcases (exp_eq_exp_iff _ _).1 h1 with h | ⟨h, h'⟩ | ⟨h, h'⟩ <;> dsimp only at h h2
  · subst h
    split_ifs at h2
    · rw [h2]
    · rw [unitInterval.symm_bijective.injective h2]
  · dsimp only at h'
    subst h h'
    rw [if_pos (by simp), if_neg (by norm_num)] at h2
    exact Quot.sound ⟨rfl, by rw [h2, unitInterval.symm_symm]⟩
  · dsimp only at h'
    subst h h'
    rw [if_neg (by norm_num), if_pos (by simp)] at h2
    exact (Quot.sound ⟨rfl, by rw [← h2, unitInterval.symm_symm]⟩ :
      MobiusBand.mk (0, t') = MobiusBand.mk (1, t)).symm

/-- The glued square wound onto the bundle. -/
def toBundle : Published2.MobiusBand → Manifold.MobiusBand :=
  Quot.lift wind fun _ _ ⟨h, h'⟩ => by
    rw [h', ← wind_zero, ← h]

/-- The point of the unit interval that is wound onto a given point of the circle. -/
def angle (z : Circle) : unitInterval :=
  ⟨Int.fract (Complex.arg z / (2 * π)), Int.fract_nonneg _, (Int.fract_lt_one _).le⟩

theorem exp_angle (z : Circle) : Circle.exp (2 * π * angle z) = z := by
  refine Eq.trans ?_ (Circle.exp_arg z)
  refine Circle.exp_eq_exp.2 ⟨-⌊Complex.arg z / (2 * π)⌋, ?_⟩
  have := pi_ne_zero
  simp only [angle, Int.fract]
  push_cast
  field_simp
  ring

theorem isHomeomorph_toBundle : IsHomeomorph toBundle := by
  have : CompactSpace Published2.MobiusBand := Quot.compactSpace
  have : T2Space Manifold.MobiusBand :=
    FurtherTheory.VectorBundleCharts.t2Space_totalSpace unitInterval mobiusCore.Fiber
  refine isHomeomorph_iff_continuous_bijective.2
    ⟨continuous_quot_lift _ continuous_wind, ?_, fun x => ?_⟩
  · rintro ⟨p⟩ ⟨q⟩ h
    exact mk_eq_of_wind_eq h
  · obtain ⟨z, v⟩ := x
    obtain ⟨s, rfl⟩ : ∃ s : unitInterval, Circle.exp (2 * π * s) = z := ⟨angle z, exp_angle z⟩
    by_cases hs : (s : ℝ) ≤ 1 / 2
    · exact ⟨MobiusBand.mk (s, v), congrArg (TotalSpace.mk _) (if_pos hs)⟩
    · exact ⟨MobiusBand.mk (s, unitInterval.symm v),
        congrArg (TotalSpace.mk _) ((if_neg hs).trans (unitInterval.symm_symm v))⟩

/-- **The Möbius band.** The square with two edges glued by a half turn is homeomorphic to the
twisted bundle of intervals over the circle. -/
def homeomorph : Published2.MobiusBand ≃ₜ Manifold.MobiusBand :=
  isHomeomorph_toBundle.homeomorph toBundle

/-- **The projections onto the circle agree** at every point of the Möbius band. -/
theorem proj_homeomorph (x : Published2.MobiusBand) : (homeomorph x).proj = x.proj := by
  obtain ⟨p⟩ := x
  rfl

/-- **The core circles agree**, point by point. -/
theorem homeomorph_core (z : Circle) :
    homeomorph (MobiusBand.core z) = Manifold.MobiusBand.core z := by
  refine (congrArg (TotalSpace.mk _) ?_).trans
    (congrArg (fun z => Manifold.MobiusBand.core z) (exp_angle z))
  by_cases h : (angle z : ℝ) ≤ 1 / 2
  · exact if_pos h
  · exact (if_neg h).trans (Subtype.ext (by norm_num))

end Published2.Links.MobiusBand

end
