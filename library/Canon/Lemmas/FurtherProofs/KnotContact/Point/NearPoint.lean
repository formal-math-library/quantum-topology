/-
A point near a straight piece of a knot.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.Ends
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.Lines
import Canon.Lemmas.FurtherProofs.KnotContact.Point.Feet
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# A point near a knot

The chords between a knot and a near point that go to the nearest point of the knot and back are the
shortest ones.  If the knot has no curvature there, they have the lowest degrees.

## Main results

* `KnotContact.exists_nearPoint`
-/

open Set Topology
open scoped RealInnerProductSpace

noncomputable section

namespace KnotContact

variable {K : SpaceKnot}

/-- The distance of the ends of a chord. -/
private theorem norm_finish_sub_start {p : Space} (c : LinkChord K p) :
    ‖c.finish.1 - c.start.1‖ = c.length := by
  rw [show c.finish.1 - c.start.1 = c.length • c.start.2 from add_sub_cancel_left _ _, norm_smul,
    c.norm_start, mul_one, Real.norm_of_nonneg c.length_pos.le]

/-- **A point near a knot**, with the shortest chords to the knot and back. -/
theorem exists_nearPoint (h : HasMorseChords K) (hl : HasSimpleLines (unitConormal K))
    {s₀ : ℝ} {U : Set Space} (hU : U ∈ 𝓝 (K 0 s₀))
    (hK : ∀ s, K 0 s ∈ U → ∃ l : ℝ, deriv (deriv (K 0)) s = l • deriv (K 0) s) :
    ∃ (p : Space) (a b : LinkChord K p) (s : ℝ), p ∈ U ∧ K 0 s ∈ U ∧
      HasMorseLinkChords K p ∧ HasSimpleLines (unitConormal K ∪ unitFibre p) ∧
      (a.IsToKnot ∧ a.degree = 0 ∧ a.finish.1 = K 0 s) ∧
      (b.IsFromKnot ∧ b.degree = 1 ∧ b.start.1 = K 0 s) ∧
      (∀ d : LinkChord K p, a.length ≤ d.length ∧ b.length ≤ d.length) ∧
      ∀ d : LinkChord K p, d.IsPure → a.length + b.length < d.length := by
  have := h.finite_reebChord
  obtain ⟨ℓ, hℓ, hℓ'⟩ := Knot.Perturbation.exists_pos_le_of_finite (fun c : ReebChord K => c.length)
    fun c => c.length_pos
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 hU
  have hr : 0 < min (ε / 2) (ℓ / 2) := by positivity
  obtain ⟨p, hp, hnd, hlp⟩ := exists_point_hasMorseLinkChords h hl Metric.isOpen_ball
    ⟨_, Metric.mem_ball_self (x := K 0 s₀) hr⟩
  -- the nearest point of the knot
  obtain ⟨_, ⟨s, rfl⟩, hs⟩ := ((K.periodic 0).compact_of_continuous (by positivity)
    (K.contDiff 0).continuous).exists_isMinOn (f := fun q => ‖q - p‖ ^ 2) (range_nonempty _)
      (by fun_prop)
  replace hs (t : ℝ) : ‖K 0 s - p‖ ≤ ‖K 0 t - p‖ :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (hs (mem_range_self t))
  have hd := (((K.contDiff 0).differentiable (by simp) s).hasDerivAt.sub_const p).norm_sq
  have h0 : ⟪K 0 s - p, deriv (K 0) s⟫ = 0 := by
    have h1 : IsLocalMin (fun t => ‖K 0 t - p‖ ^ 2) s :=
      Filter.Eventually.of_forall fun t => pow_le_pow_left₀ (norm_nonneg _) (hs t) 2
    simpa using h1.hasDerivAt_eq_zero hd
  have hsp : ‖K 0 s - p‖ < min (ε / 2) (ℓ / 2) :=
    (hs s₀).trans_lt (by rwa [norm_sub_rev, ← dist_eq_norm])
  rw [Metric.mem_ball, dist_eq_norm] at hp
  have hpr := hp.trans_le (min_le_left _ _)
  have hsU : K 0 s ∈ U := hεU (by
    rw [Metric.mem_ball, dist_eq_norm, ← sub_add_sub_cancel _ p]
    linarith [norm_add_le (K 0 s - p) (p - K 0 s₀), hsp.trans_le (min_le_left _ _)])
  obtain ⟨⟨a, ha, ha'⟩, b, hb, hb'⟩ := exists_linkChord (hnd.notMem s) h0
  have hto {d : LinkChord K p} (hd : d.IsToKnot) {t : ℝ} (ht : K 0 t = d.finish.1) :
      d.length = ‖K 0 t - p‖ := by
    rw [← norm_finish_sub_start, ht, hd.1.1]
  have hfrom {d : LinkChord K p} (hd : d.IsFromKnot) {t : ℝ} (ht : K 0 t = d.start.1) :
      d.length = ‖K 0 t - p‖ := by
    rw [← norm_finish_sub_start, ht, norm_sub_rev, hd.2.1]
  have hpos : ¬ footHessian K p (K 0 s) < 0 := by
    obtain ⟨l, hl⟩ := hK s hsU
    rw [footHessian, (deriv_parameter K s).1, (deriv_parameter K s).2, hl, real_inner_smul_right,
      h0, mul_zero, add_zero]
    exact real_inner_self_nonneg.not_gt
  have hab : a.length + b.length < ℓ := by
    rw [hto ha ha'.symm, hfrom hb hb'.symm]
    linarith [hsp.trans_le (min_le_right _ _)]
  have hpure (d : LinkChord K p) (hd : d.IsPure) : a.length + b.length < d.length :=
    hab.trans_le (hℓ' (d.toReebChord hd))
  refine ⟨p, a, b, s, hεU ?_, hsU, hnd, hlp, ⟨ha, ?_, ha'⟩, ⟨hb, ?_, hb'⟩, fun d => ?_, hpure⟩
  · rw [Metric.mem_ball, dist_eq_norm]
    linarith
  · obtain ⟨t, ht, -, h1⟩ := ha.exists_parameter hnd.notMem
    rw [h1, ht, ha', if_neg hpos]
  · obtain ⟨t, ht, -, h1⟩ := hb.exists_parameter hnd.notMem
    rw [h1, ht, hb', if_neg hpos]
  · rw [hto ha ha'.symm, hfrom hb hb'.symm, and_self]
    obtain hd | hd | hd := d.isPure_or
    · have h1 := hpure d hd
      rw [hto ha ha'.symm] at h1
      linarith [b.length_pos]
    · obtain ⟨t, ht, -⟩ := hd.exists_parameter hnd.notMem
      exact (hs t).trans_eq (hto hd ht).symm
    · obtain ⟨t, ht, -⟩ := hd.exists_parameter hnd.notMem
      exact (hs t).trans_eq (hfrom hd ht).symm

end KnotContact

end
