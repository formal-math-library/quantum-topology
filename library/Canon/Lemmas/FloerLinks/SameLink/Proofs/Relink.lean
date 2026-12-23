/-
A diagram drawn on one parametrization of an oriented link is drawn on every other.
-/
import Canon.Bridge.Proofs.Knot.Movie.Exist.Holds
import Canon.FoamCategories.Lasagna.DrawnLink
import Canon.Lemmas.Knot.IntervalLift

/-!
# Drawings and parametrizations

When the product of one drawn link has the same positive frames as a cobordism to a second one,
the two links are one oriented link with two parametrizations, and the diagram of the second is
drawn on the first.

## Main results

* `FloerLinks.SameLink.draws_of_sameFrames`: the statement.
-/

open Set FoamCat Knot
open scoped Manifold ContDiff

noncomputable section

namespace FloerLinks.SameLink

/-- The diagram of a drawn link is drawn on every link that has the same product. -/
theorem draws_of_sameFrames {X X' : DrawnLink} {T : LinkCobordism X.link X'.link}
    (hT : (LinkCobordism.cylinder X.link).SameFrames T) :
    Draws X'.diagram X.link X'.chart := by
  obtain ⟨hψ, -, comp, u, hu, hjoin, hall, hover⟩ := X'.draws
  have hL := (LinkCobordism.cylinder X.link).toSlab.slice_one
  have hL' := (hT.isSliceAt_iff ⟨zero_le_one, le_rfl⟩).2 T.toSlab.slice_one
  have himg : X'.link.carrier = X.link.carrier := by
    rw [← Link.image_toPeriodOne X'.link, ← Link.image_toPeriodOne X.link]
    exact hL'.1.symm.trans hL.1
  -- at a common point the two links run the same way
  have hdir : ∀ (j : Fin X'.numComponents) (i : Fin X.numComponents) (r t : ℝ),
      X.link i r = X'.link j t →
      ∃ c : ℝ, 0 < c ∧ deriv (X.link i) r = c • deriv (X'.link j) t := by
    intro j i r t he
    have hp : (2 * Real.pi) ≠ 0 := by positivity
    obtain ⟨c, hc, hd⟩ := Canon.LinkCobordism.IsSliceAt.exists_pos_smul hL' hL (i := j) (j := i)
      (r := t / (2 * Real.pi)) (s := r / (2 * Real.pi))
      (show X.link i (2 * Real.pi * (r / (2 * Real.pi))) =
        X'.link j (2 * Real.pi * (t / (2 * Real.pi))) by
          rw [mul_div_cancel₀ r hp, mul_div_cancel₀ t hp]; exact he)
    change deriv (fun x => X.link i (2 * Real.pi * x)) _ =
      c • deriv (fun x => X'.link j (2 * Real.pi * x)) _ at hd
    rw [Link.deriv_curve_comp_const_mul, Link.deriv_curve_comp_const_mul,
      mul_div_cancel₀ r hp, mul_div_cancel₀ t hp, smul_comm c] at hd
    exact ⟨c, hc, smul_right_injective _ hp hd⟩
  have hlift : ∀ e, ∃ (i : Fin X.numComponents) (ψ : ℝ → ℝ), Continuous ψ ∧
      (∀ t ∈ Icc (u e 0) (u e 1), X'.link (comp e) t = X.link i (ψ t)) ∧
      StrictMonoOn ψ (Icc (u e 0) (u e 1)) := by
    intro e
    obtain ⟨i, ψ, hψ, hval, hmono⟩ := X.link.exists_monotone_lift_Icc
      (α := X'.link (comp e)) (X'.link.contDiff _)
      ((hu e).2.1 (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_lt_one).le
      (fun t _ => himg ▸ mem_iUnion.2 ⟨comp e, t, rfl⟩) false
      (fun t _ i r he => by simpa using hdir (comp e) i r t he)
    exact ⟨i, ψ, hψ, hval, by simpa using hmono⟩
  choose I ψ hψc hval hmono using hlift
  have hmem : ∀ e, MapsTo (u e) (Icc (0 : ℝ) 1) (Icc (u e 0) (u e 1)) := fun e s hs =>
    ⟨(hu e).2.1.monotoneOn (left_mem_Icc.2 zero_le_one) hs hs.1,
      (hu e).2.1.monotoneOn hs (right_mem_Icc.2 zero_le_one) hs.2⟩
  have hpt : ∀ e, ∀ s ∈ Icc (0 : ℝ) 1,
      X.link (I e) (ψ e (u e s)) = X'.link (comp e) (u e s) := fun e s hs =>
    (hval e _ (hmem e hs)).symm
  refine ⟨hψ, X.draws.2.1, I, fun e s => ψ e (u e s), fun e => ⟨?_, ?_, fun s hs => ?_⟩, ?_, ?_,
    fun c s hs s' hs' he => ?_⟩
  · exact (hψc e).comp_continuousOn (hu e).1
  · exact (hmono e).comp (hu e).2.1 (hmem e)
  · rw [hpt e s hs]
    exact (hu e).2.2 s hs
  · intro e e' he
    rw [hpt e' 0 (left_mem_Icc.2 zero_le_one), hpt e 1 (right_mem_Icc.2 zero_le_one)]
    exact hjoin e e' he
  · intro i θ
    obtain ⟨j, t, hjt⟩ := mem_iUnion.1 (himg ▸ mem_iUnion.2 ⟨i, θ, rfl⟩ :
      X.link i θ ∈ X'.link.carrier)
    obtain ⟨e, s, hs, he⟩ := hall j t
    exact ⟨e, s, hs, by rw [hpt e s hs, ← he, ← hjt]⟩
  · rw [hpt _ s hs, hpt _ s' hs']
    exact hover c s hs s' hs' he

end FloerLinks.SameLink
