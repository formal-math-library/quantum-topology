/-
The two families of links of a sweep and of the opposite sweep.
-/
import Canon.Lemmas.Lasagna.DiffeoIsotopy.FamilyIsotopy
import Canon.Lemmas.Lasagna.CableBraid.Slide.PassageParity
import Canon.Lemmas.FurtherProofs.LasagnaBraid.Proofs.SweepTwins

/-!
# The links of a sweep

The links of a fine sweep form a smooth family.  Outside the finitely many times of the contacts
and of the passages they have regular projections; those of the opposite sweep have the same
projections, so the two families have the same regular times.

## Main definitions

* `FurtherProofs.LasagnaBraid.sweepLink`: the link of a sweep at a time.
* `FurtherProofs.LasagnaBraid.eventTimes`: the contacts and the passages.

## Main results

* `FurtherProofs.LasagnaBraid.isLinkFamily_sweepLink`: the family is smooth.
* `FurtherProofs.LasagnaBraid.exists_isProjectionOf_sweepLink`: the regular times.
-/

noncomputable section

open FoamCat Knot Set Lasagna.CableBraid
open scoped Manifold ContDiff

namespace FurtherProofs.LasagnaBraid

variable {m n : ℕ} {W : Winding m} {X : Exchange W n} {S : X.Sweep} {η σ γ d : ℝ}

/-- The link of a fine sweep at a time. -/
def sweepLink (h : S.IsFine η σ γ d) (u : ℝ) : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n :=
  (S.winding u).link (isEmbedded_winding h u)

/-- The heights of a sweep depend smoothly on the time and the parameter. -/
theorem contDiff_height_winding (S : X.Sweep) (a : Fin n) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => (S.winding p.1).height a p.2 := by
  have hs : ContDiff ℝ ∞ fun p : ℝ × ℝ => ((X.dir a : ℤ) : ℝ) * p.2 :=
    contDiff_const.mul contDiff_snd
  have ho := Exchange.State.contDiff_offset_family S.state contDiff_const
    S.profile.contDiff_turn a
  exact ((W.contDiff_height _).comp hs).add (Complex.imCLM.contDiff.comp
    (ho.comp (f := fun p : ℝ × ℝ => (p.1, ((X.dir a : ℤ) : ℝ) * p.2)) (contDiff_fst.prodMk hs)))

/-- **The links of a sweep form a smooth family.** -/
theorem isLinkFamily_sweepLink (h : S.IsFine η σ γ d) : Link.IsLinkFamily (sweepLink h) := by
  intro i
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, contMDiff_iff_contDiff]
  have ha : ContDiff ℝ ∞ fun p : ℝ × ℝ => ((S.winding 0).turns i : ℝ) * p.2 :=
    contDiff_const.mul contDiff_snd
  refine (show ContDiff ℝ ∞ fun p : ℝ × ℝ => (S.winding p.1).curve i p.2 from ?_)
  rw [contDiff_euclidean]
  intro k
  fin_cases k
  · simpa [Winding.curve, Braid.ClosedBraid.cyl, congrFun (S.turns_winding _) i] using
      (S.contDiff_radius i).mul (Real.contDiff_cos.comp ha)
  · simpa [Winding.curve, Braid.ClosedBraid.cyl, congrFun (S.turns_winding _) i] using
      (S.contDiff_radius i).mul (Real.contDiff_sin.comp ha)
  · simpa [Winding.curve, Braid.ClosedBraid.cyl] using contDiff_height_winding S i

/-- The times of the contacts and of the passages. -/
def eventTimes (h : S.IsFine η σ γ d) : Finset ℝ :=
  (h.finite_passages.union ((show {u : ℝ | |S.profile.level u| = 1}.Finite by
    obtain ⟨ub, ud, -, -, -, -, -, heq, -⟩ := S.profile.exists_contacts
    exact heq ▸ Set.toFinite _))).toFinset

/-- A time is an event time at a contact or at a passage. -/
theorem mem_eventTimes {h : S.IsFine η σ γ d} {u : ℝ} :
    u ∈ eventTimes h ↔ (∃ k υ, S.IsPassage η u k υ) ∨ |S.profile.level u| = 1 := by
  simp [eventTimes]

/-- **Off the events the projection is regular.** -/
theorem exists_isProjectionOf_sweepLink (h : S.IsFine η σ γ d) {u : ℝ} (hu : u ∉ eventTimes h) :
    ∃ D : Diagram.PlaneDiagram n, D.IsProjectionOf (sweepLink h u) := by
  rw [mem_eventTimes, not_or, not_exists] at hu
  exact (Winding.exists_isProjectionOf_link_iff _ (isEmbedded_winding h u)).2
    (Exchange.Sweep.isGeneric h hu.2 fun k υ => fun hp => hu.1 k ⟨υ, hp⟩)

end FurtherProofs.LasagnaBraid

end
