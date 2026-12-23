import Canon.Lemmas.GroupTheory.FreeGroup.CommuteGenerator
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# The fundamental group of the pair of pants

The plane without the points `0` and `1` is covered by a left and a right part, each of which
retracts radially onto a circle around one of the two points, and which meet in a convex strip.

* `FurtherProofs.DInvariant.FreeGroup.eq_one_of_commute_of`,
  `FurtherProofs.DInvariant.FreeGroup.center_eq_bot`: an element of a free group that commutes
  with two different generators is trivial, so the centre of a free group on at least two generators
  is trivial. If the reduced word of the element is not empty, conjugating it by a suitable power
  `±1` of a generator different from its first letter gives a longer reduced word for the same
  element. -/

namespace FurtherProofs.DInvariant.FreeGroup

open _root_.FreeGroup

variable {α : Type*}

variable [DecidableEq α]

/-- In a free group, an element that commutes with two different generators is trivial. -/
theorem eq_one_of_commute_of {x y : α} (hxy : x ≠ y) {w : FreeGroup α} (hx : Commute w (of x))
    (hy : Commute w (of y)) : w = 1 := by
  by_contra hw
  have hne : w.toWord ≠ [] := fun h => hw (toWord_eq_nil_iff.1 h)
  obtain ⟨c, tl, hL⟩ := List.exists_cons_of_ne_nil hne
  obtain ⟨z, hzc, hz⟩ : ∃ z, z ≠ c.1 ∧ Commute w (of z) := by
    by_cases h : x = c.1
    · exact ⟨y, fun h' => hxy (h.trans h'.symm), hy⟩
    · exact ⟨x, h, hx⟩
  obtain ⟨s, hs⟩ : ∃ s : Bool, ∀ d ∈ w.toWord.getLast?, d.1 = z → d.2 = !s := by
    refine ⟨!(w.toWord.getLast hne).2, fun d hd _ => ?_⟩
    rw [List.getLast?_eq_some_getLast hne] at hd
    have hd' : w.toWord.getLast hne = d := by simpa using hd
    rw [hd', Bool.not_not]
  have hred : FreeGroup.IsReduced ((z, s) :: (w.toWord ++ [(z, !s)])) := by
    refine IsReduced.cons_append_singleton isReduced_toWord hne (fun d hd h => ?_) hs
    rw [hL] at hd
    have hd' : c = d := by simpa using hd
    rw [← hd'] at h
    exact absurd h hzc
  have hg : Commute w (mk [(z, s)]) := by
    cases s
    · exact Commute.inv_right hz
    · exact hz
  have hmk : mk ((z, s) :: (w.toWord ++ [(z, !s)])) = w := by
    have h1 : mk ((z, s) :: (w.toWord ++ [(z, !s)])) =
        mk [(z, s)] * mk w.toWord * (mk [(z, s)])⁻¹ := by
      rw [inv_mk, mul_mk, mul_mk]
      rfl
    rw [h1, mk_toWord, ← hg.eq, mul_inv_cancel_right]
  have h2 := congrArg toWord hmk
  rw [toWord_mk, hred.reduce_eq] at h2
  have h3 := congrArg List.length h2
  simp only [List.length_cons, List.length_append, List.length_nil] at h3
  omega

/-- The centre of a free group on at least two generators is trivial. -/
theorem center_eq_bot [Nontrivial α] : Subgroup.center (FreeGroup α) = ⊥ := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne α
  rw [eq_bot_iff]
  intro w hw
  rw [Subgroup.mem_bot]
  exact eq_one_of_commute_of hxy (Subgroup.mem_center_iff.1 hw _).symm
    (Subgroup.mem_center_iff.1 hw _).symm

end FurtherProofs.DInvariant.FreeGroup
