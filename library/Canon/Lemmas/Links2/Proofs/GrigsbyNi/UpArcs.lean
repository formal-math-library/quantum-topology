import Canon.Lemmas.FloerLinks.GrigsbyNi.UpArcs

/-!
# Upward arcs and balanced tangles

Systems of upward arcs of the cylinder are the arcs of the balanced tangles that are oriented
upwards and have no closed components. Such a tangle is a braid exactly when its arcs are rising.

## Main results

* `Published2.Links.GrigsbyNi.isUpSystem_iff`
* `Published2.Links.GrigsbyNi.isBraid_iff_isRising`
-/

open Set
open Knot (BalancedTangle)
open FloerLinks.GrigsbyNi (IsUpSystem IsRising isUpSystem_arc)

namespace Published2.Links.GrigsbyNi

variable {n : ℕ}

/-- **Systems of upward arcs and upward oriented tangles agree.** Curves `a i` form a system of
upward arcs in the sense of `FloerLinks.GrigsbyNi.IsUpSystem` exactly when they are the arcs of a
balanced tangle without closed components that is upward oriented in the sense of
`Knot.BalancedTangle.IsUpwardOriented`. -/
theorem isUpSystem_iff {a : Fin n → ℝ → ℂ × ℝ} :
    IsUpSystem a ↔ ∃ T : BalancedTangle n 0, T.arc = a ∧ T.IsUpwardOriented :=
  ⟨fun h => ⟨h.tangle, rfl, fun i => ⟨(h.arc i).zero.2, (h.arc i).one.2⟩⟩,
    fun ⟨T, h, hT⟩ => h ▸ isUpSystem_arc T hT⟩

/-- **Rising arcs and braids agree.** An upward oriented balanced tangle without closed components
is a braid in the sense of `Knot.BalancedTangle.IsBraid` exactly when all its arcs are rising in the
sense of `FloerLinks.GrigsbyNi.IsRising`. -/
theorem isBraid_iff_isRising {T : BalancedTangle n 0} (hT : T.IsUpwardOriented) :
    T.IsBraid ↔ ∀ i, IsRising (T.arc i) := by
  constructor
  · intro h i
    have hd : ∀ t, HasDerivAt (fun t => (T.arc i t).2) (deriv (T.arc i) t).2 t := fun t =>
      (ContinuousLinearMap.snd ℝ ℂ ℝ).hasFDerivAt.comp_hasDerivAt t
        ((T.arc_contDiff i).differentiable (by simp) t).hasDerivAt
    refine (hasDerivWithinAt_forall_lt_or_forall_gt_of_forall_ne (convex_Icc (0 : ℝ) 1)
      (fun t _ => (hd t).hasDerivWithinAt) (h.2.1 i)).resolve_left fun hneg => ?_
    have hanti := strictAntiOn_of_deriv_neg (convex_Icc (0 : ℝ) 1)
      (fun t _ => (hd t).continuousAt.continuousWithinAt)
      (fun t ht => by rw [(hd t).deriv]; exact hneg t (interior_subset ht))
      (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_lt_one
    simp only [(hT i).1, (hT i).2] at hanti
    exact hanti.not_gt zero_lt_one
  · intro h
    have hc : (isUpSystem_arc T hT).tangle = T := by
      obtain ⟨arc, circle⟩ := T
      obtain rfl : circle = fun j => j.elim0 := Subsingleton.elim _ _
      rfl
    exact hc ▸ (isUpSystem_arc T hT).isBraid_tangle h

end Published2.Links.GrigsbyNi
