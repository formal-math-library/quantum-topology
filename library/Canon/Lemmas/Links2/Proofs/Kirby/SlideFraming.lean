import Canon.Bridge.Proofs.Export.FiniteType.FramedClosure
import Canon.Kirby.SlideFraming
import Canon.Other.Proofs.Lemmas.FiniteType.YClasses.BraidCalculus.Meridian
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Universal.SplitSlide

/-!
# Framings after a handle slide of a closed braid

`Canon.BraidGroup.slideFraming X u φ` gives one number for each position of a braid whose last
strand runs along a loop around the others.  Officially the framings after a handle slide are given
for the components of a framed link.

## Main results

* `Published2.Links.SlideFraming.slideFraming_eq`: on the closure of the braid, with the framing
  numbers `φ`, the numbers `slideFraming X u φ` are the official framings after the component of the
  last position of `X` has been slid over that of the last strand.
-/

open scoped Manifold

namespace Published2.Links.SlideFraming

open Canon.BraidGroup

variable {n m : ℕ} {X : Canon.BraidGroup (n + 1)} {u : FreeGroup (Fin n)}
  {β : Braid.BraidGroup (n + 2)} {g : Fin (n + 2) → Fin m}
  {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}

/-- The positions of the braid `X`, with one more strand that runs along the loop `u`, lie on the
same component of the closure as the last position of `X` exactly when they do so for `X`. -/
theorem apply_eq_iff (hβ : Bridge.Braid.groupEquiv (n + 2) β =
      Canon.BraidGroup.inclusion (n + 1).le_succ X * outerLoop n u)
    (h : Export.IsBraidClosureThrough β g L.toLink) (p : Fin (n + 1)) :
    g p.castSucc = g (Fin.last n).castSucc ↔ (toPerm X).SameCycle (Fin.last n) p := by
  rw [eq_comm, h.apply_eq_iff, hβ, map_mul, toPerm_outerLoop, mul_one, sameCycle_inclusion_castSucc]

/-- The last strand is a component of its own. -/
theorem apply_castSucc_ne (hβ : Bridge.Braid.groupEquiv (n + 2) β =
      Canon.BraidGroup.inclusion (n + 1).le_succ X * outerLoop n u)
    (h : Export.IsBraidClosureThrough β g L.toLink) (p : Fin (n + 1)) :
    g p.castSucc ≠ g (Fin.last (n + 1)) := by
  rw [Ne, h.apply_eq_iff, hβ, map_mul, toPerm_outerLoop, mul_one]
  exact not_sameCycle_inclusion_last X p

/-- The linking number of the component of the last position of `X` with that of the last strand is
the exponent sum of the loop at the strands of the first. -/
theorem sphereLinkingNumber_eq (hβ : Bridge.Braid.groupEquiv (n + 2) β =
      Canon.BraidGroup.inclusion (n + 1).le_succ X * outerLoop n u)
    (h : Export.IsBraidClosureThrough β g L.toLink) :
    L.toLink.sphereLinkingNumber (g (Fin.last n).castSucc) (g (Fin.last (n + 1))) =
      (loopWinding X u).toAdd := by
  have hne := apply_castSucc_ne hβ h
  have hperm : g ∘ toPerm (Canon.BraidGroup.inclusion (n + 1).le_succ X) = g := funext fun p => by
    rw [Function.comp_apply, h.apply_eq_iff, hβ, map_mul, toPerm_outerLoop, mul_one,
      Equiv.Perm.sameCycle_apply_left]
  have h1 := h.crossingCount_eq (hne (Fin.last n))
  rw [hβ, crossingCount_mul, hperm, crossingCount_inclusion,
    crossingCount_eq_zero_of_forall_ne X (g ∘ Fin.castSucc) (Sym2.mem_mk_right _ _) hne,
    crossingCount_outerLoop g _ (loopWinding X) (fun i => ?_), zero_add] at h1
  · exact (mul_left_cancel₀ two_ne_zero h1).symm
  · rw [loopWinding, FreeGroup.lift_apply_of, toAdd_ofAdd, pairIndicator]
    simp only [← apply_eq_iff hβ h, Sym2.congr_left]

/-- **The framings after a slide.**  Let `L` be a framed link whose link is the closure of the
braid `X` with one more strand along the loop `u`, the component through the position `p` being
`g p`.  Sliding the component of the last position of `X` over that of the last strand gives the
framings of `Canon.BraidGroup.slideFraming`. -/
theorem slideFraming_eq (hβ : Bridge.Braid.groupEquiv (n + 2) β =
      Canon.BraidGroup.inclusion (n + 1).le_succ X * outerLoop n u)
    (h : Export.IsBraidClosureThrough β g L.toLink) :
    slideFraming X u (L.framing ∘ g) =
      Kirby.slideFraming L (g (Fin.last n).castSucc) (g (Fin.last (n + 1))) ∘ g := by
  funext p
  induction p using Fin.lastCases with
  | last =>
    rw [slideFraming, Fin.lastCases_last, Function.comp_apply, Function.comp_apply,
      Kirby.slideFraming, if_neg (apply_castSucc_ne hβ h _),
      Function.update_of_ne (apply_castSucc_ne hβ h _).symm]
  | cast p =>
    rw [slideFraming, Fin.lastCases_castSucc]
    simp only [Function.comp_apply, Kirby.slideFraming, if_neg (apply_castSucc_ne hβ h _)]
    by_cases hp : g p.castSucc = g (Fin.last n).castSucc
    · rw [if_pos ((apply_eq_iff hβ h p).1 hp), hp, Function.update_self,
        sphereLinkingNumber_eq hβ h, add_assoc]
    · rw [if_neg (mt (apply_eq_iff hβ h p).2 hp), Function.update_of_ne hp, add_zero]

end Published2.Links.SlideFraming
