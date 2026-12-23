/-
Drawings of the strands of ribbon tangles in the plane.
-/
import Canon.Lemmas.Analysis.Seeley.Segment
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.PlanePerturbation
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.SweepCurve
import Canon.Published2.PlaneDrawing.Morse

/-!
# The projections of ribbon tangles

The strands of a ribbon tangle are drawn by projecting them to the plane of the first two
coordinates, the second of which is the height.  The arcs are curves on `[0, 1]`, and the notions of
`Published2.PlaneDrawing` take velocities of curves on the line, so the projected arcs are prolonged
smoothly.  How this is done does not matter.

## Main definitions and results

* `Published2.Links.PlaneDrawing.Draws`: a family of plane curves draws the strands of a tangle.
* `Published2.Links.PlaneDrawing.exists_draws`: every tangle has such a drawing.
* `Published2.Links.PlaneDrawing.Draws.isRegularProjection_iff`: regular projections are immersed
  drawings.
* `Published2.Links.PlaneDrawing.Draws.isDoublePoint_iff`: the double points agree.
-/

open Set
open scoped ContDiff

namespace Published2.Links.PlaneDrawing

open Canon Canon.Skein.RibbonTangle

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {G : Tangle κ Coupon} {c : G.Strand → ℝ → ℝ × ℝ}

variable (G c) in
/-- The plane curves `c` **draw** the strands of the tangle `G`: they are smooth, and at the
parameters of the strands they are the projections of their points. -/
structure Draws : Prop where
  smooth : ∀ e, ContDiff ℝ ∞ (c e)
  eq_planePart : ∀ e, ∀ t ∈ G.domain e, c e t = planePart (G.curve e t)

/-- Every tangle has a drawing. -/
theorem exists_draws (G : Tangle κ Coupon) : ∃ c, Draws G c := by
  suffices ∀ e, ∃ g : ℝ → ℝ × ℝ, ContDiff ℝ ∞ g ∧ ∀ t ∈ G.domain e, g t = planePart (G.curve e t) by
    choose c h h' using this
    exact ⟨c, h, h'⟩
  intro e
  have h := planePart.contDiff.comp_contDiffOn (contDiffOn_curve G e)
  rcases e with i | i
  · exact ⟨_, contDiffOn_univ.1 h, fun _ _ => rfl⟩
  · obtain ⟨x, hx, hx'⟩ := Skein.KRel.exists_contDiff_extension_Icc zero_lt_one h.fst
    obtain ⟨y, hy, hy'⟩ := Skein.KRel.exists_contDiff_extension_Icc zero_lt_one h.snd
    exact ⟨_, hx.prodMk hy, fun t ht => Prod.ext (hx' t ht) (hy' t ht)⟩

namespace Draws

variable (h : Draws G c)

include h

/-- The velocities of a drawing are the projections of those of the strands. -/
theorem deriv_eq {e : G.Strand} {t : ℝ} (ht : t ∈ G.domain e) :
    deriv (c e) t = planePart (speed G e t) := by
  have h1 := ((h.smooth e).differentiable (by simp) t).derivWithin (uniqueDiffOn_domain G e t ht)
  have h2 := planePart.hasFDerivAt.comp_hasDerivWithinAt t (hasDerivWithinAt_curve G e ht)
  rw [← h1, derivWithin_congr (h.eq_planePart e) (h.eq_planePart e t ht)]
  exact h2.derivWithin (uniqueDiffOn_domain G e t ht)

/-- **Regular projections are immersed drawings.** -/
theorem isRegularProjection_iff :
    IsRegularProjection G ↔ Published2.PlaneDrawing.IsImmersed (paramSet G) c := by
  have key {e : G.Strand} {t : ℝ} (ht : t ∈ G.domain e) :
      speed G e t 0 ≠ 0 ∨ speed G e t 1 ≠ 0 ↔ deriv (c e) t ≠ 0 := by
    rw [h.deriv_eq ht, ← not_and_or, planePart_apply]
    exact not_congr Prod.mk_eq_zero.symm
  refine ⟨fun hG e t ht => (key (paramSet_subset G e ht)).1 (hG e t (paramSet_subset G e ht)),
    fun hc e t ht => ?_⟩
  obtain ⟨t₀, ht₀, -, -, hs, -⟩ := exists_paramSet G e ht
  exact hs ▸ (key (paramSet_subset G e ht₀)).2 (hc e t₀ ht₀)

/-- **Double points of the projection are those of the drawing.** -/
theorem isDoublePoint_iff {a b : G.Strand × ℝ} :
    IsDoublePoint G a b ↔ Published2.PlaneDrawing.IsDoublePoint (paramSet G) c a b := by
  refine and_congr_right fun ha => and_congr_right fun hb => and_congr_right fun _ => ?_
  rw [h.eq_planePart _ _ (paramSet_subset G _ ha), h.eq_planePart _ _ (paramSet_subset G _ hb),
    planePart_apply, planePart_apply, Prod.mk_inj]

end Draws

end Published2.Links.PlaneDrawing
