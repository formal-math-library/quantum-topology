/-
The orientation of a bordered manifold is fixed by its parametrisation.
-/
import Canon.BorderedFloer.BorderedManifold
import Canon.Lemmas.BorderedFloer.DiagramExistence.BoundarySign
import Canon.Lemmas.Manifold.Orientation.Basic

/-!
# The orientation of a bordered manifold

A connected manifold has two orientations, and a parametrisation of the boundary preserves only
one of them: a small loop about the centre has one winding number.  So two diagrams of one
parametrised manifold represent the same oriented manifold.

## Main results

* `FloerTheory.BorderedUniqueness.orientation_eq_of_isBorderedManifold`: the orientation is unique.
-/

open scoped Manifold ContDiff Real
open Set Complex BorderedFloer BorderedFloer.PointedMatchedCircle

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {k : ℕ} {Z : PointedMatchedCircle k} {Y : Type*} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanHalfSpace 3) Y] [IsManifold (𝓡∂ 3) ∞ Y]

/-- **A parametrisation of the boundary preserves one orientation only.** -/
theorem orientation_eq_of_isBorderedManifold {o o' : Manifold.Orientation (𝓡∂ 3) Y}
    {φ : Z.Surface → Y} (h : IsBorderedManifold Z o φ) (h' : IsBorderedManifold Z o' φ) :
    o = o' := by
  have := h.connectedSpace
  refine (Manifold.Orientation.eq_or_eq_neg o o').resolve_right fun he => ?_
  obtain ⟨b, ε, hb, hε, δ, hδ, hwind⟩ := h.orientation
  obtain ⟨b', ε', hb', hε', δ', hδ', hwind'⟩ := h'.orientation
  obtain rfl : b = b' := Module.Basis.eq_of_apply_eq fun i => by
    obtain ⟨j, rfl⟩ : ∃ j : Fin 3, j.cast finrank_euclideanSpace_fin.symm = i :=
      ⟨i.cast finrank_euclideanSpace_fin, by simp⟩
    exact (hb j).trans (hb' j).symm
  obtain ⟨r, hr⟩ : ∃ r, r ∈ Ioo 0 (min δ δ') := nonempty_Ioo.2 (lt_min hδ hδ')
  obtain ⟨-, θ, hθ, hθ1, hθv⟩ := hwind r ⟨hr.1, hr.2.trans_le (min_le_left _ _)⟩
  obtain ⟨-, θ', hθ', hθ1', hθv'⟩ := hwind' r ⟨hr.1, hr.2.trans_le (min_le_right _ _)⟩
  have hsame : θ 1 - θ 0 = θ' 1 - θ' 0 := by
    refine sub_eq_sub_of_exp_eq hθ.continuousOn hθ'.continuousOn fun t ht => ?_
    obtain ⟨hne, e⟩ := hθv t ht
    obtain ⟨-, e'⟩ := hθv' t ht
    refine Subtype.ext ?_
    rw [Circle.coe_exp, Circle.coe_exp]
    exact mul_left_cancel₀ (by simpa using hne) (e.symm.trans e')
  have hεε : ε = ε' := by
    rw [hθ1, hθ1'] at hsame
    exact Units.ext (by exact_mod_cast mul_right_cancel₀ Real.two_pi_pos.ne' hsame)
  subst hεε
  rcases Manifold.Orientation.toFun_eq_or_eq_neg o o' (φ (Surface.polar Z 0 0)) with e | e
  · have hx := congrArg (fun q : Manifold.Orientation (𝓡∂ 3) Y => q.toFun (φ (Surface.polar Z 0 0))) he
    exact Module.Ray.ne_neg_self _ (e.symm.trans hx)
  · rcases Int.units_eq_one_or ε with h1 | h1
    · exact Module.Ray.ne_neg_self _ ((hε'.1 h1).symm.trans ((hε.1 h1).trans e))
    · have h1' : ε ≠ 1 := by subst h1; decide
      rcases Module.Basis.orientation_eq_or_eq_neg b (o'.toFun (φ (Surface.polar Z 0 0))) with g | g
      · exact h1' (hε'.2 g.symm)
      · exact h1' (hε.2 ((neg_neg _).symm.trans ((congrArg Neg.neg g.symm).trans e.symm)))

end FloerTheory.BorderedUniqueness

end
