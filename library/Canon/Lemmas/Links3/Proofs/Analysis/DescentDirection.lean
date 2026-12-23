/-
Directions of descent of a function on a manifold.
-/
import Canon.Lemmas.Riemannian.Surgery.OpenPositive.Descent
import Canon.Published3.Analysis.ClarkeDerivative

/-!
# Directions of descent

The proofs on open manifolds of positive curvature ask of a direction of descent that small steps in
directions near it lower the function at a definite rate.  This means that Clarke's derivative is
negative.

## Main results

* `Published3.Links.isDescentAt_iff`
-/

open Filter
open scoped Manifold Topology

namespace Published3.Links

/-- A tangent vector is a direction of descent in the proofs exactly when Clarke's generalised
directional derivative is negative. -/
theorem isDescentAt_iff {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace M]
    [ChartedSpace E M] (f : M → ℝ) (z : M) (V : TangentSpace 𝓘(ℝ, E) z) :
    Descent.IsDescentAt f z V ↔ IsDescentDirection f z V := by
  have hpos : ∀ᶠ q : (E × ℝ) × E in (𝓝 (chartAt E z z) ×ˢ 𝓝[>] 0) ×ˢ 𝓝 V, 0 < q.1.2 :=
    (tendsto_snd.comp tendsto_fst).eventually self_mem_nhdsWithin
  constructor
  · rintro ⟨c, hc, h⟩
    refine (limsup_le_of_le (a := ((-c : ℝ) : EReal)) (by isBoundedDefault) ?_).trans_lt
      (EReal.coe_neg'.2 (neg_neg_of_pos hc))
    filter_upwards [h, hpos] with q hq ht
    rw [EReal.coe_le_coe_iff, div_le_iff₀ ht]
    simp only [Function.comp_apply]
    linarith
  · intro h
    obtain ⟨c, hc, hc'⟩ := EReal.lt_iff_exists_real_btwn.1 h
    refine ⟨-c, neg_pos.2 (EReal.coe_neg'.1 hc'), ?_⟩
    filter_upwards [eventually_lt_of_limsup_lt hc, hpos] with q hq ht
    rw [EReal.coe_lt_coe_iff, div_lt_iff₀ ht] at hq
    simp only [Function.comp_apply] at hq
    linarith

end Published3.Links
