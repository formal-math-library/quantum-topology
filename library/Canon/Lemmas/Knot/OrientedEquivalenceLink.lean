/-
The two forms of the equivalence of oriented knots: circle maps and periodic curves.
-/
import Canon.Knot.HomeomorphEquivalence
import Canon.Knot.OrientationPreservingEquivalence
import Canon.Lemmas.Topology.CircleOrderIso

/-!
# Oriented knots as circle maps and as periodic curves

A map `k` of the circle gives the closed curve `t ↦ k (exp (i t))`.  A homeomorphism carries `k`
onto `k'` with its orientation exactly when it carries the one curve onto the other up to an
increasing change of parameter.  So for a single component `Knot.HomeomorphEquivalent` and
`Knot.OrientedLinkEquivalent` differ at most in how preserving the orientation of the sphere is
expressed.

## Main results

* `Knot.carriesOrientation_iff_exists_orderIso`
* `Knot.orientedLinkEquivalent_comp_exp_iff`
-/

open scoped Manifold
open Metric

namespace Knot

/-- A homeomorphism carries the oriented circle `k` onto `k'` exactly when it carries the periodic
curve of `k` onto that of `k'` up to an increasing change of parameter. -/
theorem carriesOrientation_iff_exists_orderIso {M : Type*} [TopologicalSpace M] {g : M ≃ₜ M}
    {k k' : Circle → M} :
    CarriesOrientation g k k' ↔ ∃ θ : ℝ ≃o ℝ, (∀ t, θ (t + 2 * Real.pi) = θ t + 2 * Real.pi) ∧
      ∀ t, g (k (Circle.exp t)) = k' (Circle.exp (θ t)) := by
  constructor
  · rintro ⟨φ, hφ, hg⟩
    obtain ⟨θ, hθ, hθφ⟩ := Circle.exists_orderIso_of_homotopic_id φ hφ
    exact ⟨θ, hθ, fun t => by rw [hg, hθφ]⟩
  · rintro ⟨θ, hθ, hg⟩
    refine ⟨Circle.homeomorphOfOrderIso θ hθ, Circle.homotopic_homeomorphOfOrderIso θ hθ,
      fun z => ?_⟩
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    rw [hg, Circle.homeomorphOfOrderIso_exp]

/-- For knots given by circle maps, equivalence of oriented links is being carried, orientations
included, by a homeomorphism that preserves the orientation of the sphere. -/
theorem orientedLinkEquivalent_comp_exp_iff
    {k k' : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    {K K' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    (hK : ∀ t, K 0 t = k (Circle.exp t)) (hK' : ∀ t, K' 0 t = k' (Circle.exp t)) :
    OrientedLinkEquivalent K K' ↔ ∃ g, PreservesSphereOrientation g ∧ CarriesOrientation g k k' := by
  constructor
  · rintro ⟨g, σ, θ, hg, hθ, h⟩
    refine ⟨g, hg, carriesOrientation_iff_exists_orderIso.2 ⟨θ 0, hθ 0, fun t => ?_⟩⟩
    rw [← hK, ← hK', h, Subsingleton.elim (σ 0) 0]
  · rintro ⟨g, hg, hc⟩
    obtain ⟨θ, hθ, h⟩ := carriesOrientation_iff_exists_orderIso.1 hc
    refine ⟨g, Equiv.refl _, fun _ => θ, hg, fun _ => hθ, fun i t => ?_⟩
    rw [Subsingleton.elim i 0, hK, Equiv.refl_apply, hK', h]

end Knot
