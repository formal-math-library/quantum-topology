/-
Finitely many points of a curve with nodes lie in an affine open set.
-/
import Canon.Lemmas.GromovWitten.PointSurface.AffineCover

/-!
# Affine open sets that contain given points of a curve

Finitely many points of a proper curve with at most nodes lie in an affine open set, the complement
of a fibre of a finite map to the projective line.

## Main results

* `GromovWitten.IsPointSurface.exists_isAffineOpen_of_finite`
-/

open CategoryTheory AlgebraicGeometry Function Set StableMappingClass.Moduli FurtherNotions.StableMap
open StatementNotions StatementNotions.SchemePoints
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold OnePoint

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten

variable {n : ℕ} {N : NodalCurve n} {X : Over (Spec (CommRingCat.of ℂ))}
  {q : N.carrier → analyticPoints X}

/-- **Finitely many points of a proper curve with nodes lie in an affine open set.** -/
theorem IsPointSurface.exists_isAffineOpen_of_finite [IsProper X.hom]
    (hX : ∀ x, HasAxesChart X.hom x) (h : IsPointSurface N q) {T : Set N.carrier} (hT : T.Finite) :
    ∃ U : X.left.Opens, IsAffineOpen U ∧ ∀ x ∈ T, q x ∈ pointsIn U := by
  obtain ⟨c⟩ := nonempty_lineCoordinate N
  obtain ⟨f, hf, hf0, hf1⟩ := c.exists_sphereMap
  have hb {x} (hx : x ∈ N.branchSet) := hf1 x ((c.order_pos_iff (i := 0)).1 (c.order_pos hx))
  -- a value out of those at the points becomes `∞`
  obtain ⟨t, ht⟩ := ((hT.image f).preimage OnePoint.coe_injective.injOn).exists_notMem
  let a := ComplementaryLemmas.Plumbing.affine 1 one_ne_zero (-t)
  have ha : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) a := ComplementaryLemmas.Plumbing.mdifferentiable_of_finite
    a.continuous finite_empty (g := fun z => 1 * z + -t) fun z _ => ⟨by fun_prop, rfl⟩
  have hinj : Injective fun z => sphereInv (a z) :=
    (LeftInverse.injective sphereInv_sphereInv).comp a.injective
  have hat : sphereInv (a t) = ∞ := by
    rw [show a t = ((1 * t + -t : ℂ) : OnePoint ℂ) from rfl, one_mul, add_neg_cancel,
      sphereInv_zero]
  obtain ⟨φ, hφ⟩ := h.exists_lineMap hX (mdifferentiable_sphereInv.comp (ha.comp hf)) fun k =>
    congrArg (fun z => sphereInv (a z)) ((hb ⟨(k, false), rfl⟩).trans (hb ⟨(k, true), rfl⟩).symm)
  have := h.isFinite_left hX hφ fun x => by
    suffices ∃ y ∈ connectedComponent x, f y ≠ f x from
      this.imp fun y hy => ⟨hy.1, hinj.ne hy.2⟩
    by_cases hx : f x = ∞
    · obtain ⟨y, hy, hy'⟩ := c.exists_order_neg 1 x
      exact ⟨y, hy, by rw [hx, hf1 y hy'.not_ge]; exact OnePoint.coe_ne_infty 0⟩
    · obtain ⟨y, hy, hy'⟩ := c.exists_order_neg 0 x
      exact ⟨y, hy, fun h => hx (h.symm.trans (hf0 y hy'.not_ge))⟩
  refine ⟨φ.left ⁻¹ᵁ lineChart 0, (isAffineOpen_lineChart 0).preimage φ.left, fun x hx => ?_⟩
  obtain ⟨s, hs⟩ := OnePoint.ne_infty_iff_exists.1 fun h0 : sphereInv (a (f x)) = ∞ =>
    ht ⟨x, hx, hinj (h0.trans hat.symm)⟩
  refine (mem_pointsIn_preimage_iff (hφ x)).2 ?_
  rw [comp_apply, comp_apply, ← hs, lineSphere_coe]
  exact ((lineHomeomorph 0).symm s).2

end GromovWitten
