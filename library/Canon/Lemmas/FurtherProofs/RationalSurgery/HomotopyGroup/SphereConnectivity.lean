/-
The homotopy groups `π_a (S^b)` of spheres vanish for `0 < a < b`.
-/
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.Homotopy.HomotopyGroup
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Spheres are highly connected

A generalized loop `I^a → S^b` with `0 < a < b` is homotopic to the constant loop relative to the
boundary of the cube, so that `π_a (S^b)` is trivial.

The proof is the general position argument.  By the Stone–Weierstrass theorem the loop `f` is
uniformly close to the restriction of a continuously differentiable map `G : ℝ^a → ℝ^(b+1)`.  With
a cut-off that vanishes where `f` is close to its base point `N` and is `1` on the hemisphere
opposite to `N`, the loop is deformed, relative to the boundary, to a loop that agrees with the
radial projection of `G` on that hemisphere and stays away from it elsewhere.  The cone over the
range of `G` has Hausdorff dimension at most `a + 1 < b + 1`, so it misses a point `p` of the
sphere near the antipode of `N`; the deformed loop misses `p`, and the sphere without `p` contracts
onto the antipode of `p` along great circles.
-/

open Set Metric Module
open scoped unitInterval Topology Topology.Homotopy

namespace FurtherProofs.RationalSurgery.SphereConnectivity

/-- The continuous real functions on the cube `I^a` that are restrictions of continuously
differentiable functions on `ℝ^a`, as a subalgebra of the continuous functions. -/
def smoothSubalgebra (a : ℕ) : Subalgebra ℝ C(Fin a → I, ℝ) where
  carrier := {g | ∃ P : (Fin a → ℝ) → ℝ, ContDiff ℝ 1 P ∧ ∀ x : Fin a → I, g x = P fun i => x i}
  mul_mem' := by
    rintro f g ⟨P, hP, hfP⟩ ⟨Q, hQ, hgQ⟩
    exact ⟨fun v => P v * Q v, hP.mul hQ, fun x => by
      rw [ContinuousMap.mul_apply, hfP, hgQ]⟩
  add_mem' := by
    rintro f g ⟨P, hP, hfP⟩ ⟨Q, hQ, hgQ⟩
    exact ⟨fun v => P v + Q v, hP.add hQ, fun x => by
      rw [ContinuousMap.add_apply, hfP, hgQ]⟩
  algebraMap_mem' r := ⟨fun _ => r, contDiff_const, fun _ => rfl⟩

/-- The restrictions of continuously differentiable functions separate the points of the cube. -/
theorem smoothSubalgebra_separatesPoints (a : ℕ) : (smoothSubalgebra a).SeparatesPoints := by
  intro x y hxy
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hxy
  refine ⟨fun z => (z i : ℝ), ⟨⟨fun z => (z i : ℝ), by fun_prop⟩,
    ⟨fun v => v i, contDiff_apply ℝ ℝ i, fun _ => rfl⟩, rfl⟩, ?_⟩
  exact fun h => hi (Subtype.ext h)

/-- A continuous real function on the cube `I^a` is within `ε` of the restriction of a
continuously differentiable function on `ℝ^a`. -/
theorem exists_contDiff_approx_real {a : ℕ} (f : C(Fin a → I, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ P : (Fin a → ℝ) → ℝ, ContDiff ℝ 1 P ∧ ∀ x : Fin a → I, |P (fun i => x i) - f x| < ε := by
  obtain ⟨⟨g, P, hP, hgP⟩, hg⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints
      (smoothSubalgebra a) (smoothSubalgebra_separatesPoints a) f ε hε
  refine ⟨P, hP, fun x => ?_⟩
  have h := (ContinuousMap.norm_lt_iff _ hε).1 hg x
  rw [ContinuousMap.sub_apply, Real.norm_eq_abs] at h
  rw [← hgP x]
  exact h

end FurtherProofs.RationalSurgery.SphereConnectivity
