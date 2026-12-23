/-
Open handles, and the orientation of the inverse of an embedding.
-/
import Canon.Lemmas.Manifold.ImplantOn
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Open handles

## Main definitions and results

* `Published3.openHandle`: the product of an open ball and a sphere.
* `Published3.preservesAt_invFunOn`: the inverse of an embedding that preserves the orientation
  preserves the orientation.
-/

noncomputable section

open Set Function Metric Filter Topology Manifold
open scoped Manifold ContDiff

namespace Published3

/-- The open handle, the product of the open unit ball of dimension `k + 1` and the sphere of
dimension `m`. -/
def openHandle (k m : ℕ) : TopologicalSpace.Opens
    (EuclideanSpace ℝ (Fin (k + 1)) × sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1) :=
  ⟨ball 0 1 ×ˢ univ, isOpen_ball.prod isOpen_univ⟩

/-- A map that preserves the orientation and embeds an open subset has an inverse that preserves the
orientation. -/
theorem preservesAt_invFunOn {E H E' H' M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [Nonempty M]
    [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
    {o : Orientation I M} {o' : Orientation J N} {f : M → N} {s : Set M} (hs : IsOpen s)
    (hinj : InjOn f s) {x : M} (hx : x ∈ s) (hf : IsLocalDiffeomorphAt I J ∞ f x)
    (h : o.PreservesAt o' f x) : o'.PreservesAt o (invFunOn f s) (f x) := by
  have h1 := isLocalDiffeomorphAt_invFunOn hs hinj hx hf
  refine h.of_comp_right ?_ (h1.contMDiffAt.mdifferentiableAt (by simp))
    (hf.contMDiffAt.mdifferentiableAt (by simp))
  refine (o.preservesAt_id x).congr_of_eventuallyEq ?_
  filter_upwards [hs.mem_nhds hx] with y hy using (hinj.leftInvOn_invFunOn hy).symm

end Published3
