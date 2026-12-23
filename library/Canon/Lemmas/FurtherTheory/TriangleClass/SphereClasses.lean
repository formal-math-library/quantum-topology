/-
On a closed surface triangles with the same constant boundary can be of different classes.
-/
import Canon.Lemmas.FurtherTheory.TriangleClass.SecondHomotopy
import Canon.Lemmas.FloerAnalysis.CLS.ClassFromJumps
import Canon.Lemmas.FloerAnalysis.ISO.Fingers

/-!
# Triangles that differ by a sphere

In the symmetric product of a closed surface, for two or more entries, a sphere through a tuple
meets the divisor of a point once.  As a triangle over the tuple it is not of the class of the
constant one, although both have the same boundary.

## Main results

* `FurtherTheory.nontrivial_triangleClass_singleton`: there is more than one class over a tuple.
-/

noncomputable section

open Set Metric FloerAnalysis HeegaardFloer
open scoped Manifold Topology

namespace FurtherTheory

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}

/-- **Spheres count.**  On a closed surface and for two or more entries there is more than one
class of triangles over one tuple. -/
theorem nontrivial_triangleClass_singleton [CompactSpace S] [ConnectedSpace S] (hd : 2 ≤ d)
    (x : SymmetricProductSpace S d) : Nontrivial (TriangleClass {x} {x} {x} x x x) := by
  obtain ⟨p, rfl⟩ := SymmetricProductSpace.mk_surjective x
  obtain ⟨o, ho⟩ := (Isotopy.dense_compl_of_finite (M := S) 𝓘(ℝ, ℂ) (finite_range p)).nonempty
  have hne : ∀ k, p k ≠ o := fun k e => ho ⟨k, e⟩
  obtain ⟨ε, hε, hball⟩ := (Metric.nhds_basis_closedBall).mem_iff.1
    ((chartAt ℂ o).open_target.mem_nhds (mem_chart_target ℂ o))
  obtain ⟨u, -, hu, hm⟩ := exists_isWhitneyDisk_self_one hd hε hball
    (fun G _ Θ hadd hinv => smallLoop_eq_zero hε hball (Θ := fun ⦃p q⦄ γ => Θ p q γ)
      ⟨fun γ δ => hadd _ _ _ γ δ, fun hγ => hinv _ _ _ _ hγ⟩)
    (a := fun k => {p k}) (b := fun k => {p k}) ⟨p, fun k => rfl, rfl⟩ ⟨p, fun k => rfl, rfl⟩
    (fun k => ⟨p k, hne k⟩) rfl
  have hT : torus (fun k => {p k}) = {SymmetricProductSpace.mk p} := Subset.antisymm
    (by rintro _ ⟨q, hq, rfl⟩; exact congrArg _ (funext hq))
    (singleton_subset_iff.2 ⟨p, fun k => rfl, rfl⟩)
  have h0 : HasMultiplicity SymmetricProductSpace.mk o
      (ContinuousMap.const (closedBall (0 : ℂ) 1) (SymmetricProductSpace.mk p)) 0 := by
    refine ⟨∅, fun _ => 1, fun z hz => ?_, by simp, by simp⟩
    simp only [Finset.notMem_empty, iff_false]
    rintro ⟨q, hq, hk⟩
    rw [diskExtension, dif_pos hz] at hq
    obtain ⟨j, hj⟩ := SymmetricProductSpace.mem_points_mk.1
      (hq ▸ SymmetricProductSpace.mem_points_mk.2 hk)
    exact hne j hj
  have hW := isWhitneyTriangle_singleton_iff.2 hu
  have hW' := (isWhitneyTriangle_singleton_iff (x := SymmetricProductSpace.mk p)
    (u := ContinuousMap.const _ (SymmetricProductSpace.mk p))).2 fun _ _ => rfl
  rw [← hT] at hW hW' ⊢
  have hk : ∀ k, o ∉ ({p k} : Set S) := fun k => (hne k).symm
  have : Nonempty S := ⟨o⟩
  exact ⟨Quot.mk _ ⟨_, hW⟩, Quot.mk _ ⟨_, hW'⟩, fun h => one_ne_zero
    ((existsUnique_isTriangleMultiplicity hk hk hk _).unique ⟨_, hW, rfl, hm⟩ ⟨_, hW', h.symm, h0⟩)⟩

end FurtherTheory
