/-
Lemmas on the supercommutator and the supercentre of a superalgebra.
-/
import Canon.LieSuper.SuperCenter

/-!
# Lemmas on the supercommutator and the supercentre

The value of the supercommutator on homogeneous elements, and membership in the supercentre;
an even supercentral element is central.
-/

namespace LieSuper

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
  (𝒜 : ZMod 2 → Submodule R A) [GradedAlgebra 𝒜]

/-- The supercommutator is the sum of the supercommutators of the homogeneous components. -/
theorem superCommutator_apply (x y : A) :
    superCommutator 𝒜 x y = ∑ i : ZMod 2, ∑ j : ZMod 2,
      (GradedAlgebra.proj 𝒜 i x * GradedAlgebra.proj 𝒜 j y -
        (-1 : R) ^ (i.val * j.val) • (GradedAlgebra.proj 𝒜 j y * GradedAlgebra.proj 𝒜 i x)) := by
  simp [superCommutator, LinearMap.sum_apply]

/-- An element is in the supercentre when its supercommutator with every element vanishes. -/
theorem mem_superCenter_iff {z : A} : z ∈ superCenter 𝒜 ↔ ∀ u, superCommutator 𝒜 z u = 0 := by
  rw [superCenter, LinearMap.mem_ker]
  exact ⟨fun h u => by rw [h]; rfl, fun h => LinearMap.ext h⟩

variable {𝒜}

/-- The components of a homogeneous element. -/
theorem proj_of_mem {i : ZMod 2} {x : A} (hx : x ∈ 𝒜 i) (k : ZMod 2) :
    GradedAlgebra.proj 𝒜 k x = if k = i then x else 0 := by
  rw [GradedAlgebra.proj_apply]
  split_ifs with h
  · subst h
    exact DirectSum.decompose_of_mem_same 𝒜 hx
  · exact DirectSum.decompose_of_mem_ne 𝒜 hx (Ne.symm h)

/-- On homogeneous elements the supercommutator is `x y - (-1)^(i j) y x`. -/
theorem superCommutator_of_mem {i j : ZMod 2} {x y : A} (hx : x ∈ 𝒜 i) (hy : y ∈ 𝒜 j) :
    superCommutator 𝒜 x y = x * y - (-1 : R) ^ (i.val * j.val) • (y * x) := by
  rw [superCommutator_apply]
  simp only [proj_of_mem hx, proj_of_mem hy]
  simp [Finset.sum_ite_eq']

/-- An even central element is supercentral. -/
theorem mem_superCenter_of_mem_zero {z : A} (hz : z ∈ 𝒜 0) (h : ∀ u, u * z = z * u) :
    z ∈ superCenter 𝒜 := by
  rw [mem_superCenter_iff]
  intro u
  rw [superCommutator_apply]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  rw [proj_of_mem hz i]
  split_ifs with hi
  · subst hi
    rw [h (GradedAlgebra.proj 𝒜 j u)]
    simp
  · simp

/-- An element is the sum of its even and its odd component. -/
theorem proj_zero_add_proj_one (𝒜 : ZMod 2 → Submodule R A) [GradedAlgebra 𝒜] (z : A) :
    GradedAlgebra.proj 𝒜 0 z + GradedAlgebra.proj 𝒜 1 z = z := by
  classical
  have h := DirectSum.sum_support_decompose 𝒜 z
  have h2 : ∑ i : ZMod 2, GradedAlgebra.proj 𝒜 i z = z := by
    conv_rhs => rw [← h]
    simp only [GradedAlgebra.proj_apply]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
    simpa using hi
  exact (Fin.sum_univ_two fun i : ZMod 2 => GradedAlgebra.proj 𝒜 i z).symm.trans h2

/-- An even supercentral element is central. -/
theorem mul_comm_of_mem_superCenter {z : A} (hz : z ∈ 𝒜 0) (h : z ∈ superCenter 𝒜) (u : A) :
    z * u = u * z := by
  have hom : ∀ j : ZMod 2, z * GradedAlgebra.proj 𝒜 j u = GradedAlgebra.proj 𝒜 j u * z := by
    intro j
    have hp : GradedAlgebra.proj 𝒜 j u ∈ 𝒜 j := by
      rw [GradedAlgebra.proj_apply]
      exact SetLike.coe_mem _
    have h0 := (mem_superCenter_iff 𝒜).1 h (GradedAlgebra.proj 𝒜 j u)
    rw [superCommutator_of_mem hz hp] at h0
    simpa [sub_eq_zero] using h0
  rw [← proj_zero_add_proj_one 𝒜 u, mul_add, add_mul, hom 0, hom 1]

end LieSuper
