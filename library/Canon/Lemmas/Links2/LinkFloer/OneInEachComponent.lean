/-
Families of points with exactly one member in each component of a set.
-/
import Mathlib.Topology.Connected.Basic

/-!
# One basepoint in each component

In a Heegaard diagram every component of the surface cut along a family of circles holds exactly one
basepoint of each kind.  A second family of points has this property when its members lie in the
components of the first ones, one in each; and then all its members lie in the set.

## Main results

* `Published2.LinkFloer.existsUnique_mem_connectedComponentIn`,
  `Published2.LinkFloer.mem_of_existsUnique`
-/

namespace Published2.LinkFloer

variable {X : Type*} [TopologicalSpace X] {F : Set X}

/-- If `z m` lies in the component of the set `F` that contains `w (σ m)`, for a bijection `σ` of
the index sets, and the component of `p` contains exactly one of the points `w i`, then it contains
exactly one of the points `z m`. -/
theorem existsUnique_mem_connectedComponentIn {ι κ : Type*} {w : ι → X} {z : κ → X} (σ : κ ≃ ι)
    (h : ∀ m, z m ∈ connectedComponentIn F (w (σ m))) {p : X}
    (hp : ∃! i, w i ∈ connectedComponentIn F p) : ∃! m, z m ∈ connectedComponentIn F p := by
  obtain ⟨i, hi, hu⟩ := hp
  refine ⟨σ.symm i, ?_, fun m hm => ?_⟩
  · have := h (σ.symm i)
    rwa [σ.apply_symm_apply, ← connectedComponentIn_eq hi] at this
  · refine (σ.eq_symm_apply).2 (hu _ ?_)
    rw [connectedComponentIn_eq hm, ← connectedComponentIn_eq (h m)]
    refine mem_connectedComponentIn ?_
    by_contra h'
    have := h m
    rw [connectedComponentIn_eq_empty h'] at this
    exact this

/-- If every component of the set `F` contains exactly one of finitely many points `w i` of `F` and
exactly one of as many points `z i`, then all the points `z i` lie in `F`. -/
theorem mem_of_existsUnique {ι : Type*} [Finite ι] {w z : ι → X} (hw : ∀ i, w i ∈ F)
    (h₁ : ∀ p ∈ F, ∃! i, w i ∈ connectedComponentIn F p)
    (h₂ : ∀ p ∈ F, ∃! i, z i ∈ connectedComponentIn F p) (j : ι) : z j ∈ F := by
  choose τ hτ using fun i => (h₂ _ (hw i)).exists
  have hinj : Function.Injective τ := fun i i' h => by
    refine (h₁ _ (hw i)).unique (mem_connectedComponentIn (hw i)) ?_
    rw [connectedComponentIn_eq (hτ i), h, ← connectedComponentIn_eq (hτ i')]
    exact mem_connectedComponentIn (hw i')
  obtain ⟨i, rfl⟩ := (Finite.injective_iff_surjective.1 hinj) j
  exact connectedComponentIn_subset _ _ (hτ i)

end Published2.LinkFloer
