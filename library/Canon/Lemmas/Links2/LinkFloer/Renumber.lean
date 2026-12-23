/-
Diagrams of links with their basepoints renumbered.
-/
import Canon.Lemmas.Links2.LinkFloer.Basepoints
import Canon.Published2.LinkFloer.Diagram

/-!
# Renumbered basepoints

The basepoints of both kinds of a diagram of a link can be numbered in any other way, and the two
kinds can be exchanged.

## Main results

* `Published2.LinkFloer.LinkDiagram.renumberBasepoints`: the diagram with other numbers.
* `Published2.LinkFloer.LinkDiagram.exchange`: the diagram with the two kinds exchanged.
* `Published2.LinkFloer.exists_perm_of_image_eq`: a map that carries one family of points onto
  another one keeps their numbers after a renumbering.
-/

open Set FloerAnalysis

namespace Published2.LinkFloer

/-- If every component holds exactly one point of a family, the same is true with other numbers. -/
theorem existsUnique_comp_perm {k : ℕ} {S : Type*} {v : Fin k → S} {A : Set S}
    (h : ∃! m, v m ∈ A) (σ : Equiv.Perm (Fin k)) : ∃! m, v (σ m) ∈ A := by
  obtain ⟨m, hm, hu⟩ := h
  exact ⟨σ.symm m, (congrArg (v · ∈ A) (σ.apply_symm_apply m)).mpr hm, fun n hn =>
    σ.injective ((hu _ hn).trans (σ.apply_symm_apply m).symm)⟩

/-- The diagram with the basepoints of the first kind renumbered by `σ` and those of the second kind
by `τ`. -/
def LinkDiagram.renumberBasepoints (D : LinkDiagram) (σ τ : Equiv.Perm (Fin D.k)) :
    LinkDiagram where
  toPointedDiagram :=
    { D.toPointedDiagram with
      w := D.w ∘ σ
      w_injective := D.w_injective.comp σ.injective
      w_notMem := fun m => D.w_notMem (σ m)
      lower_component := fun p hp => existsUnique_comp_perm (D.lower_component p hp) σ
      upper_component := fun p hp => existsUnique_comp_perm (D.upper_component p hp) σ }
  z := D.z ∘ τ
  basepoint_injective := by
    have h := D.basepoint_injective.comp (Equiv.sumCongr σ τ).injective
    convert h using 1
    funext x
    rcases x with i | i <;> rfl
  lower_component_z p hp := existsUnique_comp_perm (D.lower_component_z p hp) τ
  upper_component_z p hp := existsUnique_comp_perm (D.upper_component_z p hp) τ

/-- The diagram with the two kinds of basepoints exchanged. -/
def LinkDiagram.exchange (D : LinkDiagram) : LinkDiagram where
  toPointedDiagram :=
    { D.toPointedDiagram with
      w := D.z
      w_injective := D.z_injective
      w_notMem := D.z_notMem
      lower_component := D.lower_component_z
      upper_component := D.upper_component_z }
  z := D.w
  basepoint_injective := Function.Injective.sumElim D.z_injective D.w_injective
    fun m n h => D.w_ne_z n m h.symm
  lower_component_z := D.lower_component
  upper_component_z := D.upper_component

/-- A map that carries one family of different points onto another one keeps the numbers after a
renumbering. -/
theorem exists_perm_of_image_eq {k k' : ℕ} {S S' : Type*} {v : Fin k → S} {v' : Fin k' → S'}
    {f : S → S'} (hv : Function.Injective v) (hv' : Function.Injective v') (hf : InjOn f (range v))
    (h : f '' range v = range v') :
    ∃ (hk : k = k') (σ : Equiv.Perm (Fin k')), ∀ i, f (v i) = v' (σ (Fin.cast hk i)) := by
  have hi : ∀ i, ∃ j, v' j = f (v i) := fun i =>
    h.subset (mem_image_of_mem f (mem_range_self i))
  choose s hs using hi
  have hinj : Function.Injective s := fun i j hij =>
    hv (hf (mem_range_self i) (mem_range_self j) (by rw [← hs, ← hs, hij]))
  have hsurj : Function.Surjective s := fun j => by
    obtain ⟨_, ⟨i, rfl⟩, hi⟩ := h.superset (mem_range_self j)
    exact ⟨i, hv' ((hs i).trans hi)⟩
  have hk : k = k' := by simpa using Fintype.card_congr (Equiv.ofBijective s ⟨hinj, hsurj⟩)
  subst hk
  exact ⟨rfl, Equiv.ofBijective s ⟨hinj, hsurj⟩, fun i => (hs i).symm⟩

end Published2.LinkFloer
