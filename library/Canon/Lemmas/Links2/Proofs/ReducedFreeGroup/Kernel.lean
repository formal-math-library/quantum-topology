/-
The Magnus expansion and the kernel of the projection to the reduced free group.
-/
import Canon.Lemmas.GroupTheory.BiOrder.MagnusRename
import Canon.Lemmas.GroupTheory.ReducedFree.Deletion

/-!
# The kernel of the projection to the reduced free group

The proofs about link homotopy use the subgroup of the elements of a free group whose Magnus
coefficients vanish at all words without repeated letters.  It is the kernel of the projection to
the reduced free group, also when there are infinitely many letters: an element involves finitely
many of them.

## Main result

* `Published2.Links.ReducedFreeGroup.nodupTrivial_eq_ker`
-/

namespace Published2.Links.ReducedFreeGroup

open FreeGroup

/-- The elements of a free group whose Magnus coefficients vanish at the words without repeated
letters form the kernel of the projection to the reduced free group. -/
theorem nodupTrivial_eq_ker (X : Type*) : nodupTrivial X = (ReducedFreeGroup.mk X).ker := by
  refine le_antisymm (fun g hg => ?_)
    fun g hg => reducedRelators_le_nodupTrivial (ReducedFreeGroup.mk_eq_one_iff.1 hg)
  obtain ⟨L, rfl⟩ := Quot.exists_rep g
  have : Fintype {x // x ∈ L.map Prod.fst} := (List.finite_toSet _).fintype
  let f : {x // x ∈ L.map Prod.fst} → X := Subtype.val
  let h : FreeGroup {x // x ∈ L.map Prod.fst} :=
    FreeGroup.mk (L.attach.map fun p => (⟨p.1.1, List.mem_map_of_mem p.2⟩, p.1.2))
  have hf : FreeGroup.map f h = FreeGroup.mk L := by
    rw [FreeGroup.map.mk, List.map_map]
    exact congrArg FreeGroup.mk L.attach_map_subtype_val
  have hh : h ∈ nodupTrivial _ := mem_nodupTrivial_iff.2 fun v hv hv₀ => by
    have h₁ : magnusSubwordCoeff (v.map f) (FreeGroup.mk L) = 0 :=
      mem_nodupTrivial_iff.1 hg _ (hv.map Subtype.val_injective) (by simpa using hv₀)
    rw [← h₁, ← hf]
    exact (wordCoeff_map_magnus_map Subtype.val_injective h v).symm
  have hmap : (ReducedFreeGroup.mk X).comp (FreeGroup.map f) =
      (ReducedFreeGroup.map f).comp (ReducedFreeGroup.mk _) :=
    FreeGroup.ext_hom _ _ fun i => by simp [ReducedFreeGroup.map_mk_of]
  have h₂ := DFunLike.congr_fun hmap h
  rw [MonoidHom.comp_apply, MonoidHom.comp_apply, hf,
    ReducedFreeGroup.mk_eq_one_iff.2 (nodupTrivial_le_reducedRelators hh), _root_.map_one] at h₂
  exact h₂

end Published2.Links.ReducedFreeGroup
