import Canon.Lemmas.LanglandsStatement.Semipurity.CoverVanishing

/-!
# Vanishing on finitely many locally closed subsets

If a locally closed subset is covered by finitely many locally closed subsets and the extensions
with supports in their locally closed parts inside it vanish below a degree, so do those with
supports in it.

## Main results

* `Semipurity.VanishBelow.of_subset_biUnion`.
-/

universe u

open CategoryTheory Abelian TopologicalSpace LanglandsStatement

noncomputable section

namespace Semipurity

variable {X : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  [HasExt.{u} (SheafOfModules.{u} R)] {M N : SheafOfModules.{u} R} {b : ℕ}

/-- **Vanishing on a finite cover by locally closed subsets.** -/
theorem VanishBelow.of_subset_biUnion {κ : Type*} (s : Finset κ) {f : κ → Set X}
    (hf : ∀ i ∈ s, IsLocallyClosed (f i)) {Z : Set X} (hZ : IsLocallyClosed Z)
    (hsub : Z ⊆ ⋃ i ∈ s, f i)
    (h : ∀ i ∈ s, ∀ Y : Set X, IsLocallyClosed Y → Y ⊆ Z ∩ f i → VanishBelow M N b Y) :
    VanishBelow M N b Z := by
  classical
  induction s using Finset.induction_on generalizing Z with
  | empty =>
    obtain rfl : Z = ∅ := Set.subset_empty_iff.1 (by simpa using hsub)
    exact vanishBelow_empty
  | insert a s _ ih =>
    obtain ⟨U, C, hU, hC, hUC⟩ := hf a (Finset.mem_insert_self a s)
    rw [Finset.set_biUnion_insert] at hsub
    have key : ∀ W : Set X, IsLocallyClosed W → Disjoint W (f a) → VanishBelow M N b (Z ∩ W) :=
      fun W hW hd => ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) (hZ.inter hW)
        (fun y hy => (hsub hy.1).resolve_left fun ha => Set.disjoint_left.1 hd hy.2 ha)
        fun i hi Y hY hYs => h i (Finset.mem_insert_of_mem hi) Y hY fun y hy =>
          ⟨(hYs hy).1.1, (hYs hy).2⟩
    refine VanishBelow.of_open_closed hC.isOpen_compl ?_ (VanishBelow.of_open_closed hU ?_ ?_)
    · rw [Set.inter_comm]
      exact key _ hC.isOpen_compl.isLocallyClosed
        (Set.disjoint_left.2 fun y hy hya => hy (hUC ▸ hya : y ∈ U ∩ C).2)
    · exact h a (Finset.mem_insert_self a s) _
        (hU.isLocallyClosed.inter (hZ.inter hC.isOpen_compl.isClosed_compl.isLocallyClosed))
        fun y hy => ⟨hy.2.1, hUC ▸ ⟨hy.1, Set.notMem_compl_iff.1 hy.2.2⟩⟩
    · exact ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
        ((hZ.inter hC.isOpen_compl.isClosed_compl.isLocallyClosed).inter
          hU.isClosed_compl.isLocallyClosed)
        (fun y hy => (hsub hy.1.1).resolve_left fun ha => hy.2 (hUC ▸ ha : y ∈ U ∩ C).1)
        fun i hi Y hY hYs => h i (Finset.mem_insert_of_mem hi) Y hY fun y hy =>
          ⟨(hYs hy).1.1.1, (hYs hy).2⟩

end Semipurity
