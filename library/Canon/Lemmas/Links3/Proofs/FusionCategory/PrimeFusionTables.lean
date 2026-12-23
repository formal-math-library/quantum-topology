/-
The two lists of the fusion rules of the prime modular categories of small rank agree.
-/
import Canon.Other.Proofs.Lemmas.Category.Modular.Datum.Tables
import Canon.Published3.FusionCategory.PrimeFusionRules

/-!
# The fusion tables of the prime modular categories of small rank

`Canon.primeFusionTable` gives the tables of the twelve fusion rules of prime modular categories of
rank two to five, `Published3.primeModularFusionRules` is the official list of these rules.  The two
have the same rules in the same order, up to the numbering of the labels; in both numberings the
unit object has the label `0`.

## Main results

* `Published3.Links.PrimeFusionTables.forall₂_primeFusionTable`: the rules agree, one by one.
* `Published3.Links.PrimeFusionTables.hasFusionTable_iff`: the same fusion numbers have them.
-/

namespace Published3.Links.PrimeFusionTables

/-- **The fusion rules agree**: each table of the one list is the table at the same place of the
other, in another numbering of the labels that keeps the label of the unit object. -/
theorem forall₂_primeFusionTable :
    List.Forall₂ (fun m t : Σ n : ℕ, Fin n → Fin n → Fin n → ℕ => ∃ e : Fin t.1 ≃ Fin m.1,
        (∀ i, (e i).val = 0 ↔ i.val = 0) ∧ ∀ i j l, m.2 (e i) (e j) (e l) = t.2 i j l)
      primeModularFusionRules (List.ofFn Canon.primeFusionTable) := by
  have h : List.ofFn Canon.primeFusionTable = [Canon.primeFusionTable 0, Canon.primeFusionTable 1,
      Canon.primeFusionTable 2, Canon.primeFusionTable 3, Canon.primeFusionTable 4,
      Canon.primeFusionTable 5, Canon.primeFusionTable 6, Canon.primeFusionTable 7,
      Canon.primeFusionTable 8, Canon.primeFusionTable 9, Canon.primeFusionTable 10,
      Canon.primeFusionTable 11] := rfl
  rw [h, primeModularFusionRules]
  refine .cons ⟨Equiv.refl (Fin 2), by decide, by decide⟩ ?_
  refine .cons ⟨Equiv.refl (Fin 2), by decide, by decide⟩ ?_
  refine .cons ⟨Equiv.refl (Fin 3), by decide, by decide⟩ ?_
  refine .cons ⟨(Equiv.swap 1 2 : Equiv.Perm (Fin 3)), by decide, by decide⟩ ?_
  refine .cons ⟨(Equiv.swap 1 2 : Equiv.Perm (Fin 3)), by decide, by decide⟩ ?_
  refine .cons ⟨Equiv.refl (Fin 4), by decide, by decide⟩ ?_
  refine .cons ⟨Equiv.refl (Fin 4), by decide, by decide⟩ ?_
  refine .cons ⟨(Equiv.swap 1 2 * Equiv.swap 2 3 : Equiv.Perm (Fin 4)), by decide, by decide⟩ ?_
  refine .cons ⟨Equiv.refl (Fin 5), by decide, by decide⟩ ?_
  refine .cons ⟨(Equiv.swap 1 4 : Equiv.Perm (Fin 5)), by decide, by decide⟩ ?_
  refine .cons ⟨Equiv.refl (Fin 5), by decide, by decide⟩ ?_
  exact .cons ⟨(Equiv.swap 2 4 : Equiv.Perm (Fin 5)), by decide, by decide⟩ .nil

/-- **The same fusion numbers have the two tables**, for each of the twelve places of the lists. -/
theorem hasFusionTable_iff {ι : Type*} (N : ι → ι → ι → ℕ) (a : Fin 12) :
    Canon.HasFusionTable N (Canon.primeFusionTable a).2 ↔
      Canon.HasFusionTable N (primeModularFusionRules[a.val]'a.isLt).2 := by
  have h := forall₂_primeFusionTable.get (i := a.val) a.isLt (by simp)
  rw [List.get_eq_getElem, List.get_eq_getElem, List.getElem_ofFn] at h
  obtain ⟨e, -, he⟩ := h
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨e.symm.trans f, fun i j l => (hf _ _ _).trans ?_⟩
    rw [← he, e.apply_symm_apply, e.apply_symm_apply, e.apply_symm_apply]
    rfl
  · rintro ⟨f, hf⟩
    exact ⟨e.trans f, fun i j l => (hf _ _ _).trans (he i j l)⟩

end Published3.Links.PrimeFusionTables
