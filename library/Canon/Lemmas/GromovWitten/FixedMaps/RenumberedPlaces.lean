/-
The new places of the ends of covers when the graph of a fixed map is numbered anew.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.BranchNumber
import Canon.Lemmas.GromovWitten.FixedMaps.PlaceDegree
import Canon.Lemmas.GromovWitten.FixedMaps.Renumbering
import Mathlib.Data.List.NodupEquivFin

/-!
# Renumbered places

A renumbering of the vertices and covers of a graph permutes the places of the ends of covers and of
the marked points at every vertex.

## Main definitions

* `GromovWitten.FixedMaps.IsRenumbering.place`: the new places at a vertex.

## Main results

* `GromovWitten.FixedMaps.IsRenumbering.getElem_slots_place`
* `GromovWitten.FixedMaps.IsRenumbering.label_eq_place`
* `GromovWitten.FixedMaps.IsRenumbering.branchNumber_eq`
* `GromovWitten.FixedMaps.IsRenumbering.placeDegree_place`
-/

open Function GromovWitten.TorusKnotBrane

noncomputable section

namespace GromovWitten.FixedMaps.IsRenumbering

variable {g d h n a b e : ℕ} {ρ : Renumbering a b e} {Γ Γ' : FixedGraph g d h a b e}
  {m m' : Fin n → Fin a ⊕ Fin b} (hρ : IsRenumbering ρ Γ m Γ' m')

open scoped Classical in
/-- The new places of the ends of covers and of the marked points at a vertex. -/
def place (v : Fin a ⊕ Fin b) :
    Fin (slots Γ m v).length ≃ Fin (slots Γ' m' (ρ.vertex v)).length :=
  ((nodup_slots.getEquiv _).trans (ρ.slot.subtypeEquiv fun x => by
    rw [mem_slots, mem_slots, hρ.slotVertex, ρ.vertex.apply_eq_iff_eq])).trans
      (nodup_slots.getEquiv _).symm

/-- The new place of `x` is that of what `x` is called now. -/
theorem getElem_slots_place (v : Fin a ⊕ Fin b) (i : Fin (slots Γ m v).length) :
    (slots Γ' m' (ρ.vertex v))[hρ.place v i] = ρ.slot (slots Γ m v)[i] := by
  classical
  exact congrArg Subtype.val ((nodup_slots.getEquiv (slots Γ' m' (ρ.vertex v))).apply_symm_apply _)

/-- The places are determined by what stands there. -/
theorem place_eq_iff {v : Fin a ⊕ Fin b} {i : Fin (slots Γ m v).length}
    {j : Fin (slots Γ' m' (ρ.vertex v)).length} :
    hρ.place v i = j ↔ (slots Γ' m' (ρ.vertex v))[j] = ρ.slot (slots Γ m v)[i] := by
  rw [← hρ.getElem_slots_place]
  exact ⟨fun h => h ▸ rfl, fun h => Fin.ext (nodup_slots.getElem_inj_iff.1 h).symm⟩

/-- The new number of a marked point of the curve at a vertex is its new place. -/
theorem label_eq_place {v : Fin a ⊕ Fin b} (hv : ¬ IsPoint Γ m v) {i : Fin (numPoints Γ m v)}
    (hi : (i : ℕ) < (slots Γ m v).length) : (hρ.label v i : ℕ) = hρ.place v ⟨i, hi⟩ := by
  have h := (hρ.getElem?_slots_label hv i _).2 (List.getElem?_eq_getElem hi)
  obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.1 h
  exact congrArg Fin.val ((hρ.place_eq_iff (j := ⟨_, h1⟩)).2 h2).symm

include hρ in
/-- The number of branch points at a vertex does not depend on the numbers. -/
theorem branchNumber_eq (v : Fin a ⊕ Fin b) : branchNumber Γ' (ρ.vertex v) = branchNumber Γ v := by
  have h1 (k : Fin e) : Γ'.ends (ρ.2.2 k) = (ρ.1 (Γ.ends k).1, ρ.2.1 (Γ.ends k).2) :=
    Prod.ext (Sum.inl_injective (hρ.slotVertex (.inl (k, false))))
      (Sum.inr_injective (hρ.slotVertex (.inl (k, true))))
  rw [branchNumber, branchNumber, hρ.genus, Finset.sum_filter, Finset.sum_filter,
    ← Equiv.sum_comp ρ.2.2]
  refine congrArg (2 * (Γ.genus v : ℕ) + · - 2) (Finset.sum_congr rfl fun k _ => ?_)
  rw [h1, hρ.degree]
  refine if_congr ?_ rfl rfl
  rcases v with v | v <;> simp [Renumbering.vertex]

/-- A renumbering keeps the degrees of the covers that end at a vertex. -/
theorem placeDegree_place {Γ Γ' : FixedGraph g d 0 a b e} (hρ : IsRenumbering ρ Γ ![] Γ' ![])
    (v : Fin a ⊕ Fin b) (i : Fin (slots Γ ![] v).length) :
    placeDegree Γ' (ρ.vertex v) (hρ.place v i) = placeDegree Γ v i := by
  have h := hρ.getElem_slots_place v i
  rw [placeDegree, placeDegree, List.getElem?_eq_getElem i.2,
    List.getElem?_eq_getElem (hρ.place v i).2]
  simp only [Fin.getElem_fin] at h
  rw [h]
  rcases (slots Γ ![] v)[(i : ℕ)] with s | y
  · exact congrArg Fin.val (hρ.degree s.1)
  · exact y.elim0

end GromovWitten.FixedMaps.IsRenumbering
