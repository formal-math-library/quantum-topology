/-
Arcs with every end shared by exactly two of them.
-/
import Canon.Lemmas.Jordan.ArcPaths

/-!
# Cycles of arcs

Finitely many arcs which meet only at common ends, each end being an end of exactly two of them,
make up finitely many disjoint Jordan curves: the case of paths and cycles of arcs with no free
ends.

## Main results

* `Jordan.exists_curves_of_arc_cycles`
-/

open Set

namespace Jordan

variable {X : Type*} [TopologicalSpace X]

/-- **Cycles of arcs**: their union is that of finitely many disjoint Jordan curves. -/
theorem exists_curves_of_arc_cycles [T2Space X] {ι : Type*} {I : Finset ι} {A : ι → Set X}
    {a b : ι → X} (harc : ∀ i ∈ I, IsArc (A i) (a i) (b i))
    (hmeet : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → ∀ x ∈ A i ∩ A j, x = a i ∨ x = b i)
    (htwo : ∀ i ∈ I, ∀ x, (x = a i ∨ x = b i) → ∃! j, j ∈ I ∧ j ≠ i ∧ (x = a j ∨ x = b j)) :
    ∃ 𝒞 : Set (Set X), 𝒞.Finite ∧ (∀ C ∈ 𝒞, IsJordanCurve C) ∧ 𝒞.PairwiseDisjoint id ∧
      ⋃₀ 𝒞 = ⋃ i ∈ I, A i := by
  obtain ⟨J, -, B, p, q, 𝒞, hfin, hcur, hB, -, hdis, hun, -⟩ :=
    exists_paths_of_arcs (E := ∅) (δ := fun _ _ => 0) (w := 0) harc hmeet (by simp)
      (fun i hi x hx => Or.inr ⟨notMem_empty x, htwo i hi x hx⟩) (fun _ _ => rfl) (by simp)
      (fun _ _ => le_rfl) (fun _ _ => le_rfl)
  obtain rfl : J = ∅ := Finset.eq_empty_of_forall_notMem fun k hk => by
    simpa using ((hB k hk).2.symm ▸ mem_insert (p k) _ : p k ∈ B k ∩ ∅)
  simp only [Finset.coe_empty, image_empty, empty_union] at hdis hun
  exact ⟨𝒞, hfin, fun C hC => (hcur C hC).1, hdis, hun⟩

end Jordan
