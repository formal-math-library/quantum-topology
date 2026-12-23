import Canon.Lemmas.InfinityCat.CompactObjects.HomCommutesCompact

/-!
# Morphisms out of a compact object that agree in a filtered colimit

They agree at a later stage of the diagram.

## Main results

* `SSet.IsCardinalCompact.exists_comp_map_eq`
-/

universe w u

open CategoryTheory SSet Simplicial InfinityCat

/-- In a filtered diagram, two arrows with equal images under parallel arrows have equal images
under one arrow. -/
theorem CategoryTheory.IsFiltered.exists_comp_map_eq {J C : Type*} [Category J] [Category C]
    [IsFilteredOrEmpty J] (P : J ⥤ C) {x : C} {j d : J} {α β : x ⟶ P.obj j} {l m : j ⟶ d}
    (h : α ≫ P.map l = β ≫ P.map m) : ∃ (i : J) (r : j ⟶ i), α ≫ P.map r = β ≫ P.map r :=
  ⟨_, l ≫ IsFiltered.coeqHom l m, by
    rw [P.map_comp, reassoc_of% h, ← P.map_comp, ← IsFiltered.coeq_condition, P.map_comp]⟩

namespace SSet.IsCardinalCompact

/-- Two morphisms from a compact object to a stage of a filtered diagram that agree in the colimit
agree at a later stage. -/
theorem exists_comp_map_eq {K X : SSet.{u}} [Quasicategory X] {x : X _⦋0⦌}
    (hx : IsCardinalCompact.{w} Cardinal.aleph0 x) [∀ n, Small.{w} (K.obj n)]
    (hK : IsCardinalFiltered.{w} Cardinal.aleph0 K) {p : K ⟶ X} {c : (coconeSpace p) _⦋0⦌}
    (hc : IsColimitCocone c) {k : K _⦋0⦌}
    {α β : Truncated.HomotopyCategory.mk (V := (truncation 2).obj X) x ⟶
      Truncated.HomotopyCategory.mk (p.app _ k)}
    (h : α ≫ edgeClass (coconeLeg c k) = β ≫ edgeClass (coconeLeg c k)) :
    ∃ (l : K _⦋0⦌) (e : Edge k l), α ≫ edgeClass (e.map p) = β ≫ edgeClass (e.map p) := by
  have := hK.1
  have := isFilteredOrEmpty_homotopyCategory hK
  obtain ⟨d, l, m, hlm⟩ := exists_eq_of_eqvGen hK (hx.eqvGen_of_coconeLeg_eq hK hc
    (IsCardinalFiltered.exists_join le_rfl hK) h)
  obtain ⟨D, r, hr⟩ := IsFiltered.exists_comp_map_eq (hoDiagram p)
    (j := Truncated.HomotopyCategory.mk k) (α := α) (β := β) hlm
  obtain ⟨z, rfl⟩ := Truncated.HomotopyCategory.mk_surjective (V := (truncation 2).obj K) D
  obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq r
  exact ⟨z, e, hr⟩

end SSet.IsCardinalCompact
