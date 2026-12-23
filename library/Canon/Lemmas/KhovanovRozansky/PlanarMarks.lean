import Canon.KhovanovRozansky.ClosedGraph
import Canon.Lemmas.CombinatorialMap.QuotientCount

/-!
# Planar marked graphs and the names of their marks

The condition `KhovanovRozansky.IsPlanar` on the wide edges and arcs of a marked graph does not
depend on the names of the marks: it is kept when the marks are renamed by an injective map into
a finite type.  A mark of the larger type that is not a name has two sides, which are faces of
their own, and is a connected piece of its own, so that both sides of Euler's formula grow by
two.

## Main statements

* `KhovanovRozansky.isPlanar_map_iff`: renaming the marks by an injective map neither creates nor
  destroys planarity.
-/

namespace KhovanovRozansky

open CombinatorialMapB

variable {M M' : Type}

/-- The faces that the marks see after the marks are renamed by an injective map: the faces seen
before, and the two sides of each mark that is not a name. -/
theorem natCard_quot_alongFace_map [Finite M'] {f : M → M'} (hf : Function.Injective f)
    (wide : List (Fin 4 → M)) (arcs : List (M × M)) :
    Nat.card (Quot (AlongFace (wide.map fun t => f ∘ t) (arcs.map (Prod.map f f)))) =
      Nat.card (Quot (AlongFace wide arcs)) + 2 * Nat.card {y : M' // y ∉ Set.range f} := by
  have key := natCard_quot_eq_add_of_injective (R := AlongFace wide arcs)
    (R' := AlongFace (wide.map fun t => f ∘ t) (arcs.map (Prod.map f f)))
    (Prod.map f (id : Bool → Bool)) (hf.prodMap Function.injective_id) ?_ ?_
  · rw [key]
    congr 1
    have e : {y : M' × Bool // y ∉ Set.range (Prod.map f (id : Bool → Bool))} ≃
        {y : M' // y ∉ Set.range f} × Bool :=
      { toFun := fun y => (⟨y.1.1, fun ⟨a, ha⟩ => y.2 ⟨(a, y.1.2), Prod.ext ha rfl⟩⟩, y.1.2)
        invFun := fun y => ⟨(y.1.1, y.2), fun ⟨a, ha⟩ => y.1.2 ⟨a.1, congrArg Prod.fst ha⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [Nat.card_congr e, Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool,
      mul_comm]
  · rintro a b (⟨h2, hmem⟩ | ⟨t, ht, h⟩)
    · exact Or.inl ⟨h2, List.mem_map.2 ⟨_, hmem, rfl⟩⟩
    · refine Or.inr ⟨f ∘ t, List.mem_map.2 ⟨t, ht, rfl⟩, ?_⟩
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
  · rintro ⟨x1, x2⟩ ⟨y1, y2⟩ (⟨h2, hmem⟩ | ⟨t', ht', h⟩)
    · obtain ⟨p, hp, hpe⟩ := List.mem_map.1 hmem
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpe
      exact Or.inr ⟨(p.2, x2), (p.1, y2), rfl, rfl, Or.inl ⟨h2, hp⟩⟩
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 ht'
      refine Or.inr ?_
      rcases h with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
      · exact ⟨(t 3, true), (t 0, true), h, h', Or.inr ⟨t, ht, Or.inl ⟨rfl, rfl⟩⟩⟩
      · exact ⟨(t 2, false), (t 1, false), h, h', Or.inr ⟨t, ht, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩⟩
      · exact ⟨(t 0, false), (t 1, true), h, h',
          Or.inr ⟨t, ht, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩⟩
      · exact ⟨(t 3, false), (t 2, true), h, h',
          Or.inr ⟨t, ht, Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩⟩

/-- The connected pieces after the marks are renamed by an injective map: the pieces before, and
each mark that is not a name. -/
theorem natCard_quot_onPiece_map [Finite M'] {f : M → M'} (hf : Function.Injective f)
    (wide : List (Fin 4 → M)) (arcs : List (M × M)) :
    Nat.card (Quot (OnPiece (wide.map fun t => f ∘ t) (arcs.map (Prod.map f f)))) =
      Nat.card (Quot (OnPiece wide arcs)) + Nat.card {y : M' // y ∉ Set.range f} := by
  refine natCard_quot_eq_add_of_injective f hf ?_ ?_
  · rintro a b (hmem | ⟨t, ht, i, j, rfl, rfl⟩)
    · exact Or.inl (List.mem_map.2 ⟨_, hmem, rfl⟩)
    · exact Or.inr ⟨f ∘ t, List.mem_map.2 ⟨t, ht, rfl⟩, i, j, rfl, rfl⟩
  · rintro x y (hmem | ⟨t', ht', i, j, rfl, rfl⟩)
    · obtain ⟨p, hp, hpe⟩ := List.mem_map.1 hmem
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpe
      exact Or.inr ⟨p.2, p.1, rfl, rfl, Or.inl hp⟩
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 ht'
      exact Or.inr ⟨t i, t j, rfl, rfl, Or.inr ⟨t, ht, i, j, rfl, rfl⟩⟩

/-- **Planarity does not depend on the names of the marks.**  The wide edges and arcs obtained
by renaming the marks by an injective map into a finite type are those of a planar graph exactly
when the given ones are. -/
theorem isPlanar_map_iff [Finite M'] {f : M → M'} (hf : Function.Injective f)
    (wide : List (Fin 4 → M)) (arcs : List (M × M)) :
    IsPlanar (wide.map fun t => f ∘ t) (arcs.map (Prod.map f f)) ↔ IsPlanar wide arcs := by
  unfold IsPlanar
  rw [natCard_quot_alongFace_map hf, natCard_quot_onPiece_map hf, List.length_map]
  omega

end KhovanovRozansky
