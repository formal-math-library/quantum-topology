import Canon.Lemmas.CobordismProgram.HalfDualizable.ClassificationComplete
import Canon.Lemmas.HigherCat.BicharacterDelooping
import Canon.Lemmas.HigherCat.EmbeddingFibre
import Canon.Lemmas.HigherCat.HoPullbackComplete
import Canon.Lemmas.HigherFusion.Ribbon.Delooping.ChainEdges
import Canon.Lemmas.HigherFusion.Ribbon.Delooping.Grid

/-!
# The grid delooping is hybrid and connected

Grids with no step in one of their directions form a category equivalent to the point, and grids
over a sum of two ordinals are pairs of grids, so the first two directions of the grid delooping
are Segal directions with contractible objects; in the last direction it is the classification
diagram of the category of grids.

## Main results

* `HigherFusion.kanComplex_gridDelooping`: its levels are Kan complexes.
* `HigherFusion.isKMonoidal_gridDelooping`: it is a 2-fold delooping.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat

noncomputable section

namespace HigherFusion

section Pairs

variable {C A B : Type} [SmallCategory C] [SmallCategory A] [SmallCategory B] (F : C ⥤ A)
  (G : C ⥤ B)
  [(F.prod' G).IsEquivalence]

/-- Into pairs, powers of an equivalence are equivalences. -/
theorem isEquivalence_pi_prod' (I : Type) :
    ((Functor.pi fun _ : I => F).prod' (Functor.pi fun _ : I => G)).IsEquivalence where
  faithful := ⟨fun h => funext fun i => (F.prod' G).map_injective
    (Prod.ext (congrFun (congrArg Prod.fst h) i) (congrFun (congrArg Prod.snd h) i))⟩
  full := ⟨fun {x y} g => ⟨fun i => (F.prod' G).preimage (X := x i) (Y := y i) (g.1 i, g.2 i),
    Prod.ext (funext fun i => congrArg Prod.fst ((F.prod' G).map_preimage (g.1 i, g.2 i)))
      (funext fun i => congrArg Prod.snd ((F.prod' G).map_preimage (g.1 i, g.2 i)))⟩⟩
  essSurj := ⟨fun y => ⟨fun i => (F.prod' G).objPreimage (y.1 i, y.2 i),
    ⟨Iso.prod
      (Pi.isoMk fun i =>
        (CategoryTheory.Prod.fst A B).mapIso ((F.prod' G).objObjPreimageIso (y.1 i, y.2 i)))
      (Pi.isoMk fun i =>
        (CategoryTheory.Prod.snd A B).mapIso ((F.prod' G).objObjPreimageIso (y.1 i, y.2 i)))⟩⟩⟩

/-- Into pairs, cores of an equivalence are equivalences. -/
theorem isEquivalence_core_prod' : (F.core.prod' G.core).IsEquivalence where
  faithful := ⟨fun h => Core.hom_ext ((F.prod' G).map_injective
    (Prod.ext (congrArg (fun k => k.1.iso.hom) h) (congrArg (fun k => k.2.iso.hom) h)))⟩
  full := ⟨fun {x y} g =>
    ⟨⟨(F.prod' G).preimageIso (X := x.of) (Y := y.of) (g.1.iso.prod g.2.iso)⟩,
      Prod.ext (Core.hom_ext (congrArg Prod.fst ((F.prod' G).map_preimage _)))
        (Core.hom_ext (congrArg Prod.snd ((F.prod' G).map_preimage _)))⟩⟩
  essSurj := ⟨fun y => ⟨⟨(F.prod' G).objPreimage (y.1.of, y.2.of)⟩,
    ⟨Iso.prod
      (Core.isoMk ((CategoryTheory.Prod.fst A B).mapIso
        ((F.prod' G).objObjPreimageIso (y.1.of, y.2.of))))
      (Core.isoMk ((CategoryTheory.Prod.snd A B).mapIso
        ((F.prod' G).objObjPreimageIso (y.1.of, y.2.of))))⟩⟩⟩

/-- Into pairs, diagrams in an equivalence are equivalences. -/
theorem isEquivalence_whiskeringRight_prod' (J : Type) [SmallCategory J] :
    (((Functor.whiskeringRight J C A).obj F).prod'
      ((Functor.whiskeringRight J C B).obj G)).IsEquivalence :=
  let e : (Functor.whiskeringRight J C (A × B)).obj (F.prod' G) ⋙ functorProdToProdFunctor J A B ≅
      ((Functor.whiskeringRight J C A).obj F).prod' ((Functor.whiskeringRight J C B).obj G) :=
    Iso.refl _
  have : (functorProdToProdFunctor J A B).IsEquivalence :=
    inferInstanceAs (functorProdFunctorEquiv J A B).inverse.IsEquivalence
  Functor.isEquivalence_of_iso e

end Pairs

/-- A category with exactly one morphism between any two objects: it is equivalent to the point. -/
abbrev IsPoint (C : Type*) [Category C] : Prop :=
  Nonempty C ∧ ∀ a b : C, Nonempty (Unique (a ⟶ b))

section Point

variable {C : Type*} [Category C]

/-- Chains without steps form the point. -/
theorem isPoint_chain (M : Type*) [Category M] [MonoidalCategory M] {n : SimplexCategory}
    (h : n.len = 0) : IsPoint (Chain M n) := by
  have := Chain.isEquivalence_edges (M := M) (n := n)
  have : IsEmpty (Fin n.len) := by rw [h]; infer_instance
  exact ⟨⟨(Chain.edges M n).objPreimage isEmptyElim⟩, fun a b =>
    ⟨{ default := (Chain.edges M n).preimage isEmptyElim
       uniq := fun f => (Chain.edges M n).map_injective (funext isEmptyElim) }⟩⟩

/-- Chains in the point form the point. -/
theorem IsPoint.chain [MonoidalCategory C] (h : IsPoint C) (n : SimplexCategory) :
    IsPoint (Chain C n) := by
  have := Chain.isEquivalence_edges (M := C) (n := n)
  exact ⟨⟨(Chain.edges C n).objPreimage fun _ => h.1.some⟩, fun a b =>
    ⟨{ default := (Chain.edges C n).preimage fun r => (h.2 _ _).some.default
       uniq := fun f => (Chain.edges C n).map_injective
        (funext fun r => (@Subsingleton.elim _ (h.2 _ _).some.instSubsingleton _ _)) }⟩⟩

/-- The nerve of the isomorphisms of diagrams in the point is contractible. -/
theorem IsPoint.isWeakEquivalence_toUnit {C : Type} [SmallCategory C] (h : IsPoint C) (J : Type)
    [SmallCategory J] : HigherCat.IsWeakEquivalence (toUnit (nerve (Core (J ⥤ C)))) := by
  have hu : ∀ a b : C, Subsingleton (a ⟶ b) := fun a b => (h.2 a b).some.instSubsingleton
  let K : Core (J ⥤ C) ⥤ Codiscrete PUnit := Codiscrete.functor fun _ => PUnit.unit
  have : K.IsEquivalence :=
    { faithful := ⟨fun _ => Core.hom_ext (NatTrans.ext (funext fun _ => (hu _ _).elim _ _))⟩
      full := ⟨fun {a b} _ => ⟨⟨NatIso.ofComponents
        (fun j => ⟨(h.2 _ _).some.default, (h.2 _ _).some.default, (hu _ _).elim _ _,
          (hu _ _).elim _ _⟩) fun _ => (hu _ _).elim _ _⟩, rfl⟩⟩
      essSurj := ⟨fun _ => ⟨⟨(Functor.const J).obj h.1.some⟩, ⟨Iso.refl _⟩⟩⟩ }
  have e : toUnit (nerve (Core (J ⥤ C))) =
      nerveMap K ≫ toUnit (nerve (Codiscrete PUnit)) := toUnit_unique _ _
  rw [e]
  exact (isWeakEquivalence_nerveMap_of_isEquivalence K).comp
    (isWeakEquivalence_toUnit_nerve_codiscrete PUnit)

end Point

variable (E : Type) [SmallCategory E] [MonoidalCategory E] [BraidedCategory E]

/-- Grids without steps in one direction form the point. -/
theorem isPoint_grid {a b : SimplexCategory} (h : a.len = 0 ∨ b.len = 0) : IsPoint (Grid E a b) :=
  letI := rowMonoidal E a
  h.elim (fun ha => (isPoint_chain E ha).chain b) fun hb => isPoint_chain (Chain E a) hb

/-- The levels are Kan complexes. -/
theorem kanComplex_gridDelooping (k : (Fin 3 → SimplexCategory)ᵒᵖ) :
    SSet.KanComplex ((gridDelooping E).obj k) :=
  kanComplex_nerve_of_groupoid ((gridDiagram E).obj k)

/-- A level without steps in one of the first two directions is contractible. -/
theorem isWeakEquivalence_toUnit_gridDelooping {k : Fin 3 → SimplexCategory}
    (h : (k 0).len = 0 ∨ (k 1).len = 0) :
    HigherCat.IsWeakEquivalence (toUnit ((gridDelooping E).obj (op k))) :=
  (isPoint_grid E h).isWeakEquivalence_toUnit _

/-- Grids over a sum in the first direction are pairs of grids. -/
theorem isEquivalence_split_first (m l : ℕ) (b : SimplexCategory) :
    ((Grid.restrict (E := E) (SimplexCategory.subinterval (n := m + l) 0 m (by omega))
        (𝟙 b)).prod'
      (Grid.restrict (SimplexCategory.subinterval (n := m + l) m l le_rfl)
        (𝟙 b))).IsEquivalence := by
  let θL := SimplexCategory.subinterval (n := m + l) 0 m (by omega)
  let θR := SimplexCategory.subinterval (n := m + l) m l le_rfl
  let ed := fun a => @Chain.edges (Chain E a) _ (rowMonoidal E a) b
  have he : ∀ a, (ed a).IsEquivalence := fun a =>
    @Chain.isEquivalence_edges (Chain E a) _ (rowMonoidal E a) b
  have := Chain.isEquivalence_split E m l
  have := isEquivalence_pi_prod' (Chain.restrict (M := E) θL) (Chain.restrict θR) (Fin b.len)
  let L := (ed ⦋m⦌).prod (ed ⦋l⦌)
  have := he ⦋m⦌
  have := he ⦋l⦌
  have := he ⦋m + l⦌
  have : L.IsEquivalence :=
    inferInstanceAs (Functor.IsEquivalence
      ((ed ⦋m⦌).asEquivalence.prod (ed ⦋l⦌).asEquivalence).functor)
  let e : (Grid.restrict (E := E) θL (𝟙 b)).prod' (Grid.restrict θR (𝟙 b)) ⋙ L ≅
      ed ⦋m + l⦌ ⋙ (Functor.pi fun _ => Chain.restrict θL).prod'
        (Functor.pi fun _ => Chain.restrict θR) :=
    Iso.refl _
  have := Functor.isEquivalence_of_iso e.symm
  exact Functor.isEquivalence_of_comp_right _ L

/-- Grids over a sum in the second direction are pairs of grids. -/
theorem isEquivalence_split_second (a : SimplexCategory) (m l : ℕ) :
    ((Grid.restrict (E := E) (𝟙 a)
        (SimplexCategory.subinterval (n := m + l) 0 m (by omega))).prod'
      (Grid.restrict (𝟙 a)
        (SimplexCategory.subinterval (n := m + l) m l le_rfl))).IsEquivalence :=
  letI := rowMonoidal E a
  Chain.isEquivalence_split (Chain E a) m l

/-- The grid delooping satisfies the Segal condition in the first two directions. -/
theorem isSegalSpace_slice_gridDelooping {i : Fin 3} (hi : i = 0 ∨ i = 1)
    (k : Fin 3 → SimplexCategory) : IsSegalSpace ((gridDelooping E).slice i k) := by
  refine isSegalSpace_nerve_of_isEquivalence ((sliceFunctor i k).op ⋙ gridDiagram E)
    (fun _ => kanComplex_gridDelooping E _) (isWeakEquivalence_toUnit_gridDelooping E ?_)
    fun m l => ?_
  · rcases hi with rfl | rfl
    · exact .inl rfl
    · exact .inr rfl
  · rcases hi with rfl | rfl
    · let F := (Functor.whiskeringRight (Fin ((k 2).len + 1)) _ _).obj (Grid.restrict (E := E)
        (SimplexCategory.subinterval (n := m + l) 0 m (by omega)) (𝟙 (k 1)))
      let G := (Functor.whiskeringRight (Fin ((k 2).len + 1)) _ _).obj (Grid.restrict (E := E)
        (SimplexCategory.subinterval (n := m + l) m l le_rfl) (𝟙 (k 1)))
      have := isEquivalence_split_first E m l (k 1)
      have : (F.prod' G).IsEquivalence := isEquivalence_whiskeringRight_prod' _ _ _
      exact isEquivalence_core_prod' F G
    · let F := (Functor.whiskeringRight (Fin ((k 2).len + 1)) _ _).obj (Grid.restrict (E := E)
        (𝟙 (k 0)) (SimplexCategory.subinterval (n := m + l) 0 m (by omega)))
      let G := (Functor.whiskeringRight (Fin ((k 2).len + 1)) _ _).obj (Grid.restrict (E := E)
        (𝟙 (k 0)) (SimplexCategory.subinterval (n := m + l) m l le_rfl))
      have := isEquivalence_split_second E (k 0) m l
      have : (F.prod' G).IsEquivalence := isEquivalence_whiskeringRight_prod' _ _ _
      exact isEquivalence_core_prod' F G

/-- In the last direction it is the classification diagram of the grids. -/
theorem isCompleteSegalSpace_slice_gridDelooping (k : Fin 3 → SimplexCategory) :
    IsCompleteSegalSpace ((gridDelooping E).slice 2 k) :=
  IsCompleteSegalSpace.of_iso
    (NatIso.ofComponents (fun _ => Iso.refl _) fun _ => rfl :
      isoNerve (Grid E (k 0) (k 1)) ≅ (gridDelooping E).slice 2 k)
    (CobordismProgram.HalfDualizableTarget.isCompleteSegalSpace_classification
      (C := Grid E (k 0) (k 1)))

/-- **The grid delooping of a braided monoidal category is a 2-fold delooping.** -/
theorem isKMonoidal_gridDelooping : IsKMonoidal 2 0 (gridDelooping E) := by
  have hz : ∀ i : Fin 3, i = 0 ∨ i = 1 → ∀ k z : Fin 3 → SimplexCategory,
      HigherCat.IsWeakEquivalence
        (toUnit (((freezeFunctor i k).op ⋙ gridDelooping E).obj (op z))) := by
    rintro i (rfl | rfl) k z
    · exact isWeakEquivalence_toUnit_gridDelooping E (.inl rfl)
    · exact isWeakEquivalence_toUnit_gridDelooping E (.inr rfl)
  have hmap : ∀ i : Fin 3, i = 0 ∨ i = 1 → ∀ (k : Fin 3 → SimplexCategory) {x y} (f : x ⟶ y),
      HigherCat.IsWeakEquivalence (((freezeFunctor i k).op ⋙ gridDelooping E).map f) := by
    intro i hi k x y f
    refine IsWeakEquivalence.of_comp_right (hz i hi k y.unop) ?_
    rw [toUnit_unique (_ ≫ toUnit _) (toUnit _)]
    exact hz i hi k x.unop
  refine ⟨⟨⟨fun i k => ?_, fun i k x => ?_⟩, fun k => kanComplex_gridDelooping E _,
    fun i hi k => ?_, fun i hi => ?_⟩, fun j hj i hi k => ?_⟩
  · fin_cases i
    · exact isSegalSpace_slice_gridDelooping E (.inl rfl) k
    · exact isSegalSpace_slice_gridDelooping E (.inr rfl) k
    · exact (isCompleteSegalSpace_slice_gridDelooping E k).1
  · fin_cases i
    · exact hmap 0 (.inl rfl) k _
    · exact hmap 1 (.inr rfl) k _
    · have : IsIso ((freezeFunctor (2 : Fin 3) k).map (toZero x)) :=
        (isIso_pi_iff _).2 fun j => by fin_cases j <;> exact inferInstanceAs (IsIso (𝟙 _))
      exact isWeakEquivalence_of_isIso
        ((gridDelooping E).map ((freezeFunctor (2 : Fin 3) k).map (toZero x)).op)
  · obtain rfl : i = 2 := Fin.ext (by omega)
    exact isCompleteSegalSpace_slice_gridDelooping E _
  · have hi' : i = 0 ∨ i = 1 := by fin_cases i <;> simp at hi ⊢
    refine (satisfiesSC_iff_isWeakEquivalence _ _).2 fun k =>
      ⟨⟨PUnit, discreteHomEquiv.symm fun _ => PUnit.unit, IsWeakEquivalence.of_comp_right
        ((isWeakEquivalence_toUnit_discrete_iff PUnit).2 ⟨inferInstance⟩) ?_⟩, fun x => ?_⟩
    · rw [toUnit_unique (_ ≫ toUnit _) (toUnit _)]
      exact hz i hi' k (zeroIndex 3)
    · exact hmap i hi' k (toZero x).op
  · obtain rfl : i = 1 := Fin.ext (by omega)
    exact isWeakEquivalence_toUnit_gridDelooping E (.inr rfl)

end HigherFusion

end
