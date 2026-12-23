import Canon.HigherCat.NFold
import Canon.Lemmas.HigherCat.SegalSpaceIso

/-!
# Trisimplicial spaces as functors of three indices

A simplicial object in simplicial objects in simplicial spaces is a functor of three indices, a
3-uple simplicial space, and every 3-uple simplicial space arises like this up to isomorphism. The
3-uple Segal condition is the Segal condition in each of the three directions.

## Main results

* `Published3.TripleSpace.isNUpleSegal_tripleSpace_iff`: the Segal conditions.
* `Published3.TripleSpace.exists_tripleSpace_iso`: every 3-uple simplicial space arises.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat

namespace Published3.TripleSpace

noncomputable section

/-- The three indices of a family, one after another. -/
def indexFunctor : (Fin 3 → SimplexCategory)ᵒᵖ ⥤
    (SimplexCategoryᵒᵖ × SimplexCategoryᵒᵖ) × SimplexCategoryᵒᵖ :=
  ((Pi.eval _ 0).op.prod' (Pi.eval _ 1).op).prod' (Pi.eval _ 2).op

variable (W : SimplicialObject (SimplicialObject (SimplicialObject SSet.{u})))

/-- A trisimplicial space as a functor of three indices. -/
def tripleSpace : NUpleSimplicialSpace.{u} 3 :=
  indexFunctor ⋙ Functor.uncurry.obj (Functor.uncurry.obj W)

/-- The space at given indices. -/
theorem tripleSpace_obj (k : Fin 3 → SimplexCategory) :
    (tripleSpace W).obj (op k) = ((W.obj (op (k 0))).obj (op (k 1))).obj (op (k 2)) :=
  rfl

/-- The simplicial spaces in the first direction. -/
def sliceZero (k : Fin 3 → SimplexCategory) :
    (tripleSpace W).slice 0 k ≅
      W ⋙ (evaluation _ _).obj (op (k 1)) ⋙ (evaluation _ _).obj (op (k 2)) :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun {a b} f => by
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    show (((W.map f).app (op (k 1)) ≫ (W.obj b).map (𝟙 (op (k 1)))).app (op (k 2)) ≫
      ((W.obj b).obj (op (k 1))).map (𝟙 (op (k 2)))) = _
    simp

/-- The simplicial spaces in the second direction. -/
def sliceOne (k : Fin 3 → SimplexCategory) :
    (tripleSpace W).slice 1 k ≅ W.obj (op (k 0)) ⋙ (evaluation _ _).obj (op (k 2)) :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun {a b} f => by
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    show (((W.map (𝟙 (op (k 0)))).app a ≫ (W.obj (op (k 0))).map f).app (op (k 2)) ≫
      ((W.obj (op (k 0))).obj b).map (𝟙 (op (k 2)))) = _
    simp

/-- The simplicial spaces in the third direction. -/
def sliceTwo (k : Fin 3 → SimplexCategory) :
    (tripleSpace W).slice 2 k ≅ (W.obj (op (k 0))).obj (op (k 1)) :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun {a b} f => by
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    show (((W.map (𝟙 (op (k 0)))).app (op (k 1)) ≫ (W.obj (op (k 0))).map (𝟙 (op (k 1)))).app a ≫
      ((W.obj (op (k 0))).obj (op (k 1))).map f) = _
    simp

/-- A trisimplicial space is a 3-uple Segal space, as a functor of three indices, exactly when it
satisfies the Segal condition in its last, its middle and its first direction. -/
theorem isNUpleSegal_tripleSpace_iff :
    IsNUpleSegal (tripleSpace W) ↔
      (∀ k a : SimplexCategoryᵒᵖ, IsSegalSpace ((W.obj k).obj a)) ∧
      (∀ k b : SimplexCategoryᵒᵖ, IsSegalSpace (W.obj k ⋙ (evaluation _ _).obj b)) ∧
      ∀ a b : SimplexCategoryᵒᵖ,
        IsSegalSpace (W ⋙ (evaluation _ _).obj a ⋙ (evaluation _ _).obj b) := by
  constructor
  · intro h
    exact ⟨fun k a => (h 2 ![k.unop, a.unop, a.unop]).of_iso (sliceTwo W _),
      fun k b => (h 1 ![k.unop, b.unop, b.unop]).of_iso (sliceOne W _),
      fun a b => (h 0 ![a.unop, a.unop, b.unop]).of_iso (sliceZero W _)⟩
  · rintro ⟨h2, h1, h0⟩ i k
    fin_cases i
    · exact (h0 _ _).of_iso (sliceZero W k).symm
    · exact (h1 _ _).of_iso (sliceOne W k).symm
    · exact (h2 _ _).of_iso (sliceTwo W k).symm

/-- A family of three indices is the same as three indices one after another. -/
theorem isEquivalence_indexFunctor : indexFunctor.IsEquivalence where
  faithful := ⟨fun {k l f g} h => Quiver.Hom.unop_inj <| funext fun i => by
    fin_cases i
    · exact congrArg (fun p => p.1.1.unop) h
    · exact congrArg (fun p => p.1.2.unop) h
    · exact congrArg (fun p => p.2.unop) h⟩
  full := ⟨fun {k l} f => ⟨Quiver.Hom.op fun i => match i with
    | 0 => f.1.1.unop
    | 1 => f.1.2.unop
    | 2 => f.2.unop, rfl⟩⟩
  essSurj := ⟨fun p => ⟨op ![p.1.1.unop, p.1.2.unop, p.2.unop], ⟨Iso.refl _⟩⟩⟩

/-- Every 3-uple simplicial space is a trisimplicial space, up to isomorphism. -/
theorem exists_tripleSpace_iso (X : NUpleSimplicialSpace.{u} 3) :
    ∃ W : SimplicialObject (SimplicialObject (SimplicialObject SSet.{u})),
      Nonempty (tripleSpace W ≅ X) := by
  have := isEquivalence_indexFunctor
  let F := indexFunctor.inv ⋙ X
  refine ⟨Functor.curry.obj (Functor.curry.obj F), ⟨?_⟩⟩
  refine Functor.isoWhiskerLeft indexFunctor (Functor.uncurry.mapIso
    (Functor.currying.counitIso.app (Functor.curry.obj F)) ≪≫
      Functor.currying.counitIso.app F) ≪≫ ?_
  exact (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight indexFunctor.asEquivalence.unitIso.symm X ≪≫ X.leftUnitor

end

end Published3.TripleSpace
