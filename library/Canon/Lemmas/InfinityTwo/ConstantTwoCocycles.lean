import Canon.Lemmas.InfinityCat.TwoCocyclesNotContractible
import Canon.Lemmas.InfinityCat.ColimitTwoCocycles
import Canon.Lemmas.InfinityTwo.ConstantObject
import Canon.Lemmas.InfinityTwo.HoVertex
import Canon.Lemmas.SSet.FunctorComplexVertex
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Biproduct.NerveExt
import Mathlib.CategoryTheory.IsomorphismClasses

/-!
# The 2-category with one object, one arrow and a group of 2-arrows

The Kan complex `HigherCat.twoCocycles` is a model of `K(ℤ/2, 2)`. As an `(∞,2)`-category it has
one object, one arrow and the group with two elements as its 2-arrows. It is ordinary, but its
levels are not, and it is not equivalent to an `(∞,2)`-category whose space of objects is ordinary.

## Main results

* `AdditionalLemmas.isOrdinary_homCategory_twoCocycles`
* `AdditionalLemmas.not_isOrdinary_twoCocycles`
* `AdditionalLemmas.isEmpty_iso_const_twoCocycles`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial SimplicialCategory
  Opposite SSet InfinityCat HigherCat SimplicialObject

namespace AdditionalLemmas

/-! ### Classes of maps -/

section MapClasses

variable {A X Y : SSet.{u}}

/-- The classes of the maps from `A` to a simplicial set, up to isomorphism in the homotopy
category of maps. -/
noncomputable def mapClasses (A : SSet.{u}) : SSet.{u} ⥤ Type u :=
  ihom A ⋙ hoFunctor ⋙ isomorphismClasses

/-- A categorical equivalence is a bijection on classes of maps. -/
theorem isIso_mapClasses_map {F : X ⟶ Y} (hF : IsCategoricalEquivalence F) :
    IsIso ((mapClasses A).map F) := by
  have hE : (hoFunctor.map ((ihom A).map F)).toFunctor.IsEquivalence := hF A
  rw [isIso_iff_bijective]
  constructor
  · rintro ⟨a⟩ ⟨b⟩ h
    obtain ⟨i⟩ := Quotient.exact h
    exact Quotient.sound ⟨(hoFunctor.map ((ihom A).map F)).toFunctor.preimageIso i⟩
  · rintro ⟨b⟩
    exact ⟨Quotient.mk _ ((hoFunctor.map ((ihom A).map F)).toFunctor.objPreimage b),
      Quotient.sound ⟨(hoFunctor.map ((ihom A).map F)).toFunctor.objObjPreimageIso b⟩⟩

/-- There is at most one class of maps to a quasicategory exactly when all maps are naturally
equivalent. -/
theorem subsingleton_mapClasses_iff [X.Quasicategory] :
    Subsingleton ((mapClasses A).obj X) ↔ ∀ g g' : A ⟶ X, AreNaturallyEquivalent g g' := by
  let cls (g : A ⟶ X) := Truncated.HomotopyCategory.mk (V := (truncation 2).obj (sHom A X))
    (MapEdge.mapVertex g)
  refine ⟨fun h g g' => areNaturallyEquivalent_iff_nonempty_iso.2 (Quotient.exact
    (h.elim (Quotient.mk _ (cls g)) (Quotient.mk _ (cls g')))), fun h => ⟨?_⟩⟩
  rintro ⟨a⟩ ⟨b⟩
  obtain ⟨a, rfl⟩ := exists_hoFunctor_obj_eq _ a
  obtain ⟨b, rfl⟩ := exists_hoFunctor_obj_eq _ b
  rw [← diagramVertex_homOfVertex_eq a, ← diagramVertex_homOfVertex_eq b]
  exact Quotient.sound (areNaturallyEquivalent_iff_nonempty_iso.1
    (h (homOfVertex a) (homOfVertex b)))

/-- Isomorphic objects of the homotopy category of `(∞,2)`-categories have the same classes of
maps to their spaces of objects. -/
theorem nonempty_equiv_mapClasses (A : SSet.{u}) {S S' : InfinityTwoCat.{u}}
    (e : InfinityTwoCat.levelwiseEquiv.Q.obj S ≅ InfinityTwoCat.levelwiseEquiv.Q.obj S') :
    Nonempty ((mapClasses A).obj (S.obj _⦋0⦌) ≃ (mapClasses A).obj (S'.obj _⦋0⦌)) := by
  let G : InfinityTwoCat.{u} ⥤ Type u :=
    ObjectProperty.ι _ ⋙ (evaluation _ _).obj (op ⦋0⦌) ⋙ mapClasses A
  have h : InfinityTwoCat.levelwiseEquiv.{u}.IsInvertedBy G :=
    fun _ _ f hf => isIso_mapClasses_map (hf (op ⦋0⦌))
  let L := InfinityTwoCat.levelwiseEquiv.{u}.Q
  let i := Localization.fac G h L
  exact ⟨(i.symm.app S ≪≫ (Localization.lift G h L).mapIso e ≪≫ i.app S').toEquiv⟩

end MapClasses

/-! ### Cocycles -/

/-- A map to the simplicial set of cocycles is determined on a simplex of dimension at least three
by its restriction to the boundary. -/
theorem twoCocycles_hom_ext_boundary (n : ℕ) (f g : Δ[n + 3] ⟶ (twoCocycles : SSet.{0}))
    (h : ∂Δ[n + 3].ι ≫ f = ∂Δ[n + 3].ι ≫ g) : f = g := by
  rw [← cancel_mono twoCocycles.ι]
  refine hom_ext_cochainOf fun y => ?_
  have hy : y ∈ (∂Δ[n + 3] : (Δ[n + 3] : SSet.{0}).Subcomplex).obj (op ⦋2⦌) := by
    rw [boundary_obj_eq_univ 2 (n + 3) (by omega)]
    exact Set.mem_univ _
  exact congrArg (fun φ : (∂Δ[n + 3] : SSet.{0}) ⟶ twoCocycles =>
    cochainOf (φ ≫ twoCocycles.ι) ⟨y, hy⟩) h

/-- The arrows of the constant simplicial object at the simplicial set of cocycles form an
ordinary category. -/
theorem isOrdinary_homCategory_twoCocycles (x y : (twoCocycles : SSet.{0}) _⦋0⦌) :
    (homCategory ((Functor.const SimplexCategoryᵒᵖ).obj (twoCocycles : SSet.{0})) x y).IsOrdinary :=
  have := kanComplex_twoCocycles
  isOrdinary_homCategory_const twoCocycles_hom_ext_boundary x y

/-- The simplicial set of cocycles has one edge at most. -/
theorem subsingleton_twoCocycles_edge : Subsingleton ((twoCocycles : SSet.{0}) _⦋1⦌) :=
  ⟨fun _ _ => Subtype.ext ((subsingleton_twoCochains 1 (by decide)).elim _ _)⟩

/-- A map from the simplicial set of cocycles to an ordinary quasicategory is naturally equivalent
to a constant map. -/
theorem areNaturallyEquivalent_const_comp {X : SSet.{0}} (hX : X.IsOrdinary)
    (v : (twoCocycles : SSet.{0}) _⦋0⦌) (g : (twoCocycles : SSet.{0}) ⟶ X) :
    AreNaturallyEquivalent g (SSet.const v ≫ g) :=
  have := hX.1
  areNaturallyEquivalent_of_isCategoricalEquivalence (X := X)
    (Y := nerveFunctor.obj (hoFunctor.obj X)) hX.2
    (FieldTheoryResults.DefectTriple.nerve_hom_ext_of_edges fun e => congrArg
      (fun z => (nerveAdjunction.unit.app X).app (op ⦋1⦌) (g.app (op ⦋1⦌) z))
      (subsingleton_twoCocycles_edge.elim e
        ((SSet.const v : (twoCocycles : SSet.{0}) ⟶ twoCocycles).app (op ⦋1⦌) e)))

/-- The identity of the simplicial set of cocycles is not naturally equivalent to a constant
map. -/
theorem not_areNaturallyEquivalent_const_id (v : (twoCocycles : SSet.{0}) _⦋0⦌) :
    ¬ AreNaturallyEquivalent (SSet.const v) (𝟙 (twoCocycles : SSet.{0})) := by
  rintro ⟨H, H₀, H₁, -⟩
  exact (TwoCocyclesMapSpace.isEmpty_homotopy_const_id v).false
    { h := H, h₀ := H₀, h₁ := H₁, rel := by ext m ⟨⟨_, hx⟩, _⟩; exact hx.elim }

/-- The simplicial set of cocycles is not ordinary. -/
theorem not_isOrdinary_twoCocycles : ¬ (twoCocycles : SSet.{0}).IsOrdinary := by
  intro h
  have := kanComplex_twoCocycles
  obtain ⟨u⟩ := nonempty_unique_twoCocycles_vertex
  exact not_areNaturallyEquivalent_const_id u.default
    (areNaturallyEquivalent_const_comp h u.default (𝟙 _)).symm

/-- The constant simplicial object at the simplicial set of cocycles is not equivalent to an
`(∞,2)`-category whose space of objects is ordinary. -/
theorem isEmpty_iso_const_twoCocycles
    (h : IsInfinityTwoCategory ((Functor.const SimplexCategoryᵒᵖ).obj (twoCocycles : SSet.{0})))
    (S : InfinityTwoCat.{0}) (hS : (S.obj _⦋0⦌).IsOrdinary) :
    IsEmpty (InfinityTwoCat.levelwiseEquiv.Q.obj ⟨_, h⟩ ≅
      InfinityTwoCat.levelwiseEquiv.Q.obj S) := by
  refine ⟨fun e => ?_⟩
  have := kanComplex_twoCocycles
  have := hS.1
  obtain ⟨u⟩ := nonempty_unique_twoCocycles_vertex
  have h₀ : Subsingleton ((mapClasses Δ[0]).obj (twoCocycles : SSet.{0})) :=
    subsingleton_mapClasses_iff.2 fun g g' => by
      rw [SSet.yonedaEquiv.injective ((u.uniq (SSet.yonedaEquiv g)).trans (u.uniq _).symm)]
      exact areNaturallyEquivalent_refl _
  obtain ⟨i₀⟩ := nonempty_equiv_mapClasses Δ[0] e
  have h₁ : Subsingleton ((mapClasses Δ[0]).obj (S.obj _⦋0⦌)) :=
    @Function.Injective.subsingleton _ _ _ i₀.symm.injective h₀
  have h₂ : Subsingleton ((mapClasses (twoCocycles : SSet.{0})).obj (S.obj _⦋0⦌)) :=
    subsingleton_mapClasses_iff.2 fun g g' =>
      ((areNaturallyEquivalent_const_comp hS u.default g).trans
        ((subsingleton_mapClasses_iff.1 h₁ (SSet.const u.default ≫ g)
          (SSet.const u.default ≫ g')).comp_left (stdSimplex.isTerminalObj₀.from _))).trans
            (areNaturallyEquivalent_const_comp hS u.default g').symm
  obtain ⟨i₁⟩ := nonempty_equiv_mapClasses (twoCocycles : SSet.{0}) e
  have h₃ : Subsingleton ((mapClasses (twoCocycles : SSet.{0})).obj (twoCocycles : SSet.{0})) :=
    i₁.injective.subsingleton
  exact not_areNaturallyEquivalent_const_id u.default (subsingleton_mapClasses_iff.1 h₃ _ _)

end AdditionalLemmas
