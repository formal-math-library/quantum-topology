/-
The combinatorics of the Ran space: tuples of points indexed by finite sets and surjections.
-/
import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.CategoryTheory.Limits.Types.Colimits
import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
import Mathlib.Data.Set.Finite.Range

/-!
# Tuples up to surjections are finite subsets

Let `J` be any model of the category of non-empty finite sets and surjections: a category with a
faithful functor `U : J ⥤ Type u` whose values are finite and non-empty, whose morphisms are
exactly the surjections, and which meets every non-empty finite type. For a type `S`, the pairs
of `j : J` and a map `U j → S` form the category `CostructuredArrow U S`. We prove that the
range of the map separates its connected components and that each component has a final object,
the inclusion of the range. Consequently the colimit over `Jᵒᵖ` of the tuples `U j → S` is the
type of non-empty finite subsets of `S`, and more generally the colimit of the tuples equipped
with a datum depending only on their range, for instance marked points in the range, is the type
of non-empty finite subsets equipped with such a datum. This is the set-level form of the
statements that the Ran space is the colimit of the powers `X ^ I` and that the Ran space with
marked points is the colimit of the unions of graphs over them.

## Main results

* `CategoryTheory.FiniteSurjections.existsUnique_hom`: a tuple maps uniquely to an injective
  one with the same range.
* `CategoryTheory.FiniteSurjections.exists_isTerminal`: the tuples with a given range form a
  category with a final object.
* `CategoryTheory.FiniteSurjections.nonempty_isColimit_rangeCocone`: the colimit of tuples equipped with a
  datum on their range.
-/

universe u v w

namespace CategoryTheory

open Limits Opposite

/-- A functor `U` to types models the category of non-empty finite sets and surjections. -/
structure FiniteSurjections {J : Type v} [Category.{w} J] (U : J ⥤ Type u) : Prop where
  /-- The values are finite. -/
  finite : ∀ j, Finite (U.obj j)
  /-- The values are non-empty. -/
  nonempty : ∀ j, Nonempty (U.obj j)
  /-- Morphisms are surjections. -/
  surjective : ∀ ⦃i j⦄ (g : i ⟶ j), Function.Surjective (U.map g)
  /-- Every surjection comes from a unique morphism. -/
  existsUnique : ∀ ⦃i j⦄ (g : U.obj i → U.obj j), Function.Surjective g →
    ∃! h : i ⟶ j, ⇑(ConcreteCategory.hom (U.map h)) = g
  /-- Every non-empty finite type is in the image, up to bijection. -/
  essSurj : ∀ (T : Type u) [Finite T] [Nonempty T], ∃ j, Nonempty (U.obj j ≃ T)

namespace FiniteSurjections

variable {J : Type v} [Category.{w} J] {U : J ⥤ Type u} (hU : FiniteSurjections U) {S : Type u}

include hU

/-- The range of a tuple is unchanged by reindexing along a surjection. -/
theorem range_comp {i j : J} (g : i ⟶ j) (f : U.obj j → S) :
    Set.range (f ∘ U.map g) = Set.range f :=
  (hU.surjective g).range_comp f

/-- Every non-empty finite subset is the range of an injective tuple. -/
theorem exists_injective (T : Set S) (hT : T.Finite) (hne : T.Nonempty) :
    ∃ (j : J) (f : U.obj j → S), Function.Injective f ∧ Set.range f = T := by
  have := hT.to_subtype
  have := hne.to_subtype
  obtain ⟨j, ⟨e⟩⟩ := hU.essSurj T
  exact ⟨j, Subtype.val ∘ e, Subtype.val_injective.comp e.injective,
    by rw [e.surjective.range_comp, Subtype.range_coe]⟩

/-- A tuple maps uniquely to an injective tuple with the same range. -/
theorem existsUnique_hom {i j : J} (f : U.obj i → S) (f' : U.obj j → S)
    (hinj : Function.Injective f') (h : Set.range f = Set.range f') :
    ∃! g : i ⟶ j, f' ∘ U.map g = f := by
  have hmem : ∀ x, ∃ y, f' y = f x := fun x => h.subset ⟨x, rfl⟩
  choose q hq using hmem
  have hsurj : Function.Surjective q := fun y => by
    obtain ⟨x, hx⟩ := h.symm.subset ⟨y, rfl⟩
    exact ⟨x, hinj ((hq x).trans hx)⟩
  obtain ⟨g, hg, huniq⟩ := hU.existsUnique q hsurj
  refine ⟨g, ?_, fun g' hg' => huniq g' (funext fun x => hinj ((congrFun hg' x).trans (hq x).symm))⟩
  funext x
  simp [hg, hq x]

/-- The tuples with a given non-empty finite range form a category with a final object. -/
theorem exists_isTerminal (T : Set S) (hT : T.Finite) (hne : T.Nonempty) :
    ∃ o : ObjectProperty.FullSubcategory
      (fun o : CostructuredArrow U S => Set.range o.hom = T), Nonempty (IsTerminal o) := by
  obtain ⟨j, f, hinj, hrange⟩ := hU.exists_injective T hT hne
  refine ⟨⟨CostructuredArrow.mk (↾f), hrange⟩, ⟨?_⟩⟩
  have key (o : ObjectProperty.FullSubcategory
      (fun o : CostructuredArrow U S => Set.range o.hom = T)) :=
    hU.existsUnique_hom (fun x => o.obj.hom x) f hinj (o.property.trans hrange.symm)
  exact IsTerminal.ofUniqueHom
    (fun o => ObjectProperty.homMk (CostructuredArrow.homMk (key o).choose
      (by ext x; exact congrFun (key o).choose_spec.1 x)))
    (fun o g => by
      apply ObjectProperty.hom_ext
      apply CostructuredArrow.hom_ext
      exact (key o).choose_spec.2 _
        (funext fun x => ConcreteCategory.congr_hom (CostructuredArrow.w g.hom) x))

/-- The tuples equipped with a datum `W` on their range, as a presheaf of types on `J`. -/
def rangeDiagram (S : Type u) (W : Set S → Type u) : Jᵒᵖ ⥤ Type u where
  obj j := Σ f : U.obj j.unop → S, W (Set.range f)
  map g := ↾fun p => ⟨p.1 ∘ U.map g.unop, hU.range_comp g.unop p.1 ▸ p.2⟩
  map_id j := by
    refine ConcreteCategory.hom_ext _ _ fun p => ?_
    refine Sigma.ext (funext fun x => ?_) (eqRec_heq _ _)
    simp
  map_comp g g' := by
    refine ConcreteCategory.hom_ext _ _ fun p => ?_
    refine Sigma.ext (funext fun x => ?_) ((eqRec_heq _ _).trans ?_)
    · simp
    · exact ((eqRec_heq _ _).trans (eqRec_heq _ _)).symm

/-- Sending a tuple to its range, as a cocone on `rangeDiagram`. -/
def rangeCocone (S : Type u) (W : Set S → Type u) : Cocone (hU.rangeDiagram S W) where
  pt := Σ T : {T : Set S // T.Finite ∧ T.Nonempty}, W T.1
  ι :=
    { app := fun j => ↾fun p =>
        have := hU.finite j.unop
        have := hU.nonempty j.unop
        ⟨⟨Set.range p.1, Set.finite_range p.1, Set.range_nonempty p.1⟩, p.2⟩
      naturality := fun i j g => by
        refine ConcreteCategory.hom_ext _ _ fun p => ?_
        exact Sigma.ext (Subtype.ext (hU.range_comp g.unop p.1)) (eqRec_heq _ _) }

/-- The non-empty finite subsets with a datum are the colimit of the tuples with a datum on
their range. -/
theorem nonempty_isColimit_rangeCocone (S : Type u) (W : Set S → Type u) :
    Nonempty (IsColimit (hU.rangeCocone S W)) := by
  have key (p : (hU.rangeCocone S W).pt) := hU.exists_injective p.1.1 p.1.2.1 p.1.2.2
  choose j f hinj hrange using key
  let rep (p : (hU.rangeCocone S W).pt) : (hU.rangeDiagram S W).obj (op (j p)) :=
    ⟨f p, (hrange p).symm ▸ p.2⟩
  have hrep (p) : (hU.rangeCocone S W).ι.app (op (j p)) (rep p) = p := by
    refine Sigma.ext (Subtype.ext (hrange p)) ?_
    exact eqRec_heq _ _
  exact ⟨{
    desc := fun s => ↾fun p => s.ι.app (op (j p)) (rep p)
    fac := fun s i => by
      ext ⟨g, y⟩
      let p := (hU.rangeCocone S W).ι.app i ⟨g, y⟩
      obtain ⟨q, hq, -⟩ := hU.existsUnique_hom g (f p) (hinj p) (hrange p).symm
      have h : (hU.rangeDiagram S W).map q.op (rep p) = ⟨g, y⟩ := by
        refine Sigma.ext hq ?_
        exact (eqRec_heq _ _).trans (eqRec_heq _ _)
      change s.ι.app (op (j p)) (rep p) = _
      rw [← h]
      exact (ConcreteCategory.congr_hom (s.w q.op) (rep p)).symm
    uniq := fun s m hm => by
      ext p
      conv_lhs => rw [← hrep p]
      exact ConcreteCategory.congr_hom (hm (op (j p))) (rep p) }⟩

end FiniteSurjections

end CategoryTheory
