import Canon.HigherFusion.FusionTwo.Classification.WittContext
import Mathlib.CategoryTheory.Retract

/-!
# Diagrams in the Morita 4-category of braided multifusion categories

The Morita 4-category `Mor_2^ss` has braided multifusion categories as objects, central multifusion
categories as 1-morphisms, composed by the relative tensor product, and bimodule categories as
2-morphisms.  It is given by its diagrams of the shapes of preordered sets.  A diagram is a linear
3-category in semistrict form, a linear Gray category, with modules over the braided categories as
endomorphisms of its objects.

## Main definitions

* `FurtherNotions.MugerFibre.IsRelativeProduct D x y`: the composite of `x` and `y` is their relative
  tensor product.
* `FurtherNotions.MugerFibre.IsMoritaDiagram r D`: diagrams of the shape `r` in `Mor_2^ss`.
* `FurtherNotions.MugerFibre.MoritaDiagram k r`: the category of these diagrams and their equivalences.
* `FurtherNotions.MugerFibre.moritaObjects k`: the 4-groupoid of objects of `Mor_2^ss`.
-/

universe w u

open CategoryTheory HigherFusion

namespace FurtherNotions.MugerFibre

section

variable {k : Type w} [Field k] {ι κ : Type}

/-- Let `x` be a 1-morphism from `i` to `j` and `y` one from `j` to `l`.  The endomorphisms of the
composite `x ⊗ y` are the *relative tensor product* `End x ⊠_B End y` over the braided category `B`
of endomorphisms of the unit of `j`: `(c, d) ↦ c ⊗ d` is the universal balanced functor
(`FurtherNotions.MugerFibre.isRelativeProduct_iff`).

In terms of products, the endomorphisms of `x ⊗ y` are the retracts of the products `c ⊗ d` with `c`
in `End x` and `d` in `End y`, and the morphisms from `c ⊗ 1` to `1 ⊗ d` are the morphisms from `c`
to `R d`, which acts on `x`, for the right adjoint `R` of the action of `B` on `y`.

See more: dhjnppry-classification-fusion-2 p.26
Convention: `C₁ ⊠_B C₂` in terms of its products; as `C₁` and `C₂` have duals, the morphisms between products are those from `c ⊗ 1` to `1 ⊗ d`. -/
structure IsRelativeProduct (D : LinearGrayCat.{w, u} k ι) {i j l : ι} (x : D.hom i j)
    (y : D.hom j l) : Prop where
  /-- Every endomorphism is a retract of a product. -/
  exists_retract (h : D.tensor x y ⟶ D.tensor x y) : ∃ (c : x ⟶ x) (d : y ⟶ y),
    Nonempty (Retract h (((D.right y).map x x).obj c ≫ ((D.left x).map y y).obj d))
  /-- The morphisms from `c ⊗ 1` to `1 ⊗ d` are those from `c` to `R d`. -/
  bijective {R : (y ⟶ y) ⥤ D.EndUnit j} (A : D.actRight y ⊣ R) (c : x ⟶ x) (d : y ⟶ y) :
    Function.Bijective fun φ : c ⟶ (D.actLeft x).obj (R.obj d) =>
      ((D.right y).map x x).map φ ≫ eqToHom (D.act_middle x y (R.obj d)) ≫
        ((D.left x).map y y).map (A.counit.app d)

/-- A linear Gray category `D` is a *diagram of the shape* `r` in the Morita 4-category `Mor_2^ss`
of braided multifusion categories, where `r` is a relation on its objects, a preorder as soon as
there is a diagram.  Strings of `n` 1-morphisms with their composites have the order of `0, …, n` as
shape, and the 4-groupoid of objects consists of the diagrams in which `r` always holds.

* An object `i` is a braided multifusion category: that of the endomorphisms of the unit of `i`.  It
  generates `D.hom i i`, which is the 2-category of its modules.
* A 1-morphism `x` from `i` to `j` is a multifusion category, that of its endomorphisms, on which
  these braided categories act centrally (`HigherFusion.LinearGrayCat.centralLeft`,
  `HigherFusion.LinearGrayCat.centralRight`).  It generates `D.hom i j`, which is the bimodule
  2-category of its modules.
* Two 1-morphisms `x` and `y` from `i` to `j` are joined by the finite semisimple bimodule category
  `x ⟶ y`, an invertible 2-morphism.
* Composition is the relative tensor product.

See more: dhjnppry-classification-fusion-2 p.25
See more: dhjnppry-classification-fusion-2 p.26
Convention: the diagrams are semistrict; the 2-categories of modules are given by generating objects, up to sums and condensations; of the 2-morphisms only the invertible ones, as the source uses the underlying (4,1)-category; a 1-morphism from `i` to `j` goes from the braided category of `j` to that of `i` in the source's notation; any field. -/
structure IsMoritaDiagram (r : ι → ι → Prop) (D : LinearGrayCat.{w, u} k ι) : Prop where
  /-- There are 1-morphisms from `i` to `j` if and only if `r i j`. -/
  nonempty_iff (i j : ι) : Nonempty (D.hom i j) ↔ r i j
  /-- Each 1-morphism from `i` to `j` generates the others. -/
  generates {i j : ι} (x : D.hom i j) : (D.hom i j).Generates fun _ : PUnit.{1} => x
  /-- The categories of morphisms between 1-morphisms are finite semisimple. -/
  isFiniteSemisimple {i j : ι} (x y : D.hom i j) : Linear.IsFiniteSemisimple k (x ⟶ y)
  /-- These morphisms have adjoints. -/
  hasAdjoints {i j : ι} {x y : D.hom i j} (f : x ⟶ y) : Bicategory.HasAdjoints f
  /-- The 1-morphisms have duals where there are some in the other direction. -/
  hasDuals {i j : ι} (h : r j i) (x : D.hom i j) :
    (∃ y, D.IsDualPair x y) ∧ ∃ y, D.IsDualPair y x
  /-- The composites are relative tensor products. -/
  isRelativeProduct {i j l : ι} (x : D.hom i j) (y : D.hom j l) : IsRelativeProduct D x y

/-- Diagrams restrict along maps of sets of objects. -/
theorem IsMoritaDiagram.reindex {r : ι → ι → Prop} {D : LinearGrayCat.{w, u} k ι}
    (hD : IsMoritaDiagram r D) (f : κ → ι) :
    IsMoritaDiagram (fun a b => r (f a) (f b)) (D.reindex f) where
  nonempty_iff a b := hD.nonempty_iff (f a) (f b)
  generates := hD.generates
  isFiniteSemisimple := hD.isFiniteSemisimple
  hasAdjoints := hD.hasAdjoints
  hasDuals := hD.hasDuals
  isRelativeProduct x y := ⟨(hD.isRelativeProduct x y).1, (hD.isRelativeProduct x y).2⟩

/-- The diagrams of the shape `r` in the Morita 4-category `Mor_2^ss`. -/
structure MoritaDiagram (k : Type w) [Field k] (r : ι → ι → Prop) where
  /-- The linear Gray category. -/
  toGrayCat : LinearGrayCat.{w, u} k ι
  /-- It is a diagram. -/
  isMoritaDiagram : IsMoritaDiagram r toGrayCat

/-- The equivalences of diagrams are the weak equivalences of linear Gray categories. -/
instance (r : ι → ι → Prop) : Category (MoritaDiagram.{w, u} k r) where
  Hom X Y := {Φ : X.toGrayCat ⟶ Y.toGrayCat // LinearGrayCat.Functor.IsWeakEquivalence Φ}
  id X := ⟨𝟙 X.toGrayCat, LinearGrayCat.Functor.isWeakEquivalence_id _⟩
  comp f g := ⟨f.1 ≫ g.1, f.2.comp g.2⟩
  id_comp f := Subtype.ext (Category.id_comp f.1)
  comp_id f := Subtype.ext (Category.comp_id f.1)
  assoc f g h := Subtype.ext (Category.assoc f.1 g.1 h.1)

/-- Restriction along a map of sets of objects. -/
def MoritaDiagram.reindex (r : ι → ι → Prop) (f : κ → ι) :
    MoritaDiagram.{w, u} k r ⥤ MoritaDiagram.{w, u} k fun a b => r (f a) (f b) where
  obj X := ⟨X.toGrayCat.reindex f, X.isMoritaDiagram.reindex f⟩
  map Φ := ⟨(LinearGrayCat.reindexFunctor f).map Φ.1,
    fun i j => Φ.2.isEquivalence (f i) (f j), fun i j => Φ.2.generates (f i) (f j)⟩

end

/-- **The 4-groupoid of objects of the Morita 4-category `Mor_2^ss`** after univalification, as a
simplicial category: its `n`-simplices are the diagrams on the objects `0, …, n` with 1-morphisms in
both directions.

See more: dhjnppry-classification-fusion-2 p.27
Convention: the space of objects after univalification consists of the diagrams of the shape of the groupoids with `n + 1` objects and one isomorphism between any two. -/
def moritaObjects (k : Type w) [Field k] : SimplicialCat.{u, max (u + 1) w} where
  obj n := .of (MoritaDiagram.{w, u} k fun _ _ : Fin (n.unop.len + 1) => True)
  map φ := (MoritaDiagram.reindex (fun _ _ => True) φ.unop.toOrderHom).toCatHom

end FurtherNotions.MugerFibre
