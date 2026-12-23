/-
Pseudofunctors that multiply like a group, up to invertible modifications.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Obstruction.Words

/-!
# Weak actions and their pentagons

Pseudofunctors `T g` of a bicategory to itself, strong transformations `T g ⋙ T h ⟶ T (g * h)`
and associativity modifications between their composites form the data of an action of a magma,
except that the pentagon may fail.

* `HigherFusion.Reduction.MergeData`: the data.
* `HigherFusion.Reduction.MergeData.pentLeft`, `HigherFusion.Reduction.MergeData.pentRight`: the
  two sides of the pentagon at an object.
* `HigherFusion.Reduction.MergeData.Defect`: the pentagon holds up to given scalars.
-/

universe w w₁ v₁ u₁

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

namespace HigherFusion.Reduction

/-- Pseudofunctors indexed by a magma with transformations for the products and associativity
modifications. -/
structure MergeData (K : Type) [Mul K] (M : Type u₁) [Bicategory.{w₁, v₁} M] where
  /-- The pseudofunctors. -/
  T : K → M ⥤ᵖ M
  /-- The transformations for products. -/
  m : ∀ {g h u : K}, g * h = u → ((T g).comp (T h) ⟶ T u)
  /-- The associativity cells. -/
  α : ∀ {g h l u v n : K} (p : g * h = u) (q : h * l = v) (r : u * l = n) (s : g * v = n) (X : M),
    (T l).map ((m p).app X) ≫ (m r).app X ≅ (m q).app ((T g).obj X) ≫ (m s).app X
  /-- The associativity cells are natural. -/
  α_natural : ∀ {g h l u v n : K} (p : g * h = u) (q : h * l = v) (r : u * l = n) (s : g * v = n)
    {X Y : M} (f : X ⟶ Y),
    moveFst (mapTwo (T l) (a := (T h).map ((T g).map f)) (a' := (m p).app X)
          (b' := (T u).map f) ((m p).naturality f).hom) ((m r).app Y) ≫
        (T l).map ((m p).app X) ◁ ((m r).naturality f).hom ≫
        moveFst (α p q r s X).hom ((T n).map f) =
      (T l).map ((T h).map ((T g).map f)) ◁ (α p q r s Y).hom ≫
        moveFst (a := (T l).map ((T h).map ((T g).map f))) (a' := (m q).app ((T g).obj X))
          (b' := (T v).map ((T g).map f))
          ((m q).naturality ((T g).map f)).hom ((m s).app Y) ≫
        (m q).app ((T g).obj X) ◁ ((m s).naturality f).hom

namespace MergeData

variable {K : Type} [Mul K] {M : Type u₁} [Bicategory.{w₁, v₁} M] (D : MergeData K M)

/-- The component of the transformation for a product. -/
def mApp {g h u : K} (p : g * h = u) (X : M) : (D.T h).obj ((D.T g).obj X) ⟶ (D.T u).obj X :=
  (D.m p).app X

/-- The associativity cell at an object. -/
def assocCell {g h l u v n : K} (p : g * h = u) (q : h * l = v) (r : u * l = n) (s : g * v = n)
    (X : M) : (D.T l).map (D.mApp p X) ≫ D.mApp r X ⟶ D.mApp q ((D.T g).obj X) ≫ D.mApp s X :=
  (D.α p q r s X).hom

/-- The naturality cell of the transformation for a product. -/
def natCell {g h u : K} (p : g * h = u) {X Y : M} (f : X ⟶ Y) :
    (D.T h).map ((D.T g).map f) ≫ D.mApp p Y ⟶ D.mApp p X ≫ (D.T u).map f :=
  ((D.m p).naturality f).hom

instance isIso_natCell {g h u : K} (p : g * h = u) {X Y : M} (f : X ⟶ Y) :
    IsIso (D.natCell p f) :=
  inferInstanceAs (IsIso ((D.m p).naturality f).hom)

instance isIso_assocCell {g h l u v n : K} (p : g * h = u) (q : h * l = v) (r : u * l = n)
    (s : g * v = n) (X : M) : IsIso (D.assocCell p q r s X) :=
  inferInstanceAs (IsIso (D.α p q r s X).hom)

/-- The associativity cells are natural, in terms of the naturality cells. -/
theorem α_natCell {g h l u v n : K} (p : g * h = u) (q : h * l = v) (r : u * l = n)
    (s : g * v = n) {X Y : M} (f : X ⟶ Y) :
    moveFst (mapTwo (D.T l) (D.natCell p f)) (D.mApp r Y) ≫
        (D.T l).map (D.mApp p X) ◁ D.natCell r f ≫
        moveFst (D.assocCell p q r s X) ((D.T n).map f) =
      (D.T l).map ((D.T h).map ((D.T g).map f)) ◁ (D.assocCell p q r s Y) ≫
        moveFst (D.natCell q ((D.T g).map f)) (D.mApp s Y) ≫
        D.mApp q ((D.T g).obj X) ◁ D.natCell s f :=
  D.α_natural p q r s f

/-- The transformation for a product passes the image of a move. -/
theorem natCell_natural {g h u : K} (t : g * h = u) {o x y x' : M} {a : o ⟶ x} {b : x ⟶ y}
    {a' : o ⟶ x'} {b' : x' ⟶ y} (β : a ≫ b ⟶ a' ≫ b') :
    moveFst (mapTwo (D.T h) (mapTwo (D.T g) β)) (D.mApp t y) ≫
        (D.T h).map ((D.T g).map a') ◁ D.natCell t b' ≫
        moveFst (D.natCell t a') ((D.T u).map b') =
      (D.T h).map ((D.T g).map a) ◁ D.natCell t b ≫ moveFst (D.natCell t a) ((D.T u).map b) ≫
        D.mApp t o ◁ mapTwo (D.T u) β := by
  rw [← mapTwo_comp]
  exact moveFst_natural (D.m t) β

variable {g h l p a b c d e n : K} (hgh : g * h = a) (hhl : h * l = b) (hlp : l * p = c)
  (hal : a * l = d) (hgb : g * b = d) (hbp : b * p = e) (hhc : h * c = e) (hdp : d * p = n)
  (hac : a * c = n) (hge : g * e = n) (X : M)

/-- The side of the pentagon through the transformation of the middle product. -/
def pentLeft :
    (D.T p).map ((D.T l).map (D.mApp hgh X)) ≫ (D.T p).map (D.mApp hal X) ≫
        D.mApp hdp X ⟶
      D.mApp hlp ((D.T h).obj ((D.T g).obj X)) ≫ D.mApp hhc ((D.T g).obj X) ≫
        D.mApp hge X :=
  (D.T p).map ((D.T l).map (D.mApp hgh X)) ◁ (D.assocCell hal hlp hdp hac X) ≫
    moveFst (D.natCell hlp (D.mApp hgh X)) (D.mApp hac X) ≫
    D.mApp hlp ((D.T h).obj ((D.T g).obj X)) ◁ (D.assocCell hgh hhc hac hge X)

/-- The side of the pentagon through three associativity cells. -/
def pentRight :
    (D.T p).map ((D.T l).map (D.mApp hgh X)) ≫ (D.T p).map (D.mApp hal X) ≫
        D.mApp hdp X ⟶
      D.mApp hlp ((D.T h).obj ((D.T g).obj X)) ≫ D.mApp hhc ((D.T g).obj X) ≫
        D.mApp hge X :=
  moveFst (mapTwo (D.T p) (D.assocCell hgh hhl hal hgb X)) (D.mApp hdp X) ≫
    (D.T p).map (D.mApp hhl ((D.T g).obj X)) ◁ (D.assocCell hgb hbp hdp hge X) ≫
    moveFst (D.assocCell hhl hlp hbp hhc ((D.T g).obj X)) (D.mApp hge X)

variable {k : Type w} [Field k] [∀ a b : M, Preadditive (a ⟶ b)]
  [∀ a b : M, Linear k (a ⟶ b)]

/-- The pentagon holds up to the scalars `z`. -/
def Defect (z : K → K → K → K → k) : Prop :=
  ∀ ⦃g h l p a b c d e n : K⦄ (hgh : g * h = a) (hhl : h * l = b) (hlp : l * p = c)
    (hal : a * l = d) (hgb : g * b = d) (hbp : b * p = e) (hhc : h * c = e) (hdp : d * p = n)
    (hac : a * c = n) (hge : g * e = n) (X : M),
    D.pentRight hgh hhl hlp hal hgb hbp hhc hdp hge X =
      z g h l p • D.pentLeft hgh hlp hal hhc hdp hac hge X

end MergeData

end HigherFusion.Reduction
