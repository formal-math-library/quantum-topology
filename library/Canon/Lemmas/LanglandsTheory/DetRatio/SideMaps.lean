import Canon.Lemmas.LanglandsTheory.DetRatio.SquareRatio

/-!
# Maps of sides of disc squares over maps of algebras

A map of sides over a map of disc squares along a map of algebras is a morphism of their bundles
as points of the stack of bundles and gives a map of the sections on the whole discs.  Maps of
modules read in classes are compatible with it when they follow these sections.

## Main definitions

* `LanglandsTheory.sideMap`: the morphism of points.
* `LanglandsTheory.discSections`: the map of the sections on the whole discs.
* `LanglandsTheory.IsReadingMap`: maps of modules read in classes over the map of sections.
* `LanglandsTheory.ReflectsPartners`: partners above come from partners below.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Opposite
open AlgebraicGeometry.DetCohomology AlgebraicGeometry.SchemeTorsor
open ClassicalLanglands hiding associatedBundle
open HopfAlgebra LanglandsStatement LanglandsSpectral

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace LanglandsTheory

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))}
  {R R' : CommAlgCat.{u} k} {ν : R ⟶ R'}
  {c : DiscSquare H (X ⊗ testScheme R)} {c' : DiscSquare H (X ⊗ testScheme R')}
  {h : DiscSquare.Hom (testHom ν) c c'} {E F G : c.Side} {E' F' G' : c'.Side}

/-- A map of sides as a morphism of their bundles in the stack. -/
def sideMap (g : DiscSquare.Side.Hom h F F') : sideObj F ⟶ sideObj F' :=
  { map := ν, torsor := g.p }

omit [Algebra.FiniteType k H] in
/-- The morphism of the bundles lies over the map of algebras. -/
theorem sideMap_map (g : DiscSquare.Side.Hom h F F') : BunPoint.Hom.map (sideMap g) = ν :=
  rfl

/-- The map of sections on the discs over the whole bases. -/
def discSections (g : DiscSquare.Side.Hom h F F') :
    Γ(F.Q.associatedBundle (adjointComodule k H),
        (discBase c ⟨⊤, isAffineOpen_top (testScheme R).left⟩).1) →+
      Γ(F'.Q.associatedBundle (adjointComodule k H),
        (discBase c' ⟨⊤, isAffineOpen_top (testScheme R').left⟩).1) :=
  comparisonHom g.q (adjointComodule k H) (discBase_le h le_top)

variable [IsSeparated X.hom] {M M' : ℕ} {T T' : Type u} [AddCommGroup T] [Module R T]
  [AddCommGroup T'] [Module R' T']

/-- A map of two modules read in classes follows the map of sections on the discs. -/
def IsReadingMap (g : DiscSquare.Side.Hom h F F')
    (q : ∀ W : (testScheme R).left.affineOpens,
      T →ₛₗ[openParam R W] ClassModule c E F (adjointComodule k H) M W)
    (q' : ∀ W : (testScheme R').left.affineOpens,
      T' →ₛₗ[openParam R' W] ClassModule c' E' F' (adjointComodule k H) M' W)
    (π : T →ₛₗ[ν.hom.toRingHom] T') : Prop :=
  ∀ (t : T) (x : Γ(F.Q.associatedBundle (adjointComodule k H),
      (discBase c ⟨⊤, isAffineOpen_top (testScheme R).left⟩).1)),
    q ⟨⊤, isAffineOpen_top _⟩ t = classMk c E F (adjointComodule k H) M _ x →
      q' ⟨⊤, isAffineOpen_top _⟩ (π t) =
        classMk c' E' F' (adjointComodule k H) M' _ (discSections g x)

/-- Sections on boxes whose images on the boxes over the whole inverse image of the open are
partners are partners. -/
def ReflectsPartners (gF : DiscSquare.Side.Hom h F F') (gG : DiscSquare.Side.Hom h G G') : Prop :=
  ∀ (W : (testScheme R).left.affineOpens) (W' : (testScheme R').left.affineOpens)
    (hW : W'.1 ≤ (testHom ν).left ⁻¹ᵁ W.1) (_ : (testHom ν).left ⁻¹ᵁ W.1 ≤ W'.1)
    (U : X.left.affineOpens)
    (s : Γ(bundle F (adjointComodule k H), box X.hom (testScheme R) U.1 W.1))
    (t : Γ(bundle G (adjointComodule k H), box X.hom (testScheme R) U.1 W.1)),
    (boxHom gF (adjointComodule k H) hW U.1 s, boxHom gG (adjointComodule k H) hW U.1 t) ∈
        partners F'.e G'.e (adjointComodule k H) (box X.hom (testScheme R') U.1 W'.1) →
      (s, t) ∈ partners F.e G.e (adjointComodule k H) (box X.hom (testScheme R) U.1 W.1)

end LanglandsTheory

end
