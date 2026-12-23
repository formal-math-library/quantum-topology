import Canon.InfinityCat.OperadAlgebra
import Canon.InfinityCat.SymmetricMonoidal
import Canon.Lemmas.InfinityCat.CommutativeModules.Labelled
import Canon.Lemmas.InfinityCat.KanExtension.Slices

/-!
# Extensions of module families to labelled semi-inert maps

A family of modules over a chain of pointed finite sets is a map on the semi-inert maps over it.
An admissible map on the labelled ones lies over the targets and sends the inert arrows that
keep the labels to coCartesian edges.  Over one step of a chain, a family is a transport if every
admissible extension has colimit cones, relative to the part at the start and the null maps, at
all other objects (compare Lurie, *Higher algebra*, Theorem 3.4.4.3).

## Main definitions

* `InfinityCat.LabelledSemiInert.IsAdmissible`
* `InfinityCat.LabelledSemiInert.IsTransport`
-/

universe u

open CategoryTheory SSet Simplicial Opposite

namespace InfinityCat

namespace SemiInertOver

variable {n : ℕ} (σ : ComposableArrows FinPtd.{u} n)

/-- The target of a semi-inert map, on nerves. -/
def target : nerve (SemiInertOver σ) ⟶ NFin.{u} :=
  nerveMap (ObjectProperty.ι _ ⋙ Comma.snd σ (𝟭 FinPtd.{u}))

/-- A map on the semi-inert maps over the targets carries inert arrows at one position to
coCartesian edges. -/
def IsInertPreserving {C : SSet.{u}} (q : C ⟶ NFin.{u}) (G : nerve (SemiInertOver σ) ⟶ C) : Prop :=
  G ≫ q = target σ ∧ ∀ (a b : SemiInertOver σ) (g : a ⟶ b), lev a = lev b →
    FinPtd.IsInert g.hom.right → IsCoCartesianEdge q (G.app _ (nerve.edgeMk g).edge)

end SemiInertOver

namespace LabelledSemiInert

variable {n : ℕ} {σ : ComposableArrows FinPtd.{u} n}

variable (σ) in
/-- The target of a labelled map, on nerves. -/
def target : nerve (LabelledSemiInert σ) ⟶ NFin.{u} :=
  nerveMap (forget σ) ≫ SemiInertOver.target σ

/-- A map on the labelled maps over the targets that carries the inert arrows which keep the
labels to coCartesian edges. -/
def IsAdmissible {C : SSet.{u}} (q : C ⟶ NFin.{u}) (F : nerve (LabelledSemiInert σ) ⟶ C) :
    Prop :=
  F ≫ q = target σ ∧ ∀ (a b : LabelledSemiInert σ) (g : a ⟶ b), IsInertHom g →
    IsCoCartesianEdge q (F.app _ (nerve.edgeMk g).edge)

/-- A map on the semi-inert maps over one step is a transport if its admissible extensions are
left Kan extensions from the initial part. -/
def IsTransport {σ : ComposableArrows FinPtd.{u} 1} {C : SSet.{u}} (q : C ⟶ NFin.{u})
    (G : nerve (SemiInertOver σ) ⟶ C) : Prop :=
  ∀ F : nerve (LabelledSemiInert σ) ⟶ C, IsAdmissible q F → nerveMap (ofSemiInert σ) ≫ F = G →
    ∀ b, ¬ IsInitialPart b → NerveCone.IsColimitOver q
      (nerveMap (KanExtension.cone IsInitialPart (ComposableArrows.mk₀ b)) ≫ F)

/-- An arrow between labelled maps is determined by the arrow of semi-inert maps. -/
theorem arrow_ext {a b a' b' : LabelledSemiInert σ} {f : a ⟶ b} {g : a' ⟶ b'} (ha : a = a')
    (hb : b = b') (h : Arrow.mk f.toHom = Arrow.mk g.toHom) : Arrow.mk f = Arrow.mk g := by
  subst ha hb
  exact congrArg Arrow.mk (hom_ext (Arrow.mk_injective _ _ h))

/-- A chain of pure maps comes from its chain of semi-inert maps. -/
theorem comp_forget_ofSemiInert {m : ℕ} (x : ComposableArrows (LabelledSemiInert σ) m)
    (h : ∀ i, IsPure (x.obj i)) : (x ⋙ forget σ) ⋙ ofSemiInert σ = x :=
  CategoryTheory.Functor.ext (fun i ↦ (h i).eq) fun i j g ↦ ((Arrow.mk_eq_mk_iff _ _).1
    (arrow_ext (f := ((x ⋙ forget σ) ⋙ ofSemiInert σ).map g) (g := x.map g) (h i).eq (h j).eq
      rfl)).2.2

end LabelledSemiInert

end InfinityCat
