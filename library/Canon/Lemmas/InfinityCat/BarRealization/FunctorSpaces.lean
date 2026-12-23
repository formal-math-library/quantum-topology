import Canon.InfinityCat.ClassifyingDiagram
import Canon.Lemmas.InfinityCat.EvaluationExtension
import Canon.Lemmas.InfinityCat.Multilinear.Basic
import Canon.Lemmas.InfinityCat.RestrictionFamilies

/-!
# Spaces of functors and functors to powers

The functors in a class and the natural equivalences between them form a space.  A functor from `A`
to the power of `E` by `Y` is a family of functors from `A` to `E`, with `Y` as its parameters.  So
the functors to a power that lie pointwise in a class are the families of members of the class.

## Main definitions and results

* `InfinityCat.functorSpace`: the space of the functors in a class.
* `InfinityCat.powerClass`: the functors to a power that lie pointwise in a class.
* `InfinityCat.nonempty_powerClassIso`: they are the families of members of the class.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet
open MonoidalClosed (pre)

namespace InfinityCat

variable {A X E : SSet.{u}}

/-- The space of the functors in a class. -/
noncomputable def functorSpace (P : Set (((ihom A).obj E) _⦋0⦌)) : ((ihom A).obj E).Subcomplex :=
  core ((ihom A).obj E) ⊓ fullSubcomplex _ P

/-- The functors to a power of `E` that lie pointwise in a class. -/
def powerClass (Y : SSet.{u}) (P : Set (((ihom A).obj E) _⦋0⦌)) :
    Set (((ihom A).obj ((ihom Y).obj E)) _⦋0⦌) :=
  {G | ∀ y : Y _⦋0⦌, SSet.diagramVertex (homOfVertex G ≫ SSet.evalAt E y) ∈ P}

/-- Exchanging the two variables of a functor to a power of `E`. -/
noncomputable def powerSwap (A Y E : SSet.{u}) :
    (ihom A).obj ((ihom Y).obj E) ⟶ (ihom Y).obj ((ihom A).obj E) :=
  uncurryFunctors A Y E ≫ (pre (lift (snd Y A) (fst Y A))).app E ≫ curryFunctors Y A E

/-- The exchange of variables is natural in the source. -/
theorem pre_comp_powerSwap (j : X ⟶ A) (Y : SSet.{u}) :
    (pre j).app ((ihom Y).obj E) ≫ powerSwap X Y E =
      powerSwap A Y E ≫ (ihom Y).map ((pre j).app E) := by
  have h : (pre j).app ((ihom Y).obj E) ≫ uncurryFunctors X Y E =
      uncurryFunctors A Y E ≫ (pre (j ▷ Y)).app E := by
    refine MonoidalClosed.uncurry_injective ?_
    rw [uncurry_comp_uncurryFunctors, MonoidalClosed.uncurry_pre_app, MonoidalClosed.uncurry_pre]
    ext m ⟨⟨x, y⟩, G⟩
    rfl
  rw [powerSwap, powerSwap, Category.assoc, Category.assoc, ← pre_comp_curryFunctors,
    reassoc_of% h]
  rfl

/-- The functor of two variables that a functor to a power gives, with the first one fixed. -/
theorem row_eq_comp_evalAt (Y : SSet.{u}) (G : ((ihom A).obj ((ihom Y).obj E)) _⦋0⦌) (y : Y _⦋0⦌) :
    lift (SSet.const y) (𝟙 A) ≫ homOfVertex (((pre (lift (snd Y A) (fst Y A))).app E).app _
      ((uncurryFunctors A Y E).app _ G)) = homOfVertex G ≫ SSet.evalAt E y := by
  have h : (curryFunctors A Y E).app _ ((uncurryFunctors A Y E).app _ G) = G := by
    rw [← NatTrans.comp_app_apply, show uncurryFunctors A Y E ≫ curryFunctors A Y E = 𝟙 _ from
      (curryFunctorsIso A Y E).inv_hom_id]
    rfl
  generalize (uncurryFunctors A Y E).app _ G = G' at h ⊢
  subst h
  rw [homOfVertex_pre, curry_comp_evalAt_eq, ← Category.assoc]
  rfl

/-- The functors to a power that lie pointwise in a class are the families of members of the
class. -/
theorem nonempty_powerClassIso (P : Set (((ihom A).obj E) _⦋0⦌)) (Y : SSet.{u}) :
    Nonempty {e : (fullSubcomplex _ (powerClass Y P) : SSet.{u}) ≅
        (ihom Y).obj (fullSubcomplex _ P : SSet.{u}) //
      e.hom ≫ (ihom Y).map (fullSubcomplex _ P).ι =
        (fullSubcomplex _ (powerClass Y P)).ι ≫ powerSwap A Y E} := by
  let β : Y ⊗ A ⟶ A ⊗ Y := lift (snd Y A) (fst Y A)
  let γ : A ⊗ Y ⟶ Y ⊗ A := lift (snd A Y) (fst A Y)
  let p : (ihom (A ⊗ Y)).obj E ≅ (ihom (Y ⊗ A)).obj E :=
    { hom := (pre β).app E
      inv := (pre γ).app E
      hom_inv_id := by
        rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, show γ ≫ β = 𝟙 _ from rfl,
          MonoidalClosed.pre_id]
        rfl
      inv_hom_id := by
        rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, show β ≫ γ = 𝟙 _ from rfl,
          MonoidalClosed.pre_id]
        rfl }
  obtain ⟨e, he⟩ := exists_iso_fullSubcomplex ((curryFunctorsIso A Y E).symm ≪≫ p)
    (P := powerClass Y P) (Q := rowFunctors P Y) fun G => forall_congr' fun y =>
      iff_of_eq (congrArg (SSet.diagramVertex · ∈ P) (row_eq_comp_evalAt Y G y).symm)
  obtain ⟨⟨c, hc⟩⟩ := nonempty_curryRowIso P Y
  refine ⟨⟨e ≪≫ c, ?_⟩⟩
  rw [Iso.trans_hom, Category.assoc, hc, ← Category.assoc, he]
  rfl

end InfinityCat
