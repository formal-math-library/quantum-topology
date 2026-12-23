import Canon.Lemmas.FurtherNotions.HigherFusion.Witt.SharpDiagonal
import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.CoefficientBar

/-!
# Objects with chosen elements

Let `F` be a functor from a category to nonempty sets.  The objects with a family of elements of
their sets form a simplicial category, and its realisation is the classifying space of the category:
the choice of elements is contractible.

## Main results

* `FurtherNotions.MugerFibre.isWeakEquivalence_forgetChosen`: elements can be forgotten.
-/

universe v u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
open CobordismProgram.Bisimplicial (diag)
open SatakeTheory.AnimatedEquivalence (isWeakEquivalence_diag_map_of_flip)

namespace FurtherNotions.MugerFibre

variable {T : Type u} [Category.{v} T] (F : T ⥤ Type)

/-- An object with a family of elements of its set. -/
structure Chosen (J : Type) where
  /-- The object. -/
  base : T
  /-- The elements. -/
  element : J → F.obj base

namespace Chosen

variable {F} {J J' : Type}

instance : Category (Chosen F J) where
  Hom X Y := {f : X.base ⟶ Y.base // ∀ j, F.map f (X.element j) = Y.element j}
  id X := ⟨𝟙 X.base, fun _ => Functor.map_id_apply F _ _⟩
  comp f g := ⟨f.1 ≫ g.1, fun j => by rw [Functor.map_comp_apply, f.2, g.2]⟩

theorem hom_ext {X Y : Chosen F J} {f g : X ⟶ Y} (h : f.1 = g.1) : f = g := Subtype.ext h

theorem hom_heq {X X' Y Y' : Chosen F J} {f : X ⟶ Y} {g : X' ⟶ Y'} (hX : X = X') (hY : Y = Y')
    (h : HEq f.1 g.1) : HEq f g := by
  subst hX hY
  exact heq_of_eq (hom_ext (eq_of_heq h))

/-- Morphisms of objects with chosen elements carry the elements to their images. -/
theorem hom_induction {X : Chosen F J} {motive : ∀ Y : Chosen F J, (X ⟶ Y) → Prop}
    (h : ∀ (B : T) (g : X.base ⟶ B), motive ⟨B, fun j => F.map g (X.element j)⟩ ⟨g, fun _ => rfl⟩)
    {Y : Chosen F J} (f : X ⟶ Y) : motive Y f := by
  obtain ⟨B, b⟩ := Y
  obtain ⟨g, hg⟩ := f
  change X.base ⟶ B at g
  obtain rfl : (fun j => F.map g (X.element j)) = b := funext hg
  exact h B g

variable (F J) in
/-- Forgetting the elements. -/
def forget : Chosen F J ⥤ T where
  obj X := X.base
  map f := f.1

/-- Choosing elements from the family. -/
def reindex (f : J' → J) : Chosen F J ⥤ Chosen F J' where
  obj X := ⟨X.base, fun j => X.element (f j)⟩
  map g := ⟨g.1, fun j => g.2 (f j)⟩

/-- A chain of objects in which some of the elements are replaced by one. -/
def mix {r : ℕ} (x : ComposableArrows (Chosen F J) r) (p : J → Prop) [DecidablePred p]
    (a : F.obj (x.obj 0).base) : ComposableArrows (Chosen F J) r where
  obj i := ⟨(x.obj i).base, fun j => if p j then (x.obj i).element j else
    F.map (x.map (homOfLE (Fin.zero_le i))).1 a⟩
  map {i i'} f := ⟨(x.map f).1, fun j => by
    dsimp only
    split_ifs
    · exact (x.map f).2 j
    · rw [← Functor.map_comp_apply]
      exact congrArg (fun g : x.obj 0 ⟶ x.obj i' => F.map g.1 a)
        ((x.map_comp _ _).symm.trans (congrArg x.map (Subsingleton.elim _ _)))⟩
  map_id i := hom_ext (congrArg (forget F J).map (x.map_id i))
  map_comp f g := hom_ext (congrArg (forget F J).map (x.map_comp f g))

/-- If no element is replaced, the chain stays. -/
theorem mix_of_forall {r : ℕ} (x : ComposableArrows (Chosen F J) r) {p : J → Prop} [DecidablePred p]
    (hp : ∀ j, p j) (a : F.obj (x.obj 0).base) : mix x p a = x := by
  have h (i : Fin (r + 1)) : (mix x p a).obj i = x.obj i :=
    congrArg (Chosen.mk (F := F) (x.obj i).base) (funext fun j => if_pos (hp j))
  exact CategoryTheory.Functor.hext h fun i i' f => hom_heq (h i) (h i') HEq.rfl

/-- A chain of objects, all with the images of one element. -/
def constant {r : ℕ} (x : ComposableArrows T r) (a : F.obj (x.obj 0)) :
    ComposableArrows (Chosen F J) r where
  obj i := ⟨x.obj i, fun _ => F.map (x.map (homOfLE (Fin.zero_le i))) a⟩
  map {i i'} f := ⟨x.map f, fun _ => by
    rw [← Functor.map_comp_apply]
    exact congrArg (fun g : x.obj 0 ⟶ x.obj i' => F.map g a)
      ((x.map_comp _ _).symm.trans (congrArg x.map (Subsingleton.elim _ _)))⟩
  map_id i := hom_ext (x.map_id i)
  map_comp f g := hom_ext (x.map_comp f g)

/-- If all elements are replaced, the chain depends on the objects only. -/
theorem mix_of_forall_not {r : ℕ} (x : ComposableArrows (Chosen F J) r) {p : J → Prop}
    [DecidablePred p] (hp : ∀ j, ¬ p j) (a : F.obj (x.obj 0).base) :
    mix x p a = constant (x ⋙ forget F J) a := by
  have h (i : Fin (r + 1)) : (mix x p a).obj i = (constant (J := J) (x ⋙ forget F J) a).obj i :=
    congrArg (Chosen.mk (F := F) (x.obj i).base) (funext fun j => if_neg (hp j))
  exact CategoryTheory.Functor.hext h fun i i' f => hom_heq (h i) (h i') HEq.rfl

end Chosen

/-- The simplicial category of objects with families of elements, as a simplicial space. -/
def chosenNerve : SimplexCategoryᵒᵖ ⥤ SSet.{max v u} where
  obj n := nerve (Chosen F (Fin (n.unop.len + 1)))
  map φ := nerveMap (Chosen.reindex φ.unop.toOrderHom)

/-- Forgetting the elements. -/
def forgetChosen : chosenNerve F ⟶ (Functor.const _).obj (nerve T) where
  app n := nerveMap (Chosen.forget F (Fin (n.unop.len + 1)))

variable {F}

/-- The chains of objects of one length with elements contract to the chains. -/
theorem isWeakEquivalence_flip_forgetChosen (hF : ∀ X, Nonempty (F.obj X)) (r : SimplexCategoryᵒᵖ) :
    IsWeakEquivalence (X := (chosenNerve F).flip.obj r)
      (Y := ((Functor.const SimplexCategoryᵒᵖ).obj (nerve T)).flip.obj r)
      (((flipFunctor _ _ _).map (forgetChosen F)).app r) := by
  let e (X : T) : F.obj X := (hF X).some
  let S : SSet := (chosenNerve F).flip.obj r
  let Z : SSet := ((Functor.const SimplexCategoryᵒᵖ).obj (nerve T)).flip.obj r
  let g : Z ⟶ S :=
    { app n := ↾fun x => (Chosen.constant (J := Fin (n.unop.len + 1)) (r := r.unop.len) x (e _) :)
      naturality n n' θ := rfl }
  let H : S ⊗ (Δ[1] : SSet.{max v u}) ⟶ S :=
    { app n := ↾fun x => (Chosen.mix (J := Fin (n.unop.len + 1)) (r := r.unop.len) x.1
        (fun j => SSet.stdSimplex.asOrderHom x.2 j = 0) (e _) :)
      naturality n n' θ := rfl }
  refine isWeakEquivalence_of_homotopyInverse _ g (HomotopyClass.mk_eq_of_homotopy
    { h := H
      h₀ := ?_
      h₁ := ?_
      rel := ?_ }).symm (congrArg _ rfl)
  · refine NatTrans.ext <| funext fun q => ConcreteCategory.hom_ext _ _ fun x => ?_
    exact Chosen.mix_of_forall (J := Fin (q.unop.len + 1)) (r := r.unop.len) x (fun _ => rfl) _
  · refine NatTrans.ext <| funext fun q => ConcreteCategory.hom_ext _ _ fun x => ?_
    exact Chosen.mix_of_forall_not (J := Fin (q.unop.len + 1)) (r := r.unop.len) x
      (fun _ => Fin.zero_ne_one.symm) _
  · ext _ ⟨⟨_, hx⟩, _⟩
    simp at hx

/-- **Chosen elements can be forgotten**: the realisation of the simplicial category of objects with
families of elements of nonempty sets is the classifying space of the category. -/
theorem isWeakEquivalence_forgetChosen (hF : ∀ X, Nonempty (F.obj X)) :
    IsWeakEquivalence (diagTo (forgetChosen F)) := by
  let e : diag.obj ((Functor.const SimplexCategoryᵒᵖ).obj (nerve T)) ≅ nerve T :=
    NatIso.ofComponents (fun _ => Iso.refl _) fun _ => rfl
  exact (isWeakEquivalence_diag_map_of_flip (forgetChosen F)
    (isWeakEquivalence_flip_forgetChosen hF)).comp (isWeakEquivalence_of_isIso e.hom)

end FurtherNotions.MugerFibre
