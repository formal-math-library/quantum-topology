import Canon.Bridge.Proofs.FactorizationHomology.Reduction.MarkedShiftData
import Canon.CategoryTheory.Monoidal.Module.Presentable

/-!
# Shifts between two attachments and balanced functors

A proof about factorization homology uses bifunctors with a shift, `MarkedShift`: discs with values
in `A` attach to two categories `E` and `M`, a loop acts on each attachment, and attaching a disc
to the second argument is attaching it to the first.

Let `A` be a braided tensor category, `E` a right and `M` a left module category over it, all
locally presentable.  Then discs attach to `E` and to `M` by the two actions, where the product of
two discs attached to `M` is exchanged by the braiding.  For these attachments, the bifunctors with
a shift are the official balanced functors whose balancing commutes with the loops; if the loops
are trivial they are all balanced functors.

## Main results

* `Published3.Links.MarkedShift.attachments`: the attachments given by two module categories.
* `Published3.Links.MarkedShift.toBalanced`: the balanced functor of a bifunctor with a shift.
* `Published3.Links.MarkedShift.injective_toBalanced`, `mem_range_toBalanced_iff`: the bifunctors
  with a shift are the balanced functors whose balancing commutes with the loops.
* `Published3.Links.MarkedShift.bijective_toBalanced`: with trivial loops they are all balanced
  functors.
-/

open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalRightAction
open FactorizationHomology.Bridge

noncomputable section

namespace Published3.Links.MarkedShift

universe w v u

variable {k : Type w} [CommRing k] (A E M T : Pr.{w, v, u} k) [MonoidalCategory A]
  [BraidedCategory A] [Pr.IsTensorCategory k A] [MonoidalRightAction A E] [MonoidalLeftAction A M]
  [Pr.IsRightModuleCategory k A E] [Pr.IsLeftModuleCategory k A M]

/-- The attachments given by a right module category `E` and a left module category `M`: discs
attach by the two actions.  Two discs attached in turn to `M` are their product in the other order,
exchanged by the braiding.  The loops are given. -/
def attachments (loopE : ∀ (P : E) (a : A), P ⊙ᵣ a ≅ P ⊙ᵣ a)
    (loopM : ∀ (m : M) (a : A), a ⊙ₗ m ≅ a ⊙ₗ m) : AttachmentPair A E M where
  mul := curriedTensor A
  one := 𝟙_ A
  braid a b := β_ a b
  out := MonoidalRightAction.curriedAction A E
  into := MonoidalLeftAction.curriedAction A M
  assocOut P a b := (αᵣ P a b).symm
  assocIn m a b := (αₗ b a m).symm ≪≫
    ((MonoidalLeftAction.curriedAction A M).mapIso (β_ b a)).app m
  unitOut P := ρᵣ P
  unitIn m := λₗ m
  loopOut := loopE
  loopIn := loopM

variable {A E M T}

variable {loopE : ∀ (P : E) (a : A), P ⊙ᵣ a ≅ P ⊙ᵣ a} {loopM : ∀ (m : M) (a : A), a ⊙ₗ m ≅ a ⊙ₗ m}

/-- The two notions of a bifunctor that is linear and cocontinuous in each variable agree. -/
theorem isCocontinuousBilinear_iff {C D P : Pr.{w, v, u} k} (F : C ⥤ D ⥤ P) :
    Canon.IsCocontinuousBilinear k F ↔ Pr.IsBilinearCocontinuous k F :=
  ⟨fun h => ⟨fun X => ⟨(h.1 X).1, (h.1 X).2, (h.1 X).3⟩, fun Y => ⟨(h.2 Y).1, (h.2 Y).2, (h.2 Y).3⟩⟩,
    fun h => ⟨fun X => ⟨(h.1 X).1, (h.1 X).2.1, (h.1 X).2.2⟩,
      fun Y => ⟨(h.2 Y).1, (h.2 Y).2.1, (h.2 Y).2.2⟩⟩⟩

/-- A square with two isomorphisms as opposite sides commutes if it does with their inverses. -/
private theorem square_iff {C : Type*} [Category* C] {X Y X' Y' : C} (i : X ≅ Y) (j : X' ≅ Y')
    (f : X ⟶ X') (g : Y ⟶ Y') : f ≫ j.hom = i.hom ≫ g ↔ g ≫ j.inv = i.inv ≫ f := by
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, eq_comm]

/-- A pentagon of isomorphisms commutes if it does with their inverses. -/
private theorem pentagon_iff {C : Type*} [Category* C] {X Y Z V W : C} (i : X ≅ Y) (j : Y ≅ Z)
    (f : V ≅ Z) (g : W ≅ X) (l : W ≅ V) :
    i.hom ≫ j.hom ≫ f.inv = g.inv ≫ l.hom ↔ l.inv ≫ g.hom = f.hom ≫ j.inv ≫ i.inv := by
  rw [Iso.eq_inv_comp, Iso.inv_comp_eq]
  constructor <;> intro h
  · simp [← h]
  · simp [h]

omit [Pr.IsTensorCategory k A] [Pr.IsRightModuleCategory k A E] [Pr.IsLeftModuleCategory k A M] in
/-- Two discs attached to `M` in turn and exchanged are their product. -/
theorem assocIn_comp_braid (m : M) (a b : A) :
    ((attachments A E M loopE loopM).assocIn m b a).hom ≫
        ((attachments A E M loopE loopM).into.map
          ((attachments A E M loopE loopM).braid a b).inv).app m = (αₗ a b m).inv := by
  change ((αₗ a b m).inv ≫ (β_ a b).hom ⊵ₗ m) ≫ (β_ a b).inv ⊵ₗ m = _
  simp

/-- The balanced functor of a bifunctor with a shift: the balancing is the shift read backwards. -/
def toBalanced (Q : FactorizationHomology.Bridge.MarkedShift (attachments A E M loopE loopM) k T) :
    Pr.BalancedFunctor A E M T where
  functor := Q.functor
  isBilinearCocontinuous := (isCocontinuousBilinear_iff _).1 Q.bilinear
  balancing P a m := (Q.shift P a m).symm
  naturality_left f a n :=
    (square_iff (Q.shift _ a n) (Q.shift _ a n) _ _).1 (Q.shift_natural_left f a n)
  naturality_mid P a a' g n :=
    (square_iff (Q.shift P a n) (Q.shift P a' n) _ _).1 (Q.shift_natural_middle P g n)
  naturality_right P a n n' h :=
    (square_iff (Q.shift P a n) (Q.shift P a n') _ _).1 (Q.shift_natural_right P a h)
  balancing_assoc P a b m := by
    refine (pentagon_iff (Q.shift P a (b ⊙ₗ m)) (Q.shift (P ⊙ᵣ a) b m)
      ((Q.functor.mapIso (αᵣ P a b)).app m) ((Q.functor.obj P).mapIso (αₗ a b m))
      (Q.shift P (a ⊗ b) m)).1 ?_
    refine (Q.shift_tensor P a b m).trans ?_
    rw [assocIn_comp_braid]
    rfl
  balancing_unit P m := (Iso.inv_comp_eq (Q.shift P (𝟙_ A) m)).2 (Q.shift_unit P m).symm

/-- The bifunctor with a shift of a balanced functor whose balancing commutes with the loops. -/
def ofBalanced (B : Pr.BalancedFunctor A E M T)
    (hB : ∀ (P : E) (a : A) (m : M), (B.functor.map (loopE P a).hom).app m ≫
      (B.balancing P a m).hom = (B.balancing P a m).hom ≫ (B.functor.obj P).map (loopM m a).hom) :
    FactorizationHomology.Bridge.MarkedShift (attachments A E M loopE loopM) k T where
  functor := B.functor
  bilinear := (isCocontinuousBilinear_iff _).2 B.isBilinearCocontinuous
  shift P a m := (B.balancing P a m).symm
  shift_natural_left f a n :=
    (square_iff (B.balancing _ a n) (B.balancing _ a n) _ _).1 (B.naturality_left f a n)
  shift_natural_middle P a a' g n :=
    (square_iff (B.balancing P a n) (B.balancing P a' n) _ _).1 (B.naturality_mid P g n)
  shift_natural_right P a n n' h :=
    (square_iff (B.balancing P a n) (B.balancing P a n') _ _).1 (B.naturality_right P a h)
  shift_tensor P a b m := by
    rw [assocIn_comp_braid]
    exact (pentagon_iff (B.balancing P a (b ⊙ₗ m)).symm (B.balancing (P ⊙ᵣ a) b m).symm
      ((B.functor.mapIso (αᵣ P a b)).app m) ((B.functor.obj P).mapIso (αₗ a b m))
      (B.balancing P (a ⊗ b) m).symm).2 (B.balancing_assoc P a b m)
  shift_unit P m := (Iso.inv_comp_eq (B.balancing P (𝟙_ A) m)).2 (B.balancing_unit P m).symm
  shift_loop P a m :=
    (square_iff (B.balancing P a m) (B.balancing P a m) _ _).1 (hB P a m)

/-- The balancing of a bifunctor with a shift commutes with the loops. -/
theorem balancing_loop
    (Q : FactorizationHomology.Bridge.MarkedShift (attachments A E M loopE loopM) k T)
    (P : E) (a : A) (m : M) :
    ((toBalanced Q).functor.map (loopE P a).hom).app m ≫ ((toBalanced Q).balancing P a m).hom =
      ((toBalanced Q).balancing P a m).hom ≫
        ((toBalanced Q).functor.obj P).map (loopM m a).hom :=
  (square_iff (Q.shift P a m) (Q.shift P a m) _ _).1 (Q.shift_loop P a m)

/-- A bifunctor with a shift is determined by its balanced functor. -/
theorem injective_toBalanced : Function.Injective
    (toBalanced (k := k) (T := T) (loopE := loopE) (loopM := loopM)) := fun Q Q' h => by
  have key : ∀ (B B' : Pr.BalancedFunctor A E M T) hB hB', B = B' →
      ofBalanced (loopE := loopE) (loopM := loopM) B hB = ofBalanced B' hB' := by
    rintro B _ _ _ rfl
    rfl
  exact key _ _ (balancing_loop Q) (balancing_loop Q') h

/-- **Shifts are balancings.** For the attachments given by two module categories, the balanced
functors that come from a bifunctor with a shift are those whose balancing commutes with the
loops. -/
theorem mem_range_toBalanced_iff (B : Pr.BalancedFunctor A E M T) :
    B ∈ Set.range (toBalanced (loopE := loopE) (loopM := loopM)) ↔
      ∀ (P : E) (a : A) (m : M), (B.functor.map (loopE P a).hom).app m ≫
        (B.balancing P a m).hom = (B.balancing P a m).hom ≫ (B.functor.obj P).map (loopM m a).hom :=
  ⟨fun ⟨Q, h⟩ => h ▸ balancing_loop Q, fun h => ⟨ofBalanced B h, rfl⟩⟩

/-- **Balanced functors.** For the attachments given by two module categories, with trivial loops,
the bifunctors with a shift are the balanced functors: the bifunctor is the same, and the balancing
is the shift read backwards. -/
theorem bijective_toBalanced : Function.Bijective
    (toBalanced (k := k) (A := A) (E := E) (M := M) (T := T) (loopE := fun _ _ => Iso.refl _)
      (loopM := fun _ _ => Iso.refl _)) :=
  ⟨injective_toBalanced, fun B => (mem_range_toBalanced_iff B).2 fun P a m => by simp⟩

end Published3.Links.MarkedShift
