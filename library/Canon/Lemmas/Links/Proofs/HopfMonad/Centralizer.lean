import Canon.Lemmas.CategoryTheory.CentralMonad.CentralizerOfConjCoend
import Canon.Lemmas.CategoryTheory.CentralMonad.OfCentralizer

/-!
# Centralizers as families of conjugation coends

A centralizer of a monoidal category with duals `∨X` is a choice of a coend of `∨X ⊗ V ⊗ X` for
every object `V` (`CategoryTheory.Centralizer`).  A conjugation coend of `V` has a universal natural
family `V ⊗ X ⟶ X ⊗ T` instead, and bending this family gives the universal dinatural family
`∨X ⊗ V ⊗ X ⟶ T` of a coend (`CategoryTheory.CentralMonad.unbendCowedge`).  So a family of
conjugation coends gives a centralizer
(`CategoryTheory.CentralMonad.centralizerOfConjCoend`).  Every centralizer arises in this way from
exactly one family.

## Main results

* `Published.Links.CentralizerCoend.conjCoendEquiv`: families of conjugation coends are the same as
  centralizers.
* `Published.Links.CentralizerCoend.unbendCowedge_conjCoend`: the cowedges are those of the
  centralizer.
-/

universe v u

namespace Published.Links.CentralizerCoend

open CategoryTheory MonoidalCategory Limits Opposite CentralMonad

section

variable {C : Type u} [Category.{v} C]

/-- Two cowedges with the same object and the same legs are equal. -/
theorem cowedge_ext {F : Cᵒᵖ ⥤ C ⥤ C} {s t : Cowedge F} (h : s.pt = t.pt)
    (hπ : ∀ X, s.π X ≫ eqToHom h = t.π X) : s = t := by
  obtain ⟨T, i⟩ := s
  obtain ⟨T', i'⟩ := t
  obtain rfl : T = T' := h
  have hi (X : C) : i.app (.right X) = i'.app (.right X) := (Category.comp_id _).symm.trans (hπ X)
  congr 1
  ext x
  cases x with
  | right X => exact hi X
  | left f =>
    have h (k : (multispanIndexCoend F).multispan ⟶ (Functor.const _).obj T) :
        k.app (.left f) = (multispanIndexCoend F).multispan.map (.fst f) ≫ k.app (.right _) :=
      ((k.naturality (WalkingMultispan.Hom.fst f)).trans (Category.comp_id _)).symm
    rw [h i, h i']
    exact congrArg _ (hi _)

/-- Two conjugation coends with the same object and the same universal family are equal. -/
theorem conjCoend_ext [MonoidalCategory C] {V : C} {K K' : ConjCoend V} (hT : K.T = K'.T)
    (hu : ∀ X, K.u X ≫ X ◁ eqToHom hT = K'.u X) : K = K' := by
  obtain ⟨T, u, _, _, _⟩ := K
  obtain ⟨T', u', _, _, _⟩ := K'
  obtain rfl : T = T' := hT
  obtain rfl : u = u' := funext fun X => by simpa using hu X
  rfl

end

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- **The universal cowedges.** The cowedge `CategoryTheory.CentralMonad.unbendCowedge` of the
conjugation coends of a centralizer is the one given with the `CategoryTheory.Centralizer`. -/
theorem unbendCowedge_conjCoend (Z : Centralizer C) (V : C) :
    unbendCowedge Z.conjCoend V = Z.cowedge V :=
  cowedge_ext rfl fun X => by
    have h : unbend (Z.conjCoend V) X = Z.leg V X := Equiv.symm_apply_apply _ _
    refine (Category.comp_id _).trans ?_
    change (α_ _ _ _).hom ≫ unbend (Z.conjCoend V) X = Z.ι V X
    rw [h]
    exact Iso.hom_inv_id_assoc _ _

/-- The conjugation coends of a centralizer give the centralizer back. -/
theorem centralizerOfConjCoend_conjCoend (Z : Centralizer C) :
    centralizerOfConjCoend Z.conjCoend = Z := by
  have h (Z' : Centralizer C) (hc : Z'.cowedge = Z.cowedge) : Z' = Z := by
    obtain ⟨c, hc⟩ := Z
    obtain ⟨c', hc'⟩ := Z'
    obtain rfl : c' = c := hc
    exact congrArg _ (funext fun V => Subsingleton.elim _ _)
  exact h _ (funext (unbendCowedge_conjCoend Z))

/-- The centralizer of a family of conjugation coends gives the family back. -/
theorem conjCoend_centralizerOfConjCoend (K : ∀ V : C, ConjCoend V) :
    (centralizerOfConjCoend K).conjCoend = K := by
  refine funext fun V => conjCoend_ext rfl fun X => ?_
  have h : bend ((centralizerOfConjCoend K).leg V) X = (K V).u X :=
    (congrArg _ (Iso.inv_hom_id_assoc _ (unbend (K V) X))).trans (bend_unbend (K V) X)
  refine (congrArg (_ ≫ ·) (MonoidalCategory.whiskerLeft_id X (K V).T)).trans ?_
  exact (Category.comp_id _).trans h

/-- **Centralizers are families of conjugation coends.** The construction
`CategoryTheory.CentralMonad.centralizerOfConjCoend` is a bijection from the families of conjugation
coends of the objects of a monoidal category to its centralizers `CategoryTheory.Centralizer`. -/
noncomputable def conjCoendEquiv : (∀ V : C, ConjCoend V) ≃ Centralizer C where
  toFun := centralizerOfConjCoend
  invFun := Centralizer.conjCoend
  left_inv := conjCoend_centralizerOfConjCoend
  right_inv := centralizerOfConjCoend_conjCoend

end Published.Links.CentralizerCoend
