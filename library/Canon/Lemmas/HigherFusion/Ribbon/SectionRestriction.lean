import Canon.Lemmas.HigherFusion.Ribbon.SectionChain
import Mathlib.CategoryTheory.Groupoid

/-!
# Restriction of pseudosections

Restriction along maps of diagrams of sets is strictly functorial, and pseudosections with values
in groupoids form a groupoid.

## Main results

* `HigherFusion.PseudoSection.precomp_id`, `HigherFusion.PseudoSection.precomp_comp`
* `HigherFusion.PseudoSection.precomp_step`: the isomorphisms of a restriction.
-/

universe w v u

open CategoryTheory

noncomputable section

namespace HigherFusion.PseudoSection

variable {D : Type} [SmallCategory D] {P Q R : D ⥤ Type w} {K : D ⥤ Cat.{v, u}}

/-- The isomorphism of a restriction is that at the image element, up to endpoints. -/
theorem precomp_iso_heq (α : Q ⟶ P) (φ : PseudoSection P K) {d d' : D} (f : d ⟶ d')
    (x : Q.obj d) : HEq (((precomp α).obj φ).iso f x).hom (φ.iso f (α.app d x)).hom :=
  comp_eqToHom_heq _ (congrArg φ.obj (NatTrans.naturality_apply α f x).symm)

/-- Restriction along the identity does nothing. -/
theorem precomp_id : precomp (K := K) (𝟙 P) = 𝟭 _ := by
  have e : ∀ φ : PseudoSection P K, (precomp (𝟙 P)).obj φ = φ := fun φ =>
    eq_of_obj_heq (fun _ => rfl) fun f x => precomp_iso_heq (𝟙 P) φ f x
  exact CategoryTheory.Functor.hext e fun φ ψ a =>
    hom_heq (e φ) (e ψ) (b := a) fun x => heq_of_eq rfl

/-- Restriction along a composite is the composite of the restrictions. -/
theorem precomp_comp (β : R ⟶ Q) (α : Q ⟶ P) :
    precomp (K := K) (β ≫ α) = precomp α ⋙ precomp β := by
  have e : ∀ φ : PseudoSection P K,
      (precomp (β ≫ α)).obj φ = (precomp β).obj ((precomp α).obj φ) := fun φ =>
    eq_of_obj_heq (fun _ => rfl) fun f x => (precomp_iso_heq (β ≫ α) φ f x).trans
      ((precomp_iso_heq β ((precomp α).obj φ) f x).trans
        (precomp_iso_heq α φ f (β.app _ x))).symm
  exact CategoryTheory.Functor.hext e fun φ ψ a =>
    hom_heq (e φ) (e ψ) (b := (precomp β).map ((precomp α).map a)) fun x => heq_of_eq rfl

/-- The isomorphism of a restricted pseudosection is that at the image elements. -/
theorem precomp_step (α : Q ⟶ P) (φ : PseudoSection P K) {d d' : D} (f : d ⟶ d') {x : Q.obj d}
    {y : Q.obj d'} (h : Q.map f x = y) (h' : P.map f (α.app d x) = α.app d' y) :
    ((precomp α).obj φ).step f h = φ.step f h' :=
  _root_.eq_of_heq ((comp_eqToHom_heq _ (congrArg ((precomp α).obj φ).obj h)).trans
    ((precomp_iso_heq α φ f x).trans (comp_eqToHom_heq _ (congrArg φ.obj h')).symm))

variable [∀ d, IsGroupoid (K.obj d)]

/-- A morphism of pseudosections of groupoids is invertible. -/
instance isGroupoid : IsGroupoid (PseudoSection P K) where
  all_isIso {φ ψ} a := by
    refine ⟨⟨{ app := fun x => inv (a.app x), naturality := fun f x => ?_ }, hom_ext fun x =>
      IsIso.hom_inv_id (a.app x), hom_ext fun x => IsIso.inv_hom_id (a.app x)⟩⟩
    rw [Functor.map_inv, IsIso.eq_inv_comp, ← Category.assoc, IsIso.comp_inv_eq]
    exact (a.naturality f x).symm

end HigherFusion.PseudoSection

end
