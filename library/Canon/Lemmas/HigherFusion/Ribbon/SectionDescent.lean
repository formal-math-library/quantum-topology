import Canon.Lemmas.HigherFusion.Ribbon.SectionRestriction

/-!
# Descent of pseudosections

A pseudosection on a diagram of sets with transition isomorphisms between the values at any two
elements of a fibre over a second diagram, natural and composing, descends along any choice of
elements in the fibres.  Restricted along a map that lifts, the descended one is the given one.

## Main definitions

* `HigherFusion.PseudoSection.Transition π τ`: the transition isomorphisms.
* `HigherFusion.PseudoSection.Transition.descend`: the descended pseudosection.
* `HigherFusion.PseudoSection.Transition.descendIso`: its restriction along a map that lifts.
-/

universe w v u

open CategoryTheory

noncomputable section

namespace HigherFusion.PseudoSection

variable {D : Type} [SmallCategory D] {P Q R : D ⥤ Type w} {K : D ⥤ Cat.{v, u}}

/-- Isomorphisms between the values at the elements of each fibre, natural and composing. -/
structure Transition (π : Q ⟶ P) (τ : PseudoSection Q K) where
  /-- The isomorphism between two elements of a fibre. -/
  app : ∀ {d : D} (x y : Q.obj d), π.app d x = π.app d y → (τ.obj x ≅ τ.obj y)
  /-- It is natural along arrows. -/
  natural : ∀ {d d' : D} (f : d ⟶ d') (x y : Q.obj d) (h : π.app d x = π.app d y),
    (K.map f).toFunctor.map (app x y h).hom ≫ (τ.iso f y).hom =
      (τ.iso f x).hom ≫ (app (Q.map f x) (Q.map f y) (by
        rw [NatTrans.naturality_apply, NatTrans.naturality_apply, h])).hom
  /-- It composes. -/
  comp : ∀ {d : D} (x y z : Q.obj d) (h : π.app d x = π.app d y) (h' : π.app d y = π.app d z),
    (app x y h).hom ≫ (app y z h').hom = (app x z (h.trans h')).hom

namespace Transition

variable {π : Q ⟶ P} {τ : PseudoSection Q K} (c : Transition π τ)

/-- Between equal elements it is the equality. -/
theorem app_eq {d : D} {x y : Q.obj d} (h : π.app d x = π.app d y) (e : x = y) :
    (c.app x y h).hom = eqToHom (congrArg τ.obj e) := by
  subst e
  have := c.comp x x x h h
  rw [← Iso.eq_comp_inv] at this
  simpa using this

/-- It depends only on the elements. -/
theorem app_congr {d : D} {x x' y y' : Q.obj d} (hx : x = x') (hy : y = y')
    (h : π.app d x = π.app d y) :
    (c.app x y h).hom = eqToHom (congrArg τ.obj hx) ≫ (c.app x' y' (hx ▸ hy ▸ h)).hom ≫
      eqToHom (congrArg τ.obj hy).symm := by
  subst hx hy
  simp

variable (s : ∀ {d : D}, P.obj d → Q.obj d) (hs : ∀ {d : D} (y : P.obj d), π.app d (s y) = y)

include hs in
/-- The chosen elements lie in one fibre along an arrow. -/
theorem app_map_section {d d' : D} (f : d ⟶ d') (y : P.obj d) :
    π.app d' (Q.map f (s y)) = π.app d' (s (P.map f y)) := by
  rw [NatTrans.naturality_apply, hs, hs]

/-- **The descended pseudosection.** -/
def descend : PseudoSection P K where
  obj y := τ.obj (s y)
  iso f y := τ.iso f (s y) ≪≫ c.app _ _ (app_map_section s hs f y)
  iso_id {d} y := by
    rw [Iso.trans_hom, τ.iso_id, c.app_eq _ (by simp), eqToHom_trans]
  iso_comp {d d' d''} f g y := by
    have e₁ : Q.map (f ≫ g) (s y) = Q.map g (Q.map f (s y)) := Q.map_comp_apply f g _
    have e₂ : s (P.map (f ≫ g) y) = s (P.map g (P.map f y)) := congrArg s (P.map_comp_apply f g y)
    have hn := c.natural g _ _ (app_map_section s hs f y)
    simp only [Iso.trans_hom, τ.iso_comp, Functor.map_comp, Category.assoc]
    rw [c.app_congr e₁ e₂, reassoc_of% hn, reassoc_of% c.comp]
    simp

/-- **Restricted along a map that lifts, the descended pseudosection is the given one.** -/
def descendIso (α : R ⟶ P) (β : R ⟶ Q) (h : β ≫ π = α) :
    (precomp α).obj (c.descend s hs) ≅ (precomp β).obj τ where
  hom :=
    { app := fun {d} x => (c.app (s (α.app d x)) (β.app d x) (by rw [hs, ← h]; rfl)).hom
      naturality := fun {d d'} f x => by
        have hn := c.natural f (s (α.app d x)) (β.app d x) (by rw [hs, ← h]; rfl)
        have e₁ : s (α.app d' (R.map f x)) = s (P.map f (α.app d x)) :=
          congrArg s (NatTrans.naturality_apply α f x)
        have e₂ : β.app d' (R.map f x) = Q.map f (β.app d x) := NatTrans.naturality_apply β f x
        simp only [precomp, descend, Iso.trans_hom, eqToIso.hom, Category.assoc]
        rw [c.app_congr e₁ e₂, reassoc_of% hn, eqToHom_trans_assoc, eqToHom_refl,
          Category.id_comp, reassoc_of% c.comp] }
  inv :=
    { app := fun {d} x => (c.app (β.app d x) (s (α.app d x)) (by rw [hs, ← h]; rfl)).hom
      naturality := fun {d d'} f x => by
        have hn := c.natural f (β.app d x) (s (α.app d x)) (by rw [hs, ← h]; rfl)
        have e₁ : s (α.app d' (R.map f x)) = s (P.map f (α.app d x)) :=
          congrArg s (NatTrans.naturality_apply α f x)
        have e₂ : β.app d' (R.map f x) = Q.map f (β.app d x) := NatTrans.naturality_apply β f x
        simp only [precomp, descend, Iso.trans_hom, eqToIso.hom, Category.assoc]
        rw [c.app_congr e₂ e₁, reassoc_of% hn, eqToHom_trans_assoc, eqToHom_refl,
          Category.id_comp, reassoc_of% c.comp] }
  hom_inv_id := hom_ext fun x => (c.comp _ _ _ _ _).trans
    ((c.app_eq _ rfl).trans (eqToHom_refl _ rfl))
  inv_hom_id := hom_ext fun x => (c.comp _ _ _ _ _).trans
    ((c.app_eq _ rfl).trans (eqToHom_refl _ rfl))

end Transition

end HigherFusion.PseudoSection

end
