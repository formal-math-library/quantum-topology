/-
Products moved along isomorphisms of their factors.
-/
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Products moved along isomorphisms

An isomorphism `a ⊗ b ≅ r` is moved along isomorphisms of `a`, `b` and `r`.  The laws of
association, of the units and of interchange still hold for the moved products.

* `FurtherNotions.LoopBraiding.conjugate`: the moved product.
-/

universe v w

open CategoryTheory MonoidalCategory

noncomputable section

namespace FurtherNotions.LoopBraiding

variable {B : Type w} [Category.{v} B] [MonoidalCategory B]

/-- A product moved along isomorphisms of its factors and of its value. -/
def conjugate {a b r a' b' r' : B} (i : a ≅ a') (j : b ≅ b') (k : r ≅ r') (m : a ⊗ b ≅ r) :
    a' ⊗ b' ≅ r' :=
  (i.symm ⊗ᵢ j.symm) ≪≫ m ≪≫ k

/-- The moved comparison of a product is the old one after the inverse isomorphisms and before the
isomorphism of the product. -/
theorem conjugate_hom {a b r a' b' r' : B} (i : a ≅ a') (j : b ≅ b') (k : r ≅ r') (m : a ⊗ b ≅ r) :
    (conjugate i j k m).hom = (i.inv ⊗ₘ j.inv) ≫ m.hom ≫ k.hom := rfl

/-- Moving back a product that was moved changes nothing. -/
theorem conjugate_symm_comp {a b r a' b' r' : B} (i : a ≅ a') (j : b ≅ b') (k : r ≅ r')
    (m : a' ⊗ b' ≅ r') : conjugate i j k ((i ⊗ᵢ j) ≪≫ m ≪≫ k.symm) = m := by
  ext; simp [conjugate]

/-- A law of association still holds after the products are moved. -/
theorem conjugate_associator {a b c d e f a' b' c' d' e' f' : B} (ia : a ≅ a') (ib : b ≅ b')
    (ic : c ≅ c') (id : d ≅ d') (ie : e ≅ e') (if' : f ≅ f') {m : b ⊗ c ≅ d} {n : a ⊗ d ≅ e}
    {m' : a ⊗ b ≅ f} {n' : f ⊗ c ≅ e}
    (h : (α_ a b c).hom ≫ a ◁ m.hom ≫ n.hom = m'.hom ▷ c ≫ n'.hom) :
    (α_ a' b' c').hom ≫ a' ◁ (conjugate ib ic id m).hom ≫ (conjugate ia id ie n).hom =
      (conjugate ia ib if' m').hom ▷ c' ≫ (conjugate if' ic ie n').hom := by
  have h' : ((ia.inv ⊗ₘ ib.inv) ⊗ₘ ic.inv) ≫ ((α_ a b c).hom ≫ a ◁ m.hom ≫ n.hom) ≫ ie.hom =
      ((ia.inv ⊗ₘ ib.inv) ⊗ₘ ic.inv) ≫ (m'.hom ▷ c ≫ n'.hom) ≫ ie.hom := by rw [h]
  simp only [conjugate_hom, ← id_tensorHom, ← tensorHom_id, tensorHom_comp_tensorHom_assoc,
    Category.assoc, Category.id_comp, Category.comp_id, Iso.hom_inv_id, associator_naturality_assoc]
    at h' ⊢
  exact h'

/-- A left unit law still holds after the product is moved. -/
theorem conjugate_leftUnitor {a z a' z' : B} (ia : a ≅ a') (iz : z ≅ z') {U : 𝟙_ B ⟶ z}
    {U' : 𝟙_ B ⟶ z'} (hU : U ≫ iz.hom = U') {m : z ⊗ a ≅ a} (h : (λ_ a).hom = U ▷ a ≫ m.hom) :
    (λ_ a').hom = U' ▷ a' ≫ (conjugate iz ia ia m).hom := by
  subst hU
  simp only [conjugate_hom, ← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.assoc,
    Category.id_comp, Category.comp_id, Iso.hom_inv_id] at h ⊢
  rw [← cancel_epi (𝟙_ B ◁ ia.hom), leftUnitor_naturality, h]
  simp [← id_tensorHom, tensorHom_comp_tensorHom_assoc]

/-- A right unit law still holds after the product is moved. -/
theorem conjugate_rightUnitor {a z a' z' : B} (ia : a ≅ a') (iz : z ≅ z') {U : 𝟙_ B ⟶ z}
    {U' : 𝟙_ B ⟶ z'} (hU : U ≫ iz.hom = U') {m : a ⊗ z ≅ a} (h : (ρ_ a).hom = a ◁ U ≫ m.hom) :
    (ρ_ a').hom = a' ◁ U' ≫ (conjugate ia iz ia m).hom := by
  subst hU
  simp only [conjugate_hom, ← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.assoc,
    Category.id_comp, Category.comp_id, Iso.hom_inv_id] at h ⊢
  rw [← cancel_epi (ia.hom ▷ 𝟙_ B), rightUnitor_naturality, h]
  simp [← tensorHom_id, tensorHom_comp_tensorHom_assoc]

/-- An interchange law still holds after the products are moved. -/
theorem conjugate_interchange [BraidedCategory B] {a b c d p q t m n a' b' c' d' p' q' t' m' n' : B}
    (ia : a ≅ a') (ib : b ≅ b') (ic : c ≅ c') (id : d ≅ d') (ip : p ≅ p') (iq : q ≅ q')
    (it : t ≅ t') (im : m ≅ m') (in' : n ≅ n') {h₁ : a ⊗ b ≅ p} {h₂ : c ⊗ d ≅ q} {V : p ⊗ q ≅ t}
    {V₁ : a ⊗ c ≅ m} {V₂ : b ⊗ d ≅ n} {W : m ⊗ n ≅ t}
    (h : (h₁.hom ⊗ₘ h₂.hom) ≫ V.hom = tensorμ a b c d ≫ (V₁.hom ⊗ₘ V₂.hom) ≫ W.hom) :
    ((conjugate ia ib ip h₁).hom ⊗ₘ (conjugate ic id iq h₂).hom) ≫ (conjugate ip iq it V).hom =
      tensorμ a' b' c' d' ≫ ((conjugate ia ic im V₁).hom ⊗ₘ (conjugate ib id in' V₂).hom) ≫
        (conjugate im in' it W).hom := by
  have h' : ((ia.inv ⊗ₘ ib.inv) ⊗ₘ (ic.inv ⊗ₘ id.inv)) ≫ ((h₁.hom ⊗ₘ h₂.hom) ≫ V.hom) ≫ it.hom =
      ((ia.inv ⊗ₘ ib.inv) ⊗ₘ (ic.inv ⊗ₘ id.inv)) ≫
        (tensorμ a b c d ≫ (V₁.hom ⊗ₘ V₂.hom) ≫ W.hom) ≫ it.hom := by rw [h]
  simp only [conjugate_hom, tensorHom_comp_tensorHom_assoc, Category.assoc, Iso.hom_inv_id,
    Category.comp_id, tensorμ_natural_assoc] at h' ⊢
  exact h'

/-- A product moved along equalities and then along the components of an isomorphism. -/
theorem conjugate_transport {A : Type*} [Category A] {G G' : A ⥤ B} (α : G ≅ G')
    {p q r p' q' r' : A} (ep : p = p') (eq : q = q') (er : r = r')
    (m : G.obj p' ⊗ G.obj q' ≅ G.obj r') :
    (eqToIso (congrArg G'.obj ep) ⊗ᵢ eqToIso (congrArg G'.obj eq)) ≪≫
        conjugate (α.app p') (α.app q') (α.app r') m ≪≫ (eqToIso (congrArg G'.obj er)).symm =
      conjugate (α.app p) (α.app q) (α.app r)
        ((eqToIso (congrArg G.obj ep) ⊗ᵢ eqToIso (congrArg G.obj eq)) ≪≫ m ≪≫
          (eqToIso (congrArg G.obj er)).symm) := by
  subst ep eq er
  ext
  simp [conjugate]

/-- A comparison with the unit moved along an equality and then along the components of an
isomorphism. -/
theorem unit_transport {A : Type*} [Category A] {G G' : A ⥤ B} (α : G ≅ G') {p q : A} (e : p = q)
    (U : 𝟙_ B ⟶ G.obj q) :
    (U ≫ eqToHom (congrArg G.obj e.symm)) ≫ α.hom.app p =
      (U ≫ α.hom.app q) ≫ eqToHom (congrArg G'.obj e.symm) := by
  subst e; simp

/-- A moved product is natural. -/
theorem conjugate_naturality {A : Type*} [Category A] {G G' : A ⥤ B} (α : G ≅ G')
    {p q r p' q' r' : A} (f : p ⟶ p') (g : q ⟶ q') (h : r ⟶ r') {m : G.obj p ⊗ G.obj q ≅ G.obj r}
    {m' : G.obj p' ⊗ G.obj q' ≅ G.obj r'}
    (e : (G.map f ⊗ₘ G.map g) ≫ m'.hom = m.hom ≫ G.map h) :
    (G'.map f ⊗ₘ G'.map g) ≫ (conjugate (α.app p') (α.app q') (α.app r') m').hom =
      (conjugate (α.app p) (α.app q) (α.app r) m).hom ≫ G'.map h := by
  simp only [conjugate_hom, Iso.app_inv, Iso.app_hom, tensorHom_comp_tensorHom_assoc,
    Category.assoc, ← α.hom.naturality, α.inv.naturality]
  rw [← tensorHom_comp_tensorHom_assoc, reassoc_of% e]

end FurtherNotions.LoopBraiding
