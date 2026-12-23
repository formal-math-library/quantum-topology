import Canon.HigherFusion.FusionTwo.Classification.Centre
import Canon.TensorCat.Centralizer

/-!
# Values of central endomorphisms are transparent

The half-braiding of a central endomorphism past a unit is the identity, as it is compatible with
the tensor product.  Its naturality in the endomorphisms of the unit then says that the exchange
on the left is the exchange on the right, so that the value is in the Müger centre of the
endomorphisms of the unit.

## Main results

* `HigherFusion.LinearGrayCat.CentralEnd.mugerCenter_app`: values of central endomorphisms lie in
  the Müger centre.
-/

universe w u

open CategoryTheory Bicategory

namespace HigherFusion

variable {k : Type w} [Field k] {ι : Type}

namespace LinearTwoCat

variable {B : LinearTwoCat.{w, u} k}

/-- The values of equal functors at a morphism are equal, up to transport. -/
theorem heq_functor_map {A : Type*} [Category A] {x y x' y' : B} {Q : A ⥤ (x ⟶ y)}
    {Q' : A ⥤ (x' ⟶ y')} (hx : x = x') (hy : y = y') (h : HEq Q Q') {p q : A} (η : p ⟶ q) :
    HEq (Q.map η) (Q'.map η) := by
  subst hx; subst hy; obtain rfl := eq_of_heq h; rfl

/-- An idempotent isomorphism, the idempotency read along transports, is the identity. -/
theorem heq_id_of_idempotent {a b : B} (h : a = b) {z p q : b ⟶ b} (g : p ≅ q) (hp : p = z)
    (hq : q = z) {P Q p₁ q₁ p₂ q₂ : a ⟶ a} (g₀ : P ⟶ Q) (g₁ : p₁ ⟶ q₁) (g₂ : p₂ ⟶ q₂)
    (hP : HEq P p) (hQ : HEq Q q) (hp₁ : HEq p₁ p) (hq₁ : HEq q₁ q) (hp₂ : HEq p₂ p)
    (hq₂ : HEq q₂ q) (h₀ : HEq g₀ g.hom) (h₁ : HEq g₁ g.hom) (h₂ : HEq g₂ g.hom)
    (e₁ : P = p₁) (e₂ : q₁ = p₂) (e₃ : q₂ = Q)
    (ht : g₀ = eqToHom e₁ ≫ g₁ ≫ eqToHom e₂ ≫ g₂ ≫ eqToHom e₃) :
    HEq g.hom (𝟙 z) := by
  subst h hp hq
  obtain rfl := eq_of_heq hP; obtain rfl := eq_of_heq hQ
  obtain rfl := eq_of_heq hp₁; obtain rfl := eq_of_heq hq₁
  obtain rfl := eq_of_heq hp₂; obtain rfl := eq_of_heq hq₂
  obtain rfl := eq_of_heq h₀; obtain rfl := eq_of_heq h₁; obtain rfl := eq_of_heq h₂
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at ht
  exact heq_of_eq ((cancel_epi g.hom).1 ((Category.comp_id _).trans ht)).symm

/-- Squares with identity sides say that their other sides agree. -/
theorem heq_of_square {b : B} {z f : b ⟶ b} {p q p' q' : b ⟶ b} (g : p ⟶ q) (g' : p' ⟶ q')
    (hp : p = z) (hq : q = z) (hp' : p' = z) (hq' : q' = z) (hg : HEq g (𝟙 z))
    (hg' : HEq g' (𝟙 z)) {S : q ≫ f ⟶ f ≫ q'} {T : p ≫ f ⟶ f ≫ p'}
    (h : g ▷ f ≫ S = T ≫ f ◁ g') : HEq S T := by
  subst hp hq hp' hq'
  obtain rfl := eq_of_heq hg; obtain rfl := eq_of_heq hg'
  simpa using h

end LinearTwoCat

namespace LinearGrayCat.CentralEnd

open LinearTwoCat

variable {D : LinearGrayCat.{w, u} k ι}

/-- The right action of a unit changes nothing. -/
theorem actRight_unit_obj (i : ι) (p : D.EndUnit i) :
    (D.actRight (D.unit i)).obj p = p :=
  eq_of_heq ((castEnd_obj_heq _ _).trans
    (heq_obj (D.tensor_unit _) (D.tensor_unit _) (D.right_unit _ _) p))

/-- The left action of a unit changes nothing. -/
theorem actLeft_unit_obj (i : ι) (p : D.EndUnit i) :
    (D.actLeft (D.unit i)).obj p = p :=
  eq_of_heq ((castEnd_obj_heq _ _).trans
    (heq_obj (D.unit_tensor _) (D.unit_tensor _) (D.left_unit _ _) p))

/-- The half-braiding past a unit is the identity. -/
theorem halfBraiding_unit (z : D.CentralEnd) (i : ι) :
    HEq (z.halfBraiding (D.unit i)).hom (𝟙 (z.app i)) := by
  have h := D.tensor_unit (D.unit i)
  have hl := D.unit_tensor (D.unit i)
  have hmapR : ∀ {p q : D.EndUnit i} (η : p ⟶ q),
      HEq (((D.right (D.unit i)).map _ _).map η) η := fun {p q} η =>
    heq_functor_map h h (D.right_unit _ _) η
  have hmapL : ∀ {p q : D.EndUnit i} (η : p ⟶ q),
      HEq (((D.left (D.unit i)).map _ _).map η) η := fun {p q} η =>
    heq_functor_map hl hl (D.left_unit _ _) η
  have hobjR : ∀ p : D.EndUnit i, HEq (((D.right (D.unit i)).map _ _).obj p) p := fun p =>
    heq_obj h h (D.right_unit _ _) p
  have hobjL : ∀ p : D.EndUnit i, HEq (((D.left (D.unit i)).map _ _).obj p) p := fun p =>
    heq_obj hl hl (D.left_unit _ _) p
  exact heq_id_of_idempotent h (z.halfBraiding (D.unit i)) (actRight_unit_obj i _)
    (actLeft_unit_obj i _) _ _ _
    (congr_arg_heq (fun x => (D.actRight x).obj (z.app i)) h)
    (congr_arg_heq (fun x => (D.actLeft x).obj (z.app i)) h)
    (hobjR _) (hobjR _) (hobjL _) (hobjL _)
    (congr_arg_heq (fun x => (z.halfBraiding x).hom) h) (hmapR _) (hmapL _) _ _ _
    (z.tensor (D.unit i) (D.unit i))

/-- The value of a central endomorphism centralises every endomorphism of the unit, so that it
braids by either of the two interchanges. -/
theorem mugerCenter_app (z : D.CentralEnd) (i : ι) :
    TensorCat.mugerCenter (D.EndUnit i) (z.app i) := by
  intro f _
  have hs := heq_of_square (z.halfBraiding (D.unit i)).hom (z.halfBraiding (D.unit i)).hom
    (actRight_unit_obj i _) (actLeft_unit_obj i _) (actRight_unit_obj i _) (actLeft_unit_obj i _)
    (halfBraiding_unit z i) (halfBraiding_unit z i) (z.natural (x := D.unit i) (y := D.unit i) f)
  have hS : HEq (D.swapLeft (z.app i) f).hom (β_ (z.app i) f).hom :=
    (castSquare_hom_heq _ _ _ _).trans ((D.grayMonoid i).endUnitBraiding_inv f (z.app i)).symm
  have hT : HEq (D.swapRight (z.app i) f).hom (β_ f (z.app i)).inv :=
    (castSquare_hom_heq _ _ _ _).trans ((D.grayMonoid i).endUnitBraiding_hom (z.app i) f).symm
  exact (Iso.comp_hom_eq_id _).2 (eq_of_heq (hS.symm.trans (hs.trans hT)))

end LinearGrayCat.CentralEnd

end HigherFusion
