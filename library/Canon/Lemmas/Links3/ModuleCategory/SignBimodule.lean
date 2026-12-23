import Canon.TensorCat.Bimodule
import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Data.Int.Order.Units

/-!
# Bimodule categories with one object and constraints of sign

The group `{±1}`, as a discrete monoidal category, acts from both sides on the category with one
object and the signs as endomorphisms, so that every sign acts as the identity.  The associator of
the left action and the middle associator can be the pairing of signs that is `-1` at `(-1, -1)`.
-/

namespace Published3.SignBimodule

open CategoryTheory MonoidalCategory

/-- The pairing of signs that is `-1` at `(-1, -1)`, or the trivial one. -/
def pairing (p : Bool) (c d : ℤˣ) : ℤˣ :=
  if p = true ∧ c = -1 ∧ d = -1 then -1 else 1

/-- The category with one object and the signs as endomorphisms. -/
def Point (_p _q : Bool) : Type :=
  SingleObj ℤˣ

variable (p q : Bool)

instance : Category.{0} (Point p q) :=
  inferInstanceAs (Category (SingleObj ℤˣ))

/-- A sign as an automorphism. -/
def signIso (u : ℤˣ) (x y : Point p q) : x ≅ y where
  hom := u
  inv := (u⁻¹ : ℤˣ)
  hom_inv_id := inv_mul_cancel u
  inv_hom_id := mul_inv_cancel u

theorem pairing_mul_left (c c' d : ℤˣ) :
    pairing p (c * c') d = pairing p c d * pairing p c' d := by
  cases p <;> revert c c' d <;> decide

theorem pairing_mul_right (c d d' : ℤˣ) :
    pairing p c (d * d') = pairing p c d * pairing p c d' := by
  cases p <;> revert c d d' <;> decide

theorem pairing_one_left (d : ℤˣ) : pairing p 1 d = 1 := by
  cases p <;> revert d <;> decide

theorem pairing_one_right (c : ℤˣ) : pairing p c 1 = 1 := by
  cases p <;> revert c <;> decide

/-- The left action, whose associator is the pairing if `p` is true. -/
instance : MonoidalLeftAction (Discrete ℤˣ) (Point p q) where
  actionObj _ m := m
  actionHomLeft _ m := 𝟙 m
  actionHomRight _ _ _ f := f
  actionAssocIso c c' m := signIso p q (pairing p c.as c'.as) m m
  actionUnitIso m := Iso.refl m
  actionAssocIso_hom_naturality {c₁ c₂ c₃ c₄ d₁ d₂} f g h := by
    have h₁ : c₁ = c₂ := Discrete.ext (Discrete.eq_of_hom f)
    have h₂ : c₃ = c₄ := Discrete.ext (Discrete.eq_of_hom g)
    subst h₁ h₂
    let u : ℤˣ := h
    exact (by rw [mul_one, mul_one, mul_comm] :
      pairing p c₁.as c₃.as * (u * 1) = (u * 1 * 1) * pairing p c₁.as c₃.as)
  whiskerLeft_actionHomLeft c c' c'' f d := by
    have h₁ : c' = c'' := Discrete.ext (Discrete.eq_of_hom f)
    subst h₁
    exact (by rw [mul_one, inv_mul_cancel] :
      1 = ((pairing p c.as c'.as)⁻¹ * 1) * pairing p c.as c'.as)
  whiskerRight_actionHomLeft {c c'} c'' f d := by
    have h₁ : c = c' := Discrete.ext (Discrete.eq_of_hom f)
    subst h₁
    exact (by rw [mul_one, inv_mul_cancel] :
      1 = ((pairing p c.as c''.as)⁻¹ * 1) * pairing p c.as c''.as)
  associator_actionHom c₁ c₂ c₃ d := by
    exact (by rw [mul_one, pairing_mul_left, pairing_mul_right]; ac_rfl :
      (pairing p c₂.as c₃.as * pairing p c₁.as (c₂.as * c₃.as)) * 1 =
        pairing p c₁.as c₂.as * pairing p (c₁.as * c₂.as) c₃.as)
  leftUnitor_actionHom c d := by
    exact (by rw [pairing_one_left, mul_one] : 1 = 1 * pairing p 1 c.as)
  rightUnitor_actionHom c d := by
    exact (by rw [pairing_one_right, mul_one] : 1 = 1 * pairing p c.as 1)

/-- The right action, with trivial constraints. -/
instance : MonoidalRightAction (Discrete ℤˣ) (Point p q) where
  actionObj m _ := m
  actionHomLeft f _ := f
  actionHomRight m _ _ _ := 𝟙 m
  actionAssocIso m _ _ := Iso.refl m
  actionUnitIso m := Iso.refl m

/-- The middle associator is the pairing if `q` is true. -/
instance : TensorCat.BimoduleCategory (Discrete ℤˣ) (Discrete ℤˣ) (Point p q) where
  middleAssocIso c m d := signIso p q (pairing q c.as d.as) m m
  middleAssocIso_hom_naturality {c c' m m' d d'} f g h := by
    have h₁ : c = c' := Discrete.ext (Discrete.eq_of_hom f)
    have h₂ : d = d' := Discrete.ext (Discrete.eq_of_hom h)
    subst h₁ h₂
    let u : ℤˣ := g
    exact (by rw [mul_one, mul_one, one_mul, mul_comm] :
      pairing q c.as d.as * (1 * (u * 1)) = ((1 * u) * 1) * pairing q c.as d.as)
  pentagon_left c c' m d := by
    exact (by rw [pairing_mul_left]; ac_rfl :
      (pairing q c'.as d.as * pairing q c.as d.as) * pairing p c.as c'.as =
        pairing p c.as c'.as * pairing q (c.as * c'.as) d.as)
  pentagon_right c m d d' := by
    exact (by rw [pairing_mul_right, mul_one, one_mul, mul_comm] :
      1 * pairing q c.as (d.as * d'.as) = (pairing q c.as d'.as * pairing q c.as d.as) * 1)
  triangle_left m d := by
    exact (by rw [pairing_one_left, mul_one] : 1 * pairing q 1 d.as = 1)
  triangle_right c m := by
    exact (by rw [pairing_one_right, mul_one] : 1 * pairing q c.as 1 = 1)

end Published3.SignBimodule
