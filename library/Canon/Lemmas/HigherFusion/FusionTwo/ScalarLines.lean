import Canon.HigherFusion.FusionTwo.Classification.Unit
import Canon.Lemmas.HigherFusion.FusionTwo.ScalarGrayMonoid
import Mathlib.Algebra.Field.Rat
import Mathlib.Data.ZMod.Basic

/-!
# Lines over a group of order two

The linear Gray monoid of lines graded by the natural numbers over the objects `ℤ/2`, with
interchange `q ^ (m * n)`, and the scalars of its basic operations: casts and actions keep the
scalar of a 2-morphism and the exchanges are powers of `q`.

## Main definitions

* `HigherFusion.ScalarTwoCat.lines q`: the model.
* `HigherFusion.ScalarTwoCat.sgn`: the non-trivial character of its monoid of objects.
-/

open CategoryTheory Bicategory

namespace HigherFusion.ScalarTwoCat

/-- The monoid of objects of `lines`. -/
abbrev Pt : Type := Multiplicative (ZMod 2)

/-- Lines graded by the natural numbers over `ℤ/2`, with interchange `q ^ (m * n)`. -/
def lines (q : ℚˣ) : LinearGrayCat.{0, 0} ℚ (Fin 1) :=
  gray ℚ Pt ℕ (fun m n => q ^ (m * n)) (fun a a' b => by rw [add_mul, pow_add])
    fun a b b' => by rw [mul_add, pow_add]

/-- The sign character of `ℤ/2`. -/
def sgn : Pt →* ℚˣ where
  toFun x := if x = 1 then 1 else -1
  map_one' := if_pos rfl
  map_mul' := by
    have h : ∀ x y : Pt, x * y = 1 ↔ (x = 1 ↔ y = 1) := by unfold Pt Multiplicative; decide
    intro x y
    have h' := h x y
    by_cases hx : x = 1 <;> by_cases hy : y = 1 <;>
      simp only [hx, hy, iff_true, true_iff, iff_false, false_iff, not_false_eq_true] at h' <;>
      simp [hx, hy, h']

/-- The character is `-1` at the element of order two. -/
theorem sgn_ofAdd_one : sgn (Multiplicative.ofAdd 1) = -1 :=
  if_neg (t := (1 : ℚˣ)) (fun h : Multiplicative.ofAdd (1 : ZMod 2) = 1 =>
    absurd (congrArg Multiplicative.toAdd h) (by decide))

/-- A cast keeps the element of a 1-morphism. -/
theorem castEnd_obj_val {k O A : Type} [Field k] [AddCommMonoid A] {a b : twoCat k O A}
    (h : a = b) (p : a ⟶ a) :
    ((LinearTwoCat.castEnd (B := twoCat k O A) h).obj p).val = p.val := by
  subst h; rfl

/-- A cast keeps the scalar of a 2-morphism. -/
theorem castEnd_map_val {k O A : Type} [Field k] [AddCommMonoid A] {a b : twoCat k O A}
    (h : a = b) {p q : a ⟶ a} (η : p ⟶ q) :
    ((LinearTwoCat.castEnd (B := twoCat k O A) h).map η).val = η.val := by
  subst h; rfl

/-- A moved square keeps its scalar. -/
theorem castSquare_hom_val {k O A : Type} [Field k] [AddCommMonoid A] {a b a' b' : twoCat k O A}
    (ha : a = a') (hb : b = b') {p : a ⟶ a} {q : a ⟶ b} {r : b ⟶ b} (e : p ≫ q ≅ q ≫ r)
    {f : a' ⟶ b'} (hf : HEq q f) :
    (LinearTwoCat.castSquare (B := twoCat k O A) ha hb e hf).hom.val = e.hom.val := by
  subst ha hb; obtain rfl := eq_of_heq hf; rfl

section Composites

variable {O A : Type} [AddCommMonoid A] {a b : ScalarTwoCat ℚ O A} {f₀ f₁ f₂ f₃ f₄ f₅ : a ⟶ b}

/-- The scalar of two 2-morphisms composed along three casts. -/
theorem eqToHom_comp₃_val (h₀ : f₀ = f₁) (η : f₁ ⟶ f₂) (h₂ : f₂ = f₃) (θ : f₃ ⟶ f₄)
    (h₄ : f₄ = f₅) :
    (eqToHom h₀ ≫ η ≫ eqToHom h₂ ≫ θ ≫ eqToHom h₄).val = η.val * θ.val := by
  subst h₀ h₂ h₄; simp only [eqToHom_refl, Category.id_comp, Category.comp_id]; rfl

/-- The scalar of three 2-morphisms composed along two casts. -/
theorem eqToHom_comp₂_val (h₀ : f₀ = f₁) (η : f₁ ⟶ f₂) (θ : f₂ ⟶ f₃) (h₃ : f₃ = f₄)
    (ζ : f₄ ⟶ f₅) :
    (eqToHom h₀ ≫ η ≫ θ ≫ eqToHom h₃ ≫ ζ).val = η.val * θ.val * ζ.val := by
  subst h₀ h₃; simp only [eqToHom_refl, Category.id_comp]; exact (mul_assoc _ _ _).symm

/-- The scalar of two 2-morphisms composed along a cast. -/
theorem comp_eqToHom_comp_val (η : f₀ ⟶ f₁) (h₁ : f₁ = f₂) (θ : f₂ ⟶ f₃) :
    (η ≫ eqToHom h₁ ≫ θ).val = η.val * θ.val := by
  subst h₁; simp only [eqToHom_refl, Category.id_comp]; rfl

/-- The scalar of two 2-morphisms composed after a cast. -/
theorem eqToHom_comp_val (h₀ : f₀ = f₁) (η : f₁ ⟶ f₂) (θ : f₂ ⟶ f₃) :
    (eqToHom h₀ ≫ η ≫ θ).val = η.val * θ.val := by
  subst h₀; simp only [eqToHom_refl, Category.id_comp]; rfl

end Composites

variable {q : ℚˣ} {i j : Fin 1} (x : (lines q).hom i j)

theorem actRight_obj_val (z : (lines q).EndUnit i) :
    Arrow.val (((lines q).actRight x).obj z) = Arrow.val z :=
  castEnd_obj_val _ _

theorem actLeft_obj_val (z : (lines q).EndUnit j) :
    Arrow.val (((lines q).actLeft x).obj z) = Arrow.val z :=
  castEnd_obj_val _ _

theorem actRight_map_val {z z' : (lines q).EndUnit i} (η : z ⟶ z') :
    Cell.val (((lines q).actRight x).map η) = Cell.val η :=
  castEnd_map_val _ _

theorem actLeft_map_val {z z' : (lines q).EndUnit j} (η : z ⟶ z') :
    Cell.val (((lines q).actLeft x).map η) = Cell.val η :=
  castEnd_map_val _ _

/-- The two actions of an endomorphism of a unit agree. -/
theorem act_eq {x : (lines q).hom i j} (z : (lines q).EndUnit i) (z' : (lines q).EndUnit j)
    (h : Arrow.val z = Arrow.val z') :
    ((lines q).actRight x).obj z = ((lines q).actLeft x).obj z' :=
  Arrow.ext (((actRight_obj_val x z).trans h).trans (actLeft_obj_val x z').symm)

theorem swapRight_val {x y : (lines q).hom i j} (z : (lines q).EndUnit i) (f : x ⟶ y) :
    Cell.val ((lines q).swapRight z f).hom = (q ^ (Arrow.val z * Arrow.val f) : ℚˣ) :=
  castSquare_hom_val _ _ _ _

theorem swapLeft_val {x y : (lines q).hom i j} (z : (lines q).EndUnit j) (f : x ⟶ y) :
    Cell.val ((lines q).swapLeft z f).hom = ((q ^ (Arrow.val f * Arrow.val z))⁻¹ : ℚˣ) :=
  castSquare_hom_val _ _ _ _

end HigherFusion.ScalarTwoCat
