/-
The double braiding of a tensor power with its generating object.
-/
import Canon.Lemmas.Hecke.Seminormal.JucysMurphyMul
import Canon.Lemmas.KazhdanWenzl.PowerHecke
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# The double braiding of a tensor power is a Jucys–Murphy element

In a linear braided category let the braiding of `X` with itself be placed on the last two
factors of the tensor powers of `X` as `γ` times the image of the last generator of the Hecke
algebras. Then the double braiding of `lpow X m` with `X` is `γ ^ (2 m)` times the image of the
multiplicative Jucys–Murphy element `T_(m-1) ⋯ T_0 T_0 ⋯ T_(m-1)`.

* `KazhdanWenzl.doubleBraiding_tensor_self`: the double braiding of `Y ⊗ X` with `X`.
* `KazhdanWenzl.doubleBraiding_lpow`: the formula for the tensor powers.
-/

open CategoryTheory MonoidalCategory

namespace KazhdanWenzl

universe v u

/-- Scalars come out of a composite `(c f) (d g) (c f)` of endomorphisms. -/
theorem smul_comp_smul_comp_smul {k : Type*} [CommRing k] {D : Type*} [Category D]
    [Preadditive D] [Linear k D] {Y : D} (c d : k) (f g : Y ⟶ Y) :
    (c • f) ≫ (d • g) ≫ (c • f) = (c * c * d) • (f ≫ g ≫ f) := by
  simp only [Linear.smul_comp, Linear.comp_smul, smul_smul]
  congr 1
  ring

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The double braiding of `Y ⊗ X` with `X` is the double braiding of `Y` with `X` between two
braidings of the two copies of `X`. -/
theorem doubleBraiding_tensor_self (Y X : C) :
    (β_ (Y ⊗ X) X).hom ≫ (β_ X (Y ⊗ X)).hom =
      lastTwo (β_ X X).hom Y ≫ ((β_ Y X).hom ≫ (β_ X Y).hom) ▷ X ≫
        lastTwo (β_ X X).hom Y := by
  rw [BraidedCategory.braiding_tensor_left_hom, BraidedCategory.braiding_tensor_right_hom]
  simp [lastTwo, comp_whiskerRight]

variable [Preadditive C] [MonoidalPreadditive C] {k : Type*} [Field k] [Linear k C]
  [MonoidalLinear k C] {X : C}

omit [BraidedCategory C] in
/-- A combination of the identity and an endomorphism of `X ⊗ X` is placed on the last two
factors as the same combination. -/
theorem lastTwo_combination (a b c : k) (e : X ⊗ X ⟶ X ⊗ X) (Y : C) :
    lastTwo (c • (a • 𝟙 (X ⊗ X) - b • e)) Y = c • (a • 𝟙 ((Y ⊗ X) ⊗ X) - b • lastTwo e Y) := by
  have h : ∀ f, lastTwo f Y = lastTwoAlgHom k X Y f := fun _ => rfl
  rw [h, h, ← lastTwo_id X Y, h]
  exact (map_smul (lastTwoAlgHom k X Y) c _).trans (congrArg (c • ·)
    ((map_sub (lastTwoAlgHom k X Y) _ _).trans
      (congrArg₂ (· - ·) (map_smul _ a _) (map_smul _ b _))))

/-- **The double braiding of the tensor powers with the generating object** is a power of the
scalar times the image of the multiplicative Jucys–Murphy element. -/
theorem doubleBraiding_lpow {a b : k}
    (φ : ∀ m, HeckeAlgebraB k a b m →ₐ[k] End (lpow X m))
    (hincl : ∀ m x, φ (m + 1) (HeckeAlgebraB.incl a b (Nat.le_succ m) x) = φ m x ▷ X) (γ : k)
    (hβ : ∀ m, lastTwo (β_ X X).hom (lpow X m) =
      γ • φ (m + 2) (HeckeAlgebraB.T a b (n := m + 2) ⟨m, Nat.lt_succ_self m⟩)) (m : ℕ) :
    (β_ (lpow X m) X).hom ≫ (β_ X (lpow X m)).hom =
      γ ^ (2 * m) • φ (m + 1) (HeckeAlgebraB.jmMul a b m) := by
  induction m with
  | zero =>
    rw [HeckeAlgebraB.jmMul_zero, map_one, Nat.mul_zero, pow_zero, one_smul, End.one_def]
    change (β_ (𝟙_ C) X).hom ≫ (β_ X (𝟙_ C)).hom = 𝟙 _
    rw [braiding_tensorUnit_left, braiding_tensorUnit_right]
    simp
  | succ m ih =>
    have e : γ ^ (2 * (m + 1)) = γ * γ * γ ^ (2 * m) := by ring
    calc (β_ (lpow X m ⊗ X) X).hom ≫ (β_ X (lpow X m ⊗ X)).hom
        = lastTwo (β_ X X).hom (lpow X m) ≫ (γ ^ (2 * m) •
            φ (m + 1) (HeckeAlgebraB.jmMul a b m)) ▷ X ≫ lastTwo (β_ X X).hom (lpow X m) := by
          rw [doubleBraiding_tensor_self, ih]
      _ = γ ^ (2 * (m + 1)) • φ (m + 1 + 1) (HeckeAlgebraB.jmMul a b (m + 1)) := by
          rw [MonoidalLinear.smul_whiskerRight, hβ, HeckeAlgebraB.jmMul_succ, map_mul, map_mul,
            hincl, End.mul_def, End.mul_def, e]
          exact smul_comp_smul_comp_smul γ (γ ^ (2 * m))
            (φ (m + 2) (HeckeAlgebraB.T a b (n := m + 2) ⟨m, Nat.lt_succ_self m⟩) :
              lpow X (m + 2) ⟶ lpow X (m + 2))
            (φ (m + 1) (HeckeAlgebraB.jmMul a b m) ▷ X)

end KazhdanWenzl
