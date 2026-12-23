import Canon.Lemmas.KazhdanWenzl.BCD.RotationScalars
import Canon.Lemmas.KazhdanWenzl.BCD.SelfDualCrossing

/-!
# The relations of a crossing with three eigenvalues

Let `X` be a self-dual object of a braided linear monoidal category, with coevaluation `η`,
evaluation `ε` and loop value `η ≫ ε = δ`.

* `KazhdanWenzl.SelfDual.CrossingData`: the braiding `c` of `X` with itself fixes the lines of
  `η` and `ε` with eigenvalue `μ ≠ 0` and satisfies `(c - a) (c - b) = μ a b (a + b) (ε ≫ η)`,
  where `(a b) ^ 2 = 1` and `μ a b (a + b) δ = (μ - a) (μ - b)`.
* `KazhdanWenzl.SelfDual.CrossingData.of_eigenDecomposition`: they hold when `X ⊗ X` has three
  eigenspaces of the braiding, one of them the unit object, with `a ≠ b`.
* `KazhdanWenzl.SelfDual.CrossingData.cupcap_cLast_cupcap` and its companion:
  `e c' e = μ⁻¹ e` for `e = ε ≫ η` and a neighbouring crossing `c'`.
-/

namespace KazhdanWenzl

open CategoryTheory MonoidalCategory
open TubaWenzl (cupcap EigenDecomposition)

universe w v u

namespace SelfDual

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C]

/-- The braiding of the self-dual object `X` with itself has the eigenvalue `μ` on the lines of
the duality and satisfies the skein relation with roots `a`, `b`; the loop has the value `δ`. -/
structure CrossingData (X : C) [ExactPairing X X] (a b μ δ : k) : Prop where
  mu_ne_zero : μ ≠ 0
  mul_sq_eq_one : (a * b) ^ 2 = 1
  loop : η_ X X ≫ ε_ X X = δ • 𝟙 (𝟙_ C)
  loop_relation : μ * (a * b) * (a + b) * δ = (μ - a) * (μ - b)
  coev_braiding : η_ X X ≫ (β_ X X).hom = μ • η_ X X
  braiding_ev : (β_ X X).hom ≫ ε_ X X = μ • ε_ X X
  quadratic : (β_ X X).hom ≫ (β_ X X).hom =
    (a + b) • (β_ X X).hom - (a * b) • 𝟙 (X ⊗ X) + (μ * (a * b) * (a + b)) • cupcap X

namespace CrossingData

variable {X : C} [ExactPairing X X] {a b μ δ : k}

/-- The product of the first two eigenvalues is not zero. -/
theorem mul_ne_zero (h : CrossingData X a b μ δ) : a * b ≠ 0 := fun h0 => by
  simpa [h0] using h.mul_sq_eq_one

/-- `ε ≫ η` followed by the braiding. -/
theorem cupcap_braiding (h : CrossingData X a b μ δ) :
    cupcap X ≫ (β_ X X).hom = μ • cupcap X := by
  simp [cupcap, h.coev_braiding]

/-- The braiding followed by `ε ≫ η`. -/
theorem braiding_cupcap (h : CrossingData X a b μ δ) :
    (β_ X X).hom ≫ cupcap X = μ • cupcap X := by
  rw [cupcap, reassoc_of% h.braiding_ev]
  simp

/-- The square of `ε ≫ η` is `δ` times itself. -/
theorem cupcap_cupcap (h : CrossingData X a b μ δ) :
    cupcap X ≫ cupcap X = δ • cupcap X := by
  rw [cupcap, Category.assoc, reassoc_of% h.loop]
  simp

variable [MonoidalPreadditive C] [MonoidalLinear k C]

/-- The relations hold when `X ⊗ X` has three eigenspaces of the braiding, one of them the unit
object, and the other two eigenvalues differ. -/
theorem of_eigenDecomposition {P Q : X ⊗ X ⟶ X ⊗ X}
    (h : EigenDecomposition X a b μ δ P Q) (hab : a ≠ b) : CrossingData X a b μ δ where
  mu_ne_zero := h.unit_ne_zero
  mul_sq_eq_one := h.mul_sq_eq_one hab
  loop := h.loop
  loop_relation := by
    have := h.left_ne_zero
    have := h.swap.left_ne_zero
    have := h.unit_ne_zero
    rw [mul_assoc _ (a + b), h.loop_relation hab]
    field_simp
    ring
  coev_braiding := h.coev_braiding
  braiding_ev := by
    have e : cupcap X ≫ ε_ X X = δ • ε_ X X := by simp [cupcap, h.loop]
    have e1 : ε_ X X = δ⁻¹ • (cupcap X ≫ ε_ X X) := by
      rw [e, smul_smul, inv_mul_cancel₀ h.d_ne, one_smul]
    conv_lhs => rw [e1, Linear.comp_smul, ← Category.assoc, h.braiding_cupcap, Linear.smul_comp,
      smul_comm]
    rw [← e1]
  quadratic := by
    rw [h.braiding_sq]
    congr 2
    have := h.left_ne_zero
    have := h.swap.left_ne_zero
    have := h.unit_ne_zero
    have := h.d_ne
    apply mul_right_cancel₀ h.d_ne
    rw [div_mul_cancel₀ _ h.d_ne, mul_assoc _ (a + b), h.loop_relation hab]
    field_simp
    ring

/-- The last crossing and the cup on the last two factors. -/
theorem onLast_cupLast (h : CrossingData X a b μ δ) :
    onLast (β_ X X).hom ≫ cupLast X = μ • cupLast X := by
  simp only [cupLast, onLast, Category.assoc, Iso.inv_hom_id_assoc]
  rw [← whiskerLeft_comp_assoc, h.braiding_ev]
  simp

/-- The first crossing and the cup on the first two factors. -/
theorem onFirst_cupFirst (h : CrossingData X a b μ δ) :
    onFirst (β_ X X).hom ≫ cupFirst X = μ • cupFirst X := by
  rw [cupFirst, onFirst, ← comp_whiskerRight_assoc, h.braiding_ev]
  simp

/-- `e c' e = μ⁻¹ e` for the first copy `e` and the last crossing `c'`. -/
theorem cupcap_cLast_cupcap (h : CrossingData X a b μ δ) :
    onFirst (cupcap X) ≫ onLast (β_ X X).hom ≫ onFirst (cupcap X) =
      μ⁻¹ • onFirst (cupcap X) := by
  have h1 : capFirst X ≫ onLast (β_ X X).hom ≫ cupFirst X = μ⁻¹ • 𝟙 X := by
    rw [← capLast_cupFirst X, ← capFirst_braiding X]
    simp only [Category.assoc, h.onFirst_cupFirst, Linear.comp_smul, smul_smul,
      inv_mul_cancel₀ h.mu_ne_zero, one_smul]
  simp only [onFirst_cupCap, Category.assoc, reassoc_of% h1]
  simp

/-- A cap on the last two factors, the first crossing and the cup on the last two factors: the
partial trace of the braiding is `μ⁻¹`. -/
theorem capLast_cFirst_cupLast (h : CrossingData X a b μ δ) :
    capLast X ≫ onFirst (β_ X X).hom ≫ cupLast X = μ⁻¹ • 𝟙 X := by
  rw [← capFirst_cupLast X, ← capLast_braiding X]
  simp only [Category.assoc, h.onLast_cupLast, Linear.comp_smul, smul_smul,
    inv_mul_cancel₀ h.mu_ne_zero, one_smul]

/-- `e c' e = μ⁻¹ e` for the last copy `e` and the first crossing `c'`. -/
theorem cupcap_cFirst_cupcap (h : CrossingData X a b μ δ) :
    onLast (cupcap X) ≫ onFirst (β_ X X).hom ≫ onLast (cupcap X) =
      μ⁻¹ • onLast (cupcap X) := by
  simp only [onLast_cupCap, Category.assoc, reassoc_of% h.capLast_cFirst_cupLast]
  simp

end CrossingData

end SelfDual

end KazhdanWenzl
