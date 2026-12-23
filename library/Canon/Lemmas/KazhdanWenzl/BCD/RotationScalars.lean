/-
The scalars of the rotations for a braiding with three eigenvalues.
-/
import Canon.Lemmas.KazhdanWenzl.BCD.Rotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# The scalars of a self-dual object whose braiding has three eigenvalues

Let `X` have an exact pairing with itself with `η ≫ ε = d ≠ 0`, and let the braiding of `X` with
itself act by `a`, `b`, `l` on the images of three orthogonal idempotents with sum `1`, the last
of which is `d⁻¹ • (ε ≫ η)`. The rotations of `Canon.Lemmas.KazhdanWenzl.BCD.Rotation` give,
without matrices and without traces:

* `TubaWenzl.EigenDecomposition.mul_sq_eq_one`, `TubaWenzl.EigenDecomposition.loop_relation`:
  `(a * b) ^ 2 = 1` and the relation between `d` and the eigenvalues of Lemma 6.3 of Tuba and
  Wenzl, for `a ≠ b`;
* `TubaWenzl.EigenDecomposition.rot_cupcap_proj`, `TubaWenzl.EigenDecomposition.rot_proj_proj`:
  the two scalars of a summand of `X ⊗ X` that depend on the monoidal structure alone, in terms
  of `a`, `b`, `l` and `d`.
-/

namespace TubaWenzl

open CategoryTheory MonoidalCategory

universe w v u

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

/-- Two orthogonal idempotents of `X ⊗ X` that add up, with the projection `d⁻¹ • (ε ≫ η)` onto
the unit object, to the identity and on which the braiding acts by `a`, `b` and `l`. -/
structure EigenDecomposition [BraidedCategory C] (X : C) [ExactPairing X X] (a b l d : k)
    (P Q : X ⊗ X ⟶ X ⊗ X) : Prop where
  loop : η_ X X ≫ ε_ X X = d • 𝟙 (𝟙_ C)
  d_ne : d ≠ 0
  cupcap_ne : cupcap X ≠ 0
  left_ne : P ≠ 0
  right_ne : Q ≠ 0
  left_idem : P ≫ P = P
  right_idem : Q ≫ Q = Q
  left_right : P ≫ Q = 0
  right_left : Q ≫ P = 0
  sum : P + Q + d⁻¹ • cupcap X = 𝟙 _
  braiding : (β_ X X).hom = a • P + b • Q + (l * d⁻¹) • cupcap X

namespace EigenDecomposition

variable [BraidedCategory C] {X : C} [ExactPairing X X] {a b l d : k}
  {P Q : X ⊗ X ⟶ X ⊗ X} (h : EigenDecomposition X a b l d P Q)
include h

/-- Exchanging the first two eigenvalues and their idempotents gives again a decomposition. -/
theorem swap : EigenDecomposition X b a l d Q P :=
  ⟨h.loop, h.d_ne, h.cupcap_ne, h.right_ne, h.left_ne, h.right_idem, h.left_idem, h.right_left,
    h.left_right, by rw [← h.sum]; abel, by rw [h.braiding]; abel⟩

/-- The coevaluation is an eigenvector of the cup-cap with eigenvalue `d`. -/
theorem coev_cupcap : η_ X X ≫ cupcap X = d • η_ X X := by
  rw [cupcap, ← Category.assoc, h.loop, Linear.smul_comp, Category.id_comp]

/-- The cup-cap squares to `d` times itself. -/
theorem cupcap_cupcap : cupcap X ≫ cupcap X = d • cupcap X := by
  conv_lhs => rw [cupcap, Category.assoc, ← cupcap, h.coev_cupcap, Linear.comp_smul]
  rfl

/-- The cup-cap is `d` times the complement of the two other idempotents. -/
theorem cupcap_eq : cupcap X = d • (𝟙 _ - P - Q) := by
  rw [← h.sum, show P + Q + d⁻¹ • cupcap X - P - Q = d⁻¹ • cupcap X by abel, smul_smul,
    mul_inv_cancel₀ h.d_ne, one_smul]

/-- The cup-cap followed by the first idempotent is zero. -/
theorem cupcap_left : cupcap X ≫ P = 0 := by
  rw [h.cupcap_eq, Linear.smul_comp, Preadditive.sub_comp, Preadditive.sub_comp, h.left_idem,
    h.right_left, Category.id_comp, sub_self, sub_zero, smul_zero]

/-- The first idempotent followed by the cup-cap is zero. -/
theorem left_cupcap : P ≫ cupcap X = 0 := by
  rw [h.cupcap_eq, Linear.comp_smul, Preadditive.comp_sub, Preadditive.comp_sub, h.left_idem,
    h.left_right, Category.comp_id, sub_self, sub_zero, smul_zero]

/-- The braiding acts by `a` on the first idempotent. -/
theorem braiding_left : (β_ X X).hom ≫ P = a • P := by
  simp only [h.braiding, Preadditive.add_comp, Linear.smul_comp, h.left_idem, h.right_left,
    h.cupcap_left, smul_zero, add_zero]

/-- The braiding acts by `l` on the cup-cap. -/
theorem braiding_cupcap : (β_ X X).hom ≫ cupcap X = l • cupcap X := by
  rw [h.braiding, Preadditive.add_comp, Preadditive.add_comp, Linear.smul_comp, Linear.smul_comp,
    Linear.smul_comp, h.left_cupcap, h.swap.left_cupcap, smul_zero, smul_zero, zero_add, zero_add,
    h.cupcap_cupcap, smul_smul, mul_assoc, inv_mul_cancel₀ h.d_ne, mul_one]

/-- The first eigenvalue of the braiding is non-zero. -/
theorem left_ne_zero : a ≠ 0 := by
  intro ha
  apply h.left_ne
  rw [← Category.id_comp P, ← (β_ X X).inv_hom_id, Category.assoc, h.braiding_left, ha,
    zero_smul, Limits.comp_zero]

/-- The eigenvalue `l` on the image of the unit is non-zero. -/
theorem unit_ne_zero : l ≠ 0 := by
  intro hl
  apply h.cupcap_ne
  rw [← Category.id_comp (cupcap X), ← (β_ X X).inv_hom_id, Category.assoc, h.braiding_cupcap,
    hl, zero_smul, Limits.comp_zero]

/-- The inverse braiding acts by `a⁻¹` on the first idempotent. -/
theorem braiding_inv_left : (β_ X X).inv ≫ P = a⁻¹ • P := by
  rw [← cancel_epi (β_ X X).hom, Iso.hom_inv_id_assoc, Linear.comp_smul, h.braiding_left,
    smul_smul, inv_mul_cancel₀ h.left_ne_zero, one_smul]

/-- The inverse braiding acts by `l⁻¹` on the cup-cap. -/
theorem braiding_inv_cupcap : (β_ X X).inv ≫ cupcap X = l⁻¹ • cupcap X := by
  rw [← cancel_epi (β_ X X).hom, Iso.hom_inv_id_assoc, Linear.comp_smul, h.braiding_cupcap,
    smul_smul, inv_mul_cancel₀ h.unit_ne_zero, one_smul]

/-- The coevaluation absorbs the braiding with factor `l`. -/
theorem coev_braiding : η_ X X ≫ (β_ X X).hom = l • η_ X X := by
  have e : η_ X X = d⁻¹ • (η_ X X ≫ cupcap X) := by
    rw [h.coev_cupcap, smul_smul, inv_mul_cancel₀ h.d_ne, one_smul]
  have c : cupcap X ≫ (β_ X X).hom = l • cupcap X := by
    rw [h.braiding, Preadditive.comp_add, Preadditive.comp_add, Linear.comp_smul,
      Linear.comp_smul, Linear.comp_smul, h.cupcap_left, h.swap.cupcap_left, smul_zero, smul_zero,
      zero_add, zero_add, h.cupcap_cupcap, smul_smul, mul_assoc, inv_mul_cancel₀ h.d_ne, mul_one]
  conv_lhs => rw [e, Linear.smul_comp, Category.assoc, c, Linear.comp_smul, smul_comm]
  rw [← e]

/-- Two morphisms into `X ⊗ X` agree when their composites with the three idempotents do. -/
theorem hom_ext {Y : C} {f g : Y ⟶ X ⊗ X} (hP : f ≫ P = g ≫ P) (hQ : f ≫ Q = g ≫ Q)
    (hE : f ≫ cupcap X = g ≫ cupcap X) : f = g := by
  rw [← Category.comp_id f, ← Category.comp_id g, ← h.sum]
  simp only [Preadditive.comp_add, Linear.comp_smul, hP, hQ, hE]

/-- The multiple `(a - b) • P` is a combination of the braiding, the identity and the cup-cap. -/
theorem sub_smul_left :
    (a - b) • P = (β_ X X).hom - b • 𝟙 _ - ((l - b) / d) • cupcap X := by
  rw [← h.sum, h.braiding]
  match_scalars <;> ring

variable [MonoidalPreadditive C] [MonoidalLinear k C]

/-- The rotation by the cup-cap of the identity is `d` times the identity. -/
theorem rot_cupcap_id : rot (cupcap X) (𝟙 _) = d • 𝟙 _ :=
  rot_id_right h.coev_cupcap

/-- The rotation by the cup-cap of the braiding is `l⁻¹` times the identity. -/
theorem rot_cupcap_braiding : rot (cupcap X) (β_ X X).hom = l⁻¹ • 𝟙 _ := by
  conv_lhs => rw [← rot_braiding_inv_cupcap]
  rw [rot_comp, h.braiding_inv_cupcap, ← rotₗ_apply k, map_smul, LinearMap.smul_apply, rotₗ_apply,
    rot_cupcap_cupcap]

/-- The partial trace of the idempotent of a summand. -/
theorem rot_cupcap_proj :
    (a - b) • rot (cupcap X) P = (l⁻¹ - b * d - (l - b) / d) • 𝟙 _ := by
  rw [← rotₗ_apply k, ← map_smul, h.sub_smul_left]
  simp only [map_sub, map_smul, rotₗ_apply, h.rot_cupcap_braiding, h.rot_cupcap_id,
    rot_cupcap_cupcap]
  module

/-- The rotation of the idempotent of a summand by itself, compressed to the summand. -/
theorem rot_proj_proj :
    (a - b) ^ 2 • (rot P P ≫ P) =
      (-(a * b) - (l - b) / (a * d) - (l - b) / (l * d) + (l - b) ^ 2 / d ^ 2) • P := by
  have hl := rot_id_right h.coev_braiding
  rw [pow_two, mul_smul, ← rotₗ_apply k, ← Linear.smul_comp, ← Linear.smul_comp, ← map_smul,
    ← LinearMap.smul_apply, ← map_smul, h.sub_smul_left]
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, rotₗ_apply, rot_id,
    hl, h.rot_cupcap_braiding, h.rot_cupcap_id, rot_cupcap_cupcap, rot_braiding_braiding,
    rot_braiding_cupcap, Preadditive.sub_comp, Linear.smul_comp, Category.id_comp, h.cupcap_left,
    h.braiding_inv_left, h.braiding_left]
  have := h.left_ne_zero
  have := h.unit_ne_zero
  have := h.d_ne
  match_scalars
  field_simp
  ring

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The quadratic relation of the braiding. -/
theorem braiding_sq :
    (β_ X X).hom ≫ (β_ X X).hom =
      (a + b) • (β_ X X).hom - (a * b) • 𝟙 _ + ((l - a) * (l - b) / d) • cupcap X := by
  have := h.d_ne
  apply h.hom_ext
  · simp only [Category.assoc, h.braiding_left, Linear.comp_smul, Preadditive.add_comp,
      Preadditive.sub_comp, Linear.smul_comp, Category.id_comp, h.cupcap_left]
    match_scalars
    ring
  · simp only [Category.assoc, h.swap.braiding_left, Linear.comp_smul, Preadditive.add_comp,
      Preadditive.sub_comp, Linear.smul_comp, Category.id_comp, h.swap.cupcap_left]
    match_scalars
    ring
  · simp only [Category.assoc, h.braiding_cupcap, Linear.comp_smul, Preadditive.add_comp,
      Preadditive.sub_comp, Linear.smul_comp, Category.id_comp, h.cupcap_cupcap]
    match_scalars
    field_simp
    ring

/-- The inverse braiding is a combination of the cup-cap, the braiding and the identity. -/
theorem key_relation :
    (a + b) • cupcap X - (a * b) • (β_ X X).hom + ((l - a) * (l - b) / (l * d)) • 𝟙 _ =
      (β_ X X).inv := by
  rw [← rot_braiding_comp_braiding, h.braiding_sq, ← rotₗ_apply k]
  simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, rotₗ_apply, rot_id, rot_braiding_braiding, h.rot_cupcap_braiding]
  have := h.unit_ne_zero
  have := h.d_ne
  match_scalars <;> field_simp

/-- The relation between the braiding and its inverse, evaluated on the first eigenvalue. -/
theorem eval_left : -(a * b * a) + (l - a) * (l - b) / (l * d) = a⁻¹ := by
  have e := congrArg (· ≫ P) h.key_relation
  simp only [Preadditive.add_comp, Preadditive.sub_comp, Linear.smul_comp, Category.id_comp,
    h.cupcap_left, h.braiding_left, h.braiding_inv_left, smul_zero, zero_sub, smul_smul,
    ← neg_smul, ← add_smul] at e
  exact smul_left_injective k h.left_ne e

/-- The product of the first two eigenvalues is a square root of one or minus one. -/
theorem mul_sq_eq_one (hab : a ≠ b) : (a * b) ^ 2 = 1 := by
  have ea := h.eval_left
  have eb := h.swap.eval_left
  have := h.left_ne_zero
  have := h.swap.left_ne_zero
  have := h.unit_ne_zero
  have := h.d_ne
  field_simp at ea eb
  have : (a - b) * ((a * b) ^ 2 - 1) * (l * d) = 0 := by linear_combination a * eb - b * ea
  simpa [sub_ne_zero.2 hab, h.unit_ne_zero, h.d_ne, sub_eq_zero] using this

/-- The relation between the loop value and the eigenvalues. -/
theorem loop_relation (hab : a ≠ b) : (a + b) * d = l⁻¹ - a⁻¹ - b⁻¹ + l / (a * b) := by
  have e := congrArg (· ≫ cupcap X) h.key_relation
  simp only [Preadditive.add_comp, Preadditive.sub_comp, Linear.smul_comp, Category.id_comp,
    h.cupcap_cupcap, h.braiding_cupcap, h.braiding_inv_cupcap, smul_smul, ← sub_smul,
    ← add_smul] at e
  have e := smul_left_injective k h.cupcap_ne e
  have ea := h.eval_left
  have hs := h.mul_sq_eq_one hab
  have := h.left_ne_zero
  have := h.swap.left_ne_zero
  have := h.unit_ne_zero
  have := h.d_ne
  field_simp at ea e ⊢
  apply mul_left_cancel₀ h.d_ne
  linear_combination a * b * e - b * ea + d * (l ^ 2 - a * l) * hs

end EigenDecomposition

end TubaWenzl
