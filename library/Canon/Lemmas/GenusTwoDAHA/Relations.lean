/-
The relations between operators that act on an eigenfamily as the genus two knot operators do.
-/
import Canon.Lemmas.GenusTwoDAHA.Bracket
import Canon.Lemmas.GenusTwoDAHA.EigenFamily
import Canon.Lemmas.GenusTwoDAHA.WeightedPaths
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Relations of the knot operators on a Pieri family

Three operators diagonal on a spanning Pieri family and three acting on it by the Pieri rules
form a Pieri model. The q-commutator of a rule with a diagonal operator is the rule weighted by
the monomials of the labels; this gives the q-Serre relation, the conjugation formula for a
Gaussian operator and the triple relation.
-/

namespace GenusTwoDAHA

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

/-- One Pieri rule with each step weighted by the monomial of the label `b + c`, inverted on the
steps that raise it. -/
def twistSum (s u : K) (G : ℤ → ℤ → ℤ → V) (a b c : ℤ) : V :=
  (raiseCoeff s u a b c * (labelMonomial s u (b + c))⁻¹) • G a b (c + 1) +
    (shiftCoeff s u a b c * labelMonomial s u (b + c)) • G (a + 1) (b - 1) c +
    (shiftCoeff s u b a c * (labelMonomial s u (b + c))⁻¹) • G (a - 1) (b + 1) c +
    (lowerCoeff s u a b c * labelMonomial s u (b + c)) • G a b (c - 1)

/-- The weighted rule depends only on the values at the admissible neighbours. -/
theorem twistSum_congr {s u : K} {G G' : ℤ → ℤ → ℤ → V} {a b c : ℤ}
    (h₁ : G a b (c + 1) = G' a b (c + 1))
    (h₂ : b ≠ 0 → G (a + 1) (b - 1) c = G' (a + 1) (b - 1) c)
    (h₃ : a ≠ 0 → G (a - 1) (b + 1) c = G' (a - 1) (b + 1) c)
    (h₄ : c ≠ 0 → G a b (c - 1) = G' a b (c - 1)) :
    twistSum s u G a b c = twistSum s u G' a b c := by
  simp only [twistSum, h₁]
  rcases eq_or_ne b 0 with rfl | hb <;> rcases eq_or_ne a 0 with rfl | ha <;>
    rcases eq_or_ne c 0 with rfl | hc <;> simp_all

/-- Operators acting on a spanning family as the knot operators: the first three diagonally with
the eigenvalues of their labels, the last three by the Pieri rules. -/
structure IsPieriModel (r u : K) (G : ℤ → ℤ → ℤ → V) (A₁ A₂ A₃ B₁ B₂ B₃ : Module.End K V) :
    Prop where
  /-- The parameters are generic. -/
  generic : IsGeneric (r ^ 2) u
  /-- The square roots of the first parameter are not of order dividing four. -/
  denom_ne_zero : r ^ 2 - r⁻¹ ^ 2 ≠ 0
  /-- The first diagonal operator. -/
  eigen₁ : ∀ x y z, A₁ (G x y z) = eigenValue (r ^ 2) u (y + z) • G x y z
  /-- The second diagonal operator. -/
  eigen₂ : ∀ x y z, A₂ (G x y z) = eigenValue (r ^ 2) u (x + z) • G x y z
  /-- The third diagonal operator. -/
  eigen₃ : ∀ x y z, A₃ (G x y z) = eigenValue (r ^ 2) u (x + y) • G x y z
  /-- The rule distinguishing the first excess. -/
  rule₁ : ∀ x y z, 0 ≤ x → 0 ≤ y → 0 ≤ z → B₁ (G x y z) = pieriOne (r ^ 2) u G x y z
  /-- The rule distinguishing the second excess. -/
  rule₂ : ∀ x y z, 0 ≤ x → 0 ≤ y → 0 ≤ z → B₂ (G x y z) = pieriTwo (r ^ 2) u G x y z
  /-- The rule distinguishing the third excess. -/
  rule₃ : ∀ x y z, 0 ≤ x → 0 ≤ y → 0 ≤ z → B₃ (G x y z) = pieriThree (r ^ 2) u G x y z
  /-- The family spans. -/
  span_eq_top : Submodule.span K (Set.range fun d : ℕ × ℕ × ℕ => G d.1 d.2.1 d.2.2) = ⊤

namespace IsPieriModel

variable {r u : K} {G : ℤ → ℤ → ℤ → V} {A₁ A₂ A₃ B₁ B₂ B₃ : Module.End K V}
  (h : IsPieriModel r u G A₁ A₂ A₃ B₁ B₂ B₃)

include h

/-- Exchanging the last two excesses gives a model. -/
theorem swap : IsPieriModel r u (fun x y z => G x z y) A₁ A₃ A₂ B₁ B₃ B₂ where
  generic := h.generic
  denom_ne_zero := h.denom_ne_zero
  eigen₁ x y z := by rw [h.eigen₁, add_comm]
  eigen₂ x y z := h.eigen₃ x z y
  eigen₃ x y z := h.eigen₂ x z y
  rule₁ x y z hx hy hz := (h.rule₁ x z y hx hz hy).trans (pieriSum_comm _ z y x).symm
  rule₂ x y z hx hy hz := h.rule₃ x z y hx hz hy
  rule₃ x y z hx hy hz := h.rule₂ x z y hx hz hy
  span_eq_top := by
    refine eq_top_iff.mpr (h.span_eq_top.ge.trans (Submodule.span_mono ?_))
    rintro _ ⟨⟨a, b, c⟩, rfl⟩
    exact ⟨(a, c, b), rfl⟩

/-- Rotating the excesses gives a model. -/
theorem rotate : IsPieriModel r u (fun x y z => G z x y) A₂ A₃ A₁ B₂ B₃ B₁ where
  generic := h.generic
  denom_ne_zero := h.denom_ne_zero
  eigen₁ x y z := by rw [h.eigen₂, add_comm]
  eigen₂ x y z := by rw [h.eigen₃, add_comm]
  eigen₃ x y z := h.eigen₁ z x y
  rule₁ x y z hx hy hz := (h.rule₂ z x y hz hx hy).trans (pieriSum_comm _ z y x).symm
  rule₂ x y z hx hy hz := (h.rule₃ z x y hz hx hy).trans (pieriSum_comm _ z x y).symm
  rule₃ x y z hx hy hz := h.rule₁ z x y hz hx hy
  span_eq_top := by
    refine eq_top_iff.mpr (h.span_eq_top.ge.trans (Submodule.span_mono ?_))
    rintro _ ⟨⟨a, b, c⟩, rfl⟩
    exact ⟨(b, c, a), rfl⟩

/-- Operators agreeing on the family are equal. -/
theorem ext {f g : Module.End K V}
    (hfg : ∀ x y z : ℤ, 0 ≤ x → 0 ≤ y → 0 ≤ z → f (G x y z) = g (G x y z)) : f = g :=
  LinearMap.ext_on_range h.span_eq_top fun d => hfg _ _ _ (by omega) (by omega) (by omega)

/-- The first parameter is not zero. -/
theorem root_ne_zero : r ≠ 0 := by
  intro hr
  exact h.generic.left_ne_zero (by simp [hr])

/-- A label monomial is not zero. -/
theorem labelMonomial_ne_zero (j : ℤ) : labelMonomial (r ^ 2) u j ≠ 0 :=
  mul_ne_zero (zpow_ne_zero _ h.generic.left_ne_zero) h.generic.right_ne_zero

/-- The factor of a step that raises the label, rule first. -/
theorem step_raise (j : ℤ) :
    r * eigenValue (r ^ 2) u j - r⁻¹ * eigenValue (r ^ 2) u (j + 1) =
      (r ^ 2 - r⁻¹ ^ 2) * (r⁻¹ * (labelMonomial (r ^ 2) u j)⁻¹) := by
  have hr := h.root_ne_zero
  have hu := h.generic.right_ne_zero
  simp only [eigenValue, labelMonomial, zpow_add₀ h.generic.left_ne_zero, zpow_one]
  field_simp
  ring

/-- The factor of a step that lowers the label, rule first. -/
theorem step_lower (j : ℤ) :
    r * eigenValue (r ^ 2) u j - r⁻¹ * eigenValue (r ^ 2) u (j - 1) =
      (r ^ 2 - r⁻¹ ^ 2) * (r⁻¹ * labelMonomial (r ^ 2) u j) := by
  have hr := h.root_ne_zero
  have hu := h.generic.right_ne_zero
  simp only [eigenValue, labelMonomial, zpow_sub₀ h.generic.left_ne_zero, zpow_one]
  field_simp
  ring

/-- The factor of a step that raises the label, diagonal operator first. -/
theorem step_raise' (j : ℤ) :
    r * eigenValue (r ^ 2) u (j + 1) - r⁻¹ * eigenValue (r ^ 2) u j =
      (r ^ 2 - r⁻¹ ^ 2) * (r * labelMonomial (r ^ 2) u j) := by
  have hr := h.root_ne_zero
  have hu := h.generic.right_ne_zero
  simp only [eigenValue, labelMonomial, zpow_add₀ h.generic.left_ne_zero, zpow_one]
  field_simp
  ring

/-- The factor of a step that lowers the label, diagonal operator first. -/
theorem step_lower' (j : ℤ) :
    r * eigenValue (r ^ 2) u (j - 1) - r⁻¹ * eigenValue (r ^ 2) u j =
      (r ^ 2 - r⁻¹ ^ 2) * (r * (labelMonomial (r ^ 2) u j)⁻¹) := by
  have hr := h.root_ne_zero
  have hu := h.generic.right_ne_zero
  simp only [eigenValue, labelMonomial, zpow_sub₀ h.generic.left_ne_zero, zpow_one]
  field_simp
  ring

/-- The q-commutator of the third rule with the first diagonal operator is the weighted rule. -/
theorem bracket_three_one {x y z : ℤ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    qBracket r B₃ A₁ (G x y z) = r⁻¹ • twistSum (r ^ 2) u G x y z := by
  refine smul_right_injective V h.denom_ne_zero ?_
  simp only [qBracket, LinearMap.smul_apply, LinearMap.sub_apply, Module.End.mul_apply,
    smul_inv_smul₀ h.denom_ne_zero, h.eigen₁, map_smul, h.rule₃ x y z hx hy hz, pieriThree,
    pieriSum, map_add, twistSum]
  rw [show y + (z + 1) = y + z + 1 by ring, show y - 1 + z = y + z - 1 by ring,
    show y + 1 + z = y + z + 1 by ring, show y + (z - 1) = y + z - 1 by ring]
  linear_combination (norm := module)
    (h.step_raise (y + z)) • (raiseCoeff (r ^ 2) u x y z • G x y (z + 1)) +
    (h.step_lower (y + z)) • (shiftCoeff (r ^ 2) u x y z • G (x + 1) (y - 1) z) +
    (h.step_raise (y + z)) • (shiftCoeff (r ^ 2) u y x z • G (x - 1) (y + 1) z) +
    (h.step_lower (y + z)) • (lowerCoeff (r ^ 2) u x y z • G x y (z - 1))

/-- The q-commutator of the second rule with the first diagonal operator is a weighted rule. -/
theorem bracket_two_one {x y z : ℤ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    qBracket r B₂ A₁ (G x y z) = r⁻¹ • twistSum (r ^ 2) u (fun a b c => G a c b) x z y :=
  h.swap.bracket_three_one hx hz hy

/-- An operator diagonal by the first label commutes with the rule that keeps that label. -/
theorem gauge_one {g : ℤ → K} {T : Module.End K V}
    (hT : ∀ x y z, T (G x y z) = g (y + z) • G x y z) : Commute T B₁ := by
  refine h.ext fun x y z hx hy hz => ?_
  simp only [Module.End.mul_apply, hT, map_smul, h.rule₁ x y z hx hy hz, pieriOne, pieriSum,
    map_add]
  rw [show y + 1 + (z - 1) = y + z by ring, show y - 1 + (z + 1) = y + z by ring]
  module

/-- A diagonal operator commutes with the rule that keeps its label. -/
theorem commute_one : Commute A₁ B₁ := h.gauge_one h.eigen₁

/-- Two diagonal operators commute. -/
theorem commute_diagonal : Commute A₁ A₂ := by
  refine h.ext fun x y z _ _ _ => ?_
  simp only [Module.End.mul_apply, h.eigen₁, h.eigen₂, map_smul]
  module

/-- The q-Serre relation of a diagonal operator with a rule that moves its label. -/
theorem serre_one_three : qBracket r A₁ (qBracket r B₃ A₁) = B₃ := by
  refine h.ext fun x y z hx hy hz => ?_
  refine smul_right_injective V h.denom_ne_zero ?_
  have e₀ : ∀ (X : Module.End K V) (v : V), qBracket r A₁ X v =
      (r ^ 2 - r⁻¹ ^ 2)⁻¹ • (r • A₁ (X v) - r⁻¹ • X (A₁ v)) := fun X v => rfl
  simp only [e₀, smul_inv_smul₀ h.denom_ne_zero, h.eigen₁, map_smul,
    h.bracket_three_one hx hy hz, h.rule₃ x y z hx hy hz, pieriThree, pieriSum, twistSum, map_add]
  rw [show y + (z + 1) = y + z + 1 by ring, show y - 1 + z = y + z - 1 by ring,
    show y + 1 + z = y + z + 1 by ring, show y + (z - 1) = y + z - 1 by ring]
  have hX := h.labelMonomial_ne_zero (y + z)
  have hr := h.root_ne_zero
  have k₁ : (r * eigenValue (r ^ 2) u (y + z + 1) - r⁻¹ * eigenValue (r ^ 2) u (y + z)) *
      (r⁻¹ * (labelMonomial (r ^ 2) u (y + z))⁻¹) = r ^ 2 - r⁻¹ ^ 2 := by
    rw [h.step_raise']; field_simp
  have k₂ : (r * eigenValue (r ^ 2) u (y + z - 1) - r⁻¹ * eigenValue (r ^ 2) u (y + z)) *
      (r⁻¹ * labelMonomial (r ^ 2) u (y + z)) = r ^ 2 - r⁻¹ ^ 2 := by
    rw [h.step_lower']; field_simp
  linear_combination (norm := module)
    k₁ • (raiseCoeff (r ^ 2) u x y z • G x y (z + 1)) +
    k₂ • (shiftCoeff (r ^ 2) u x y z • G (x + 1) (y - 1) z) +
    k₁ • (shiftCoeff (r ^ 2) u y x z • G (x - 1) (y + 1) z) +
    k₂ • (lowerCoeff (r ^ 2) u x y z • G x y (z - 1))

/-- A diagonal operator whose values grow by `r` times the label monomial carries the
q-commutator of a rule with the first diagonal operator to that rule. -/
theorem gauge_three_one {g : ℤ → K} (hg : ∀ j, g (j + 1) = r * labelMonomial (r ^ 2) u j * g j)
    {T : Module.End K V} (hT : ∀ x y z, T (G x y z) = g (y + z) • G x y z) :
    B₃ * T = T * qBracket r B₃ A₁ := by
  have hr := h.root_ne_zero
  refine h.ext fun x y z hx hy hz => ?_
  simp only [Module.End.mul_apply, hT, map_smul, h.bracket_three_one hx hy hz,
    h.rule₃ x y z hx hy hz, pieriThree, pieriSum, twistSum, map_add]
  rw [show y + (z + 1) = y + z + 1 by ring, show y - 1 + z = y + z - 1 by ring,
    show y + 1 + z = y + z + 1 by ring, show y + (z - 1) = y + z - 1 by ring]
  have hX := h.labelMonomial_ne_zero (y + z)
  have k₁ : r⁻¹ * (labelMonomial (r ^ 2) u (y + z))⁻¹ * g (y + z + 1) = g (y + z) := by
    rw [hg]; field_simp
  have k₂ : r⁻¹ * labelMonomial (r ^ 2) u (y + z) * g (y + z - 1) = g (y + z) := by
    have hX' := h.labelMonomial_ne_zero (y + z - 1)
    have := hg (y + z - 1)
    rw [sub_add_cancel] at this
    rw [this]
    simp only [labelMonomial, zpow_sub₀ h.generic.left_ne_zero, zpow_one]
    field_simp
  linear_combination (norm := module)
    k₁.symm • (raiseCoeff (r ^ 2) u x y z • G x y (z + 1)) +
    k₂.symm • (shiftCoeff (r ^ 2) u x y z • G (x + 1) (y - 1) z) +
    k₁.symm • (shiftCoeff (r ^ 2) u y x z • G (x - 1) (y + 1) z) +
    k₂.symm • (lowerCoeff (r ^ 2) u x y z • G x y (z - 1))

/-- The outer q-commutator with the second diagonal operator of the twisted first rule. -/
theorem bracket_two_one_three {x y z : ℤ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    qBracket r A₂ (qBracket r B₁ A₃) (G x y z) =
      (raiseCoeff (r ^ 2) u y z x * (labelMonomial (r ^ 2) u (x + z) *
          (labelMonomial (r ^ 2) u (x + y))⁻¹)) • G (x + 1) y z +
      (shiftCoeff (r ^ 2) u y z x * ((labelMonomial (r ^ 2) u (x + z))⁻¹ *
          (labelMonomial (r ^ 2) u (x + y))⁻¹)) • G x (y + 1) (z - 1) +
      (shiftCoeff (r ^ 2) u z y x * (labelMonomial (r ^ 2) u (x + z) *
          labelMonomial (r ^ 2) u (x + y))) • G x (y - 1) (z + 1) +
      (lowerCoeff (r ^ 2) u y z x * ((labelMonomial (r ^ 2) u (x + z))⁻¹ *
          labelMonomial (r ^ 2) u (x + y))) • G (x - 1) y z := by
  have inner : qBracket r B₁ A₃ (G x y z) =
      r⁻¹ • twistSum (r ^ 2) u (fun a b c => G c b a) z y x := by
    simpa using h.rotate.rotate.bracket_two_one (x := z) (y := x) (z := y) hz hx hy
  refine smul_right_injective V h.denom_ne_zero ?_
  have e₀ : ∀ (X : Module.End K V) (v : V), qBracket r A₂ X v =
      (r ^ 2 - r⁻¹ ^ 2)⁻¹ • (r • A₂ (X v) - r⁻¹ • X (A₂ v)) := fun X v => rfl
  simp only [e₀, smul_inv_smul₀ h.denom_ne_zero, h.eigen₂, map_smul, inner, twistSum, map_add]
  rw [show x + 1 + z = x + z + 1 by ring, show x + (z + 1) = x + z + 1 by ring,
    show x + (z - 1) = x + z - 1 by ring, show x - 1 + z = x + z - 1 by ring, add_comm y x,
    raiseCoeff_comm z y, lowerCoeff_comm z y]
  have hr := h.root_ne_zero
  have k₁ := h.step_raise' (x + z)
  have k₂ := h.step_lower' (x + z)
  have w₁ : ∀ Y, (r * eigenValue (r ^ 2) u (x + z + 1) - r⁻¹ * eigenValue (r ^ 2) u (x + z)) *
      (r⁻¹ * Y) = (r ^ 2 - r⁻¹ ^ 2) * (labelMonomial (r ^ 2) u (x + z) * Y) := fun Y => by
    rw [k₁]; field_simp
  have w₂ : ∀ Y, (r * eigenValue (r ^ 2) u (x + z - 1) - r⁻¹ * eigenValue (r ^ 2) u (x + z)) *
      (r⁻¹ * Y) = (r ^ 2 - r⁻¹ ^ 2) * ((labelMonomial (r ^ 2) u (x + z))⁻¹ * Y) := fun Y => by
    rw [k₂]; field_simp
  linear_combination (norm := module)
    (w₁ (labelMonomial (r ^ 2) u (x + y))⁻¹) •
      (raiseCoeff (r ^ 2) u y z x • G (x + 1) y z) +
    (w₂ (labelMonomial (r ^ 2) u (x + y))⁻¹) •
      (shiftCoeff (r ^ 2) u y z x • G x (y + 1) (z - 1)) +
    (w₁ (labelMonomial (r ^ 2) u (x + y))) •
      (shiftCoeff (r ^ 2) u z y x • G x (y - 1) (z + 1)) +
    (w₂ (labelMonomial (r ^ 2) u (x + y))) •
      (lowerCoeff (r ^ 2) u y z x • G (x - 1) y z)

/-- The triple relation: the two double q-commutators of opposite triples agree. -/
theorem triple :
    qBracket r A₂ (qBracket r B₁ A₃) = qBracket r (qBracket r B₂ A₁) B₃ := by
  refine h.ext fun x y z hx hy hz => ?_
  refine smul_right_injective V h.denom_ne_zero ?_
  have hr := h.root_ne_zero
  set T : ℤ → ℤ → ℤ → V := fun a b c => twistSum (r ^ 2) u (fun i j k => G i k j) a c b
  have first : qBracket r B₂ A₁ (B₃ (G x y z)) = r⁻¹ • pieriThree (r ^ 2) u T x y z := by
    rw [h.rule₃ x y z hx hy hz]
    simp only [pieriThree, pieriSum, map_add, map_smul]
    rw [show r⁻¹ • (raiseCoeff (r ^ 2) u x y z • T x y (z + 1) +
      shiftCoeff (r ^ 2) u x y z • T (x + 1) (y - 1) z +
      shiftCoeff (r ^ 2) u y x z • T (x - 1) (y + 1) z +
      lowerCoeff (r ^ 2) u x y z • T x y (z - 1)) =
        pieriSum (r ^ 2) u (fun a b c => r⁻¹ • T a b c) x y z by simp only [pieriSum]; module]
    refine pieriSum_congr (G := fun a b c => qBracket r B₂ A₁ (G a b c)) ?_ ?_ ?_ ?_ <;> intros <;>
      exact h.bracket_two_one (by omega) (by omega) (by omega)
  have second : B₃ (qBracket r B₂ A₁ (G x y z)) =
      r⁻¹ • twistSum (r ^ 2) u (fun i j k => pieriThree (r ^ 2) u G i k j) x z y := by
    rw [h.bracket_two_one hx hy hz, map_smul]
    congr 1
    have e : ∀ H : ℤ → ℤ → ℤ → V, ∀ a b c, B₃ (twistSum (r ^ 2) u H a b c) =
        twistSum (r ^ 2) u (fun i j k => B₃ (H i j k)) a b c := fun H a b c => by
      simp only [twistSum, map_add, map_smul]
    rw [e]
    refine twistSum_congr ?_ ?_ ?_ ?_ <;> intros <;>
      exact h.rule₃ _ _ _ (by omega) (by omega) (by omega)
  have hout : qBracket r (qBracket r B₂ A₁) B₃ (G x y z) = (r ^ 2 - r⁻¹ ^ 2)⁻¹ •
      (r • qBracket r B₂ A₁ (B₃ (G x y z)) - r⁻¹ • B₃ (qBracket r B₂ A₁ (G x y z))) := rfl
  dsimp only
  rw [hout, smul_inv_smul₀ h.denom_ne_zero, first, second, h.bracket_two_one_three hx hy hz,
    smul_smul r, mul_inv_cancel₀ hr, one_smul, smul_smul r⁻¹]
  have g := h.generic
  have w₁ := weighted_raise_first g hx hy hz
  have w₂ := weighted_lower_first g hx hy hz
  have w₃ := weighted_exchange g hx hy hz
  have w₄ := weighted_exchange_swap g hx hy hz
  have hs : (r ^ 2)⁻¹ = r⁻¹ * r⁻¹ := by field_simp
  have hd : r ^ 2 - (r ^ 2)⁻¹ = r ^ 2 - r⁻¹ ^ 2 := by rw [inv_pow]
  rw [hd, hs] at w₁ w₂ w₃ w₄
  have hN : ∀ j, labelMonomial (r ^ 2) u (j + 1) = r ^ 2 * labelMonomial (r ^ 2) u j := fun j => by
    simp only [labelMonomial, zpow_add₀ g.left_ne_zero, zpow_one]; ring
  have hP : ∀ j, (labelMonomial (r ^ 2) u (j - 1))⁻¹ = r ^ 2 * (labelMonomial (r ^ 2) u j)⁻¹ :=
    fun j => by
      simp only [labelMonomial, zpow_sub₀ g.left_ne_zero, zpow_one]; field_simp
  have hP' : ∀ j, labelMonomial (r ^ 2) u (j - 1) = r⁻¹ ^ 2 * labelMonomial (r ^ 2) u j :=
    fun j => by
      simp only [labelMonomial, zpow_sub₀ g.left_ne_zero, zpow_one]; field_simp
  rw [hN, hP] at w₁ w₂ w₃ w₄
  set X := labelMonomial (r ^ 2) u (y + z)
  have s₁ : raiseCoeff (r ^ 2) u x y z * raiseCoeff (r ^ 2) u x (z + 1) y =
      raiseCoeff (r ^ 2) u x z y * raiseCoeff (r ^ 2) u x (y + 1) z := by
    simp only [raiseCoeff, pieriDen, div_mul_div_comm]; ring_nf
  have s₂ : raiseCoeff (r ^ 2) u x y z * shiftCoeff (r ^ 2) u (z + 1) x y =
      shiftCoeff (r ^ 2) u z x y * raiseCoeff (r ^ 2) u (x - 1) y (z + 1) := by
    simp only [raiseCoeff, shiftCoeff, pieriDen, div_mul_div_comm]; ring_nf
  have s₃ : shiftCoeff (r ^ 2) u x y z * shiftCoeff (r ^ 2) u (x + 1) z (y - 1) =
      shiftCoeff (r ^ 2) u x z y * shiftCoeff (r ^ 2) u (x + 1) y (z - 1) := by
    simp only [shiftCoeff, pieriDen, div_mul_div_comm]; ring_nf
  have s₄ : shiftCoeff (r ^ 2) u x y z * lowerCoeff (r ^ 2) u (x + 1) z (y - 1) =
      lowerCoeff (r ^ 2) u x z y * shiftCoeff (r ^ 2) u x (y - 1) z := by
    simp only [shiftCoeff, lowerCoeff, pieriDen, div_mul_div_comm]; ring_nf
  have s₅ : shiftCoeff (r ^ 2) u y x z * raiseCoeff (r ^ 2) u (x - 1) z (y + 1) =
      raiseCoeff (r ^ 2) u x z y * shiftCoeff (r ^ 2) u (y + 1) x z := by
    simp only [raiseCoeff, shiftCoeff, pieriDen, div_mul_div_comm]; ring_nf
  have s₆ : shiftCoeff (r ^ 2) u y x z * shiftCoeff (r ^ 2) u z (x - 1) (y + 1) =
      shiftCoeff (r ^ 2) u z x y * shiftCoeff (r ^ 2) u y (x - 1) (z + 1) := by
    simp only [shiftCoeff, pieriDen, div_mul_div_comm]; ring_nf
  have s₇ : lowerCoeff (r ^ 2) u x y z * shiftCoeff (r ^ 2) u x (z - 1) y =
      shiftCoeff (r ^ 2) u x z y * lowerCoeff (r ^ 2) u (x + 1) y (z - 1) := by
    simp only [shiftCoeff, lowerCoeff, pieriDen, div_mul_div_comm]; ring_nf
  have s₈ : lowerCoeff (r ^ 2) u x y z * lowerCoeff (r ^ 2) u x (z - 1) y =
      lowerCoeff (r ^ 2) u x z y * lowerCoeff (r ^ 2) u x (y - 1) z := by
    simp only [lowerCoeff, pieriDen, div_mul_div_comm]; ring_nf
  simp only [T, pieriThree, pieriSum, twistSum, smul_add, smul_smul, add_sub_cancel_right,
    sub_add_cancel]
  rw [show z + 1 + y = y + z + 1 by ring, show z + (y - 1) = y + z - 1 by ring,
    show z + (y + 1) = y + z + 1 by ring, show z - 1 + y = y + z - 1 by ring,
    show z + y = y + z by ring, show x + 1 + 1 = x + 2 by ring, show x - 1 - 1 = x - 2 by ring,
    show y - 1 - 1 = y - 2 by ring, show y + 1 + 1 = y + 2 by ring,
    show z + 1 + 1 = z + 2 by ring, show z - 1 - 1 = z - 2 by ring]
  simp only [hN, hP']
  linear_combination (norm := skip) w₁.symm • G (x + 1) y z + w₂.symm • G (x - 1) y z +
    w₃.symm • G x (y - 1) (z + 1) + w₄.symm • G x (y + 1) (z - 1) -
    (r⁻¹ * r⁻¹ * X⁻¹) • s₁ • G x (y + 1) (z + 1) - (r⁻¹ * r⁻¹ * X⁻¹) • s₂ • G (x - 1) y (z + 2) -
    (r⁻¹ * r⁻¹ * X) • s₃ • G (x + 2) (y - 1) (z - 1) - (r⁻¹ * r⁻¹ * X) • s₄ • G (x + 1) (y - 2) z -
    (r⁻¹ * r⁻¹ * X⁻¹) • s₅ • G (x - 1) (y + 2) z -
    (r⁻¹ * r⁻¹ * X⁻¹) • s₆ • G (x - 2) (y + 1) (z + 1) -
    (r⁻¹ * r⁻¹ * X) • s₇ • G (x + 1) y (z - 2) - (r⁻¹ * r⁻¹ * X) • s₈ • G x (y - 1) (z - 1)
  match_scalars <;> field_simp <;> ring

end IsPieriModel

end GenusTwoDAHA
