/-
Kuperberg's rule for framed 3-manifolds with another exponent of the antipode.
-/
import Canon.Kuperberg.FramedObject
import Canon.Lemmas.Kuperberg.ObjectDiagramValue

/-!
# Kuperberg's rule with another exponent

Kuperberg's rule attaches a scalar to a framed Heegaard diagram and a Hopf object. A crossing
carries a power of the antipode. In print the exponent is `2 (θ_l - θ_u) - 1/2`, where `θ_l` and
`θ_u` are the rotations of the lower and of the upper circle from their base points to the crossing;
the proof of invariance has an exponent greater by one. Here is the rule with the printed exponent
plus any integer `m`. The order of the crossings on the circles stands in a figure, so the rule is
given for both orders.

## Main definitions

* `FurtherProofs.KuperbergExponent.IsShiftedValue`: the values of a framed manifold by this rule.

## Main results

* `FurtherProofs.KuperbergExponent.isShiftedValue_one_iff`: for `m = 1` and the crossings in the
  order of travel they are the values of the library.
-/

open CategoryTheory MonoidalCategory Kuperberg
open scoped Manifold ContDiff

universe v u

namespace FurtherProofs.KuperbergExponent

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] {H : C} [HopfObj H] (P : Integrals H) (k : Type*) [Field k] [Linear k C]
  {B : Type*} [TopologicalSpace B] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) B}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace B M] [IsManifold I ∞ M]

/-- The scalar `z` is a value of the closed 3-manifold `M` with orientation `o` and framing `F` by
Kuperberg's rule with the exponent `2 (θ_l - θ_u) - 1/2 + m` of the antipode, for a Hopf object `H`
with a system `P` of integrals. For `m = 0` this is the exponent as printed, if no half turn is
counted at the base points.

See more: kuperberg-noninvolutory-hopf p.30

This means: some framed Heegaard diagram presents a framing homotopic to `F`, and `z` is what the
rule gives for it. In the rule
* a lower circle of total rotation `θ` has the cointegral `e_θ`, the twisted cointegral of the index
  `el` with `el - 1/2 = θ`;
* an upper circle of total rotation `θ` has the integral `μ_{-θ}`, the twisted integral of the index
  `mu` with `mu - 1/2 = -θ`;
* a crossing `x` has `𝒮 ^ (n x + m) ∘ T ^ t x`, where `n x = 2 (θ_l - θ_u) - 1/2` and
  `t x = φ_l - φ_u` for the rotations and the twists from just after the base points to `x`.

The factors of the coproduct of a lower circle go to its crossings in the order of travel, or
against it if `r` is `true`; likewise the factors of the product of an upper circle come from its
crossings in the order of travel, or against it if `r'` is `true`. -/
def IsShiftedValue (m : ℤ) (r r' : Bool) (o : Manifold.Orientation I M)
    (F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p) (z : k) : Prop :=
  ∃ (F' G : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p) (g : ℕ) (H₁ H₂ : Set M)
    (α β : Fin g → Circle → M),
    Manifold.FramingHomotopic o F F' ∧ IsPresentedFraming o F' G H₁ H₂ α β ∧
    CompactSpace M ∧ BoundarylessManifold I M ∧
    ∃ (c : ℕ) (lower upper : Fin g → ℝ × List (Fin c)) (n t : Fin c → ℤ) (el mu : Fin g → ℤ),
      IsFramedHeegaardCode o F' H₁ H₂ α β lower upper n t ∧
      (∀ i, (el i : ℝ) - 1 / 2 = (lower i).1) ∧ (∀ j, (mu j : ℝ) - 1 / 2 = -(upper j).1) ∧
      z • 𝟙 (𝟙_ C) = Integrals.IsDiagramValue.contraction P
        (List.ofFn fun i => (el i, if r then (lower i).2.reverse else (lower i).2))
        (List.ofFn fun j => (mu j, if r' then (upper j).2.reverse else (upper j).2))
        (fun x => n x + m) t

variable {P k} {o : Manifold.Orientation I M}
  {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p} {z : k}

/-- The library's values are those of the rule with the printed exponent plus one and the crossings
in the order of travel. -/
theorem isShiftedValue_one_iff :
    IsShiftedValue P k 1 false false o F z ↔ P.IsFramedValue k o F z := by
  refine exists_congr fun F' => exists_congr fun G => exists_congr fun g => exists_congr fun H₁ =>
    exists_congr fun H₂ => exists_congr fun α => exists_congr fun β => and_congr_right fun _ =>
    and_congr_right fun _ => ?_
  rw [Integrals.isDiagramValue_iff]
  refine and_congr_right fun _ => and_congr_right fun _ => exists_congr fun c => exists_congr
    fun lower => exists_congr fun upper => exists_congr fun n => exists_congr fun t => ?_
  rw [P.isCodeValue_typed_iff]
  constructor
  · rintro ⟨el, mu, hc, h⟩
    exact ⟨hc, hc.perm, el, mu, h⟩
  · rintro ⟨hc, -, el, mu, h⟩
    exact ⟨el, mu, hc, h⟩

end FurtherProofs.KuperbergExponent
