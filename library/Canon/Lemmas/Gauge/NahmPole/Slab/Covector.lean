/-
A covector on the values of the linearised equations at a Nahm pole.
-/
import Canon.Lemmas.Gauge.NahmPole.Slab.Pole

/-!
# A covector at a Nahm pole

Let `τ` be a functional with `τ (X Y) = τ (Y X)`.  On a two-form `w` with values in the algebra the
covector `τ (t₁ w₂₀) - τ (t₂ w₀₁)` reads from the linearisation `L` at the pole `y⁻¹ t` of a triple
the expression `∂_y p - p / y`, up to derivatives along the boundary.  So `1 / y` times the covector
solves the transposed equations up to terms of size `1 / y`.

## Main definitions

* `KapustinWitten.NahmSlab.covector`: the covector.
* `KapustinWitten.NahmSlab.symbol`, `KapustinWitten.NahmSlab.zeroPart`: the parts of its composition
  with the operator on the derivatives and on the values.

## Main results

* `KapustinWitten.NahmSlab.covector_linearization`: the composition.
* `KapustinWitten.NahmSlab.zeroPart_pole`: its value at the pole.
-/

open Set

noncomputable section

namespace KapustinWitten.NahmSlab

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] (τ : 𝔸 →L[ℝ] ℝ) (t : Fin 3 → 𝔸)

/-- The functional `X ↦ τ (tᵢ X)`. -/
def pairing (i : Fin 3) : 𝔸 →L[ℝ] ℝ := τ ∘L ContinuousLinearMap.mul ℝ 𝔸 (t i)

/-- The covector `w ↦ τ (t₁ w₂₀) - τ (t₂ w₀₁)` on the values of the equations. -/
def covector : Target 𝔸 →L[ℝ] ℝ :=
  (pairing τ t 1 ∘L ContinuousLinearMap.proj 0 ∘L ContinuousLinearMap.proj 2 -
    pairing τ t 2 ∘L ContinuousLinearMap.proj 1 ∘L ContinuousLinearMap.proj 0) ∘L
      ContinuousLinearMap.fst ℝ (Fin 4 → Fin 4 → 𝔸) (𝔸 × 𝔸)

/-- The component `a_μ` of a pair `(a, ϕ)`. -/
def formPart (μ : Fin 4) : (Fin 4 → 𝔸) × (Fin 4 → 𝔸) →L[ℝ] 𝔸 :=
  ContinuousLinearMap.proj μ ∘L ContinuousLinearMap.fst ℝ (Fin 4 → 𝔸) (Fin 4 → 𝔸)

/-- The component `ϕ_μ` of a pair `(a, ϕ)`. -/
def higgsPart (μ : Fin 4) : (Fin 4 → 𝔸) × (Fin 4 → 𝔸) →L[ℝ] 𝔸 :=
  ContinuousLinearMap.proj μ ∘L ContinuousLinearMap.snd ℝ (Fin 4 → 𝔸) (Fin 4 → 𝔸)

/-- The covector of the operator on the derivative in the direction `μ`. -/
def symbol : Fin 4 → (Fin 4 → 𝔸) × (Fin 4 → 𝔸) →L[ℝ] ℝ :=
  ![-(pairing τ t 1 ∘L formPart 2) - pairing τ t 2 ∘L formPart 1,
    pairing τ t 1 ∘L higgsPart 3 + pairing τ t 2 ∘L formPart 0,
    pairing τ t 1 ∘L formPart 0 - pairing τ t 2 ∘L higgsPart 3,
    pairing τ t 2 ∘L higgsPart 2 - pairing τ t 1 ∘L higgsPart 1]

/-- The functional `τ (tᵢ [X, Y])` of two linear maps `X` and `Y` to the algebra. -/
def bracketTerm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (i : Fin 3) (X : E →L[ℝ] 𝔸) (Y : F →L[ℝ] 𝔸) : E →L[ℝ] F →L[ℝ] ℝ :=
  ContinuousLinearMap.compL ℝ F 𝔸 ℝ (pairing τ t i) ∘L
    (ContinuousLinearMap.compL ℝ F 𝔸 𝔸).flip Y ∘L
      (ContinuousLinearMap.mul ℝ 𝔸 - (ContinuousLinearMap.mul ℝ 𝔸).flip) ∘L X

/-- Its values. -/
theorem bracketTerm_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (i : Fin 3) (X : E →L[ℝ] 𝔸) (Y : F →L[ℝ] 𝔸) (e : E)
    (f : F) : bracketTerm τ t i X Y e f = τ (t i * (X e * Y f - Y f * X e)) := rfl

/-- The covector of the operator on the values, for the connection `A dy` and the one-form `Φ`,
where the component of `Φ` on `dy` vanishes. -/
def zeroPart : (Fin 4 → 𝔸) × (Fin 4 → 𝔸) →L[ℝ] (Fin 4 → 𝔸) × (Fin 4 → 𝔸) →L[ℝ] ℝ :=
  bracketTerm τ t 1 (higgsPart 0) (higgsPart 2) - bracketTerm τ t 1 (higgsPart 2) (higgsPart 0) -
      bracketTerm τ t 1 (formPart 3) (higgsPart 1) + bracketTerm τ t 1 (higgsPart 1) (formPart 3) -
    (bracketTerm τ t 2 (higgsPart 1) (higgsPart 0) - bracketTerm τ t 2 (higgsPart 0) (higgsPart 1) -
      bracketTerm τ t 2 (formPart 3) (higgsPart 2) + bracketTerm τ t 2 (higgsPart 2) (formPart 3))

/-- **The covector of the operator.** -/
theorem covector_linearization {A Φ : Fin 4 → 𝔸} (h0 : A 0 = 0) (h1 : A 1 = 0) (h2 : A 2 = 0)
    (h3 : Φ 3 = 0) (j : OneJet 𝔸 × OneJet 𝔸) :
    covector τ t (jetLinearization 1 0 A Φ j) =
      zeroPart τ t (A, Φ) (j.1.1, j.2.1) + ∑ μ, symbol τ t μ (j.1.2 μ, j.2.2 μ) := by
  have hw : ∀ w : Target 𝔸, covector τ t w = τ (t 1 * w.1 2 0) - τ (t 2 * w.1 0 1) := fun _ => rfl
  have hb : ∀ i X, pairing τ t i X = τ (t i * X) := fun _ _ => rfl
  obtain ⟨-, -, -, -, s20, s01⟩ := starTwo_one_values (ω := fun κ l => j.2.2 κ l - j.2.2 l κ +
    (A κ * j.2.1 l - j.2.1 l * A κ) - (A l * j.2.1 κ - j.2.1 κ * A l) +
      ((j.1.1 κ * Φ l - Φ l * j.1.1 κ) - (j.1.1 l * Φ κ - Φ κ * j.1.1 l))) fun μ ν => by abel
  rw [hw]
  simp only [jetLinearization, s20, s01, h0, h1, h2, h3]
  simp only [zeroPart, symbol, formPart, higgsPart, bracketTerm_apply, add_apply, sub_apply,
    neg_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', ContinuousLinearMap.proj_apply, hb, Fin.sum_univ_four,
    Matrix.cons_val, mul_add, mul_sub, map_add, map_sub, zero_mul, mul_zero, map_zero]
  ring

/-- **At the pole** the part on the values is the part on the normal derivatives over `-y`. -/
theorem zeroPart_pole (hτ : ∀ X Y, τ (X * Y) = τ (Y * X)) (h01 : t 0 * t 1 - t 1 * t 0 = t 2)
    (h12 : t 1 * t 2 - t 2 * t 1 = t 0) (h20 : t 2 * t 0 - t 0 * t 2 = t 1)
    (p : (Fin 4 → 𝔸) × (Fin 4 → 𝔸)) :
    zeroPart τ t (0, ![t 0, t 1, t 2, 0]) p = -symbol τ t 3 p := by
  have hb : ∀ i X, pairing τ t i X = τ (t i * X) := fun _ _ => rfl
  have hc : ∀ i k X, τ (t i * (t k * X - X * t k)) = τ ((t i * t k - t k * t i) * X) :=
    fun i k X => by
      rw [mul_sub, sub_mul, map_sub, map_sub, ← mul_assoc, ← mul_assoc, hτ (t i * X) (t k),
        ← mul_assoc]
  have h10 : t 1 * t 0 - t 0 * t 1 = -t 2 := by rw [← h01]; abel
  have h21 : t 2 * t 1 - t 1 * t 2 = -t 0 := by rw [← h12]; abel
  simp only [zeroPart, symbol, formPart, higgsPart, bracketTerm_apply, add_apply, sub_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', ContinuousLinearMap.proj_apply, hb,
    Matrix.cons_val, hc, h10, h12, h21, h20, sub_self, zero_mul, mul_zero, neg_mul,
    map_neg, map_zero]
  ring

end KapustinWitten.NahmSlab

end
