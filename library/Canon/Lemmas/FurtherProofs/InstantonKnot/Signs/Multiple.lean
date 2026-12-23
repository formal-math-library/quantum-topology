/-
Orientations of families of operators, multiplied by a sign.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Coherent
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.Fields

/-!
# Orientations multiplied by a sign

An orientation of a family of operators may be multiplied by a sign.  So is the number of solutions
which are counted with this orientation.

## Main results

* `FurtherProofs.InstantonKnot.Orientation.IsGlued.smul_left`,
  `FurtherProofs.InstantonKnot.Orientation.IsGlued.smul_right`: compatibility with glueing.
* `FurtherProofs.InstantonKnot.Problem.number_smul`: numbers of solutions.
-/

open scoped Manifold ContDiff
open Set Filter MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot

namespace Orientation

section

variable {E F Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [TopologicalSpace Z] {D : Z → E →L[ℝ] F}

instance : SMul ℤˣ (Orientation D) where
  smul e o :=
    { sign z _ _ S := e * o.sign z S
      sign_eq_one_or h hS := by
        rcases Int.units_eq_one_or e with rfl | rfl <;>
          rcases o.sign_eq_one_or h hS with h | h <;> simp [h]
      sign_eq_mul_relSign h h' hS hS' := by rw [o.sign_eq_mul_relSign h h' hS hS', mul_assoc]
      eventually_sign_eq h hS := (o.eventually_sign_eq h hS).mono fun _ h h' => by rw [h h'] }

theorem smul_sign (e : ℤˣ) (o : Orientation D) (z : Z) {p q : ℕ}
    (S : E × (Fin p → ℝ) →L[ℝ] F × (Fin q → ℝ)) : (e • o).sign z S = e * o.sign z S := rfl

end

variable {ι : Type*} {E F Z : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
  [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)] [∀ i, TopologicalSpace (Z i)]
  {D : ∀ i, Z i → E i →L[ℝ] F i}
  {E₁ F₁ Z₁ E₂ F₂ Z₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup F₁]
  [NormedSpace ℝ F₁] [TopologicalSpace Z₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [TopologicalSpace Z₂] {D₁ : Z₁ → E₁ →L[ℝ] F₁}
  {D₂ : Z₂ → E₂ →L[ℝ] F₂} {l : Filter ι} {P : ∀ i, Pieces (E i) (F i) (E₁ × E₂) (F₁ × F₂)}
  {χ : ι → Z₁ → Z₂ → ℤ} {o : ∀ i, Orientation (D i)} {o₁ : Orientation D₁} {o₂ : Orientation D₂}

/-- The orientations of the first half are multiplied by a sign. -/
theorem IsGlued.smul_left (h : IsGlued l P χ o o₁ o₂) (e e₁ : ℤˣ) :
    IsGlued l P (fun i z₁ z₂ => e * e₁ * χ i z₁ z₂) (fun i => e • o i) (e₁ • o₁) o₂ := by
  intro z₁ z₂ p₁ q₁ p₂ q₂ S₁ S₂ h₁ h₂ hS₁ hS₂
  obtain ⟨ε, hε, h⟩ := h z₁ z₂ p₁ q₁ p₂ q₂ S₁ S₂ h₁ h₂ hS₁ hS₂
  refine ⟨ε, hε, h.mono fun i hi z hz => ?_⟩
  rw [smul_sign, smul_sign, hi z hz]
  linear_combination (-e * (-1) ^ (p₁ * (p₂ + q₂)) * χ i z₁ z₂ * o₁.sign z₁ S₁ *
    o₂.sign z₂ S₂ : ℤ) * Int.units_coe_mul_self e₁

/-- The orientations of the second half are multiplied by a sign. -/
theorem IsGlued.smul_right (h : IsGlued l P χ o o₁ o₂) (e e₂ : ℤˣ) :
    IsGlued l P (fun i z₁ z₂ => e * e₂ * χ i z₁ z₂) (fun i => e • o i) o₁ (e₂ • o₂) := by
  intro z₁ z₂ p₁ q₁ p₂ q₂ S₁ S₂ h₁ h₂ hS₁ hS₂
  obtain ⟨ε, hε, h⟩ := h z₁ z₂ p₁ q₁ p₂ q₂ S₁ S₂ h₁ h₂ hS₁ hS₂
  refine ⟨ε, hε, h.mono fun i hi z hz => ?_⟩
  rw [smul_sign, smul_sign, hi z hz]
  linear_combination (-e * (-1) ^ (p₁ * (p₂ + q₂)) * χ i z₁ z₂ * o₁.sign z₁ S₁ *
    o₂.sign z₂ S₂ : ℤ) * Int.units_coe_mul_self e₂

end Orientation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {V D : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D] {𝒯 : Theory T V D}
  {Λ Φ Ψ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
  [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] [FiniteDimensional ℝ Φ] [NormedAddCommGroup Ψ]
  [NormedSpace ℝ Ψ]

namespace Problem

variable {Q : Problem 𝒯 Λ Ψ} {K K' : Set (Λ × (M → V))} (o : Q.Signs K) (e : ℤˣ)

theorem Signs.smul_sgn (z : Λ × (M → V)) (L : Λ × 𝒯.bundle.jets →L[ℝ] Lp D 2 T.volume × Φ) :
    (e • o).sgn z L = e * o.sgn z L := by
  unfold sgn
  split_ifs
  exacts [rfl, (mul_zero _).symm]

/-- **The number of solutions** for an orientation which is multiplied by a sign. -/
theorem number_smul (P : Problem 𝒯 Λ Φ) : P.number K' (e • o).sgn = e * P.number K' o.sgn := by
  classical
  refine Eq.trans (finsum_congr fun c => ?_) (smul_finsum (e : ℤ) _).symm
  rw [smul_ite, smul_zero]
  exact if_congr Iff.rfl (o.smul_sgn e _ _) rfl

end Problem

end FurtherProofs.InstantonKnot
