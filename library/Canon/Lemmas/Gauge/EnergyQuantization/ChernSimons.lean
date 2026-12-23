/-
The Chern–Simons primitive of the second Chern form in coordinates, and its variation under gauge
transformations.
-/
import Canon.Lemmas.Gauge.CurvatureEstimates.Basic
import Canon.Lemmas.Analysis.JacobianDegree
import Mathlib.Analysis.Calculus.FDeriv.Star

/-!
# The Chern–Simons primitive in coordinates

For a connection form on an open set of `ℝ⁴` with values in a normed algebra and a trace `τ`, the
density of `τ (F ∧ F)` is the exterior derivative of the Chern–Simons form, and a gauge
transformation changes the latter by an exact form and by the cubic form of the transformation.

## Main definitions

* `Gauge.EnergyQuantization.alt3`, `Gauge.EnergyQuantization.alt4`: antisymmetrisation.
* `Gauge.EnergyQuantization.pontryagin`: the density of `τ (F ∧ F)`.
* `Gauge.EnergyQuantization.cubicPairing`: the density of `dχ ∧ τ (du u⁻¹)³`.

## Main results

* `Gauge.EnergyQuantization.setIntegral_csPairing_gaugeAct`: the variation of the pairing of a
  cut-off with the Chern–Simons form.
* `Gauge.EnergyQuantization.setIntegral_pontryagin_sub`: for gauge equivalent forms the integrals
  against a cut-off differ by the pairing of the cut-off with the cubic form.
* `Gauge.EnergyQuantization.setIntegral_cubicPairing_eq_zero`: the cubic form is closed.
-/

open MeasureTheory Set Filter
open scoped ContDiff Topology

noncomputable section

namespace Gauge.EnergyQuantization

open CurvatureEstimates (Space basisVec pd)

/-- The sum over the orders of three indices with their signs. -/
def alt3 (φ : Fin 4 → Fin 4 → Fin 4 → ℝ) (i j k : Fin 4) : ℝ :=
  φ i j k + φ j k i + φ k i j - φ j i k - φ i k j - φ k j i

/-- The sum over the orders of `0, 1, 2, 3` with their signs. -/
def alt4 (φ : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) : ℝ :=
  alt3 (φ 0) 1 2 3 - alt3 (φ 1) 0 2 3 + alt3 (φ 2) 0 1 3 - alt3 (φ 3) 0 1 2

/-- The antisymmetrisation is additive. -/
theorem alt4_add (φ ψ : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) :
    alt4 (fun i j k l => φ i j k l + ψ i j k l) = alt4 φ + alt4 ψ := by
  simp only [alt4, alt3]; ring

/-- The antisymmetrisation is homogeneous. -/
theorem alt4_const_mul (c : ℝ) (φ : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) :
    alt4 (fun i j k l => c * φ i j k l) = c * alt4 φ := by
  simp only [alt4, alt3]; ring

variable {𝔹 : Type*} [NormedRing 𝔹] [NormedAlgebra ℝ 𝔹] (τ : 𝔹 →L[ℝ] ℝ)

/-- The curvature `dA + A ∧ A` of a form with values in the algebra. -/
def formCurv (a : Fin 4 → Space 4 → 𝔹) (i j : Fin 4) (x : Space 4) : 𝔹 :=
  pd i (a j) x - pd j (a i) x + (a i x * a j x - a j x * a i x)

/-- The form `u⋆ A u + u⋆ du`, the transform of `A` by the unitary valued function `u`. -/
def gaugeAct [Star 𝔹] (u : Space 4 → 𝔹) (a : Fin 4 → Space 4 → 𝔹) (i : Fin 4) (x : Space 4) : 𝔹 :=
  star (u x) * a i x * u x + star (u x) * pd i u x

/-- The Chern–Simons form before antisymmetrisation: `τ (aᵢ ∂ⱼ aₖ + (2/3) aᵢ aⱼ aₖ)`. -/
def csTerm (a : Fin 4 → Space 4 → 𝔹) (x : Space 4) (i j k : Fin 4) : ℝ :=
  τ (a i x * pd j (a k) x) + 2 / 3 * τ (a i x * a j x * a k x)

/-- The density of `τ (F ∧ F)`. -/
def pontryagin (a : Fin 4 → Space 4 → 𝔹) (x : Space 4) : ℝ :=
  1 / 4 * alt4 fun i j k l => τ (formCurv a i j x * formCurv a k l x)

/-- The right logarithmic derivative `∂ᵢu u⋆`. -/
def rightDeriv [Star 𝔹] (u : Space 4 → 𝔹) (i : Fin 4) (x : Space 4) : 𝔹 :=
  pd i u x * star (u x)

/-- The density of `dχ ∧ τ (du u⁻¹)³`. -/
def cubicPairing [Star 𝔹] (χ : Space 4 → ℝ) (u : Space 4 → 𝔹) (x : Space 4) : ℝ :=
  alt4 fun i j k l => pd i χ x * τ (rightDeriv u j x * rightDeriv u k x * rightDeriv u l x)

section Algebra

variable (hτ : ∀ x y, τ (x * y) = τ (y * x))
include hτ

/-- A trace is invariant under cyclic permutations of three factors. -/
theorem trace_cycle (x y z : 𝔹) : τ (x * (y * z)) = τ (z * (x * y)) := by
  rw [← mul_assoc, hτ]

/-- The second Chern form is the differential of the Chern–Simons form: the identity at a point. -/
theorem alt4_deriv_csTerm (a : Fin 4 → 𝔹) (D : Fin 4 → Fin 4 → 𝔹) (H : Fin 4 → Fin 4 → Fin 4 → 𝔹)
    (hH : ∀ i k l, H i k l = H k i l) :
    alt4 (fun i j k l => τ (D i j * D k l) + τ (a j * H i k l) +
        2 / 3 * (τ (D i j * (a k * a l)) + τ (a j * (D i k * a l)) + τ (a j * (a k * D i l)))) =
      1 / 4 * alt4 fun i j k l => τ ((D i j - D j i + (a i * a j - a j * a i)) *
        (D k l - D l k + (a k * a l - a l * a k))) := by
  have hD₁ : ∀ i j k, τ (a i * (a j * D k 0)) = τ (D k 0 * (a i * a j)) := fun i j k =>
    trace_cycle τ hτ _ _ _
  have hD₂ : ∀ i j k l, τ (a i * (a j * D k l)) = τ (D k l * (a i * a j)) := fun i j k l =>
    trace_cycle τ hτ _ _ _
  have hD₃ : ∀ i j k l, τ (a i * (D j k * a l)) = τ (D j k * (a l * a i)) := fun i j k l => by
    rw [trace_cycle τ hτ, trace_cycle τ hτ]
  have hDD₁ : ∀ i j l, τ (D i j * D 0 l) = τ (D 0 l * D i j) := fun i j l => hτ _ _
  have hDD₂ : ∀ i j k, τ (D i j * D k 0) = τ (D k 0 * D i j) := fun i j k => hτ _ _
  have h4₁ : ∀ i j k, τ (a i * (a j * (a k * a 0))) = τ (a 0 * (a i * (a j * a k))) :=
      fun i j k => by
    rw [show a i * (a j * (a k * a 0)) = a i * (a j * a k) * a 0 by simp [mul_assoc], hτ]
  have h4₂ : ∀ i j l, τ (a i * (a j * (a 0 * a l))) = τ (a 0 * (a l * (a i * a j))) :=
      fun i j l => by
    rw [show a i * (a j * (a 0 * a l)) = a i * a j * (a 0 * a l) by simp [mul_assoc], hτ]
    simp [mul_assoc]
  have h4₃ : ∀ i k l, τ (a i * (a 0 * (a k * a l))) = τ (a 0 * (a k * (a l * a i))) :=
      fun i k l => by
    rw [hτ]; simp [mul_assoc]
  simp only [alt4, alt3, mul_add, add_mul, mul_sub, sub_mul, map_add, map_sub, mul_assoc, hD₁, hD₂,
    hD₃, hH 1 0, hH 2 0, hH 3 0, hH 2 1, hH 3 1, hH 3 2]
  simp only [hDD₁, hDD₂, h4₁, h4₂, h4₃]
  ring

/-- The cubic form of a gauge transformation is closed: the identity at a point. -/
theorem alt4_deriv_cube (ρ : Fin 4 → 𝔹) (S : Fin 4 → Fin 4 → 𝔹) (hS : ∀ i j, S i j = S j i) :
    alt4 (fun i j k l => τ ((S i j - ρ j * ρ i) * ρ k * ρ l) +
      τ (ρ j * (S i k - ρ k * ρ i) * ρ l) + τ (ρ j * ρ k * (S i l - ρ l * ρ i))) = 0 := by
  have hD₂ : ∀ i j k l, τ (ρ i * (ρ j * S k l)) = τ (S k l * (ρ i * ρ j)) := fun i j k l =>
    trace_cycle τ hτ _ _ _
  have hD₃ : ∀ i j k l, τ (ρ i * (S j k * ρ l)) = τ (S j k * (ρ l * ρ i)) := fun i j k l => by
    rw [trace_cycle τ hτ, trace_cycle τ hτ]
  have h4₁ : ∀ i j k, τ (ρ i * (ρ j * (ρ k * ρ 0))) = τ (ρ 0 * (ρ i * (ρ j * ρ k))) :=
      fun i j k => by
    rw [show ρ i * (ρ j * (ρ k * ρ 0)) = ρ i * (ρ j * ρ k) * ρ 0 by simp [mul_assoc], hτ]
  have h4₂ : ∀ i j l, τ (ρ i * (ρ j * (ρ 0 * ρ l))) = τ (ρ 0 * (ρ l * (ρ i * ρ j))) :=
      fun i j l => by
    rw [show ρ i * (ρ j * (ρ 0 * ρ l)) = ρ i * ρ j * (ρ 0 * ρ l) by simp [mul_assoc], hτ]
    simp [mul_assoc]
  have h4₃ : ∀ i k l, τ (ρ i * (ρ 0 * (ρ k * ρ l))) = τ (ρ 0 * (ρ k * (ρ l * ρ i))) :=
      fun i k l => by
    rw [hτ]; simp [mul_assoc]
  simp only [alt4, alt3, mul_sub, sub_mul, map_sub, mul_assoc, hD₂, hD₃,
    hS 1 0, hS 2 0, hS 3 0, hS 2 1, hS 3 1, hS 3 2]
  simp only [h4₁, h4₂, h4₃]
  ring

/-- The variation of the Chern–Simons form: the identity at a point. -/
theorem alt3_variation (a ρ : Fin 4 → 𝔹) (D S : Fin 4 → Fin 4 → 𝔹) (hS : ∀ i j, S i j = S j i)
    (i j k : Fin 4) :
    alt3 (fun p q r => τ ((a p + ρ p) *
        (D q r + (S q r - ρ r * ρ q) + (a r + ρ r) * ρ q - ρ q * (a r + ρ r))) +
        2 / 3 * τ ((a p + ρ p) * (a q + ρ q) * (a r + ρ r))) i j k =
      alt3 (fun p q r => τ (a p * D q r) + 2 / 3 * τ (a p * a q * a r) -
        1 / 3 * τ (ρ p * ρ q * ρ r) -
        (τ ((S p q - ρ q * ρ p) * a r) + τ (ρ q * D p r))) i j k := by
  have h₁ : ∀ x y, τ (x * (y * a i)) = τ (a i * (x * y)) := fun x y => trace_cycle τ hτ _ _ _
  have h₂ : ∀ x y, τ (x * (y * ρ i)) = τ (ρ i * (x * y)) := fun x y => trace_cycle τ hτ _ _ _
  have h₃ : ∀ x y, τ (x * (a i * y)) = τ (a i * (y * x)) := fun x y => by
    rw [trace_cycle τ hτ, trace_cycle τ hτ]
  have h₄ : ∀ x y, τ (x * (ρ i * y)) = τ (ρ i * (y * x)) := fun x y => by
    rw [trace_cycle τ hτ, trace_cycle τ hτ]
  have h₅ : ∀ p q r, τ (S p q * a r) = τ (a r * S p q) := fun p q r => hτ _ _
  simp only [alt3, mul_add, add_mul, mul_sub, sub_mul, map_add, map_sub, mul_assoc, h₁, h₂, h₃,
    h₄, h₅, hS j i, hS k i, hS k j]
  ring

end Algebra

/-! ### Differentiation -/

variable {U W : Set (Space 4)} {a b : Fin 4 → Space 4 → 𝔹} {u : Space 4 → 𝔹}
  {χ : Space 4 → ℝ}

/-- The product rule for a partial derivative. -/
theorem pd_mul {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] {f g : Space 4 → R}
    {x : Space 4} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (i : Fin 4) :
    pd i (fun y => f y * g y) x = pd i f x * g x + f x * pd i g x := by
  simp only [pd, fderiv_fun_mul' hf hg]
  simp [add_comm]

/-- A partial derivative commutes with a linear map. -/
theorem pd_clm {V V' : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V']
    [NormedSpace ℝ V'] (L : V →L[ℝ] V') {f : Space 4 → V} {x : Space 4}
    (hf : DifferentiableAt ℝ f x) (i : Fin 4) : pd i (fun y => L (f y)) x = L (pd i f x) := by
  simp only [pd]
  rw [show (fun y => L (f y)) = L ∘ f from rfl, fderiv_comp x L.differentiableAt hf, L.fderiv]
  rfl

/-- The second partial derivatives are symmetric. -/
theorem pd_pd_comm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : Space 4 → V}
    {x : Space 4} (hf : ContDiffAt ℝ 2 f x) (i j : Fin 4) :
    pd i (fun y => pd j f y) x = pd j (fun y => pd i f y) x := by
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have h : ∀ p q : Fin 4, pd p (fun y => pd q f y) x =
      fderiv ℝ (fderiv ℝ f) x (basisVec p) (basisVec q) := fun p q => by
    simp only [pd]
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  rw [h, h]
  exact hf.isSymmSndFDerivAt (by simp) _ _

/-- A partial derivative of a map of class `n + 1` is of class `n`. -/
theorem contDiffOn_pd {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : Space 4 → V} {n : WithTop ℕ∞} (hU : IsOpen U) (hf : ContDiffOn ℝ (n + 1) f U)
    (i : Fin 4) : ContDiffOn ℝ n (fun y => pd i f y) U :=
  (hf.fderiv_of_isOpen hU le_rfl).clm_apply contDiffOn_const

/-- The Chern–Simons terms of a smooth form are smooth. -/
theorem contDiffOn_csTerm (hU : IsOpen U) (ha : ∀ i, ContDiffOn ℝ ∞ (a i) U) (i j k : Fin 4) :
    ContDiffOn ℝ ∞ (fun x => csTerm τ a x i j k) U :=
  (τ.contDiff.comp_contDiffOn ((ha i).mul (contDiffOn_pd hU ((ha k).of_le (by simp)) j))).add
    (contDiffOn_const.mul (τ.contDiff.comp_contDiffOn (((ha i).mul (ha j)).mul (ha k))))

/-- The second Chern form is the differential of the Chern–Simons form. -/
theorem pontryagin_eq (hτ : ∀ x y, τ (x * y) = τ (y * x)) (hU : IsOpen U)
    (ha : ∀ i, ContDiffOn ℝ ∞ (a i) U) {x : Space 4} (hx : x ∈ U) :
    pontryagin τ a x = alt4 fun i j k l => pd i (fun y => csTerm τ a y j k l) x := by
  have hd : ∀ i, DifferentiableAt ℝ (a i) x := fun i =>
    ((ha i).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
  have hdd : ∀ i j, DifferentiableAt ℝ (fun y => pd j (a i) y) x := fun i j =>
    ((contDiffOn_pd (n := 1) hU ((ha i).of_le (WithTop.coe_le_coe.2 le_top)) j).contDiffAt
      (hU.mem_nhds hx)).differentiableAt one_ne_zero
  have h : ∀ i j k l, pd i (fun y => csTerm τ a y j k l) x =
      τ (pd i (a j) x * pd k (a l) x) + τ (a j x * pd i (fun y => pd k (a l) y) x) +
        2 / 3 * (τ (pd i (a j) x * (a k x * a l x)) + τ (a j x * (pd i (a k) x * a l x)) +
          τ (a j x * (a k x * pd i (a l) x))) := by
    intro i j k l
    have e₁ : DifferentiableAt ℝ (fun y => τ (a j y * pd k (a l) y)) x :=
      τ.differentiableAt.comp x ((hd j).mul (hdd l k))
    have e₂ : DifferentiableAt ℝ (fun y => τ (a j y * a k y * a l y)) x :=
      τ.differentiableAt.comp x (((hd j).mul (hd k)).mul (hd l))
    show fderiv ℝ (fun y => τ (a j y * pd k (a l) y) + 2 / 3 * τ (a j y * a k y * a l y)) x
      (basisVec i) = _
    rw [fderiv_fun_add e₁ (e₂.const_mul _), fderiv_const_mul e₂]
    show pd i (fun y => τ (a j y * pd k (a l) y)) x +
      2 / 3 * pd i (fun y => τ (a j y * a k y * a l y)) x = _
    rw [pd_clm τ ((hd j).fun_mul (hdd l k)), pd_clm τ (((hd j).fun_mul (hd k)).fun_mul (hd l)),
      pd_mul (hd j) (hdd l k), pd_mul (f := fun y => a j y * a k y) ((hd j).mul (hd k)) (hd l),
      pd_mul (hd j) (hd k)]
    simp [add_mul, mul_assoc, map_add]
  simp only [h]
  rw [alt4_deriv_csTerm τ hτ (fun i => a i x) (fun i j => pd i (a j) x)
    (fun i k l => pd i (fun y => pd k (a l) y) x) fun i k l =>
      pd_pd_comm (((ha l).contDiffAt (hU.mem_nhds hx)).of_le
        (WithTop.coe_le_coe.2 le_top)) i k]
  rfl

variable [StarRing 𝔹] [ContinuousStar 𝔹] [StarModule ℝ 𝔹]

section Unitary

variable (hW : IsOpen W) (hu : ContDiffOn ℝ ∞ u W) (huu : ∀ x ∈ W, u x ∈ unitary 𝔹)
include hW hu huu

/-- The derivative of the inverse of a gauge transformation. -/
theorem pd_star {x : Space 4} (hx : x ∈ W) (i : Fin 4) :
    pd i (fun y => star (u y)) x = -(star (u x) * rightDeriv u i x) := by
  have hd : DifferentiableAt ℝ u x := (hu.contDiffAt (hW.mem_nhds hx)).differentiableAt (by simp)
  have hs : DifferentiableAt ℝ (fun y => star (u y)) x := hd.star
  have h1 : pd i (fun y => star (u y) * u y) x = 0 := by
    have : (fun y => star (u y) * u y) =ᶠ[𝓝 x] fun _ => (1 : 𝔹) :=
      (hW.eventually_mem hx).mono fun y hy => Unitary.star_mul_self_of_mem (huu y hy)
    rw [pd, this.fderiv_eq]
    simp
  rw [pd_mul hs hd, add_eq_zero_iff_eq_neg] at h1
  have := congrArg (fun z => z * star (u x)) h1
  simpa [mul_assoc, Unitary.mul_star_self_of_mem (huu x hx), rightDeriv, neg_mul] using this

omit huu in
/-- The right logarithmic derivatives are smooth. -/
theorem contDiffOn_rightDeriv (i : Fin 4) : ContDiffOn ℝ ∞ (fun y => rightDeriv u i y) W :=
  (contDiffOn_pd hW (hu.of_le (by simp)) i).mul
    ((starL' ℝ : 𝔹 ≃L[ℝ] 𝔹).contDiff.comp_contDiffOn hu)

/-- The derivative of a right logarithmic derivative. -/
theorem pd_rightDeriv {x : Space 4} (hx : x ∈ W) (i j : Fin 4) :
    pd i (fun y => rightDeriv u j y) x =
      pd i (fun y => pd j u y) x * star (u x) - rightDeriv u j x * rightDeriv u i x := by
  have hd : DifferentiableAt ℝ u x := (hu.contDiffAt (hW.mem_nhds hx)).differentiableAt (by simp)
  have hdd : DifferentiableAt ℝ (fun y => pd j u y) x :=
    ((contDiffOn_pd (n := 1) hW (hu.of_le (WithTop.coe_le_coe.2 le_top)) j).contDiffAt
      (hW.mem_nhds hx)).differentiableAt one_ne_zero
  show pd i (fun y => pd j u y * star (u y)) x = _
  rw [pd_mul hdd hd.star, pd_star hW hu huu hx]
  simp [rightDeriv, mul_assoc, sub_eq_add_neg]

/-- The cubic form of a gauge transformation is closed. -/
theorem alt4_pd_cube (hτ : ∀ x y, τ (x * y) = τ (y * x)) {x : Space 4} (hx : x ∈ W) :
    alt4 (fun i j k l => pd i
      (fun y => τ (rightDeriv u j y * rightDeriv u k y * rightDeriv u l y)) x) = 0 := by
  have hd : ∀ i, DifferentiableAt ℝ (fun y => rightDeriv u i y) x := fun i =>
    ((contDiffOn_rightDeriv hW hu i).contDiffAt (hW.mem_nhds hx)).differentiableAt (by simp)
  have h : ∀ i j k l, pd i
      (fun y => τ (rightDeriv u j y * rightDeriv u k y * rightDeriv u l y)) x =
      τ ((pd i (fun y => pd j u y) x * star (u x) - rightDeriv u j x * rightDeriv u i x) *
        rightDeriv u k x * rightDeriv u l x) +
      τ (rightDeriv u j x *
        (pd i (fun y => pd k u y) x * star (u x) - rightDeriv u k x * rightDeriv u i x) *
        rightDeriv u l x) +
      τ (rightDeriv u j x * rightDeriv u k x *
        (pd i (fun y => pd l u y) x * star (u x) - rightDeriv u l x * rightDeriv u i x)) := by
    intro i j k l
    rw [pd_clm τ (((hd j).fun_mul (hd k)).fun_mul (hd l)),
      pd_mul (f := fun y => rightDeriv u j y * rightDeriv u k y) ((hd j).mul (hd k)) (hd l),
      pd_mul (hd j) (hd k), pd_rightDeriv hW hu huu hx, pd_rightDeriv hW hu huu hx,
      pd_rightDeriv hW hu huu hx]
    simp only [add_mul, map_add]
  simp only [h]
  exact alt4_deriv_cube τ hτ (fun i => rightDeriv u i x)
    (fun i j => pd i (fun y => pd j u y) x * star (u x)) fun i j => by
      rw [pd_pd_comm ((hu.contDiffAt (hW.mem_nhds hx)).of_le (WithTop.coe_le_coe.2 le_top))]

/-- **The variation of the Chern–Simons form.**  It changes by the differential of `τ (du u⁻¹ a)`
and by a third of the cubic form. -/
theorem alt3_csTerm_gaugeAct (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (ha : ∀ i, ContDiffOn ℝ ∞ (a i) W) (hb : ∀ i, ∀ y ∈ W, b i y = gaugeAct u a i y)
    {x : Space 4} (hx : x ∈ W) (i j k : Fin 4) :
    alt3 (csTerm τ b x) i j k = alt3 (fun p q r => csTerm τ a x p q r -
      1 / 3 * τ (rightDeriv u p x * rightDeriv u q x * rightDeriv u r x) -
      pd p (fun y => τ (rightDeriv u q y * a r y)) x) i j k := by
  set c : Fin 4 → Space 4 → 𝔹 := fun p y => a p y + rightDeriv u p y
  have hbc : ∀ p, ∀ y ∈ W, b p y = star (u y) * c p y * u y := fun p y hy => by
    rw [hb p y hy, gaugeAct]
    simp [c, rightDeriv, mul_add, add_mul, mul_assoc, Unitary.star_mul_self_of_mem (huu y hy)]
  have hd : DifferentiableAt ℝ u x := (hu.contDiffAt (hW.mem_nhds hx)).differentiableAt (by simp)
  have hda : ∀ p, DifferentiableAt ℝ (a p) x := fun p =>
    ((ha p).contDiffAt (hW.mem_nhds hx)).differentiableAt (by simp)
  have hdρ : ∀ p, DifferentiableAt ℝ (fun y => rightDeriv u p y) x := fun p =>
    ((contDiffOn_rightDeriv hW hu p).contDiffAt (hW.mem_nhds hx)).differentiableAt (by simp)
  have hdc : ∀ p, DifferentiableAt ℝ (c p) x := fun p => (hda p).add (hdρ p)
  have hpu : ∀ q, pd q u x = rightDeriv u q x * u x := fun q => by
    simp [rightDeriv, mul_assoc, Unitary.star_mul_self_of_mem (huu x hx)]
  have hdb : ∀ q r, pd q (b r) x = star (u x) * (pd q (a r) x +
      (pd q (fun y => pd r u y) x * star (u x) - rightDeriv u r x * rightDeriv u q x) +
      c r x * rightDeriv u q x - rightDeriv u q x * c r x) * u x := by
    intro q r
    have he : b r =ᶠ[𝓝 x] fun y => star (u y) * c r y * u y :=
      (hW.eventually_mem hx).mono fun y hy => hbc r y hy
    have hc' : pd q (c r) x = pd q (a r) x + pd q (fun y => rightDeriv u r y) x := by
      simp only [pd, c]
      rw [fderiv_fun_add (hda r) (hdρ r)]
      rfl
    show fderiv ℝ (b r) x (basisVec q) = _
    rw [he.fderiv_eq]
    show pd q (fun y => star (u y) * c r y * u y) x = _
    rw [pd_mul (f := fun y => star (u y) * c r y) (hd.star.mul (hdc r)) hd,
      pd_mul hd.star (hdc r), pd_star hW hu huu hx, hc', pd_rightDeriv hW hu huu hx, hpu]
    simp only [mul_add, add_mul, mul_sub, sub_mul, neg_mul, mul_assoc]
    abel
  have hconj : ∀ X Y : 𝔹, star (u x) * X * u x * (star (u x) * Y * u x) =
      star (u x) * (X * Y) * u x := fun X Y => by
    calc _ = star (u x) * X * (u x * star (u x)) * Y * u x := by simp only [mul_assoc]
      _ = _ := by simp [Unitary.mul_star_self_of_mem (huu x hx), mul_assoc]
  have htr : ∀ X : 𝔹, τ (star (u x) * X * u x) = τ X := fun X => by
    rw [hτ, ← mul_assoc, Unitary.mul_star_self_of_mem (huu x hx), one_mul]
  have key := alt3_variation τ hτ (fun p => a p x) (fun p => rightDeriv u p x)
    (fun q r => pd q (a r) x) (fun q r => pd q (fun y => pd r u y) x * star (u x))
    (fun q r => by
      rw [pd_pd_comm ((hu.contDiffAt (hW.mem_nhds hx)).of_le (WithTop.coe_le_coe.2 le_top))])
    i j k
  refine Eq.trans ?_ (key.trans ?_)
  · simp only [alt3, csTerm, hdb, hbc _ x hx, hconj, htr]
    rfl
  · have hmix : ∀ p q r, pd p (fun y => τ (rightDeriv u q y * a r y)) x =
        τ ((pd p (fun y => pd q u y) x * star (u x) - rightDeriv u q x * rightDeriv u p x) *
          a r x) + τ (rightDeriv u q x * pd p (a r) x) := fun p q r => by
      rw [pd_clm τ ((hdρ q).fun_mul (hda r)), pd_mul (hdρ q) (hda r), pd_rightDeriv hW hu huu hx,
        map_add]
    simp only [hmix]
    rfl

end Unitary

/-! ### Integration by parts -/

/-- The integral of a partial derivative of a function with compact support in `U` vanishes. -/
theorem setIntegral_pd_eq_zero {g : Space 4 → ℝ} {K : Set (Space 4)} (hU : IsOpen U)
    (hK : IsCompact K) (hKU : K ⊆ U) (hg : ContDiffOn ℝ 1 g U) (h0 : ∀ x ∈ U, x ∉ K → g x = 0)
    (i : Fin 4) : ∫ x in U, pd i g x = 0 := by
  set G := U.indicator g
  have hloc : ∀ x ∈ U, G =ᶠ[𝓝 x] g := fun x hx =>
    (hU.eventually_mem hx).mono fun y hy => indicator_of_mem hy g
  have hout : ∀ x ∉ K, G =ᶠ[𝓝 x] fun _ => 0 := fun x hx =>
    (hK.isClosed.isOpen_compl.eventually_mem hx).mono fun y hy => by
      by_cases hyU : y ∈ U
      · rw [show G y = g y from indicator_of_mem hyU g, h0 y hyU hy]
      · exact indicator_of_notMem hyU g
  have hG : ContDiff ℝ 1 G := contDiff_iff_contDiffAt.2 fun x => by
    by_cases hx : x ∈ U
    · exact (hg.contDiffAt (hU.mem_nhds hx)).congr_of_eventuallyEq (hloc x hx)
    · exact contDiffAt_const.congr_of_eventuallyEq (hout x fun h => hx (hKU h))
  have hGs : HasCompactSupport G := HasCompactSupport.intro hK fun x hx => (hout x hx).self_of_nhds
  have heq : U.indicator (fun x => pd i g x) = fun x => fderiv ℝ G x (basisVec i) := by
    funext x
    by_cases hx : x ∈ U
    · rw [indicator_of_mem hx, (hloc x hx).fderiv_eq]; rfl
    · rw [indicator_of_notMem hx, (hout x fun h => hx (hKU h)).fderiv_eq]; simp
  rw [← integral_indicator hU.measurableSet, heq]
  have key := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable (μ := volume)
    (f := fun _ : Space 4 => (1 : ℝ)) (g := G) (v := basisVec i) (by simp)
    (by simpa using (((hG.continuous_fderiv one_ne_zero).clm_apply
      continuous_const).integrable_of_hasCompactSupport (hGs.fderiv_apply ℝ _)))
    (by simpa using hG.continuous.integrable_of_hasCompactSupport hGs)
    (fun _ _ => differentiableAt_const _) fun x _ => hG.differentiable one_ne_zero x
  simpa using key

/-- A continuous function with compact support in `U` is integrable over `U`. -/
theorem integrableOn_of_eq_zero {g : Space 4 → ℝ} {K : Set (Space 4)} (hU : IsOpen U)
    (hK : IsCompact K) (hKU : K ⊆ U) (hg : ContinuousOn g U) (h0 : ∀ x ∈ U, x ∉ K → g x = 0) :
    IntegrableOn g U := by
  rw [← integrable_indicator_iff hU.measurableSet]
  refine (Degree.continuous_indicator_of_eq_zero hU hK.isClosed hKU hg h0
    ).integrable_of_hasCompactSupport (HasCompactSupport.intro hK fun x hx => ?_)
  by_cases hxU : x ∈ U
  · rw [indicator_of_mem hxU, h0 x hxU hx]
  · exact indicator_of_notMem hxU g

/-- The integral of the differential of a three-form with compact support in `U` vanishes. -/
theorem setIntegral_alt4_pd_eq_zero {g : Fin 4 → Fin 4 → Fin 4 → Space 4 → ℝ}
    {K : Set (Space 4)} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hg : ∀ j k l, ContDiffOn ℝ 1 (g j k l) U) (h0 : ∀ j k l, ∀ x ∈ U, x ∉ K → g j k l x = 0) :
    ∫ x in U, alt4 (fun i j k l => pd i (g j k l) x) = 0 := by
  set G : Fin 4 → Fin 4 → Fin 4 → Space 4 → ℝ := fun j k l y =>
    alt3 (fun p q r => g p q r y) j k l
  have hG : ∀ j k l, ContDiffOn ℝ 1 (G j k l) U := fun j k l =>
    (((((hg _ _ _).add (hg _ _ _)).add (hg _ _ _)).sub (hg _ _ _)).sub (hg _ _ _)).sub (hg _ _ _)
  have hG0 : ∀ j k l, ∀ x ∈ U, x ∉ K → G j k l x = 0 := fun j k l x hx hxK => by
    simp [G, alt3, h0 _ _ _ x hx hxK]
  have hpd : ∀ x ∈ U, alt4 (fun i j k l => pd i (g j k l) x) =
      pd 0 (G 1 2 3) x - pd 1 (G 0 2 3) x + pd 2 (G 0 1 3) x - pd 3 (G 0 1 2) x := by
    intro x hx
    have hd : ∀ j k l, DifferentiableAt ℝ (g j k l) x := fun j k l =>
      ((hg j k l).contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero
    have h : ∀ i j k l, pd i (G j k l) x = alt3 (fun p q r => pd i (g p q r) x) j k l := by
      intro i j k l
      simp only [pd, G, alt3]
      rw [fderiv_fun_sub (((((hd _ _ _).fun_add (hd _ _ _)).fun_add (hd _ _ _)).fun_sub
          (hd _ _ _)).fun_sub (hd _ _ _)) (hd _ _ _),
        fderiv_fun_sub ((((hd _ _ _).fun_add (hd _ _ _)).fun_add (hd _ _ _)).fun_sub (hd _ _ _))
          (hd _ _ _),
        fderiv_fun_sub (((hd _ _ _).fun_add (hd _ _ _)).fun_add (hd _ _ _)) (hd _ _ _),
        fderiv_fun_add ((hd _ _ _).fun_add (hd _ _ _)) (hd _ _ _),
        fderiv_fun_add (hd _ _ _) (hd _ _ _)]
      rfl
    simp only [h, alt4]
  have hi : ∀ i j k l, IntegrableOn (fun x => pd i (G j k l) x) U := fun i j k l => by
    refine integrableOn_of_eq_zero hU hK hKU
      ((contDiffOn_pd (n := 0) hU (by simpa using hG j k l) i).continuousOn) fun x hx hxK => ?_
    have : G j k l =ᶠ[𝓝 x] fun _ => 0 :=
      ((hU.eventually_mem hx).and (hK.isClosed.isOpen_compl.eventually_mem hxK)).mono
        fun y hy => hG0 j k l y hy.1 hy.2
    simp [pd, this.fderiv_eq]
  have h3 : ∀ i j k l, ∫ x in U, pd i (G j k l) x = 0 := fun i j k l =>
    setIntegral_pd_eq_zero hU hK hKU (hG j k l) (hG0 j k l) i
  have h01 : IntegrableOn (fun x => pd 0 (G 1 2 3) x - pd 1 (G 0 2 3) x) U :=
    (hi _ _ _ _).sub (hi _ _ _ _)
  have h012 : IntegrableOn
      (fun x => pd 0 (G 1 2 3) x - pd 1 (G 0 2 3) x + pd 2 (G 0 1 3) x) U :=
    h01.add (hi _ _ _ _)
  rw [setIntegral_congr_fun hU.measurableSet hpd, integral_sub h012 (hi _ _ _ _),
    integral_add h01 (hi _ _ _ _), integral_sub (hi _ _ _ _) (hi _ _ _ _)]
  simp only [h3]
  ring

/-- Integration by parts against a cut-off. -/
theorem setIntegral_mul_alt4_pd {g : Fin 4 → Fin 4 → Fin 4 → Space 4 → ℝ}
    (hU : IsOpen U) (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (hχU : tsupport χ ⊆ U)
    (hg : ∀ j k l, ContDiffOn ℝ 1 (g j k l) U) :
    ∫ x in U, χ x * alt4 (fun i j k l => pd i (g j k l) x) =
      -∫ x in U, alt4 (fun i j k l => pd i χ x * g j k l x) := by
  have h0 : ∀ x, x ∉ tsupport χ → χ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
  have hp0 : ∀ i x, x ∉ tsupport χ → pd i χ x = 0 := fun i x hx => by
    have : χ =ᶠ[𝓝 x] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.1 hx
    simp [pd, this.fderiv_eq]
  have hgd : ∀ i j k l, ContinuousOn (fun x => pd i (g j k l) x) U := fun i j k l =>
    (contDiffOn_pd (n := 0) hU (by simpa using hg j k l) i).continuousOn
  have hp : ∀ i, Continuous fun x => pd i χ x := fun i =>
    (hχ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hprod : ∀ x ∈ U, ∀ i j k l, pd i (fun y => χ y * g j k l y) x =
      pd i χ x * g j k l x + χ x * pd i (g j k l) x := fun x hx i j k l =>
    pd_mul (hχ.differentiable (by simp) x)
      (((hg j k l).contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero) i
  have hz := setIntegral_alt4_pd_eq_zero (g := fun j k l y => χ y * g j k l y) hU hχc.isCompact
    hχU (fun j k l => ((hχ.of_le (WithTop.coe_le_coe.2 le_top)).contDiffOn).mul (hg j k l))
    fun j k l x _ hx => by simp [h0 x hx]
  rw [eq_neg_iff_add_eq_zero, ← hz, ← integral_add]
  · refine setIntegral_congr_fun hU.measurableSet fun x hx => ?_
    rw [← alt4_const_mul, ← alt4_add]
    simp only [hprod x hx]
    congr 1
    funext i j k l
    ring
  · refine integrableOn_of_eq_zero hU hχc.isCompact hχU ?_ fun x _ hx => by simp [h0 x hx]
    have := hχ.continuous
    simp only [alt4, alt3]
    fun_prop
  · refine integrableOn_of_eq_zero hU hχc.isCompact hχU ?_ fun x _ hx => by
      simp [alt4, alt3, hp0 _ x hx]
    have := fun j k l => (hg j k l).continuousOn
    simp only [alt4, alt3]
    fun_prop

/-- The pairing with the cubic form only depends on the cut-off up to compact support. -/
theorem setIntegral_cubicPairing_eq_zero (hτ : ∀ x y, τ (x * y) = τ (y * x)) (hW : IsOpen W)
    (hu : ContDiffOn ℝ ∞ u W) (huu : ∀ x ∈ W, u x ∈ unitary 𝔹) (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hχW : tsupport χ ⊆ W) :
    ∫ x in W, cubicPairing τ χ u x = 0 := by
  have hρ : ∀ j, ContDiffOn ℝ 1 (fun y => rightDeriv u j y) W := fun j =>
    (contDiffOn_rightDeriv hW hu j).of_le (WithTop.coe_le_coe.2 le_top)
  have hmain := setIntegral_mul_alt4_pd (g := fun j k l y =>
    τ (rightDeriv u j y * rightDeriv u k y * rightDeriv u l y)) hW hχ hχc hχW
    fun j k l => τ.contDiff.comp_contDiffOn (((hρ j).mul (hρ k)).mul (hρ l))
  rw [← neg_eq_zero]
  refine hmain.symm.trans (setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_)
  rw [alt4_pd_cube τ hW hu huu hτ hx, mul_zero]

omit [StarRing 𝔹] [ContinuousStar 𝔹] [StarModule ℝ 𝔹] in
/-- The pairing of a cut-off with the Chern–Simons form. -/
theorem setIntegral_mul_pontryagin (hτ : ∀ x y, τ (x * y) = τ (y * x)) (hU : IsOpen U)
    (ha : ∀ i, ContDiffOn ℝ ∞ (a i) U) (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχU : tsupport χ ⊆ U) :
    ∫ x in U, χ x * pontryagin τ a x =
      -∫ x in U, alt4 (fun i j k l => pd i χ x * csTerm τ a x j k l) := by
  rw [← setIntegral_mul_alt4_pd hU hχ hχc hχU fun j k l =>
    (contDiffOn_csTerm τ hU ha j k l).of_le (WithTop.coe_le_coe.2 le_top)]
  exact setIntegral_congr_fun hU.measurableSet fun x hx => by rw [pontryagin_eq τ hτ hU ha hx]

/-- **The pairing with the Chern–Simons form of a transform.**  On the set where `b` is the
transform of `a` by `u` the two pairings differ by a third of the cubic pairing of `u`. -/
theorem setIntegral_csPairing_gaugeAct (hτ : ∀ x y, τ (x * y) = τ (y * x)) (hW : IsOpen W)
    (ha : ∀ i, ContDiffOn ℝ ∞ (a i) W) (hu : ContDiffOn ℝ ∞ u W)
    (huu : ∀ x ∈ W, u x ∈ unitary 𝔹) (hab : ∀ i, ∀ y ∈ W, b i y = gaugeAct u a i y)
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (hdχ : tsupport (fderiv ℝ χ) ⊆ W) :
    ∫ x in W, alt4 (fun i j k l => pd i χ x * csTerm τ b x j k l) =
      (∫ x in W, alt4 (fun i j k l => pd i χ x * csTerm τ a x j k l)) -
        1 / 3 * ∫ x in W, cubicPairing τ χ u x := by
  set K := tsupport (fderiv ℝ χ)
  have hK : IsCompact K := hχc.isCompact.of_isClosed_subset (isClosed_tsupport _)
    (tsupport_fderiv_subset ℝ)
  have hp0 : ∀ i x, x ∉ K → pd i χ x = 0 := fun i x hx => by
    simp [pd, image_eq_zero_of_notMem_tsupport hx]
  set mix : Fin 4 → Fin 4 → Space 4 → ℝ := fun k l y => τ (rightDeriv u k y * a l y)
  have hmix : ∀ k l, ContDiffOn ℝ ∞ (mix k l) W := fun k l =>
    τ.contDiff.comp_contDiffOn ((contDiffOn_rightDeriv hW hu k).mul (ha l))
  have hpdχ : ∀ i, ContDiff ℝ ∞ fun x => pd i χ x := fun i =>
    (hχ.fderiv_right le_rfl).clm_apply contDiff_const
  have hsup : ∀ i, ∀ x ∈ W, x ∉ K → pd i χ x = 0 := fun i x _ hx => hp0 i x hx
  -- the exact part integrates to zero
  have hexact : ∫ x in W, alt4 (fun i j k l => pd i χ x * pd j (mix k l) x) = 0 := by
    have h := setIntegral_alt4_pd_eq_zero
      (g := fun i k l y => pd i χ y * mix k l y) hW hK hdχ
      (fun i k l => ((hpdχ i).contDiffOn.mul (hmix k l)).of_le (WithTop.coe_le_coe.2 le_top))
      fun i k l x hx hxK => by simp [hp0 i x hxK]
    rw [← neg_eq_zero, ← integral_neg, ← h]
    refine setIntegral_congr_fun hW.measurableSet fun x hx => ?_
    have hd : ∀ j i k l, pd j (fun y => pd i χ y * mix k l y) x =
        pd j (fun y => pd i χ y) x * mix k l x + pd i χ x * pd j (mix k l) x := fun j i k l =>
      pd_mul ((hpdχ i).differentiable (by simp) x)
        (((hmix k l).contDiffAt (hW.mem_nhds hx)).differentiableAt (by simp)) j
    have hs : ∀ i j, pd j (fun y => pd i χ y) x = pd i (fun y => pd j χ y) x := fun i j =>
      pd_pd_comm (hχ.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top)) j i
    simp only [alt4, alt3, hd, hs 0 1, hs 0 2, hs 0 3, hs 1 2, hs 1 3, hs 2 3]
    ring
  have hpt : ∀ x ∈ W,
      alt4 (fun i j k l => pd i χ x * csTerm τ b x j k l) =
      (alt4 (fun i j k l => pd i χ x * csTerm τ a x j k l) - 1 / 3 * cubicPairing τ χ u x) -
        alt4 (fun i j k l => pd i χ x * pd j (mix k l) x) := by
    intro x hx
    have h := alt3_csTerm_gaugeAct τ hW hu huu hτ ha hab hx
    have e : ∀ (c : ℝ) (G : Fin 4 → Fin 4 → Fin 4 → ℝ) p q r,
        alt3 (fun j k l => c * G j k l) p q r = c * alt3 G p q r := fun c G p q r => by
      simp only [alt3]; ring
    simp only [alt4, cubicPairing, e, h]
    simp only [alt3, mix]
    ring
  have hca : IntegrableOn (fun x => alt4 fun i j k l => pd i χ x * csTerm τ a x j k l) W := by
    refine integrableOn_of_eq_zero hW hK hdχ ?_ fun x _ hx => by simp [alt4, alt3, hp0 _ x hx]
    have := fun i => (hpdχ i).continuous
    have := fun j k l => ((contDiffOn_csTerm τ hW ha j k l)).continuousOn
    simp only [alt4, alt3]
    fun_prop
  have hcu : IntegrableOn (fun x => cubicPairing τ χ u x) W := by
    refine integrableOn_of_eq_zero hW hK hdχ ?_ fun x _ hx => by
      simp [cubicPairing, alt4, alt3, hp0 _ x hx]
    have := fun i => (hpdχ i).continuous
    have hρc := fun i => (contDiffOn_rightDeriv hW hu i).continuousOn
    have := fun j k l => τ.continuous.comp_continuousOn (((hρc j).mul (hρc k)).mul (hρc l))
    simp only [Function.comp_def] at this
    simp only [cubicPairing, alt4, alt3]
    fun_prop
  have hcm : IntegrableOn (fun x => alt4 fun i j k l => pd i χ x * pd j (mix k l) x) W := by
    refine integrableOn_of_eq_zero hW hK hdχ ?_ fun x _ hx => by simp [alt4, alt3, hp0 _ x hx]
    have := fun i => (hpdχ i).continuous
    have := fun j k l =>
      (contDiffOn_pd (n := 0) hW ((hmix k l).of_le (by simp)) j).continuousOn
    simp only [alt4, alt3]
    fun_prop
  have hcau : IntegrableOn (fun x => alt4 (fun i j k l => pd i χ x * csTerm τ a x j k l) -
      1 / 3 * cubicPairing τ χ u x) W := hca.sub (hcu.const_mul _)
  rw [setIntegral_congr_fun hW.measurableSet hpt, integral_sub hcau hcm,
    integral_sub hca (hcu.const_mul _), hexact, integral_const_mul]
  ring

/-- **Gauge equivalent forms.**  If `b` is the transform of `a` by `u` on `W`, and the derivative
of the cut-off has its support in `W`, then the integrals of the second Chern forms against the
cut-off differ by a third of the pairing of the cut-off with the cubic form of `u`. -/
theorem setIntegral_pontryagin_sub (hτ : ∀ x y, τ (x * y) = τ (y * x)) (hU : IsOpen U)
    (hW : IsOpen W) (hWU : W ⊆ U) (ha : ∀ i, ContDiffOn ℝ ∞ (a i) U)
    (hb : ∀ i, ContDiffOn ℝ ∞ (b i) U) (hu : ContDiffOn ℝ ∞ u W)
    (huu : ∀ x ∈ W, u x ∈ unitary 𝔹) (hab : ∀ i, ∀ y ∈ W, b i y = gaugeAct u a i y)
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (hχU : tsupport χ ⊆ U)
    (hdχ : tsupport (fderiv ℝ χ) ⊆ W) :
    (∫ x in U, χ x * pontryagin τ b x) - ∫ x in U, χ x * pontryagin τ a x =
      1 / 3 * ∫ x in W, cubicPairing τ χ u x := by
  rw [setIntegral_mul_pontryagin τ hτ hU hb hχ hχc hχU,
    setIntegral_mul_pontryagin τ hτ hU ha hχ hχc hχU]
  set K := tsupport (fderiv ℝ χ)
  have hp0 : ∀ i x, x ∉ K → pd i χ x = 0 := fun i x hx => by
    simp [pd, image_eq_zero_of_notMem_tsupport hx]
  have hrestrict : ∀ G : Space 4 → Fin 4 → Fin 4 → Fin 4 → ℝ,
      ∫ x in U, alt4 (fun i j k l => pd i χ x * G x j k l) =
        ∫ x in W, alt4 (fun i j k l => pd i χ x * G x j k l) := fun G =>
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hU.measurableSet hWU fun x hx => by
      simp [alt4, alt3, hp0 _ x fun h => hx.2 (hdχ h)]
  rw [hrestrict, hrestrict, setIntegral_csPairing_gaugeAct τ hτ hW (fun i => (ha i).mono hWU)
    hu huu hab hχ hχc hdχ]
  ring

end Gauge.EnergyQuantization
