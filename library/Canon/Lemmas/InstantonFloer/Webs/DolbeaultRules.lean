/-
Rules for the covariant derivatives of 1-forms turned by an almost complex structure.
-/
import Canon.Lemmas.GaugeAnalysis.ComplexFramingSign.ComplexField
import Canon.Lemmas.GaugeAnalysis.ComplexFramingSign.KaehlerAlgebra
import Canon.Lemmas.GaugeAnalysis.WebElliptic.PartialDerivative
import Canon.Lemmas.InstantonFloer.Webs.Dolbeault

/-!
# The operator `∂̄_B + ∂̄_B*` in one chart

For a 1-form `u` and an almost complex structure `J` in a chart of dimension four the exterior
derivative of `u ∘ J` and the adjoint `d_B* (u ∘ J)` are expressed by the covariant derivatives of
the components of `u`, up to terms without derivatives of `u`.

## Main results

* `InstantonWeb.Dolbeault.derivOne_rotate`: the exterior derivative of `u ∘ J`.
* `InstantonWeb.Dolbeault.map_derivAdjoint_rotate`: the adjoint at `u ∘ J`.
* `InstantonWeb.Dolbeault.matrixOf_realOperator`: the 2-form part of `∂̄_B + ∂̄_B*`.
-/

open Filter Matrix Topology

noncomputable section

namespace InstantonWeb.Dolbeault

open GaugeAnalysis GaugeAnalysis.FourComplex GaugeAnalysis.ComplexField

/-- The covariant derivative of a combination of fields with functions as coefficients. -/
theorem derivZero_sum_smul {n : ℕ} {ι : Type*} [Fintype ι] {B : Coord n → Fin n → End3}
    {c : ι → Coord n → ℝ} {f : ι → Coord n → End3} {z : Coord n}
    (hc : ∀ k, DifferentiableAt ℝ (c k) z) (hf : ∀ k, DifferentiableAt ℝ (f k) z) (μ : Fin n) :
    derivZero B (fun y => ∑ k, c k y • f k y) z μ =
      ∑ k, (pderiv μ (c k) z • f k z + c k z • derivZero B (f k) z μ) := by
  have hs : ∀ k, c k z • (B z μ * f k z - f k z * B z μ) =
      B z μ * (c k z • f k z) - c k z • f k z * B z μ := fun k => by
    rw [mul_smul_end3, smul_mul_end3, smul_sub_end3]
  simp only [derivZero]
  rw [pderiv_sum fun k => (hc k).fun_smul (hf k), Finset.mul_sum, Finset.sum_mul,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [pderiv_smul (hc k) (hf k), smul_add, hs, add_assoc]

/-- The exterior derivative in terms of the covariant derivatives of the components. -/
theorem derivOne_eq {n : ℕ} (B b : Coord n → Fin n → End3) (z : Coord n) (μ ν : Fin n) :
    derivOne B b z μ ν = derivZero B (fun y => b y ν) z μ - derivZero B (fun y => b y μ) z ν := by
  simp only [derivOne, derivZero]
  abel

/-- The adjoint in terms of the covariant derivatives of the raised components. -/
theorem derivAdjoint_eq {n : ℕ} (G : Coord n → Matrix (Fin n) (Fin n) ℝ)
    (B b : Coord n → Fin n → End3) (z : Coord n) :
    derivAdjoint G B b z = -((√(G z).det)⁻¹ • ∑ μ, derivZero B
      (fun y => √(G y).det • ∑ ν, (G y)⁻¹ μ ν • b y ν) z μ) :=
  rfl

/-- The covariant derivative of the negative of a function. -/
theorem derivZero_neg {n : ℕ} (B : Coord n → Fin n → End3) (f : Coord n → End3) (z : Coord n)
    (μ : Fin n) : derivZero B (fun y => -f y) z μ = -derivZero B f z μ := by
  have h : pderiv μ (fun y => -f y) z = -pderiv μ f z := by
    simp only [pderiv, fderiv_fun_neg]
    rfl
  simp only [derivZero, h, mul_neg_end3, neg_mul_end3]
  abel

/-- The exterior derivative of the negative of a 1-form. -/
theorem derivOne_neg {n : ℕ} (B b : Coord n → Fin n → End3) : derivOne B (-b) = -derivOne B b := by
  funext z μ ν
  simp only [derivOne_eq, Pi.neg_apply, derivZero_neg]
  abel

/-- The adjoint of the covariant derivative at the negative of a 1-form. -/
theorem derivAdjoint_neg {n : ℕ} (G : Coord n → Matrix (Fin n) (Fin n) ℝ)
    (B b : Coord n → Fin n → End3) : derivAdjoint G B (-b) = -derivAdjoint G B b := by
  funext z
  refine end3_ext fun c => ?_
  simp [derivAdjoint_eq, derivZero_neg]

/-- The exterior derivative depends on the 1-form near the point only. -/
theorem derivOne_congr {n : ℕ} {B b b' : Coord n → Fin n → End3} {z : Coord n}
    (h : b =ᶠ[𝓝 z] b') : derivOne B b z = derivOne B b' z := by
  have h' : ∀ μ ν, pderiv μ (fun y => b y ν) z = pderiv μ (fun y => b' y ν) z := fun μ ν =>
    pderiv_congr (h.mono fun y hy => congrFun hy ν)
  funext μ ν
  simp only [derivOne, h', h.eq_of_nhds]

/-- The adjoint of the covariant derivative depends on the 1-form near the point only. -/
theorem derivAdjoint_congr {n : ℕ} {G : Coord n → Matrix (Fin n) (Fin n) ℝ}
    {B b b' : Coord n → Fin n → End3} {z : Coord n} (h : b =ᶠ[𝓝 z] b') :
    derivAdjoint G B b z = derivAdjoint G B b' z := by
  have h' : ∀ μ, derivZero B (fun y => √(G y).det • ∑ ν, (G y)⁻¹ μ ν • b y ν) z μ =
      derivZero B (fun y => √(G y).det • ∑ ν, (G y)⁻¹ μ ν • b' y ν) z μ := fun μ =>
    covAt_congr (h.mono fun y hy => by simp only [hy])
  simp only [derivAdjoint_eq, h']

variable {G J : Coord 4 → Matrix (Fin 4) (Fin 4) ℝ} {B u : Coord 4 → Fin 4 → End3} {z : Coord 4}

/-- The exterior derivative of `u ∘ J`. -/
theorem derivOne_rotate (hJ : ∀ μ ν, DifferentiableAt ℝ (fun y => J y μ ν) z)
    (hu : ∀ μ, DifferentiableAt ℝ (fun y => u y μ) z) (μ ν : Fin 4) :
    derivOne B (rotate J u) z μ ν =
      (∑ ρ, J z ρ ν • derivZero B (fun y => u y ρ) z μ -
        ∑ ρ, J z ρ μ • derivZero B (fun y => u y ρ) z ν) +
      ∑ ρ, (pderiv μ (fun y => J y ρ ν) z - pderiv ν (fun y => J y ρ μ) z) • u z ρ := by
  have h : ∀ μ ν, derivZero B (fun y => rotate J u y ν) z μ =
      ∑ ρ, (pderiv μ (fun y => J y ρ ν) z • u z ρ + J z ρ ν • derivZero B (fun y => u y ρ) z μ) :=
    fun μ ν => derivZero_sum_smul (c := fun ρ y => J y ρ ν) (f := fun ρ y => u y ρ)
      (fun ρ => hJ ρ ν) hu μ
  rw [derivOne_eq, h, h]
  refine end3_ext fun c => ?_
  simp only [Finset.sum_add_distrib, map_sub, map_add, map_sum, map_smul, smul_eq_mul, sub_mul,
    Finset.sum_sub_distrib]
  ring

variable (G J) in
/-- The raised components of the Kähler form, times the density of the volume. -/
def kaehlerDensity (μ ρ : Fin 4) (y : Coord 4) : ℝ :=
  √(G y).det * ((G y)⁻¹ * (J y)ᵀ) μ ρ

/-- The adjoint of the covariant derivative at `u ∘ J` is, up to a term of order zero, minus twice
the contraction of `d_B u` with the Kähler form. -/
theorem map_derivAdjoint_rotate (hJ : ∀ μ ν, DifferentiableAt ℝ (fun y => J y μ ν) z)
    (hd : DifferentiableAt ℝ (fun y => √(G y).det) z)
    (hG : ∀ μ ν, DifferentiableAt ℝ (fun y => (G y)⁻¹ μ ν) z)
    (hu : ∀ μ, DifferentiableAt ℝ (fun y => u y μ) z) (hpos : 0 < (G z).det)
    (hsymm : ((G z)⁻¹)ᵀ = (G z)⁻¹) (hK : J z * (G z)⁻¹ = -((G z)⁻¹ * (J z)ᵀ))
    (c : End3 →ₗ[ℝ] ℝ) :
    c (derivAdjoint G B (rotate J u) z) =
      2 * valueFst (G z) (J z) (Matrix.of fun μ ν => c (derivOne B u z μ ν)) -
        (√(G z).det)⁻¹ * ∑ μ, ∑ ρ, pderiv μ (kaehlerDensity G J μ ρ) z * c (u z ρ) := by
  have hw : ∀ μ ρ, DifferentiableAt ℝ (kaehlerDensity G J μ ρ) z := fun μ ρ => by
    change DifferentiableAt ℝ (fun y => √(G y).det * ((G y)⁻¹ * (J y)ᵀ) μ ρ) z
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact hd.fun_mul (DifferentiableAt.fun_sum fun ν _ => (hG μ ν).fun_mul (hJ ρ ν))
  have he : ∀ μ, (fun y => √(G y).det • ∑ ν, (G y)⁻¹ μ ν • rotate J u y ν) =
      fun y => ∑ ρ, kaehlerDensity G J μ ρ y • u y ρ := fun μ => by
    funext y
    refine end3_ext fun c => ?_
    simp only [rotate, kaehlerDensity, Matrix.mul_apply, Matrix.transpose_apply, map_smul, map_sum,
      smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  set N : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun μ ν => c (derivZero B (fun y => u y ν) z μ)
    with hN
  have hD : (Matrix.of fun μ ν => c (derivOne B u z μ ν)) = N - Nᵀ := by
    ext μ ν
    simp [hN, derivOne_eq]
  have h1 : derivAdjoint G B (rotate J u) z = -((√(G z).det)⁻¹ • ∑ μ, derivZero B
      (fun y => √(G y).det • ∑ ν, (G y)⁻¹ μ ν • rotate J u y ν) z μ) := rfl
  have h2 : ((G z)⁻¹ * (N * J z)ᵀ).trace = ∑ μ, ∑ ρ, ((G z)⁻¹ * (J z)ᵀ) μ ρ * N μ ρ := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring
  have h3 : (√(G z).det)⁻¹ * ∑ μ, ∑ ρ, kaehlerDensity G J μ ρ z * N μ ρ =
      ∑ μ, ∑ ρ, ((G z)⁻¹ * (J z)ᵀ) μ ρ * N μ ρ := by
    simp only [kaehlerDensity, mul_assoc, ← Finset.mul_sum]
    rw [← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.2 hpos).ne', one_mul]
  rw [hD, two_mul_valueFst hsymm hK, h2, ← h3, h1]
  simp only [he, derivZero_sum_smul (fun ρ => hw _ ρ) hu, map_neg, map_smul, map_sum, map_add,
    smul_eq_mul, Finset.sum_add_distrib, mul_add, hN, Matrix.of_apply]
  ring

/-- The real matrix of a 2-form at a point, read by a functional on the coefficients. -/
def matrixOf (c : End3 →ₗ[ℝ] ℝ) (β : Fin 4 → Fin 4 → End3) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun μ ν => c (β μ ν)

/-- The real part of the part of type `(0, 2)`, read by a functional. -/
theorem matrixOf_antiTwo (c : End3 →ₗ[ℝ] ℝ) (J : Coord 4 → Matrix (Fin 4) (Fin 4) ℝ)
    (a : (Coord 4 → Fin 4 → Fin 4 → End3) × (Coord 4 → Fin 4 → Fin 4 → End3)) (z : Coord 4) :
    matrixOf c ((antiTwo J a).1 z) = (4 : ℝ)⁻¹ • (matrixOf c (a.1 z) -
      (J z)ᵀ * matrixOf c (a.2 z) - matrixOf c (a.2 z) * J z -
        (J z)ᵀ * matrixOf c (a.1 z) * J z) := by
  ext μ ν
  simp [matrixOf, antiTwo, timesI, rotateLeft, rotateRight, Matrix.mul_apply, Fin.sum_univ_four]
  ring

/-- The 2-form part of `∂̄_B + ∂̄_B*`, read by a functional. -/
theorem matrixOf_realOperator (c : End3 →ₗ[ℝ] ℝ) (G J : Coord 4 → Matrix (Fin 4) (Fin 4) ℝ)
    (B u : Coord 4 → Fin 4 → End3) (z : Coord 4) :
    matrixOf c ((realOperator G J B u).2 z) =
      (2 : ℝ)⁻¹ • (matrixOf c (derivOne B u z) - (J z)ᵀ * matrixOf c (derivOne B (rotate J u) z) -
        matrixOf c (derivOne B (rotate J u) z) * J z - (J z)ᵀ * matrixOf c (derivOne B u z) * J z) -
      c (derivAdjoint G B (rotate J u) z) • ((J z)ᵀ * G z) := by
  have h : matrixOf c ((realOperator G J B u).2 z) =
      (2 : ℝ) • matrixOf c ((dbarOne J B (ofReal J u)).1 z) -
        c (derivAdjoint G B (rotate J u) z) • ((J z)ᵀ * G z) := by
    ext μ ν
    simp [matrixOf, realOperator, toReal, dbarAdjoint, ofReal, mul_comm]
  rw [h, dbarOne, matrixOf_antiTwo, smul_smul]
  norm_num [ofReal]

end InstantonWeb.Dolbeault

end
