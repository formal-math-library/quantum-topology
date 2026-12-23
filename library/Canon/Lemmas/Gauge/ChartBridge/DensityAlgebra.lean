/-
The pointwise algebra of the energy density of a two-form in coordinates.
-/
import Canon.Lemmas.Gauge.CurvatureEstimates.AntiSelfDual
import Canon.Lemmas.Gauge.CurvatureEstimates.SpecialUnitary
import Canon.Lemmas.Gauge.EnergyQuantization.ChernSimons
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The energy density in coordinates

For a bilinear form `F` on an inner product space the sum of the squares of its values on an
orthonormal basis is `∑ G p r * G q s * ⟨F (d p, d q), F (d r, d s)⟩` in any basis `d`, with `G` the
inverse of its Gram matrix.  When `F` is anti-self-dual in four dimensions, half of it times the
volume density is the density of `tr (F ∧ F)`: the identity between the energy and the second
Chern number of an anti-self-dual connection.

## Main definitions

* `Gauge.ChartBridge.frobForm`: the real inner product of complex matrices entry by entry.

## Main results

* `Gauge.ChartBridge.sum_orthonormal_eq_sum_gram`: the change of basis.
* `Gauge.ChartBridge.sum_norm_sq_le_gram_mul`: the density controls the squares of the
  coordinates.
* `Gauge.ChartBridge.density_mul_eq_of_antiSelfDual`: anti-self-dual densities.
-/

open Finset Gauge.CurvatureEstimates Gauge.EnergyQuantization
open scoped RealInnerProductSpace

noncomputable section

namespace Gauge.ChartBridge

variable {W : Type*} [AddCommGroup W] [Module ℝ W]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- In a basis `d` whose Gram matrix has the inverse `G` the vectors of an orthonormal basis have
coefficients `P` with `Pᵀ P = G`. -/
theorem exists_coeff_of_gram [DecidableEq ι] [FiniteDimensional ℝ V] (b : OrthonormalBasis κ ℝ V)
    {d : ι → V} (hcard : Fintype.card ι = Module.finrank ℝ V) {G : ι → ι → ℝ}
    (hsymm : ∀ i j, G i j = G j i)
    (hGH : ∀ i k, ∑ j, G i j * ⟪d j, d k⟫ = if i = k then 1 else 0) :
    ∃ P : κ → ι → ℝ, (∀ a, b a = ∑ i, P a i • d i) ∧
      ∀ i j, ∑ a, P a i * P a j = G i j := by
  have hHG : ∀ i k, ∑ j, ⟪d i, d j⟫ * G j k = if k = i then 1 else 0 := fun i k => by
    rw [← hGH k i]
    exact Finset.sum_congr rfl fun j _ => by rw [hsymm j k, real_inner_comm, mul_comm]
  have hcoef : ∀ (c : ι → ℝ) i, ∑ p, G i p * ⟪∑ k, c k • d k, d p⟫ = c i := fun c i => by
    simp only [sum_inner, real_inner_smul_left, Finset.mul_sum]
    rw [Finset.sum_comm]
    have h : ∀ k, ∑ p, G i p * (c k * ⟪d k, d p⟫) = if i = k then c k else 0 := fun k => by
      calc ∑ p, G i p * (c k * ⟪d k, d p⟫) = c k * ∑ p, G i p * ⟪d p, d k⟫ := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun p _ => by rw [real_inner_comm]; ring
        _ = _ := by rw [hGH]; simp
    simp [h]
  have hli : LinearIndependent ℝ d := Fintype.linearIndependent_iff.2 fun c hc i => by
    have h := hcoef c i
    simp [hc] at h
    exact h.symm
  have hspan := hli.span_eq_top_of_card_eq_finrank' hcard
  refine ⟨fun a i => ∑ p, G i p * ⟪b a, d p⟫, fun a => ?_, fun i j => ?_⟩
  · obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1
      (hspan ▸ Submodule.mem_top : b a ∈ Submodule.span ℝ (Set.range d))
    simp only [← hc, hcoef]
  · simp only [Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    have h : ∀ p, ∑ a, ∑ q, G i p * ⟪b a, d p⟫ * (G j q * ⟪b a, d q⟫) =
        G i p * if j = p then 1 else 0 := fun p => by
      rw [Finset.sum_comm]
      calc ∑ q, ∑ a, G i p * ⟪b a, d p⟫ * (G j q * ⟪b a, d q⟫) =
            ∑ q, G i p * G j q * ⟪d p, d q⟫ := Finset.sum_congr rfl fun q _ => by
            rw [← b.sum_inner_mul_inner (d p) (d q), Finset.mul_sum]
            exact Finset.sum_congr rfl fun a _ => by rw [real_inner_comm (d p) (b a)]; ring
        _ = G i p * ∑ q, G j q * ⟪d q, d p⟫ := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun q _ => by rw [real_inner_comm]; ring
        _ = _ := by rw [hGH]
    simp [h]

/-- Expansion of a square of a bilinear form on sums of vectors. -/
theorem apply_apply_sum (B : W →ₗ[ℝ] W →ₗ[ℝ] ℝ) (F : V →ₗ[ℝ] V →ₗ[ℝ] W) (d : ι → V)
    (c c' : ι → ℝ) :
    B (F (∑ i, c i • d i) (∑ i, c' i • d i)) (F (∑ i, c i • d i) (∑ i, c' i • d i)) =
      ∑ p, ∑ q, ∑ r, ∑ s, c p * c r * (c' q * c' s) * B (F (d p) (d q)) (F (d r) (d s)) := by
  have h1 : F (∑ i, c i • d i) (∑ i, c' i • d i) = ∑ p, ∑ q, (c p * c' q) • F (d p) (d q) := by
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum,
      smul_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by rw [mul_comm]
  rw [h1, LinearMap.map_sum₂]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [LinearMap.map_sum₂]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [LinearMap.map_smul₂, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_smul, smul_eq_mul, smul_eq_mul]
  ring

/-- **Change of basis.**  The squares of the values of a bilinear form on an orthonormal basis in
a basis with inverse Gram matrix `G`. -/
theorem sum_orthonormal_eq_sum_gram [DecidableEq ι] [FiniteDimensional ℝ V]
    (B : W →ₗ[ℝ] W →ₗ[ℝ] ℝ) (F : V →ₗ[ℝ] V →ₗ[ℝ] W) (b : OrthonormalBasis κ ℝ V) {d : ι → V}
    (hcard : Fintype.card ι = Module.finrank ℝ V) {G : ι → ι → ℝ}
    (hsymm : ∀ i j, G i j = G j i)
    (hGH : ∀ i k, ∑ j, G i j * ⟪d j, d k⟫ = if i = k then 1 else 0) :
    ∑ a, ∑ a', B (F (b a) (b a')) (F (b a) (b a')) =
      ∑ p, ∑ q, ∑ r, ∑ s, G p r * G q s * B (F (d p) (d q)) (F (d r) (d s)) := by
  obtain ⟨P, hb, hP⟩ := exists_coeff_of_gram b hcard hsymm hGH
  simp only [hb, apply_apply_sum]
  rw [Finset.sum_comm_cycle]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm_cycle]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.sum_comm_cycle]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_comm_cycle]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [← hP, ← hP, Finset.sum_mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun a _ => by rw [Finset.sum_mul]

/-- The squares of the values on any family are at most their squared lengths times the squares
of the values on an orthonormal basis. -/
theorem sum_norm_sq_le_gram_mul {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    (F : V →ₗ[ℝ] V →ₗ[ℝ] U) (b : OrthonormalBasis κ ℝ V) (d : ι → V) :
    ∑ p, ∑ q, ‖F (d p) (d q)‖ ^ 2 ≤
      (∑ p, ⟪d p, d p⟫) ^ 2 * ∑ a, ∑ a', ‖F (b a) (b a')‖ ^ 2 := by
  set S := ∑ a, ∑ a', ‖F (b a) (b a')‖ ^ 2
  have hexp : ∀ x, x = ∑ a, ⟪b a, x⟫ • b a := fun x => (b.sum_repr' x).symm
  have hpt : ∀ x y, ‖F x y‖ ^ 2 ≤ ⟪x, x⟫ * ⟪y, y⟫ * S := by
    intro x y
    have h1 : F x y = ∑ a, ∑ a', (⟪b a, x⟫ * ⟪b a', y⟫) • F (b a) (b a') := by
      conv_lhs => rw [hexp x, hexp y]
      simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum,
        smul_smul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a' _ => by rw [mul_comm]
    have h2 : ‖F x y‖ ≤ ∑ q : κ × κ, |⟪b q.1, x⟫ * ⟪b q.2, y⟫| * ‖F (b q.1) (b q.2)‖ := by
      rw [h1, Fintype.sum_prod_type]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ =>
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun a' _ => by
          rw [norm_smul, Real.norm_eq_abs]))
    refine (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans
      ((Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans (le_of_eq ?_))
    simp only [S, Fintype.sum_prod_type, sq_abs, mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]
    have hsq : ∀ z, ∑ a, ⟪b a, z⟫ ^ 2 = ⟪z, z⟫ := fun z => by
      rw [← b.sum_inner_mul_inner z z]
      exact Finset.sum_congr rfl fun a _ => by rw [pow_two, real_inner_comm z (b a)]
    rw [hsq, hsq]
  refine (Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => hpt _ _).trans (le_of_eq ?_)
  simp only [← Finset.sum_mul, ← Finset.mul_sum, pow_two]

/-- The antisymmetrised sum with the alternating symbol. -/
theorem alt4_eq_sum_alternator (φ : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) :
    alt4 φ = ∑ p, ∑ q, ∑ i, ∑ j, alternator p q i j * φ p q i j := by
  simp [alt4, alt3, alternator, Fin.sum_univ_four]
  ring

/-- **Anti-self-dual densities.**  If the coordinates satisfy the equation of anti-self-duality
then half their squared norm times the volume density is minus the density of `B (F ∧ F)`. -/
theorem density_mul_eq_of_antiSelfDual (B : W →ₗ[ℝ] W →ₗ[ℝ] ℝ) {G : Fin 4 → Fin 4 → ℝ} {ρ : ℝ}
    {T : Fin 4 → Fin 4 → W}
    (hT : ∀ p q, ρ • ∑ r, ∑ s, (G p r * G q s) • T r s = -dualForm T p q) :
    ρ * (2⁻¹ * ∑ p, ∑ q, ∑ r, ∑ s, G p r * G q s * B (T p q) (T r s)) =
      4⁻¹ * alt4 fun i j k l => -B (T i j) (T k l) := by
  have h : ∀ p q, ρ * ∑ r, ∑ s, G p r * G q s * B (T p q) (T r s) =
      ∑ i, ∑ j, alternator p q i j / 2 * -B (T p q) (T i j) := fun p q => by
    have h' := congrArg (B (T p q)) (hT p q)
    simp only [map_smul, map_sum, map_neg, smul_eq_mul, dualForm] at h'
    rw [h', ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [alt4_eq_sum_alternator, ← mul_assoc, mul_comm ρ, mul_assoc, Finset.mul_sum (a := ρ),
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum (a := ρ), Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [h, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-! ### Matrices -/

variable {N : ℕ}

/-- The real inner product of complex matrices entry by entry, `Re tr (X⋆ Y)`. -/
def frobForm :
    Matrix (Fin N) (Fin N) ℂ →ₗ[ℝ] Matrix (Fin N) (Fin N) ℂ →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun X Y => (Matrix.trace (star X * Y)).re)
    (fun X X' Y => by simp [add_mul])
    (fun c X Y => by simp)
    (fun X Y Y' => by simp [mul_add])
    (fun c X Y => by simp)

/-- The square of a matrix is the sum of the squares of the absolute values of its entries. -/
theorem frobForm_self (X : Matrix (Fin N) (Fin N) ℂ) :
    frobForm X X = ∑ p, ∑ q, ‖X p q‖ ^ 2 := by
  rw [Finset.sum_comm]
  simp [frobForm, Matrix.trace, Matrix.mul_apply, Matrix.star_apply, Complex.sq_norm,
    Complex.normSq_apply]

/-- Against a skew-Hermitian matrix the inner product is minus the trace of the product. -/
theorem frobForm_of_skew {X : Matrix (Fin N) (Fin N) ℂ} (hX : star X = -X)
    (Y : Matrix (Fin N) (Fin N) ℂ) : frobForm X Y = -(Matrix.trace (X * Y)).re := by
  simp [frobForm, hX]

/-- On matrices of coordinates the inner product is twice that of the coordinates. -/
theorem frobForm_su2Matrix (u v : Space 3) : frobForm (su2Matrix u) (su2Matrix v) = 2 * ⟪u, v⟫ := by
  rw [frobForm_of_skew (star_su2Matrix u), re_trace_su2Matrix_mul]
  ring

end Gauge.ChartBridge

end
