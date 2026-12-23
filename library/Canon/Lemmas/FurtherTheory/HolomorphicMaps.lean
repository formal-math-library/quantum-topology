/-
Examples of maps between the complex points of algebras: affine spaces, a torus and a cusp.
-/
import Canon.Lemmas.AlgebraicGeometry.ExponentialFlow.Points
import Canon.Lemmas.FurtherTheory.HolomorphicPoints
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Maps of complex points

Bijections between the complex points of some algebras, for examples and counterexamples: the map
`(z, w) ↦ (z, w + eᶻ)` of the plane, the maps `(y, k) ↦ (y, eᵗʸ k)` of the product of a line and a
punctured line, complex conjugation of the line, and the map `t ↦ (t², t³)` from the line onto the
cuspidal cubic.

## Main definitions

* `FurtherTheory.HolomorphicMaps.affinePoints ι`, `FurtherTheory.HolomorphicMaps.linePoints`: the
  complex points of a polynomial ring are those of an affine space.
* `FurtherTheory.HolomorphicMaps.affineMap F`: a bijection of affine spaces on the points.
* `FurtherTheory.HolomorphicMaps.torusMap t`: the map `(y, k) ↦ (y, eᵗʸ k)`.

## Main results

* `FurtherTheory.HolomorphicMaps.holomorphic_affine_iff`,
  `FurtherTheory.HolomorphicMaps.holomorphic_line_iff`: maps of affine spaces have holomorphic
  coordinates exactly when they are analytic.
* `FurtherTheory.HolomorphicMaps.bijective_comp_cusp`, `FurtherTheory.HolomorphicMaps.cusp_not_mem`:
  the map `t ↦ (t², t³)` onto the cuspidal cubic is bijective with an inverse that is not
  holomorphic.
-/

noncomputable section

open Algebra Polynomial

namespace FurtherTheory.HolomorphicMaps

/-! ### Affine spaces -/

section AffineSpace

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- The complex points of a polynomial ring are the points of affine space. -/
def affinePoints (ι : Type*) : (ι → ℂ) ≃ (MvPolynomial ι ℂ →ₐ[ℂ] ℂ) where
  toFun z := MvPolynomial.aeval z
  invFun χ i := χ (MvPolynomial.X i)
  left_inv z := funext fun i => MvPolynomial.aeval_X z i
  right_inv _ := MvPolynomial.algHom_ext fun i => MvPolynomial.aeval_X _ i

/-- On affine space the holomorphic functions are the functions that are analytic everywhere. -/
theorem mem_affine_iff (f : (MvPolynomial ι ℂ →ₐ[ℂ] ℂ) → ℂ) :
    f ∈ holomorphicFunctions (MvPolynomial ι ℂ) ↔
      AnalyticOnNhd ℂ (fun z => f (affinePoints ι z)) Set.univ := by
  have hX : ∀ z : ι → ℂ, (fun i => affinePoints ι z (MvPolynomial.X i)) = z :=
    (affinePoints ι).left_inv
  constructor
  · intro hf z _
    obtain ⟨W, g, hW, hmem, hg, hfg⟩ := ExponentialFlow.exists_analytic_of_mem
      (MvPolynomial.adjoin_range_X (σ := ι) (R := ℂ)) hf (affinePoints ι z)
    rw [hX] at hmem
    refine (hg z hmem).congr ?_
    filter_upwards [hW.mem_nhds hmem] with w hw
    have h := hfg (affinePoints ι w) (by rwa [hX])
    rw [hX] at h
    exact h.symm
  · intro hf
    refine ExponentialFlow.mem_holomorphicFunctions_of_analytic (a := MvPolynomial.X) fun _ =>
      ⟨Set.univ, _, isOpen_univ, trivial, hf, fun χ _ => ?_⟩
    exact congrArg f ((affinePoints ι).right_inv χ).symm

/-- A bijection of affine spaces as a bijection of the points of the polynomial rings. -/
def affineMap {ι κ : Type*} (F : (ι → ℂ) ≃ (κ → ℂ)) :
    (MvPolynomial ι ℂ →ₐ[ℂ] ℂ) ≃ (MvPolynomial κ ℂ →ₐ[ℂ] ℂ) :=
  ((affinePoints ι).symm.trans F).trans (affinePoints κ)

/-- A map of affine spaces has holomorphic values on the polynomials exactly when it is analytic. -/
theorem holomorphic_affine_iff (F : (ι → ℂ) → (κ → ℂ)) :
    (∀ p, (fun χ => affinePoints κ (F ((affinePoints ι).symm χ)) p) ∈
      holomorphicFunctions (MvPolynomial ι ℂ)) ↔ AnalyticOnNhd ℂ F Set.univ := by
  constructor
  · intro h
    refine AnalyticOnNhd.pi fun k => ((mem_affine_iff _).1 (h (MvPolynomial.X k))).congr
      isOpen_univ fun z _ => ?_
    rw [Equiv.symm_apply_apply]
    exact MvPolynomial.aeval_X _ k
  · intro h
    refine HolomorphicPoints.mem_of_generators MvPolynomial.adjoin_range_X fun k =>
      (mem_affine_iff _).2 ?_
    refine AnalyticOnNhd.congr isOpen_univ (f := fun z => F z k) (fun z hz =>
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : κ => ℂ) k).analyticAt _).comp (h z hz))
      fun z _ => ?_
    rw [Equiv.symm_apply_apply]
    exact (MvPolynomial.aeval_X _ k).symm

/-- The map `(z, w) ↦ (z, w + eᶻ)` of the plane. -/
def shear : (Fin 2 → ℂ) ≃ (Fin 2 → ℂ) where
  toFun z := ![z 0, z 1 + Complex.exp (z 0)]
  invFun z := ![z 0, z 1 - Complex.exp (z 0)]
  left_inv z := by ext i; fin_cases i <;> simp
  right_inv z := by ext i; fin_cases i <;> simp

/-- The map `(z, w) ↦ (z, w + eᶻ)` and its inverse are analytic. -/
theorem analyticOnNhd_shear :
    AnalyticOnNhd ℂ shear Set.univ ∧ AnalyticOnNhd ℂ shear.symm Set.univ := by
  have h0 : ∀ z : Fin 2 → ℂ, AnalyticAt ℂ (fun z : Fin 2 → ℂ => z 0) z := fun z =>
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 0).analyticAt z
  have h1 : ∀ z : Fin 2 → ℂ, AnalyticAt ℂ (fun z : Fin 2 → ℂ => z 1) z := fun z =>
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 => ℂ) 1).analyticAt z
  refine ⟨AnalyticOnNhd.pi fun i => ?_, AnalyticOnNhd.pi fun i => ?_⟩
  · fin_cases i
    · exact fun z _ => h0 z
    · exact fun z _ => (h1 z).add (h0 z).cexp
  · fin_cases i
    · exact fun z _ => h0 z
    · exact fun z _ => (h1 z).sub (h0 z).cexp

/-- The exponential is not a polynomial. -/
theorem exists_eval_ne_exp (p : ℂ[X]) : ∃ z, p.eval z ≠ Complex.exp z := by
  by_contra! hp
  have hconst : p = 1 := by
    refine Polynomial.eq_of_infinite_eval_eq _ _ (Set.infinite_of_injective_forall_mem
      (f := fun n : ℕ => (n : ℂ) * (2 * Real.pi * Complex.I)) (fun m n hmn => ?_) fun n => ?_)
    · exact Nat.cast_injective (mul_right_cancel₀ Complex.two_pi_I_ne_zero hmn)
    · show p.eval _ = _
      rw [hp, Complex.exp_nat_mul_two_pi_mul_I, Polynomial.eval_one]
  have h1 := hp (Real.pi * Complex.I)
  rw [hconst, Complex.exp_pi_mul_I, Polynomial.eval_one] at h1
  norm_num at h1

/-- The second coordinate of `(z, w) ↦ (z, w + eᶻ)` is not the value of a polynomial. -/
theorem exists_ne_of_shear
    {f : (MvPolynomial (Fin 2) ℂ →ₐ[ℂ] ℂ) → (MvPolynomial (Fin 2) ℂ →ₐ[ℂ] ℂ)}
    (hf : ∀ z w, f (MvPolynomial.aeval ![z, w]) = MvPolynomial.aeval ![z, w + Complex.exp z])
    (p : MvPolynomial (Fin 2) ℂ) : ∃ χ, f χ (MvPolynomial.X 1) ≠ χ p := by
  obtain ⟨z, hz⟩ := exists_eval_ne_exp (MvPolynomial.aeval ![X, 0] p)
  refine ⟨MvPolynomial.aeval ![z, 0], fun h => hz ?_⟩
  have h2 : Polynomial.aeval z (MvPolynomial.aeval ![(X : ℂ[X]), 0] p) =
      MvPolynomial.aeval ![z, 0] p := by
    rw [MvPolynomial.comp_aeval_apply]
    refine congrArg (fun v : Fin 2 → ℂ => MvPolynomial.aeval v p) (funext fun i => ?_)
    fin_cases i <;> simp
  rw [← Polynomial.coe_aeval_eq_eval, h2, ← h, hf, MvPolynomial.aeval_X]
  simp

end AffineSpace

/-! ### The product of a line and a punctured line -/

section Torus

open LaurentPolynomial (T)

/-- Generators of the coordinate ring `ℂ[y, k, k⁻¹]`. -/
def torusGenerators : Fin 3 → LaurentPolynomial ℂ[X] :=
  ![LaurentPolynomial.C X, T 1, T (-1)]

/-- They generate the coordinate ring. -/
theorem adjoin_torusGenerators : adjoin ℂ (Set.range torusGenerators) = ⊤ := by
  have hmem : ∀ i, torusGenerators i ∈ adjoin ℂ (Set.range torusGenerators) :=
    fun i => subset_adjoin ⟨i, rfl⟩
  refine Algebra.eq_top_iff.2 fun p => ?_
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => exact add_mem hp hq
  | C_mul_T n a =>
    refine mul_mem ?_ ?_
    · induction a using Polynomial.induction_on' with
      | add p q hp hq => exact map_add LaurentPolynomial.C p q ▸ add_mem hp hq
      | monomial m c =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
        exact mul_mem (algebraMap_mem _ c) (pow_mem (hmem 0) m)
    · obtain ⟨m, rfl | rfl⟩ := n.eq_nat_or_neg
      · simpa [torusGenerators] using pow_mem (hmem 1) m
      · simpa [torusGenerators] using pow_mem (hmem 2) m

/-- The last two generators are inverse to each other. -/
theorem torus_mul_inv (χ : LaurentPolynomial ℂ[X] →ₐ[ℂ] ℂ) : χ (T 1) * χ (T (-1)) = 1 := by
  rw [← map_mul, ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero, map_one]

/-- Two points of the product of a line and a punctured line are equal if their coordinates are. -/
theorem torus_ext {χ χ' : LaurentPolynomial ℂ[X] →ₐ[ℂ] ℂ}
    (h : χ (LaurentPolynomial.C X) = χ' (LaurentPolynomial.C X)) (h' : χ (T 1) = χ' (T 1)) :
    χ = χ' := by
  refine AlgHom.ext_of_adjoin_eq_top adjoin_torusGenerators ?_
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · exact h
  · exact h'
  · refine mul_left_cancel₀ (left_ne_zero_of_mul_eq_one (torus_mul_inv χ))
      ((torus_mul_inv χ).trans ?_)
    rw [h']
    exact (torus_mul_inv χ').symm

/-- The image of a point under the map `(y, k) ↦ (y, eᵗʸ k)`. -/
def torusFun (t : ℂ) (χ : LaurentPolynomial ℂ[X] →ₐ[ℂ] ℂ) : LaurentPolynomial ℂ[X] →ₐ[ℂ] ℂ :=
  { LaurentPolynomial.eval₂ ((χ : LaurentPolynomial ℂ[X] →+* ℂ).comp LaurentPolynomial.C)
      (Units.mk0 (Complex.exp (t * χ (LaurentPolynomial.C X))) (Complex.exp_ne_zero _) *
        ((LaurentPolynomial.isUnit_T 1).map χ).unit) with
    commutes' := fun c => (LaurentPolynomial.eval₂_C _ _ (Polynomial.C c)).trans (χ.commutes c) }

/-- The first coordinate of the image. -/
theorem torusFun_C (t : ℂ) (χ : LaurentPolynomial ℂ[X] →ₐ[ℂ] ℂ) :
    torusFun t χ (LaurentPolynomial.C X) = χ (LaurentPolynomial.C X) :=
  LaurentPolynomial.eval₂_C _ _ X

/-- The second coordinate of the image. -/
theorem torusFun_T (t : ℂ) (χ : LaurentPolynomial ℂ[X] →ₐ[ℂ] ℂ) :
    torusFun t χ (T 1) = Complex.exp (t * χ (LaurentPolynomial.C X)) * χ (T 1) :=
  (LaurentPolynomial.eval₂_T _ _ 1).trans (by rw [zpow_one]; rfl)

/-- The inverse of the second coordinate of the image. -/
theorem torusFun_T_neg (t : ℂ) (χ : LaurentPolynomial ℂ[X] →ₐ[ℂ] ℂ) :
    torusFun t χ (T (-1)) = Complex.exp (-t * χ (LaurentPolynomial.C X)) * χ (T (-1)) := by
  refine mul_left_cancel₀ (left_ne_zero_of_mul_eq_one (torus_mul_inv (torusFun t χ)))
    ((torus_mul_inv _).trans ?_)
  rw [torusFun_T, mul_mul_mul_comm, torus_mul_inv, ← Complex.exp_add]
  simp

/-- The maps for `t` and `-t` are inverse to each other. -/
theorem torusFun_neg (t : ℂ) (χ : LaurentPolynomial ℂ[X] →ₐ[ℂ] ℂ) :
    torusFun (-t) (torusFun t χ) = χ :=
  torus_ext (by rw [torusFun_C, torusFun_C]) (by
    rw [torusFun_T, torusFun_T, torusFun_C, ← mul_assoc, ← Complex.exp_add]
    simp)

/-- The map `(y, k) ↦ (y, eᵗʸ k)` on the points of `ℂ[y, k, k⁻¹]`. -/
def torusMap (t : ℂ) : (LaurentPolynomial ℂ[X] →ₐ[ℂ] ℂ) ≃ (LaurentPolynomial ℂ[X] →ₐ[ℂ] ℂ) where
  toFun := torusFun t
  invFun := torusFun (-t)
  left_inv := torusFun_neg t
  right_inv χ := by simpa using torusFun_neg (-t) χ

/-- The coordinates of the map `(y, k) ↦ (y, eᵗʸ k)` are holomorphic. -/
theorem torusFun_mem (t : ℂ) (p : LaurentPolynomial ℂ[X]) :
    (fun χ => torusFun t χ p) ∈ holomorphicFunctions (LaurentPolynomial ℂ[X]) := by
  have h : ∀ (c : ℂ) (q : LaurentPolynomial ℂ[X]),
      (fun χ : LaurentPolynomial ℂ[X] →ₐ[ℂ] ℂ =>
        Complex.exp (c * χ (LaurentPolynomial.C X)) * χ q) ∈
      holomorphicFunctions (LaurentPolynomial ℂ[X]) := fun c q =>
    mul_mem (HolomorphicPoints.exp_mem c _) (toHolomorphic _ q).2
  refine HolomorphicPoints.mem_of_generators adjoin_torusGenerators (fun i => ?_) p
  fin_cases i
  · exact (funext fun χ => torusFun_C t χ) ▸
      (toHolomorphic _ (LaurentPolynomial.C X : LaurentPolynomial ℂ[X])).2
  · exact (funext fun χ => torusFun_T t χ) ▸ h t (T 1)
  · exact (funext fun χ => torusFun_T_neg t χ) ▸ h (-t) (T (-1))

end Torus

/-! ### The line and the cuspidal cubic -/

section Line

/-- The complex points of the polynomial ring in one variable are the complex numbers. -/
def linePoints : ℂ ≃ (ℂ[X] →ₐ[ℂ] ℂ) where
  toFun z := Polynomial.aeval z
  invFun χ := χ X
  left_inv z := Polynomial.aeval_X z
  right_inv _ := Polynomial.algHom_ext (Polynomial.aeval_X _)

/-- On the line the holomorphic functions are the entire functions. -/
theorem mem_line_iff (f : (ℂ[X] →ₐ[ℂ] ℂ) → ℂ) :
    f ∈ holomorphicFunctions ℂ[X] ↔ Differentiable ℂ fun z => f (linePoints z) := by
  have hX : ∀ z : ℂ, linePoints z X = z := linePoints.left_inv
  constructor
  · intro hf z
    obtain ⟨W, g, hW, hmem, hg, hfg⟩ := ExponentialFlow.exists_analytic_of_mem
      (a := fun _ : Unit => X) (by rw [Set.range_const, Polynomial.adjoin_X]) hf (linePoints z)
    simp only [hX] at hmem hfg
    have hd : DifferentiableAt ℂ (fun w : ℂ => fun _ : Unit => w) z :=
      differentiableAt_pi.2 fun _ => differentiableAt_id
    refine ((hg _ hmem).differentiableAt.comp z hd).congr_of_eventuallyEq ?_
    filter_upwards [hd.continuousAt.preimage_mem_nhds (hW.mem_nhds hmem)] with w hw
    have h := hfg (linePoints w) (by
      simp only [hX]
      exact hw)
    simp only [hX] at h
    exact h
  · intro hf
    refine ExponentialFlow.mem_holomorphicFunctions_of_analytic (a := fun _ : Unit => X) fun _ =>
      ⟨Set.univ, fun v => f (linePoints (v ())), isOpen_univ, trivial, fun v _ =>
        (hf.analyticAt _).comp ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Unit => ℂ)
          ()).analyticAt v), fun χ _ => congrArg f (linePoints.right_inv χ).symm⟩

/-- A map of the line has holomorphic values on the polynomials exactly when it is entire. -/
theorem holomorphic_line_iff (f : (ℂ[X] →ₐ[ℂ] ℂ) → (ℂ[X] →ₐ[ℂ] ℂ)) :
    (∀ p, (fun χ => f χ p) ∈ holomorphicFunctions ℂ[X]) ↔
      Differentiable ℂ fun z => linePoints.symm (f (linePoints z)) :=
  ⟨fun h => (mem_line_iff _).1 (h X), fun h => HolomorphicPoints.mem_of_generators
    (b := fun _ : Unit => X) (by rw [Set.range_const, Polynomial.adjoin_X]) fun _ =>
      (mem_line_iff _).2 h⟩

/-- Complex conjugation of the line is not holomorphic. -/
theorem conj_not_mem {f : (ℂ[X] →ₐ[ℂ] ℂ) → (ℂ[X] →ₐ[ℂ] ℂ)}
    (hf : ∀ z, f (Polynomial.aeval z) = Polynomial.aeval (starRingEnd ℂ z)) :
    (fun χ => f χ X) ∉ holomorphicFunctions ℂ[X] := by
  intro h
  have hd := (mem_line_iff _).1 h
  have hz : (fun z => f (linePoints z) X) = starRingEnd ℂ := funext fun z =>
    (DFunLike.congr_fun (hf z) X).trans (Polynomial.aeval_X _)
  rw [hz] at hd
  have hL := ((hd 0).hasFDerivAt.restrictScalars ℝ).unique Complex.conjCLE.hasFDerivAt
  have h1 := DFunLike.congr_fun hL 1
  have hI := DFunLike.congr_fun hL Complex.I
  simp only [ContinuousLinearMap.coe_restrictScalars', ContinuousLinearEquiv.coe_coe,
    Complex.conjCLE_apply, map_one, Complex.conj_I] at h1 hI
  have h2 := (fderiv ℂ (starRingEnd ℂ) 0).map_smul Complex.I 1
  rw [smul_eq_mul, mul_one, hI, h1, smul_eq_mul, mul_one] at h2
  have h3 := congrArg Complex.im h2
  norm_num at h3

/-- The coordinate ring of the cuspidal cubic `y² = x³`. -/
abbrev cusp : Subalgebra ℂ ℂ[X] := adjoin ℂ {X ^ 2, X ^ 3}

/-- The functions on the cuspidal cubic have no linear term. -/
theorem coeff_one_of_mem_cusp {p : ℂ[X]} (hp : p ∈ cusp) : p.coeff 1 = 0 := by
  induction hp using adjoin_induction with
  | mem p hp => rcases hp with rfl | rfl <;> simp [Polynomial.coeff_X_pow]
  | algebraMap c => exact Polynomial.coeff_C_of_ne_zero one_ne_zero
  | add p q _ _ hp hq => rw [Polynomial.coeff_add, hp, hq, add_zero]
  | mul p q _ _ hp hq => rw [Polynomial.mul_coeff_one, hp, hq, mul_zero, zero_mul, add_zero]

/-- The map `t ↦ (t², t³)` from the line onto the cuspidal cubic is a bijection. -/
theorem bijective_comp_cusp : Function.Bijective fun χ : ℂ[X] →ₐ[ℂ] ℂ => χ.comp cusp.val := by
  constructor
  · intro χ χ' h
    have h2 : χ X ^ 2 = χ' X ^ 2 := by
      rw [← map_pow, ← map_pow]
      exact DFunLike.congr_fun h ⟨X ^ 2, subset_adjoin (by simp)⟩
    have h3 : χ X ^ 3 = χ' X ^ 3 := by
      rw [← map_pow, ← map_pow]
      exact DFunLike.congr_fun h ⟨X ^ 3, subset_adjoin (by simp)⟩
    refine Polynomial.algHom_ext ?_
    by_cases h0 : χ X = 0
    · rw [h0, zero_pow two_ne_zero, eq_comm, sq_eq_zero_iff] at h2
      rw [h0, h2]
    · rw [pow_succ, pow_succ (χ' X), h2] at h3
      exact mul_left_cancel₀ (h2 ▸ pow_ne_zero 2 h0) h3
  · intro ψ
    let x : cusp := ⟨X ^ 2, subset_adjoin (by simp)⟩
    let y : cusp := ⟨X ^ 3, subset_adjoin (by simp)⟩
    have h : ψ y ^ 2 = ψ x ^ 3 := by
      rw [← map_pow ψ, ← map_pow ψ]
      exact congrArg ψ (Subtype.ext (by show (X ^ 3) ^ 2 = (X ^ 2) ^ 3; ring))
    obtain ⟨t, h2, h3⟩ : ∃ t : ℂ, t ^ 2 = ψ x ∧ t ^ 3 = ψ y := by
      by_cases h0 : ψ x = 0
      · rw [h0, zero_pow three_ne_zero, sq_eq_zero_iff] at h
        exact ⟨0, by simp [h0], by simp [h]⟩
      · refine ⟨ψ y / ψ x, ?_, ?_⟩
        · rw [div_pow, h]
          field_simp
        · rw [div_pow, ← h]
          field_simp
    refine ⟨linePoints t, AlgHom.adjoin_ext fun p hp => ?_⟩
    rcases hp with rfl | rfl
    · show Polynomial.aeval t (X ^ 2) = ψ x
      rw [map_pow, Polynomial.aeval_X, h2]
    · show Polynomial.aeval t (X ^ 3) = ψ y
      rw [map_pow, Polynomial.aeval_X, h3]

/-- The inverse of the map onto the cubic is not holomorphic at the cusp. -/
theorem cusp_not_mem {f : (cusp →ₐ[ℂ] ℂ) → (ℂ[X] →ₐ[ℂ] ℂ)} (hf : ∀ χ, f (χ.comp cusp.val) = χ) :
    (fun ψ => f ψ X) ∉ holomorphicFunctions cusp := by
  intro h
  obtain ⟨m, a, W, g, hW, hmem, hg, hfg⟩ := h ((linePoints 0).comp cusp.val)
  have ha : HasDerivAt (fun t (i : Fin m) => (a i).1.eval t) 0 0 :=
    hasDerivAt_pi.2 fun i => by
      have h1 := (a i).1.hasDerivAt 0
      have h2 : (derivative (a i).1).eval 0 = 0 := by
        rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]
        exact mul_eq_zero_of_left (coeff_one_of_mem_cusp (a i).2) _
      rwa [h2] at h1
  have hval : ∀ t (i : Fin m), (linePoints t).comp cusp.val (a i) = (a i).1.eval t :=
    fun t i => Polynomial.coe_aeval_eq_eval t ▸ rfl
  simp only [hval] at hmem
  have h1 := (hg _ hmem).differentiableAt.hasFDerivAt.comp_hasDerivAt (0 : ℂ) ha
  rw [map_zero] at h1
  refine one_ne_zero ((hasDerivAt_id (0 : ℂ)).unique (h1.congr_of_eventuallyEq ?_))
  filter_upwards [ha.continuousAt.preimage_mem_nhds (hW.mem_nhds hmem)] with t ht
  have h2 := hfg ((linePoints t).comp cusp.val) (by
    simp only [hval]
    exact ht)
  simp only [hf, hval] at h2
  exact (linePoints.left_inv t).symm.trans h2

end Line

end FurtherTheory.HolomorphicMaps

end
