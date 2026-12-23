/-
The upper half-space as the rays of the future cone, and the linear action of its isometries.
-/
import Canon.Lemmas.Hyperbolic.SiteCells.Cone
import Canon.Lemmas.Hyperbolic.HalfSpaceTopology
import Mathlib.RepresentationTheory.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# The upper half-space in the future cone

A point of the upper half-space gives its Hermitian matrix of determinant one. This identifies the
half-space with the hyperboloid; twice the hyperbolic cosine of a distance is the polar form, and
the height is the reciprocal of the value of the null vector at infinity. The group `SL(2, ℂ)`
acts linearly by congruence, compatibly with the Poincaré extension and with positive determinant.

## Main results

* `Hyperbolic.SiteCells.ofPoint`, `exists_ofPoint_eq`, `polar_ofPoint`
* `Hyperbolic.SiteCells.congruence`, `congruence_ofPoint`, `det_congruence_pos`
-/

noncomputable section

open Complex ComplexConjugate Matrix
open scoped MatrixGroups

namespace Hyperbolic.SiteCells

/-- The Hermitian matrix of a triple. -/
def toMatrix : Space →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun x := !![(x.1 : ℂ), x.2.2; conj x.2.2, (x.2.1 : ℂ)]
  map_add' x y := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_smul' c x := by ext i j; fin_cases i <;> fin_cases j <;> simp

/-- The triple of a matrix. -/
def ofMatrix : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℝ] Space where
  toFun X := ((X 0 0).re, (X 1 1).re, X 0 1)
  map_add' X Y := by simp
  map_smul' c X := by simp

/-- A triple is recovered from its matrix. -/
theorem ofMatrix_toMatrix (x : Space) : ofMatrix (toMatrix x) = x := by
  show ((x.1 : ℂ).re, (x.2.1 : ℂ).re, x.2.2) = x
  simp

/-- A Hermitian matrix is recovered from its triple. -/
theorem toMatrix_ofMatrix {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : X.IsHermitian) :
    toMatrix (ofMatrix X) = X := by
  ext i j
  fin_cases i <;> fin_cases j
  · exact Complex.conj_eq_iff_re.1 (hX.apply 0 0)
  · rfl
  · exact hX.apply 1 0
  · exact Complex.conj_eq_iff_re.1 (hX.apply 1 1)

/-- The matrices of triples are Hermitian. -/
theorem isHermitian_toMatrix (x : Space) : (toMatrix x).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [toMatrix]

/-- The polar form as a trace. -/
theorem polar_eq_trace (x y : Space) :
    (polar x y : ℂ) = (adjugate (toMatrix x) * toMatrix y).trace := by
  rw [Matrix.adjugate_fin_two, Matrix.trace_fin_two]
  simp [toMatrix, Matrix.mul_apply, polar_apply, Complex.ext_iff, Complex.mul_re]
  constructor <;> ring

/-- The congruence by a matrix. -/
def congruence : Representation ℝ SL(2, ℂ) Space where
  toFun g := ofMatrix ∘ₗ
    { toFun := fun X => (g : Matrix (Fin 2) (Fin 2) ℂ) * X * (g : Matrix (Fin 2) (Fin 2) ℂ)ᴴ
      map_add' := fun X Y => by rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c X => by simp } ∘ₗ toMatrix
  map_one' := LinearMap.ext fun x => by simp [ofMatrix_toMatrix]
  map_mul' g h := LinearMap.ext fun x => by
    simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, Module.End.mul_apply]
    rw [toMatrix_ofMatrix (isHermitian_mul_mul_conjTranspose _ (isHermitian_toMatrix x)),
      SpecialLinearGroup.coe_mul, conjTranspose_mul]
    simp only [Matrix.mul_assoc]

/-- The matrix of a congruent triple. -/
theorem toMatrix_congruence (g : SL(2, ℂ)) (x : Space) :
    toMatrix (congruence g x) =
      (g : Matrix (Fin 2) (Fin 2) ℂ) * toMatrix x * (g : Matrix (Fin 2) (Fin 2) ℂ)ᴴ :=
  toMatrix_ofMatrix (isHermitian_mul_mul_conjTranspose _ (isHermitian_toMatrix x))

/-- Congruences preserve the polar form. -/
theorem polar_congruence (g : SL(2, ℂ)) (x y : Space) :
    polar (congruence g x) (congruence g y) = polar x y := by
  refine Complex.ofReal_injective ?_
  rw [polar_eq_trace, polar_eq_trace, toMatrix_congruence, toMatrix_congruence,
    HalfSpaceAux.trace_adjugate_congr _ _ _ g.det_coe]

/-- Congruences preserve the determinant. -/
theorem quad_congruence (g : SL(2, ℂ)) (x : Space) : quad (congruence g x) = quad x := by
  have h := polar_congruence g x x
  rw [polar_self, polar_self] at h
  linarith

/-- The point of the hyperboloid of a point of the upper half-space. -/
def ofPoint (p : UpperHalfSpace) : Space :=
  ((normSq p.z + p.t ^ 2) / p.t, 1 / p.t, p.z / p.t)

/-- The triple of a point is that of its Hermitian matrix. -/
theorem toMatrix_ofPoint (p : UpperHalfSpace) :
    toMatrix (ofPoint p) = HalfSpaceAux.herm p.z p.t := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [toMatrix, ofPoint, HalfSpaceAux.herm]

/-- The determinant at a point is one. -/
theorem quad_ofPoint (p : UpperHalfSpace) : quad (ofPoint p) = 1 := by
  have := p.t_pos
  simp [quad, ofPoint]
  field_simp
  ring

/-- A point gives a vector of the open cone. -/
theorem ofPoint_mem_future (p : UpperHalfSpace) : ofPoint p ∈ future := by
  have := p.t_pos
  refine ⟨div_pos (add_pos_of_nonneg_of_pos (normSq_nonneg _) (by positivity)) this, ?_⟩
  rw [quad_ofPoint]
  exact one_pos

/-- A point is determined by its vector. -/
theorem ofPoint_injective : Function.Injective ofPoint := fun p q h =>
  UpperHalfSpace.ext (HalfSpaceAux.herm_inj p.t_pos.ne' q.t_pos.ne'
      (by rw [← toMatrix_ofPoint, ← toMatrix_ofPoint, h])).1
    (HalfSpaceAux.herm_inj p.t_pos.ne' q.t_pos.ne'
      (by rw [← toMatrix_ofPoint, ← toMatrix_ofPoint, h])).2

/-- Every vector of the open cone of determinant one comes from a point. -/
theorem exists_ofPoint_eq {x : Space} (hx : x ∈ future) (h1 : quad x = 1) :
    ∃ p, ofPoint p = x := by
  have hb := snd_pos_of_mem_future hx
  refine ⟨UpperHalfSpace.mk (x.2.2 / x.2.1) (1 / x.2.1) (one_div_pos.2 hb), ?_⟩
  rw [quad] at h1
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · show (normSq (x.2.2 / x.2.1) + (1 / x.2.1) ^ 2) / (1 / x.2.1) = x.1
    rw [normSq_div, normSq_ofReal]
    field_simp
    linarith
  · exact one_div_one_div _
  · show x.2.2 / x.2.1 / ((1 / x.2.1 : ℝ) : ℂ) = x.2.2
    have : (x.2.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hb.ne'
    push_cast
    field_simp

/-- The vector depends continuously on the point. -/
theorem continuous_ofPoint : Continuous ofPoint := by
  have hz : Continuous fun p : UpperHalfSpace => p.z :=
    continuous_fst.comp UpperHalfSpace.continuous_coords
  have ht : Continuous fun p : UpperHalfSpace => p.t :=
    continuous_snd.comp UpperHalfSpace.continuous_coords
  have hne : ∀ p : UpperHalfSpace, p.t ≠ 0 := fun p => p.t_pos.ne'
  exact ((((Complex.continuous_normSq.comp hz).add (ht.pow 2)).div₀ ht hne).prodMk
    ((continuous_const.div₀ ht hne).prodMk (hz.div₀ (Complex.continuous_ofReal.comp ht)
      fun p => Complex.ofReal_ne_zero.2 (hne p))))

/-- The vector of an image under the Poincaré extension. -/
theorem congruence_ofPoint (g : SL(2, ℂ)) (p : UpperHalfSpace) :
    congruence g (ofPoint p) = ofPoint (g • p) := by
  have h : toMatrix (congruence g (ofPoint p)) = toMatrix (ofPoint (g • p)) := by
    rw [toMatrix_congruence, toMatrix_ofPoint, toMatrix_ofPoint,
      ← HalfSpaceAux.herm_mob g p.z p.t_pos]
    rfl
  simpa [ofMatrix_toMatrix] using congrArg ofMatrix h

/-- Congruences preserve the open cone. -/
theorem congruence_mem_future (g : SL(2, ℂ)) {x : Space} (hx : x ∈ future) :
    congruence g x ∈ future := by
  obtain ⟨p, hp⟩ := exists_ofPoint_eq (smul_mem_future (inv_pos.2 (Real.sqrt_pos.2 hx.2)) hx)
    (by rw [quad_smul, inv_pow, Real.sq_sqrt hx.2.le, inv_mul_cancel₀ hx.2.ne'])
  rw [eq_inv_smul_iff₀ (Real.sqrt_pos.2 hx.2).ne'] at hp
  rw [← hp, map_smul, congruence_ofPoint]
  exact smul_mem_future (Real.sqrt_pos.2 hx.2) (ofPoint_mem_future _)

/-- Linear maps that agree at all points are equal. -/
theorem ext_ofPoint {L L' : Space →ₗ[ℝ] Space} (h : ∀ p, L (ofPoint p) = L' (ofPoint p)) :
    L = L' := by
  refine LinearMap.ext fun x => ?_
  have key : ∀ y ∈ future, L y = L' y := fun y hy => by
    obtain ⟨p, hp⟩ := exists_ofPoint_eq (smul_mem_future (inv_pos.2 (Real.sqrt_pos.2 hy.2)) hy)
      (by rw [quad_smul, inv_pow, Real.sq_sqrt hy.2.le, inv_mul_cancel₀ hy.2.ne'])
    rw [eq_inv_smul_iff₀ (Real.sqrt_pos.2 hy.2).ne'] at hp
    rw [← hp, map_smul, map_smul, h]
  obtain ⟨c, hc⟩ : ∃ c : ℝ, x + c • ((1, 1, 0) : Space) ∈ future ∧
      c • ((1, 1, 0) : Space) ∈ future := by
    refine ⟨|x.1| + |x.2.1| + ‖x.2.2‖ + 1, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
      simp [quad, Complex.normSq_eq_norm_sq]
    · linarith [neg_abs_le x.1, abs_nonneg x.2.1, norm_nonneg x.2.2]
    · nlinarith [neg_abs_le x.1, neg_abs_le x.2.1, norm_nonneg x.2.2,
        abs_nonneg x.1, abs_nonneg x.2.1]
    all_goals positivity
  have h₁ := key _ hc.1
  rw [map_add, map_add, key _ hc.2] at h₁
  exact add_right_cancel h₁

/-- Matrices with the same isometry have the same congruence. -/
theorem congruence_eq_of_moebius_eq {g g' : SL(2, ℂ)} (h : moebius g = moebius g') :
    congruence g = congruence g' :=
  ext_ofPoint fun p => by
    rw [congruence_ofPoint, congruence_ofPoint]
    exact congrArg ofPoint (DFunLike.congr_fun h p)

/-- Twice the hyperbolic cosine of a distance is the polar form. -/
theorem polar_ofPoint (p q : UpperHalfSpace) :
    polar (ofPoint p) (ofPoint q) = 2 * Real.cosh (dist p q) := by
  refine Complex.ofReal_injective ?_
  rw [polar_eq_trace, toMatrix_ofPoint, toMatrix_ofPoint,
    HalfSpaceAux.trace_adjugate_herm _ _ p.t_pos q.t_pos, UpperHalfSpace.cosh_dist]
  congr 1
  field_simp
  ring

/-- The value of the null vector at infinity is the reciprocal of the height. -/
theorem polar_infty_ofPoint (p : UpperHalfSpace) :
    polar ((1, 0, 0) : Space) (ofPoint p) = 1 / p.t := by
  simp [polar_apply, ofPoint]

/-- The value at a point of the null vector of a coordinate is the reciprocal of the height. -/
theorem polar_congruence_infty_ofPoint (g : SL(2, ℂ)) (p : UpperHalfSpace) :
    polar (congruence g ((1, 0, 0) : Space)) (ofPoint (g • p)) = 1 / p.t := by
  rw [← congruence_ofPoint, polar_congruence, polar_infty_ofPoint]

/-- Congruences have positive determinant: every matrix is, up to sign, a square. -/
theorem det_congruence_pos (g : SL(2, ℂ)) : 0 < LinearMap.det (congruence g) := by
  have hsq : ∀ u h : SL(2, ℂ), congruence u = congruence (h * h) →
      0 < LinearMap.det (congruence u) := fun u h e => by
    have hne : LinearMap.det (congruence h) ≠ 0 := left_ne_zero_of_mul_eq_one
      (show LinearMap.det (congruence h) * LinearMap.det (congruence h⁻¹) = 1 by
        rw [← map_mul, ← map_mul, mul_inv_cancel, map_one, map_one])
    rw [e, map_mul, map_mul]
    exact mul_self_pos.2 hne
  have hroot : ∀ u : SL(2, ℂ), u 0 0 + u 1 1 + 2 ≠ 0 → ∃ h, h * h = u := fun u hu => by
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (u 0 0 + u 1 1 + 2) two_pos
    have hd := HalfSpaceAux.det_entries u
    have hs0 : s ≠ 0 := by rintro rfl; exact hu (by rw [← hs]; simp)
    refine ⟨⟨!![(u 0 0 + 1) / s, u 0 1 / s; u 1 0 / s, (u 1 1 + 1) / s], ?_⟩, ?_⟩
    · rw [Matrix.det_fin_two_of]
      field_simp
      linear_combination hd - hs
    · refine Subtype.ext ?_
      refine (SpecialLinearGroup.coe_mul _ _).trans ?_
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply] <;> field_simp
      · linear_combination -hd - u 0 0 * hs
      · linear_combination -(u 0 1) * hs
      · linear_combination -(u 1 0) * hs
      · linear_combination -hd - u 1 1 * hs
  have hneg : congruence (-g) = congruence g :=
    LinearMap.ext fun x => congrArg ofMatrix (by simp [conjTranspose_neg])
  by_cases htr : g 0 0 + g 1 1 + 2 = 0
  · obtain ⟨h, hh⟩ := hroot (-g) (by
      have : (-g : SL(2, ℂ)) 0 0 + (-g : SL(2, ℂ)) 1 1 = -(g 0 0 + g 1 1) := by simp; ring
      rw [this, show g 0 0 + g 1 1 = -2 from eq_neg_of_add_eq_zero_left htr]
      norm_num)
    exact hsq g h (by rw [hh, hneg])
  · obtain ⟨h, hh⟩ := hroot g htr
    exact hsq g h (by rw [hh])

end Hyperbolic.SiteCells
