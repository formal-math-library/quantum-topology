/-
The coefficients of the divergence after a change of coordinates.
-/
import Canon.Gauge.KapustinWitten
import Canon.Lemmas.Manifold.Divergence.Determinant
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# The coefficients of the divergence under a change of coordinates

For a change of coordinates with Jacobian `J` and Hessian `H` the cofactors of `J` have vanishing
divergence, because `H` is symmetric.  Hence the coefficients `KapustinWitten.divCoeff` of two
Gram fields moved by `J` differ by the Laplacians of the new coordinates.

## Main definitions

* `KapustinWitten.jacobianOf`, `KapustinWitten.hessianOf`: the Jacobian and its derivatives.

## Main results

* `KapustinWitten.sum_fderiv_adjugate`: the cofactors have vanishing divergence.
* `KapustinWitten.divCoeff_pull`: the relation between the coefficients.
-/

open Matrix Filter
open scoped Topology

noncomputable section

namespace KapustinWitten

/-- The Jacobian `∂Φ^ν/∂z^μ` of a map of the coordinate space. -/
def jacobianOf (Φ : Coord → Coord) (z : Coord) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun μ ν => fderiv ℝ Φ z (Pi.single μ 1) ν

/-- The derivatives of the Jacobian. -/
def hessianOf (Φ : Coord → Coord) (z : Coord) (μ ν l : Fin 4) : ℝ :=
  fderiv ℝ (fun w => jacobianOf Φ w ν l) z (Pi.single μ 1)

variable {Φ : Coord → Coord} {x : Coord}

theorem differentiableAt_jacobianOf (hΦ : ContDiffAt ℝ 2 Φ x) (μ ν : Fin 4) :
    DifferentiableAt ℝ (fun z => jacobianOf Φ z μ ν) x := by
  have h : DifferentiableAt ℝ (fun z => fderiv ℝ Φ z (Pi.single μ 1)) x :=
    (((hΦ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const _))
  exact differentiableAt_pi.1 h ν

theorem hessianOf_symm (hΦ : ContDiffAt ℝ 2 Φ x) (μ ν l : Fin 4) :
    hessianOf Φ x μ ν l = hessianOf Φ x ν μ l := by
  have hd : DifferentiableAt ℝ (fderiv ℝ Φ) x :=
    (hΦ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have h : ∀ μ ν, hessianOf Φ x μ ν l =
      fderiv ℝ (fderiv ℝ Φ) x (Pi.single μ 1) (Pi.single ν 1) l := fun μ ν => by
    have he : DifferentiableAt ℝ (fun z => fderiv ℝ Φ z (Pi.single ν 1)) x :=
      hd.clm_apply (differentiableAt_const _)
    change fderiv ℝ (fun z => fderiv ℝ Φ z (Pi.single ν 1) l) x (Pi.single μ 1) = _
    rw [show (fun z => fderiv ℝ Φ z (Pi.single ν 1) l) =
      (ContinuousLinearMap.proj l : Coord →L[ℝ] ℝ) ∘ fun z => fderiv ℝ Φ z (Pi.single ν 1) from rfl,
      fderiv_comp x (ContinuousLinearMap.proj l : Coord →L[ℝ] ℝ).differentiableAt he,
      ContinuousLinearMap.fderiv, fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  rw [h, h, hΦ.isSymmSndFDerivAt (by simp) (Pi.single μ 1) (Pi.single ν 1)]

section Fields

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : E → Matrix (Fin 4) (Fin 4) ℝ}
  {y : E}

theorem differentiableAt_det (hM : ∀ i j, DifferentiableAt ℝ (fun z => M z i j) y) :
    DifferentiableAt ℝ (fun z => (M z).det) y := by
  simp only [Matrix.det_apply']
  exact DifferentiableAt.fun_sum fun σ _ =>
    (differentiableAt_const _).mul
      (HasFDerivAt.finsetProd fun i _ => (hM (σ i) i).hasFDerivAt).differentiableAt

theorem differentiableAt_adjugate (hM : ∀ i j, DifferentiableAt ℝ (fun z => M z i j) y)
    (i j : Fin 4) : DifferentiableAt ℝ (fun z => (M z).adjugate i j) y := by
  simp only [Matrix.adjugate_apply]
  refine differentiableAt_det fun k l => ?_
  by_cases hk : k = j
  · subst hk; simp
  · simpa [Matrix.updateRow_ne hk] using hM k l

theorem differentiableAt_sqrt_det_mul_inv (hM : ∀ i j, DifferentiableAt ℝ (fun z => M z i j) y)
    (hpos : 0 < (M y).det) (i j : Fin 4) :
    DifferentiableAt ℝ (fun z => Real.sqrt (M z).det * (M z)⁻¹ i j) y := by
  refine ((differentiableAt_det hM).sqrt hpos.ne').mul ?_
  simp only [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  exact ((differentiableAt_det hM).inv hpos.ne').mul (differentiableAt_adjugate hM i j)

end Fields

/-- The cofactors of a Jacobian of positive determinant have vanishing divergence. -/
theorem sum_fderiv_adjugate (hΦ : ContDiffAt ℝ 2 Φ x) (hdet : 0 < (jacobianOf Φ x).det)
    (k : Fin 4) :
    ∑ μ, fderiv ℝ (fun z => (jacobianOf Φ z).adjugate k μ) x (Pi.single μ 1) = 0 := by
  set J := jacobianOf Φ
  set H := hessianOf Φ x
  set I := (J x)⁻¹
  have hJ : ∀ i j, DifferentiableAt ℝ (fun z => J z i j) x := differentiableAt_jacobianOf hΦ
  have hu : IsUnit (J x).det := isUnit_iff_ne_zero.2 hdet.ne'
  have hK : (J x).adjugate = (J x).det • I := by
    simp only [I, Matrix.inv_def, smul_smul, Ring.mul_inverse_cancel _ hu, one_smul]
  have hdd : ∀ μ, fderiv ℝ (fun z => (J z).det) x (Pi.single μ 1) =
      (J x).det * ∑ l, ∑ a, I l a * H μ a l := by
    intro μ
    have h1 : HasFDerivAt (fun z => (I * J z).det)
        (∑ l, ∑ a, I l a • fderiv ℝ (fun z => J z a l) x) x := by
      refine Manifold.hasFDerivAt_det_of_eq_one
        (A' := fun i j => ∑ a, I i a • fderiv ℝ (fun z => J z a j) x) (fun i j => ?_)
        (Matrix.nonsing_inv_mul _ hu)
      simp only [Matrix.mul_apply]
      exact HasFDerivAt.fun_sum fun a _ => (hJ a j).hasFDerivAt.const_mul _
    have h2 : (fun z => (J z).det) = fun z => (J x).det * (I * J z).det := by
      funext z
      rw [det_mul, ← mul_assoc, ← det_mul, Matrix.mul_nonsing_inv _ hu, det_one, one_mul]
    rw [h2, (h1.const_mul _).fderiv]
    simp only [_root_.smul_apply, _root_.sum_apply, smul_eq_mul, H, hessianOf, J]
  have hdiff : ∀ μ l, ∑ a, (fderiv ℝ (fun z => (J z).adjugate k a) x (Pi.single μ 1) * J x a l +
      (J x).adjugate k a * H μ a l) =
      fderiv ℝ (fun z => (J z).det) x (Pi.single μ 1) * (1 : Matrix (Fin 4) (Fin 4) ℝ) k l := by
    intro μ l
    have he : (fun z => ∑ a, (J z).adjugate k a * J z a l) =
        fun z => (J z).det * (1 : Matrix (Fin 4) (Fin 4) ℝ) k l := funext fun z => by
      rw [← Matrix.mul_apply, Matrix.adjugate_mul, Matrix.smul_apply, smul_eq_mul]
    have h2 : fderiv ℝ (fun z => ∑ a, (J z).adjugate k a * J z a l) x (Pi.single μ 1) =
        fderiv ℝ (fun z => (J z).det * (1 : Matrix (Fin 4) (Fin 4) ℝ) k l) x (Pi.single μ 1) := by
      rw [he]
    rw [fderiv_fun_sum (fun a _ => (differentiableAt_adjugate hJ k a).fun_mul (hJ a l)),
      _root_.sum_apply, fderiv_mul_const (differentiableAt_det hJ)] at h2
    simp only [_root_.smul_apply, smul_eq_mul] at h2
    rw [mul_comm _ ((1 : Matrix (Fin 4) (Fin 4) ℝ) k l), ← h2]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [fderiv_fun_mul (differentiableAt_adjugate hJ k a) (hJ a l)]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, H, hessianOf, J]
    ring
  have hval : ∀ μ, fderiv ℝ (fun z => (J z).adjugate k μ) x (Pi.single μ 1) =
      fderiv ℝ (fun z => (J z).det) x (Pi.single μ 1) * I k μ -
        ∑ l, ∑ a, (J x).adjugate k a * H μ a l * I l μ := by
    intro μ
    have h3 : ∑ l, (∑ a, fderiv ℝ (fun z => (J z).adjugate k a) x (Pi.single μ 1) * J x a l) *
        I l μ = fderiv ℝ (fun z => (J z).adjugate k μ) x (Pi.single μ 1) := by
      simp only [Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, ← Matrix.mul_apply, I, Matrix.mul_nonsing_inv _ hu,
        Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [← h3]
    have h4 : ∀ l, (∑ a, fderiv ℝ (fun z => (J z).adjugate k a) x (Pi.single μ 1) * J x a l) *
        I l μ = fderiv ℝ (fun z => (J z).det) x (Pi.single μ 1) *
          ((1 : Matrix (Fin 4) (Fin 4) ℝ) k l * I l μ) -
          ∑ a, (J x).adjugate k a * H μ a l * I l μ := fun l => by
      rw [← mul_assoc, ← hdiff, ← Finset.sum_mul, Finset.sum_add_distrib]
      ring
    simp only [h4, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Matrix.mul_apply, Matrix.one_mul]
  simp only [hval, hdd, hK, Matrix.smul_apply, smul_eq_mul, Finset.sum_sub_distrib, sub_eq_zero,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm_cycle]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun l _ => ?_
  rw [show H l μ a = H μ l a from hessianOf_symm hΦ l μ a]
  ring

/-- **The coefficients of the divergence under a change of coordinates.**  If near `x` the Gram
field `g` is `g'` moved by the Jacobian of `Φ`, then they differ by the Laplacians of the new
coordinates. -/
theorem divCoeff_pull {g g' : Coord → Matrix (Fin 4) (Fin 4) ℝ} {s s' : Set Coord}
    (hs : s ∈ 𝓝 x) (hs' : s' ∈ 𝓝 (Φ x)) (hΦ : ContDiffAt ℝ 2 Φ x)
    (hdet : 0 < (jacobianOf Φ x).det)
    (hg' : ∀ i j, DifferentiableAt ℝ (fun z => g' z i j) (Φ x)) (hpos : 0 < (g' (Φ x)).det)
    (hg : ∀ᶠ z in 𝓝 x, g z = jacobianOf Φ z * g' (Φ z) * (jacobianOf Φ z)ᵀ) (l : Fin 4) :
    ∑ ν, divCoeff g s x ν * jacobianOf Φ x ν l +
        ∑ μ, ∑ ν, (g x)⁻¹ μ ν * hessianOf Φ x μ ν l = divCoeff g' s' (Φ x) l := by
  set J := jacobianOf Φ
  have hJ : ∀ i j, DifferentiableAt ℝ (fun z => J z i j) x := differentiableAt_jacobianOf hΦ
  have hΦd : DifferentiableAt ℝ Φ x := hΦ.differentiableAt (by norm_num)
  set V : Coord → Matrix (Fin 4) (Fin 4) ℝ := fun z => Real.sqrt (g z).det • (g z)⁻¹
  set W : Coord → Matrix (Fin 4) (Fin 4) ℝ := fun z => Real.sqrt (g' z).det • (g' z)⁻¹
  have hgx : ∀ i j, DifferentiableAt ℝ (fun z => g z i j) x := fun i j => by
    have he : (fun z => g z i j) =ᶠ[𝓝 x]
        fun z => ∑ b, (∑ a, J z i a * g' (Φ z) a b) * J z j b :=
      hg.mono fun z hz => by simp [hz, Matrix.mul_apply, J]
    refine DifferentiableAt.congr_of_eventuallyEq ?_ he
    exact DifferentiableAt.fun_sum fun b _ => (DifferentiableAt.fun_sum fun a _ =>
      (hJ i a).fun_mul ((hg' a b).fun_comp' x hΦd)).fun_mul (hJ j b)
  have hdx : (g x).det = (J x).det * (J x).det * (g' (Φ x)).det := by
    rw [hg.self_of_nhds, det_mul, det_mul, det_transpose]; ring
  have hgpos : 0 < (g x).det := by rw [hdx]; positivity
  have hV : ∀ i j, DifferentiableAt ℝ (fun z => V z i j) x := fun i j => by
    simpa [V, Matrix.smul_apply] using differentiableAt_sqrt_det_mul_inv hgx hgpos i j
  have hW : ∀ i j, DifferentiableAt ℝ (fun z => W z i j) (Φ x) := fun i j => by
    simpa [W, Matrix.smul_apply] using differentiableAt_sqrt_det_mul_inv hg' hpos i j
  have hid : ∀ᶠ z in 𝓝 x, V z * J z = (J z).adjugateᵀ * W (Φ z) := by
    have h1 : ∀ᶠ z in 𝓝 x, 0 < (J z).det :=
      (differentiableAt_det hJ).continuousAt.eventually (lt_mem_nhds hdet)
    filter_upwards [hg, h1] with z hz hzJ
    have hu : IsUnit (J z).det := isUnit_iff_ne_zero.2 hzJ.ne'
    have hK : (J z).adjugate = (J z).det • (J z)⁻¹ := by
      rw [Matrix.inv_def, smul_smul, Ring.mul_inverse_cancel _ hu, one_smul]
    have hsq : Real.sqrt (g z).det = (J z).det * Real.sqrt (g' (Φ z)).det := by
      rw [hz, det_mul, det_mul, det_transpose, mul_comm ((J z).det * (g' (Φ z)).det), ← mul_assoc,
        Real.sqrt_mul (mul_self_nonneg _), Real.sqrt_mul_self hzJ.le]
    have hinv : (g z)⁻¹ * J z = (J z)⁻¹ᵀ * (g' (Φ z))⁻¹ := by
      rw [hz, Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← transpose_nonsing_inv, Matrix.mul_assoc,
        Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hu, Matrix.mul_one]
    simp only [V, W, hK, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hinv, hsq]
    rw [mul_comm]
  have hdiv : ∀ μ, ∑ ν, (fderiv ℝ (fun z => V z μ ν) x (Pi.single μ 1) * J x ν l +
      V x μ ν * hessianOf Φ x μ ν l) =
      ∑ k, (fderiv ℝ (fun z => (J z).adjugate k μ) x (Pi.single μ 1) * W (Φ x) k l +
        (J x).adjugate k μ *
          ∑ m, J x μ m * fderiv ℝ (fun z => W z k l) (Φ x) (Pi.single m 1)) := by
    intro μ
    have he : (fun z => ∑ ν, V z μ ν * J z ν l) =ᶠ[𝓝 x]
        fun z => ∑ k, (J z).adjugate k μ * W (Φ z) k l :=
      hid.mono fun z hz => by
        simpa [Matrix.mul_apply] using congrFun (congrFun hz μ) l
    have h2 : fderiv ℝ (fun z => ∑ ν, V z μ ν * J z ν l) x (Pi.single μ 1) =
        fderiv ℝ (fun z => ∑ k, (J z).adjugate k μ * W (Φ z) k l) x (Pi.single μ 1) := by
      rw [he.fderiv_eq]
    rw [fderiv_fun_sum (fun ν _ => (hV μ ν).fun_mul (hJ ν l)),
      fderiv_fun_sum (fun k _ => (differentiableAt_adjugate hJ k μ).fun_mul
        ((hW k l).fun_comp' x hΦd)), _root_.sum_apply, _root_.sum_apply] at h2
    refine Eq.trans (Finset.sum_congr rfl fun ν _ => ?_) (h2.trans
      (Finset.sum_congr rfl fun k _ => ?_))
    · rw [fderiv_fun_mul (hV μ ν) (hJ ν l)]
      simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, hessianOf, J]
      ring
    · rw [fderiv_fun_mul (differentiableAt_adjugate hJ k μ) ((hW k l).fun_comp' x hΦd),
        fderiv_fun_comp (f := Φ) x (hW k l) hΦd]
      simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply]
      rw [pi_eq_sum_univ' (fderiv ℝ Φ x (Pi.single μ 1)), map_sum]
      simp only [map_smul, smul_eq_mul, J, jacobianOf]
      ring
  have hsum : ∑ μ, ∑ k, (fderiv ℝ (fun z => (J z).adjugate k μ) x (Pi.single μ 1) * W (Φ x) k l +
      (J x).adjugate k μ * ∑ m, J x μ m * fderiv ℝ (fun z => W z k l) (Φ x) (Pi.single m 1)) =
      (J x).det * ∑ k, fderiv ℝ (fun z => W z k l) (Φ x) (Pi.single k 1) := by
    rw [Finset.sum_comm]
    simp only [Finset.sum_add_distrib, ← Finset.sum_mul, J, sum_fderiv_adjugate hΦ hdet, zero_mul,
      zero_add, Finset.mul_sum, ← mul_assoc]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, ← Matrix.mul_apply, Matrix.adjugate_mul, Matrix.smul_apply,
      smul_eq_mul, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have hmain := (Finset.sum_congr rfl fun μ _ => hdiv μ).trans hsum
  have hc : ∀ ν, divCoeff g s x ν = (Real.sqrt (g x).det)⁻¹ *
      ∑ μ, fderiv ℝ (fun z => V z μ ν) x (Pi.single μ 1) := fun ν => by
    simp only [divCoeff, fderivWithin_of_mem_nhds hs, V, Matrix.smul_apply, smul_eq_mul]
  have hc' : divCoeff g' s' (Φ x) l = (Real.sqrt (g' (Φ x)).det)⁻¹ *
      ∑ k, fderiv ℝ (fun z => W z k l) (Φ x) (Pi.single k 1) := by
    simp only [divCoeff, fderivWithin_of_mem_nhds hs', W, Matrix.smul_apply, smul_eq_mul]
  have hs0 : Real.sqrt (g x).det ≠ 0 := (Real.sqrt_pos.2 hgpos).ne'
  refine mul_left_cancel₀ hs0 ?_
  rw [hc', hdx, Real.sqrt_mul (mul_self_nonneg _), Real.sqrt_mul_self hdet.le,
    mul_assoc _ _ ((Real.sqrt _)⁻¹ * _),
    mul_inv_cancel_left₀ (Real.sqrt_pos.2 hpos).ne', ← hmain]
  rw [show (J x).det * Real.sqrt (g' (Φ x)).det = Real.sqrt (g x).det by
    rw [hdx, Real.sqrt_mul (mul_self_nonneg _), Real.sqrt_mul_self hdet.le], mul_add]
  simp only [hc, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
  refine congrArg₂ _ ?_ (Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_)
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by
      rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hs0, one_mul]
  · simp only [V, Matrix.smul_apply, smul_eq_mul]
    ring

end KapustinWitten

end
