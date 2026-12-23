/-
The curvature of Hitchin's connection in homogeneous coordinates of the moduli space.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.FrameOperator
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.ProjectiveFamily
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.SecondOrder
import Canon.Lemmas.FurtherTheory.Faithful.Operator.Curvature

/-!
# The curvature of Hitchin's connection in homogeneous coordinates

In homogeneous coordinates of the moduli space that depend smoothly on the point of Teichmüller
space, let the connection differ from the derivative of the coordinates by operators of second order
with quadratic coefficients.  If the Poisson bracket of the symbols of these coefficients is their
exterior derivative, the curvature of the connection is a number.

## Main results

* `FurtherTheory.Faithful.IsHitchinFrame.exists_coordCurvature_eq`
-/

open Filter FlatConnection QuantumRep.SUn Topology
open scoped Manifold ContDiff MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

/-- Through every point of an open set there is a smooth curve in the set with a given velocity. -/
theorem exists_contDiff_curve {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {W : Set E}
    (hW : IsOpen W) {y : E} (hy : y ∈ W) (v : E) :
    ∃ γ : ℝ → E, ContDiff ℝ ∞ γ ∧ γ 0 = y ∧ HasDerivAt γ v 0 ∧ ∀ t, γ t ∈ W := by
  obtain ⟨r, hr, hrW⟩ := Metric.isOpen_iff.1 hW y hy
  obtain ⟨ε, hε, hεr⟩ : ∃ ε : ℝ, 0 < ε ∧ ε * ‖v‖ < r := by
    refine ⟨r / (‖v‖ + 1), by positivity, ?_⟩
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [norm_nonneg v]
  refine ⟨fun t => y + (ε * Real.sin (t / ε)) • v, contDiff_const.add ((contDiff_const.mul
    (Real.contDiff_sin.comp (contDiff_id.div_const ε))).smul contDiff_const), by simp, ?_,
    fun t => hrW ?_⟩
  · have h := ((((hasDerivAt_id (0 : ℝ)).div_const ε).sin.const_mul ε).smul_const v).const_add y
    simpa [hε.ne'] using h
  · rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_mul,
      abs_of_pos hε]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ (norm_nonneg v)) hεr
    exact mul_le_of_le_one_right hε.le (Real.abs_sin_le_one _)

/-- The values of the homogeneous polynomials of one degree as sums over the same monomials. -/
theorem exists_eval_eq_sum (m l : ℕ) : ∃ S : Finset (Fin m →₀ ℕ), ∀ R : MvPolynomial (Fin m) ℂ,
    R.IsHomogeneous l → ∀ z, MvPolynomial.eval z R = ∑ e ∈ S, R.coeff e * ∏ a, z a ^ e a := by
  have hfin : {e : Fin m →₀ ℕ | e.degree ≤ l}.Finite := Finsupp.finite_of_degree_le l
  refine ⟨hfin.toFinset, fun R hR z => ?_⟩
  rw [MvPolynomial.eval_eq']
  refine Finset.sum_subset (fun e he => ?_) fun e _ he => by
    rw [MvPolynomial.notMem_support_iff.1 he, zero_mul]
  rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  have h := hR (MvPolynomial.mem_support_iff.1 he)
  rw [← h, Finsupp.degree_eq_weight_one]
  rfl

/-- An operator of second order with quadratic coefficients preserves the degree. -/
theorem SecondOrder.isHomogeneous_operator {m k : ℕ}
    {q : Fin m → Fin m → MvPolynomial (Fin m) ℂ} (hq : ∀ a b, (q a b).IsHomogeneous 2)
    {P : MvPolynomial (Fin m) ℂ} (hP : P.IsHomogeneous k) : (operator q P).IsHomogeneous k := by
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun a _ =>
    MvPolynomial.IsHomogeneous.sum _ _ _ fun b _ => ?_
  have h := hP.pderiv (i := b)
  by_cases hk : k ≤ 1
  · rw [Nat.sub_eq_zero_of_le hk, ← MvPolynomial.totalDegree_zero_iff_isHomogeneous,
      MvPolynomial.totalDegree_eq_zero_iff_eq_C] at h
    rw [h, MvPolynomial.pderiv_C, mul_zero]
    exact MvPolynomial.isHomogeneous_zero _ _ _
  · have := (hq a b).mul (h.pderiv (i := a))
    rwa [show 2 + (k - 1 - 1) = k by omega] at this

namespace IsHitchinFrame

variable {g n N m : ℕ} {d : ZMod n} {Q : QuantumModuli g n d} {C : TeichmullerCoordinates g N}
  {W : Set (EuclideanSpace ℝ (Fin N))} {Z : EuclideanSpace ℝ (Fin N) → Q.Total → Fin m → ℂ}
  {q : EuclideanSpace ℝ (Fin N) → Fin N → Fin m → Fin m → MvPolynomial (Fin m) ℂ}
  (hZ : IsHitchinFrame Q C W Z q) {k : ℕ+} {y : EuclideanSpace ℝ (Fin N)}
  {γ : ℝ → EuclideanSpace ℝ (Fin N)}

include hZ

/-- Homogeneous polynomials in the coordinates are smooth sections. -/
theorem eval_mem_smoothSections (hy : y ∈ W) {P : MvPolynomial (Fin m) ℂ}
    (hP : P.IsHomogeneous k) :
    (fun p : IrrTotal Q => MvPolynomial.eval (Z y p.1) P) ∈ Q.smoothSections k :=
  ⟨(contDiff_eval P).contMDiff.comp (hZ.contMDiff_frame hy), fun c p p' h => by
    beta_reduce
    rw [hZ.frame_smul hy h, eval_smul_of_isHomogeneous hP, mul_comm]⟩

/-- Along a curve the values of a polynomial form a smooth family of sections. -/
theorem contMDiff_eval_curve (hγ : ContDiff ℝ ∞ γ) (hγW : ∀ t, γ t ∈ W)
    (P : MvPolynomial (Fin m) ℂ) :
    ContMDiff (𝓘(ℝ).prod (𝓡 (moduliDim g n + 1))) 𝓘(ℝ, ℂ) ∞
      fun x : ℝ × IrrTotal Q => MvPolynomial.eval (Z (γ x.1) x.2.1) P :=
  (contDiff_eval P).contMDiff.comp fun x => ContMDiffAt.comp
    (g := fun x : EuclideanSpace ℝ (Fin N) × IrrTotal Q => Z x.1 x.2.1)
    (f := fun x : ℝ × IrrTotal Q => (γ x.1, x.2)) x (hZ.contMDiffAt_frame (hγW x.1) x.2)
    ((hγ.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd).contMDiffAt

/-- The values of a polynomial at one point depend smoothly on the parameter. -/
theorem contDiffAt_eval (hy : y ∈ W) (p : IrrTotal Q) (P : MvPolynomial (Fin m) ℂ) :
    ContDiffAt ℝ ∞ (fun y => MvPolynomial.eval (Z y p.1) P) y := by
  have h1 : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) 𝓘(ℝ, Fin m → ℂ) ∞ (fun y => Z y p.1) y :=
    ContMDiffAt.comp (f := fun y => (y, p)) y (hZ.contMDiffAt_frame hy p)
      (contMDiffAt_id.prodMk contMDiffAt_const)
  exact (contDiff_eval P).contDiffAt.comp y h1.contDiffAt

theorem eventually_mem (hy : y ∈ W) (v : EuclideanSpace ℝ (Fin N)) :
    ∀ᶠ t : ℝ in 𝓝 0, y + t • v ∈ W := by
  have h : Tendsto (fun t : ℝ => y + t • v) (𝓝 0) (𝓝 y) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  exact h.eventually (hZ.isOpen.mem_nhds hy)

/-- The coefficients of the tensors are differentiable along lines. -/
theorem hasDerivAt_coeff (hy : y ∈ W) (v : EuclideanSpace ℝ (Fin N)) (j : Fin N) (a b : Fin m)
    (e : Fin m →₀ ℕ) : HasDerivAt (fun t : ℝ => (q (y + t • v) j a b).coeff e)
      (deriv (fun t : ℝ => (q (y + t • v) j a b).coeff e) 0) 0 :=
  ((((hZ.contDiffOn_coeff j a b e).contDiffAt (hZ.isOpen.mem_nhds hy)).differentiableAt
    (by simp)).hasFDerivAt.hasLineDerivAt v).differentiableAt.hasDerivAt

section Exterior

variable {i j : Fin N} {r : Fin m → Fin m → MvPolynomial (Fin m) ℂ}
  (hr : ∀ a b e, (r a b).coeff e =
    deriv (fun t : ℝ => (q (y + t • EuclideanSpace.single i 1) j a b).coeff e) 0 -
      deriv (fun t : ℝ => (q (y + t • EuclideanSpace.single j 1) i a b).coeff e) 0)

include hr

/-- The exterior derivative of the tensors is symmetric. -/
theorem exterior_symm (hy : y ∈ W) (a b : Fin m) : r a b = r b a := by
  have h : ∀ v j e, deriv (fun t : ℝ => (q (y + t • v) j a b).coeff e) 0 =
      deriv (fun t : ℝ => (q (y + t • v) j b a).coeff e) 0 := fun v j e =>
    Filter.EventuallyEq.deriv_eq <| (hZ.eventually_mem hy v).mono fun t ht => by
      beta_reduce
      rw [hZ.tensor_symm _ ht]
  ext e
  rw [hr, hr, h, h]

/-- The exterior derivative of the tensors has quadratic coefficients. -/
theorem isHomogeneous_exterior (hy : y ∈ W) (a b : Fin m) : (r a b).IsHomogeneous 2 := by
  intro e he
  by_contra h2
  have h : ∀ v j, deriv (fun t : ℝ => (q (y + t • v) j a b).coeff e) 0 = 0 := fun v j => by
    rw [Filter.EventuallyEq.deriv_eq (f := fun _ => (0 : ℂ)), deriv_const]
    exact (hZ.eventually_mem hy v).mono fun t ht => by_contra fun h0 =>
      h2 (hZ.isHomogeneous_tensor _ ht j a b h0)
  exact he (by rw [hr, h, h, sub_zero])

/-- The exterior derivative of the tensors has no divergence. -/
theorem divergence_exterior (hy : y ∈ W) (b : Fin m) : ∑ a, MvPolynomial.pderiv a (r a b) = 0 := by
  have h : ∀ v j e, ∑ a, deriv (fun t : ℝ => (q (y + t • v) j a b).coeff
      (e + Finsupp.single a 1)) 0 * (e a + 1 : ℂ) = 0 := fun v j e => by
    refine (HasDerivAt.fun_sum (u := Finset.univ) fun a _ => (hZ.hasDerivAt_coeff hy v j a b
      (e + Finsupp.single a 1)).mul_const (e a + 1 : ℂ)).unique
        ((hasDerivAt_const (0 : ℝ) (0 : ℂ)).congr_of_eventuallyEq ?_)
    refine (hZ.eventually_mem hy v).mono fun t ht => ?_
    have h1 := congrArg (MvPolynomial.coeff e) (hZ.divergence_tensor _ ht j b)
    simpa only [MvPolynomial.coeff_sum, MvPolynomial.coeff_pderiv, MvPolynomial.coeff_zero] using h1
  ext e
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_pderiv, hr, sub_mul,
    Finset.sum_sub_distrib, h, sub_zero, MvPolynomial.coeff_zero]

/-- The values of the exterior derivative of the tensors. -/
theorem eval_exterior (hy : y ∈ W) (a b : Fin m) (z : Fin m → ℂ) : MvPolynomial.eval z (r a b) =
    deriv (fun t : ℝ => MvPolynomial.eval z (q (y + t • EuclideanSpace.single i 1) j a b)) 0 -
      deriv (fun t : ℝ => MvPolynomial.eval z (q (y + t • EuclideanSpace.single j 1) i a b)) 0 := by
  obtain ⟨S, hS⟩ := exists_eval_eq_sum m 2
  have h : ∀ v j, deriv (fun t : ℝ => MvPolynomial.eval z (q (y + t • v) j a b)) 0 =
      ∑ e ∈ S, deriv (fun t : ℝ => (q (y + t • v) j a b).coeff e) 0 * ∏ a, z a ^ e a :=
    fun v j => ((HasDerivAt.fun_sum fun e _ =>
      (hZ.hasDerivAt_coeff hy v j a b e).mul_const _).congr_of_eventuallyEq
        ((hZ.eventually_mem hy v).mono fun t ht =>
          hS _ (hZ.isHomogeneous_tensor _ ht j a b) z)).deriv
  rw [hS _ (hZ.isHomogeneous_exterior hr hy a b), h, h, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun e _ => by rw [hr, sub_mul]

end Exterior

/-- The derivative of a polynomial in the coordinates of one point along a curve. -/
theorem hasDerivAt_eval_curve (hy : y ∈ W) (hγ0 : γ 0 = y) {v : EuclideanSpace ℝ (Fin N)}
    (hγ' : HasDerivAt γ v 0) (P : MvPolynomial (Fin m) ℂ) (p : IrrTotal Q) :
    HasDerivAt (fun t => MvPolynomial.eval (Z (γ t) p.1) P)
      (deriv (fun t : ℝ => MvPolynomial.eval (Z (y + t • v) p.1) P) 0) 0 := by
  subst hγ0
  have hd := (hZ.contDiffAt_eval hy p P).differentiableAt (by simp)
  exact (hd.hasFDerivAt.comp_hasDerivAt 0 hγ').congr_deriv hd.lineDeriv_eq_fderiv.symm

/-- The derivative of the second order operator on a polynomial, at a moving point. -/
theorem hasDerivAt_eval_operator (hy : y ∈ W) (hγ0 : γ 0 = y) {v : EuclideanSpace ℝ (Fin N)}
    (hγ' : HasDerivAt γ v 0) (j : Fin N) (P : MvPolynomial (Fin m) ℂ) (p : IrrTotal Q) :
    HasDerivAt (fun t => MvPolynomial.eval (Z (γ t) p.1) (SecondOrder.operator (q (γ t) j) P))
      (∑ a, ∑ b, deriv (fun t : ℝ => MvPolynomial.eval (Z y p.1) (q (y + t • v) j a b)) 0 *
          MvPolynomial.eval (Z y p.1) (MvPolynomial.pderiv a (MvPolynomial.pderiv b P)) +
        deriv (fun t : ℝ => MvPolynomial.eval (Z (y + t • v) p.1)
          (SecondOrder.operator (q y j) P)) 0) 0 := by
  subst hγ0
  set z := Z (γ 0) p.1
  have hT := fun a b => ((hZ.contDiffAt_tensor hy j a b z).differentiableAt (by simp))
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : EuclideanSpace ℝ (Fin N) × (Fin m → ℂ) → ℂ, ∀ y z, Φ (y, z) =
      ∑ a, ∑ b, MvPolynomial.eval z (q y j a b) *
        MvPolynomial.eval z (MvPolynomial.pderiv a (MvPolynomial.pderiv b P)) :=
    ⟨fun x => ∑ a, ∑ b, MvPolynomial.eval x.2 (q x.1 j a b) *
      MvPolynomial.eval x.2 (MvPolynomial.pderiv a (MvPolynomial.pderiv b P)), fun _ _ => rfl⟩
  have hop : ∀ y z, MvPolynomial.eval z (SecondOrder.operator (q y j) P) = Φ (y, z) := fun y z => by
    simp only [hΦ, SecondOrder.operator_apply, map_sum, map_mul]
  have hd : DifferentiableAt ℝ Φ (γ 0, z) := by
    refine DifferentiableAt.congr_of_eventuallyEq (DifferentiableAt.fun_sum (u := Finset.univ)
      fun a _ => DifferentiableAt.fun_sum (u := Finset.univ) fun b _ => (hT a b).mul ?_)
        (.of_forall fun x => hΦ x.1 x.2)
    exact DifferentiableAt.comp (f := Prod.snd) _
      ((contDiff_eval _).differentiable (by simp) _) differentiableAt_snd
  have hζ : DifferentiableAt ℝ (fun y => Z y p.1) (γ 0) :=
    differentiableAt_pi.2 fun a => (hZ.hasFDerivAt_frame hy p a).differentiableAt
  have h1 := HasFDerivAt.comp_hasDerivAt (f := fun t => (γ t, Z (γ t) p.1)) 0 hd.hasFDerivAt
    (hγ'.prodMk (hζ.hasFDerivAt.comp_hasDerivAt 0 hγ'))
  have hl := hasFDerivAt_prodMk_left (𝕜 := ℝ) (γ 0) z
  have h2 : HasDerivAt (fun t : ℝ => Φ (γ 0 + t • v, z)) (fderiv ℝ Φ (γ 0, z) (v, 0)) 0 :=
    (HasFDerivAt.comp (f := fun y => (y, z)) (γ 0) hd.hasFDerivAt hl).hasLineDerivAt v
  have hr : HasFDerivAt (fun y => (γ 0, Z y p.1)) (ContinuousLinearMap.prod 0 (fderiv ℝ
      (fun y => Z y p.1) (γ 0))) (γ 0) := (hasFDerivAt_const (γ 0) (γ 0)).prodMk hζ.hasFDerivAt
  have h3 : HasDerivAt (fun t : ℝ => Φ (γ 0, Z (γ 0 + t • v) p.1))
      (fderiv ℝ Φ (γ 0, z) (0, fderiv ℝ (fun y => Z y p.1) (γ 0) v)) 0 :=
    (HasFDerivAt.comp (f := fun y => (γ 0, Z y p.1)) (γ 0) hd.hasFDerivAt hr).hasLineDerivAt v
  have h4 : ∀ a b, HasDerivAt (fun t : ℝ => MvPolynomial.eval z (q (γ 0 + t • v) j a b))
      (deriv (fun t : ℝ => MvPolynomial.eval z (q (γ 0 + t • v) j a b)) 0) 0 := fun a b =>
    HasDerivAt.differentiableAt ((HasFDerivAt.comp (f := fun y => (y, z)) (γ 0)
      (hT a b).hasFDerivAt hl).hasLineDerivAt v) |>.hasDerivAt
  have h5 := HasDerivAt.fun_sum (u := Finset.univ) fun a _ => HasDerivAt.fun_sum
    (u := Finset.univ) fun b _ => (h4 a b).mul_const
      (MvPolynomial.eval z (MvPolynomial.pderiv a (MvPolynomial.pderiv b P)))
  simp only [← hΦ] at h5
  simp only [hop]
  rw [h5.unique h2, h3.deriv, ← map_add, Prod.mk_add_mk, add_zero, zero_add]
  exact h1

variable {U : EuclideanSpace ℝ (Fin N) → Fin N → (IrrTotal Q → ℂ) → IrrTotal Q → ℂ}
  (hU : IsCoordinateFamily Q C k U)

include hU

/-- The chain rule for the operators on a polynomial in the coordinates. -/
theorem hasDerivAt_operator (hγ : ContDiff ℝ ∞ γ) (hγ0 : γ 0 = y) {i : Fin N}
    (hγ' : HasDerivAt γ (EuclideanSpace.single i 1) 0) (hγW : ∀ t, γ t ∈ W) (j : Fin N)
    {P : MvPolynomial (Fin m) ℂ} (hP : P.IsHomogeneous k) (p : IrrTotal Q) :
    HasDerivAt (fun t => U (γ t) j (fun p => MvPolynomial.eval (Z (γ t) p.1) P) p)
      (deriv (fun t : ℝ => U (y + t • EuclideanSpace.single i 1) j
          (fun p => MvPolynomial.eval (Z y p.1) P) p) 0 +
        U y j (fun p => deriv (fun t : ℝ =>
          MvPolynomial.eval (Z (y + t • EuclideanSpace.single i 1) p.1) P) 0) p) 0 := by
  have h := hU.hasDerivAt_comp hγ' j
    (s := fun t p => MvPolynomial.eval (Z (γ t) p.1) P)
    (fun t => hZ.eval_mem_smoothSections (hγW t) hP) (hZ.contMDiff_eval_curve hγ hγW P) p
  subst hγ0
  refine h.congr_deriv (congrArg₂ (· + ·) ?_ (congrFun (congrArg _ (funext fun p =>
    (hZ.hasDerivAt_eval_curve (hγW 0) rfl hγ' P p).deriv)) p))
  rw [Finset.sum_eq_single i (fun b _ hb => by simp [hb]) (fun h => absurd (Finset.mem_univ i) h)]
  simp

variable {c : EuclideanSpace ℝ (Fin N) → Fin N → ℂ}
  (hUZ : ∀ y ∈ W, ∀ i, ∀ P : MvPolynomial (Fin m) ℂ, P.IsHomogeneous k → ∀ p : IrrTotal Q,
    deriv (fun t : ℝ => MvPolynomial.eval (Z (y + t • EuclideanSpace.single i 1) p.1) P) 0 -
      U y i (fun p => MvPolynomial.eval (Z y p.1) P) p =
    MvPolynomial.eval (Z y p.1) (SecondOrder.operator (q y i) P) / (2 * (k : ℕ) + m) +
      c y i * MvPolynomial.eval (Z y p.1) P)

include hUZ

/-- The derivative of the correction of the connection in the coordinates. -/
theorem hasDerivAt_correction (hγ : ContDiff ℝ ∞ γ) (hγ0 : γ 0 = y) {i : Fin N}
    (hγ' : HasDerivAt γ (EuclideanSpace.single i 1) 0) (hγW : ∀ t, γ t ∈ W) (j : Fin N)
    {P : MvPolynomial (Fin m) ℂ} (hP : P.IsHomogeneous k) (p : IrrTotal Q) :
    HasDerivAt (fun t => MvPolynomial.eval (Z (γ t) p.1) (SecondOrder.operator (q (γ t) j) P) /
        (2 * (k : ℕ) + m) + c (γ t) j * MvPolynomial.eval (Z (γ t) p.1) P)
      (fderiv ℝ (fderiv ℝ fun y => MvPolynomial.eval (Z y p.1) P) y (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1) -
        (deriv (fun t : ℝ => U (y + t • EuclideanSpace.single i 1) j
            (fun p => MvPolynomial.eval (Z y p.1) P) p) 0 +
          U y j (fun p => deriv (fun t : ℝ =>
            MvPolynomial.eval (Z (y + t • EuclideanSpace.single i 1) p.1) P) 0) p)) 0 := by
  have hy : y ∈ W := hγ0 ▸ hγW 0
  have h1 : HasDerivAt (fun t => fderiv ℝ (fun y => MvPolynomial.eval (Z y p.1) P) (γ t)
      (EuclideanSpace.single j 1)) (fderiv ℝ (fderiv ℝ fun y => MvPolynomial.eval (Z y p.1) P) y
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) 0 := by
    have h2 := (((hZ.contDiffAt_eval hy p P).fderiv_right (m := ∞) (by simp)).differentiableAt
      (by simp)).hasFDerivAt
    subst hγ0
    have h3 := (h2.comp_hasDerivAt 0 hγ').clm_apply
      (hasDerivAt_const (0 : ℝ) (EuclideanSpace.single j (1 : ℝ)))
    simpa using h3
  exact (h1.sub (hZ.hasDerivAt_operator hU hγ hγ0 hγ' hγW j hP p)).congr_of_eventuallyEq
    (.of_forall fun t => (hUZ _ (hγW t) j P hP p).symm.trans (congrArg (· - _)
      ((hZ.contDiffAt_eval (hγW t) p P).differentiableAt (by simp)).lineDeriv_eq_fderiv))

/-- The numbers by which the connection differs from its part of second order are differentiable
along curves. -/
theorem differentiableAt_number (hγ : ContDiff ℝ ∞ γ) (hγ0 : γ 0 = y) {i : Fin N}
    (hγ' : HasDerivAt γ (EuclideanSpace.single i 1) 0) (hγW : ∀ t, γ t ∈ W) (j : Fin N)
    (p : IrrTotal Q) : DifferentiableAt ℝ (fun t => c (γ t) j) 0 := by
  have hy : y ∈ W := hγ0 ▸ hγW 0
  obtain ⟨a, ha⟩ := Function.ne_iff.1 (hZ.ne_zero y hy p.1)
  have hP : (MvPolynomial.X a ^ (k : ℕ) : MvPolynomial (Fin m) ℂ).IsHomogeneous k := by
    simpa using (MvPolynomial.isHomogeneous_X ℂ a).pow k
  have h1 := (hZ.hasDerivAt_correction hU hUZ hγ hγ0 hγ' hγW j hP p).sub
    ((hZ.hasDerivAt_eval_operator hy hγ0 hγ' j (MvPolynomial.X a ^ (k : ℕ)) p).div_const
      (2 * (k : ℕ) + m : ℂ))
  have h2 := hZ.hasDerivAt_eval_curve hy hγ0 hγ' (MvPolynomial.X a ^ (k : ℕ)) p
  have h0 : MvPolynomial.eval (Z (γ 0) p.1) (MvPolynomial.X a ^ (k : ℕ)) ≠ 0 := by
    rw [hγ0, map_pow, MvPolynomial.eval_X]
    exact pow_ne_zero _ ha
  refine (h1.div h2 h0).differentiableAt.congr_of_eventuallyEq ?_
  filter_upwards [h2.continuousAt.eventually_ne h0] with t ht
  simp only [Pi.sub_apply, Pi.div_apply, add_sub_cancel_left]
  exact (mul_div_cancel_right₀ _ ht).symm

/-- The derivative of the operators of the connection in the coordinates. -/
theorem deriv_operator_eq (hγ : ContDiff ℝ ∞ γ) (hγ0 : γ 0 = y) {i : Fin N}
    (hγ' : HasDerivAt γ (EuclideanSpace.single i 1) 0) (hγW : ∀ t, γ t ∈ W) (j : Fin N)
    {P : MvPolynomial (Fin m) ℂ} (hP : P.IsHomogeneous k) (p : IrrTotal Q) :
    fderiv ℝ (fderiv ℝ fun y => MvPolynomial.eval (Z y p.1) P) y (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) -
      (deriv (fun t : ℝ => U (y + t • EuclideanSpace.single i 1) j
          (fun p => MvPolynomial.eval (Z y p.1) P) p) 0 +
        U y j (fun p => deriv (fun t : ℝ =>
          MvPolynomial.eval (Z (y + t • EuclideanSpace.single i 1) p.1) P) 0) p) =
    (∑ a, ∑ b, deriv (fun t : ℝ => MvPolynomial.eval (Z y p.1)
          (q (y + t • EuclideanSpace.single i 1) j a b)) 0 *
        MvPolynomial.eval (Z y p.1) (MvPolynomial.pderiv a (MvPolynomial.pderiv b P)) +
      deriv (fun t : ℝ => MvPolynomial.eval (Z (y + t • EuclideanSpace.single i 1) p.1)
        (SecondOrder.operator (q y j) P)) 0) / (2 * (k : ℕ) + m) +
    (deriv (fun t => c (γ t) j) 0 * MvPolynomial.eval (Z y p.1) P + c y j *
      deriv (fun t : ℝ => MvPolynomial.eval (Z (y + t • EuclideanSpace.single i 1) p.1) P) 0) := by
  have hy : y ∈ W := hγ0 ▸ hγW 0
  have h := (hZ.hasDerivAt_correction hU hUZ hγ hγ0 hγ' hγW j hP p).unique
    (((hZ.hasDerivAt_eval_operator hy hγ0 hγ' j P p).div_const _).add
      ((hZ.differentiableAt_number hU hUZ hγ hγ0 hγ' hγW j p).hasDerivAt.mul
        (hZ.hasDerivAt_eval_curve hy hγ0 hγ' P p)))
  rwa [hγ0] at h

/-- **The curvature of Hitchin's connection in homogeneous coordinates.**  Operators that act in a
Hitchin frame by the tensors of the variations of the complex structure have scalar curvature, if
the bracket of the symbols of the tensors is their exterior derivative. -/
theorem exists_coordCurvature_eq (hy : y ∈ W) {i j : Fin N}
    {r : Fin m → Fin m → MvPolynomial (Fin m) ℂ}
    (hr : ∀ a b e, (r a b).coeff e =
      deriv (fun t : ℝ => (q (y + t • EuclideanSpace.single i 1) j a b).coeff e) 0 -
        deriv (fun t : ℝ => (q (y + t • EuclideanSpace.single j 1) i a b).coeff e) 0) {c' : ℂ}
    (h : SecondOrder.bracket (SecondOrder.symbol (q y i)) (SecondOrder.symbol (q y j)) =
      -(2 • (SecondOrder.symbol r * SecondOrder.pairing (Fin m))) +
        c' • SecondOrder.pairing (Fin m) ^ 3) :
    ∃ ρ : ℂ, ∀ s ∈ Q.verlindeFibre k (C.lift y) (C.isTeichmullerPoint_lift y), ∀ p,
      coordCurvature U y i j s p = ρ * s p := by
  obtain ⟨γ₁, hγ₁, h01, h11, hW1⟩ := exists_contDiff_curve hZ.isOpen hy (EuclideanSpace.single i 1)
  obtain ⟨γ₂, hγ₂, h02, h12, hW2⟩ := exists_contDiff_curve hZ.isOpen hy (EuclideanSpace.single j 1)
  refine ⟨(k * (k - 1) * (3 / 2 * (m + 2) + (k - 2)) * c' : ℂ) / (2 * (k : ℕ) + m) ^ 2 +
    deriv (fun t => c (γ₁ t) j) 0 - deriv (fun t => c (γ₂ t) i) 0, fun s hs p => ?_⟩
  obtain ⟨P, hP, hsP⟩ := hZ.exists_isHomogeneous y hy k s hs
  obtain rfl : s = fun p => MvPolynomial.eval (Z y p.1) P := funext hsP
  have hk : (2 * (k : ℕ) + m : ℂ) ≠ 0 := by
    have := k.pos
    exact_mod_cast (by omega : 2 * (k : ℕ) + m ≠ 0)
  have hmem := fun {R : MvPolynomial (Fin m) ℂ} => hZ.eval_mem_smoothSections (k := k) hy (P := R)
  have hH := fun i => SecondOrder.isHomogeneous_operator (hZ.isHomogeneous_tensor y hy i) hP
  -- the operators on the operators
  have hUU : ∀ (i j : Fin N) (γ : ℝ → EuclideanSpace ℝ (Fin N)), ContDiff ℝ ∞ γ → γ 0 = y →
      HasDerivAt γ (EuclideanSpace.single j 1) 0 → (∀ t, γ t ∈ W) →
      U y i (U y j fun p => MvPolynomial.eval (Z y p.1) P) p =
        U y i (fun p => deriv (fun t : ℝ =>
          MvPolynomial.eval (Z (y + t • EuclideanSpace.single j 1) p.1) P) 0) p -
        U y i (fun p => MvPolynomial.eval (Z y p.1) (SecondOrder.operator (q y j) P)) p /
          (2 * (k : ℕ) + m) - c y j * U y i (fun p => MvPolynomial.eval (Z y p.1) P) p := by
    intro i j γ hγ h0 h1 hγW
    obtain ⟨L, hL⟩ := hU.exists_linearMap y i
    have hD : (fun p : IrrTotal Q => deriv (fun t : ℝ =>
        MvPolynomial.eval (Z (y + t • EuclideanSpace.single j 1) p.1) P) 0) ∈
        Q.smoothSections k := by
      have h2 := deriv_mem_smoothSections
        (fun t => hZ.eval_mem_smoothSections (hγW t) hP) (hZ.contMDiff_eval_curve hγ hγW P) 0
      simpa only [(hZ.hasDerivAt_eval_curve hy h0 h1 P _).deriv] using h2
    have h3 : (U y j fun p => MvPolynomial.eval (Z y p.1) P) =
        (fun p : IrrTotal Q => deriv (fun t : ℝ =>
          MvPolynomial.eval (Z (y + t • EuclideanSpace.single j 1) p.1) P) 0) -
        (2 * (k : ℕ) + m : ℂ)⁻¹ • (fun p : IrrTotal Q =>
          MvPolynomial.eval (Z y p.1) (SecondOrder.operator (q y j) P)) -
        c y j • fun p : IrrTotal Q => MvPolynomial.eval (Z y p.1) P := funext fun p => by
      have := hUZ y hy j P hP p
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination -this
    rw [← hL _ (hU.mem_smoothSections y j _ (hmem hP)), h3, map_sub, map_sub, map_smul, map_smul,
      hL _ hD, hL _ (hmem (hH j)), hL _ (hmem hP)]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have e1 := hZ.deriv_operator_eq hU hUZ hγ₁ h01 h11 hW1 j hP p
  have e1' := hZ.deriv_operator_eq hU hUZ hγ₂ h02 h12 hW2 i hP p
  rw [((hZ.contDiffAt_eval hy p P).of_le (m := 2) (by norm_cast)).isSymmSndFDerivAt (by simp)
    (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)] at e1'
  have e2 := hUZ y hy i _ (hH j) p
  have e2' := hUZ y hy j _ (hH i) p
  have e3 := hUZ y hy i P hP p
  have e3' := hUZ y hy j P hP p
  have e5 := congrArg (MvPolynomial.eval (Z y p.1)) (SecondOrder.commutator_operator
    (hZ.tensor_symm y hy i) (hZ.tensor_symm y hy j) (hZ.exterior_symm hr hy)
    (hZ.divergence_tensor y hy i) (hZ.divergence_tensor y hy j) (hZ.divergence_exterior hr hy)
    (hZ.isHomogeneous_exterior hr hy) h hP)
  have e6 : ∑ a, ∑ b, deriv (fun t : ℝ => MvPolynomial.eval (Z y p.1)
          (q (y + t • EuclideanSpace.single i 1) j a b)) 0 *
        MvPolynomial.eval (Z y p.1) (MvPolynomial.pderiv a (MvPolynomial.pderiv b P)) -
      ∑ a, ∑ b, deriv (fun t : ℝ => MvPolynomial.eval (Z y p.1)
          (q (y + t • EuclideanSpace.single j 1) i a b)) 0 *
        MvPolynomial.eval (Z y p.1) (MvPolynomial.pderiv a (MvPolynomial.pderiv b P)) =
      MvPolynomial.eval (Z y p.1) (SecondOrder.operator r P) := by
    simp only [SecondOrder.operator_apply, map_sum, map_mul, hZ.eval_exterior hr hy, sub_mul,
      Finset.sum_sub_distrib]
  simp only [map_sub, map_add, map_neg, map_mul, map_natCast, MvPolynomial.smul_eval, nsmul_eq_mul,
    Fintype.card_fin] at e5
  simp only [coordCurvature, hUU i j γ₂ hγ₂ h02 h12 hW2, hUU j i γ₁ hγ₁ h01 h11 hW1]
  push_cast at e5
  have hw := inv_mul_cancel₀ hk
  simp only [div_eq_mul_inv, ← inv_pow] at e1 e1' e2 e2' e3 e3' ⊢
  set w := (2 * (k : ℕ) + m : ℂ)⁻¹
  linear_combination e1 - e1' + w * e2 - w * e2' + c y j * e3 - c y i * e3' + w ^ 2 * e5 +
    w * e6 - w * MvPolynomial.eval (Z y p.1) (SecondOrder.operator r P) * hw

end IsHitchinFrame

end FurtherTheory.Faithful

end
