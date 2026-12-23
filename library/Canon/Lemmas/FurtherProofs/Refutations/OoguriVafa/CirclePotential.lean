/-
A Kähler form of the resolved conifold for which the conormal of the great circle is Lagrangian.
-/
import Canon.Lemmas.FurtherProofs.Refutations.OoguriVafa.CircleTorus
import Canon.Lemmas.FurtherProofs.Refutations.OoguriVafa.ScaledPotential

/-!
# A Kähler form for the conormal of the great circle

The conormal of the great circle, shifted by one, is Lagrangian for the form of the cone, but not
for the standard Kähler forms of the resolved conifold.  A potential corrects this.

## Main results

* `FurtherProofs.OoguriVafa.circlePotential`: the potential.
* `FurtherProofs.OoguriVafa.areaForm_add_potentialForm_circleTorus`: the area form of the line,
  corrected by the potential, vanishes on the torus.
-/

open ConifoldTransition ConifoldTransition.ResolvedConifoldTest Real SkeinCount Set
open scoped ComplexConjugate ContDiff RealInnerProductSpace

noncomputable section

namespace FurtherProofs.OoguriVafa

/-- The potentials `W ↦ g (W / ν)` for the correction `g`, extended to `ν = 0`. -/
def scaledPotential (p : ℝ × (Fin 2 → Fin 2 → ℂ)) : ℝ :=
  (‖p.2 0 1‖ ^ 2 - ‖p.2 1 0‖ ^ 2) / ((∑ i, ∑ j, ‖p.2 i j‖ ^ 2) + 4 * p.1 ^ 2) -
    4 * p.1 ^ 2 * (‖p.2 0 0‖ ^ 2 - ‖p.2 1 1‖ ^ 2 - 4 * p.1 ^ 2) /
      ((∑ i, ∑ j, ‖p.2 i j‖ ^ 2) ^ 2 + 16 * p.1 ^ 4)

/-- The potential that corrects the standard form. -/
def circlePotential (W : Fin 2 → Fin 2 → ℂ) : ℝ := scaledPotential (1, W)

/-- The squares of the entries of a matrix add up to a positive number. -/
theorem sum_norm_sq_pos {W : Fin 2 → Fin 2 → ℂ} (hW : W ≠ 0) : 0 < ∑ i, ∑ j, ‖W i j‖ ^ 2 := by
  have h := norm_sq_le_sum_normSq W
  simp only [Complex.normSq_eq_norm_sq] at h
  exact (pow_pos (norm_pos_iff.2 hW) 2).trans_le h

/-- The scaled potentials are smooth where one of the denominators cannot vanish. -/
theorem contDiffAt_scaledPotential {p : ℝ × (Fin 2 → Fin 2 → ℂ)} (hp : p.1 ≠ 0 ∨ p.2 ≠ 0) :
    ContDiffAt ℝ ∞ scaledPotential p := by
  have he : ∀ i j, ContDiff ℝ ∞ fun q : ℝ × (Fin 2 → Fin 2 → ℂ) => ‖q.2 i j‖ ^ 2 := fun i j =>
    ContDiff.norm_sq ℝ (by fun_prop)
  have hN : ContDiff ℝ ∞ fun q : ℝ × (Fin 2 → Fin 2 → ℂ) => ∑ i, ∑ j, ‖q.2 i j‖ ^ 2 :=
    ContDiff.sum fun i _ => ContDiff.sum fun j _ => he i j
  have hν : ContDiff ℝ ∞ fun q : ℝ × (Fin 2 → Fin 2 → ℂ) => q.1 := contDiff_fst
  have hN0 : 0 ≤ ∑ i, ∑ j, ‖p.2 i j‖ ^ 2 := by positivity
  have h0 : 0 < (∑ i, ∑ j, ‖p.2 i j‖ ^ 2) + 4 * p.1 ^ 2 ∧
      0 < (∑ i, ∑ j, ‖p.2 i j‖ ^ 2) ^ 2 + 16 * p.1 ^ 4 := by
    rcases hp with hp | hp
    · constructor <;> positivity
    · have := sum_norm_sq_pos hp
      constructor <;> positivity
  exact ((((he 0 1).sub (he 1 0)).contDiffAt.div (hN.add (contDiff_const.mul (hν.pow 2))).contDiffAt
    h0.1.ne').sub (((contDiff_const.mul (hν.pow 2)).mul (((he 0 0).sub (he 1 1)).sub
      (contDiff_const.mul (hν.pow 2)))).contDiffAt.div
        ((hN.pow 2).add (contDiff_const.mul (hν.pow 4))).contDiffAt h0.2.ne'))

/-- The potential is smooth. -/
theorem contDiff_circlePotential : ContDiff ℝ ∞ circlePotential :=
  contDiff_iff_contDiffAt.2 fun W => (contDiffAt_scaledPotential (.inl one_ne_zero)).comp W
    (contDiffAt_const.prodMk contDiffAt_id)

/-- The scaled potentials. -/
theorem circlePotential_smul {ν : ℝ} (hν : ν ∈ Ioc (0 : ℝ) 1) (W : Fin 2 → Fin 2 → ℂ) :
    circlePotential (ν⁻¹ • W) = scaledPotential (ν, W) := by
  have h0 : ν ≠ 0 := hν.1.ne'
  simp only [circlePotential, scaledPotential, Pi.smul_apply, norm_smul, mul_pow,
    ← Finset.mul_sum, norm_inv, norm_eq_abs, inv_pow, sq_abs]
  have hN : 0 ≤ ∑ i, ∑ j, ‖W i j‖ ^ 2 := by positivity
  generalize ∑ i, ∑ j, ‖W i j‖ ^ 2 = N at hN
  have h1 : N + 4 * ν ^ 2 ≠ 0 := by positivity
  have h2 : N ^ 2 + 16 * ν ^ 4 ≠ 0 := by positivity
  have h3 : (ν ^ 2)⁻¹ * N + 4 * 1 ^ 2 = (N + 4 * ν ^ 2) / ν ^ 2 := by field_simp
  have h4 : ((ν ^ 2) ^ 2)⁻¹ * N ^ 2 + 16 * 1 ^ 4 = (N ^ 2 + 16 * ν ^ 4) / ν ^ 4 := by field_simp
  rw [h3, h4]
  field_simp

/-- The derivative of the potential at the matrices on which its numerators vanish. -/
theorem fderiv_circlePotential {W : Fin 2 → Fin 2 → ℂ} (h1 : ‖W 0 1‖ ^ 2 = ‖W 1 0‖ ^ 2)
    (h2 : ‖W 0 0‖ ^ 2 - ‖W 1 1‖ ^ 2 = 4) (V : Fin 2 → Fin 2 → ℂ) :
    fderiv ℝ circlePotential W V =
      2 * (⟪W 0 1, V 0 1⟫ - ⟪W 1 0, V 1 0⟫) / ((∑ i, ∑ j, ‖W i j‖ ^ 2) + 4) -
        8 * (⟪W 0 0, V 0 0⟫ - ⟪W 1 1, V 1 1⟫) / ((∑ i, ∑ j, ‖W i j‖ ^ 2) ^ 2 + 16) := by
  let N : (Fin 2 → Fin 2 → ℂ) → ℝ := fun W => ∑ i, ∑ j, ‖W i j‖ ^ 2
  have he : ∀ i j, ContDiff ℝ ∞ fun W : Fin 2 → Fin 2 → ℂ => ‖W i j‖ ^ 2 := fun i j =>
    ContDiff.norm_sq ℝ (by fun_prop)
  have hN : ContDiff ℝ ∞ N := ContDiff.sum fun i _ => ContDiff.sum fun j _ => he i j
  have hN0 : 0 ≤ N W := by positivity
  let c : ℝ → Fin 2 → Fin 2 → ℂ := fun t => W + t • V
  have hc : HasDerivAt c V 0 := by
    simpa [c] using ((hasDerivAt_id (0 : ℝ)).smul_const V).const_add W
  have hc0 : c 0 = W := by simp [c]
  have hn : ∀ i j, HasDerivAt (fun t => ‖c t i j‖ ^ 2) (2 * ⟪W i j, V i j⟫) 0 := fun i j => by
    have h := (hasDerivAt_pi.1 (hasDerivAt_pi.1 hc i) j).norm_sq
    rwa [hc0] at h
  have hA : DifferentiableAt ℝ (fun t => (N (c t) + 4)⁻¹) 0 := by
    refine DifferentiableAt.inv ?_ (by rw [hc0]; positivity)
    exact ((hN.differentiable (by simp)).differentiableAt.comp 0 hc.differentiableAt).add_const 4
  have hB : DifferentiableAt ℝ (fun t => (N (c t) ^ 2 + 16)⁻¹) 0 := by
    refine DifferentiableAt.inv ?_ (by rw [hc0]; positivity)
    exact (((hN.differentiable (by simp)).differentiableAt.comp 0
      hc.differentiableAt).pow 2).add_const 16
  have h3 := (((hn 0 1).sub (hn 1 0)).mul hA.hasDerivAt).sub
    ((((hn 0 0).sub (hn 1 1)).sub_const 4).mul hB.hasDerivAt |>.const_mul 4)
  have hg := (contDiff_circlePotential.differentiable (by simp) W).hasFDerivAt
  have h4 := (hg.comp_hasDerivAt_of_eq 0 hc hc0.symm).unique
    (h3.congr_of_eventuallyEq (.of_forall fun t => by
      simp [circlePotential, scaledPotential, N, div_eq_mul_inv]
      ring))
  rw [h4]
  simp [hc0, h1, h2, N, div_eq_mul_inv]
  ring

/-- A real factor does not count in the angular velocity of a curve in the plane. -/
theorem inner_I_mul_deriv {ρ : ℝ → ℝ} {m : ℝ → ℂ} {m' f' : ℂ} (hρ : DifferentiableAt ℝ ρ 0)
    (hm : HasDerivAt m m' 0) (hf : HasDerivAt (fun u => (ρ u : ℂ) * m u) f' 0) :
    ⟪(ρ 0 : ℂ) * m 0, Complex.I * f'⟫ = ρ 0 ^ 2 * ⟪m 0, Complex.I * m'⟫ := by
  rw [hf.unique (hρ.hasDerivAt.ofReal_comp.mul hm)]
  simp only [Complex.inner]
  simp
  ring

/-- The transferred conormal is smooth. -/
theorem contDiff_circleTorus : ContDiff ℝ ∞ circleTorus :=
  contDiff_conifoldMap_comp (isKnotFrame_greatCircle.contDiff_displacedTorus 1) circleConormal_mem

/-- The angular velocities of the entries of the matrix and of the line of the torus. -/
theorem circleTorus_velocities (x a : ℝ × ℂ) :
    ⟪(circleTorus x).2 0 0, Complex.I * (fderiv ℝ circleTorus x a).2 0 0⟫ =
        -((radius x.2 + 1) ^ 2 * a.1 / radius x.2) ∧
      ⟪(circleTorus x).2 1 1, Complex.I * (fderiv ℝ circleTorus x a).2 1 1⟫ =
        (radius x.2 - 1) ^ 2 * a.1 / radius x.2 ∧
      ⟪(circleTorus x).2 0 1, Complex.I * (fderiv ℝ circleTorus x a).2 0 1⟫ =
        -((x.2.re * a.2.im - x.2.im * a.2.re) / radius x.2) ∧
      ⟪(circleTorus x).2 1 0, Complex.I * (fderiv ℝ circleTorus x a).2 1 0⟫ =
        (x.2.re * a.2.im - x.2.im * a.2.re) / radius x.2 ∧
      (circleTorus x).1 0 * (fderiv ℝ circleTorus x a).1 1 -
          (circleTorus x).1 1 * (fderiv ℝ circleTorus x a).1 0 =
        -((x.2.re * a.2.im - x.2.im * a.2.re + a.1 * (radius x.2 ^ 2 - 1)) / radius x.2 ^ 2) := by
  let c : ℝ → ℝ × ℂ := fun u => x + u • a
  have hc : HasDerivAt c a 0 := by
    simpa [c] using ((hasDerivAt_id (0 : ℝ)).smul_const a).const_add x
  have hc0 : c 0 = x := by simp [c]
  have hD := (contDiff_circleTorus.differentiable (by simp)
    x).hasFDerivAt.comp_hasDerivAt_of_eq 0 hc hc0.symm
  have hr : DifferentiableAt ℝ (fun u => radius (c u).2) 0 := by
    have h : DifferentiableAt ℝ (fun u => 1 + ‖(c u).2‖ ^ 2) 0 :=
      (hc.differentiableAt.snd.norm_sq ℝ).const_add 1
    exact h.sqrt (by positivity)
  have hr0 := radius_pos x.2
  have hq : DifferentiableAt ℝ (fun u => (√(radius (c u).2))⁻¹) 0 := by
    refine (hr.sqrt ?_).inv ?_ <;> rw [hc0] <;> positivity
  have hW : ∀ i j, HasDerivAt (fun u => (circleTorus (c u)).2 i j)
      ((fderiv ℝ circleTorus x a).2 i j) 0 := fun i j => hasDerivAt_pi.1 (hasDerivAt_pi.1
    ((ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) (Fin 2 → Fin 2 → ℂ)).hasFDerivAt.comp_hasDerivAt 0 hD)
      i) j
  have hn : ∀ i, HasDerivAt (fun u => (circleTorus (c u)).1 i) ((fderiv ℝ circleTorus x a).1 i) 0 :=
    fun i => hasDerivAt_pi.1 ((ContinuousLinearMap.fst ℝ (Fin 3 → ℝ)
      (Fin 2 → Fin 2 → ℂ)).hasFDerivAt.comp_hasDerivAt 0 hD) i
  have h0 : HasDerivAt (fun u => (c u).2) a.2 0 :=
    (ContinuousLinearMap.snd ℝ ℝ ℂ).hasFDerivAt.comp_hasDerivAt 0 hc
  have h1 : HasDerivAt (fun u => ((c u).1 : ℂ) * Complex.I) (a.1 * Complex.I) 0 :=
    (((ContinuousLinearMap.fst ℝ ℝ ℂ).hasFDerivAt.comp_hasDerivAt 0 hc).ofReal_comp).mul_const _
  have h2 : HasDerivAt (fun u => conj (c u).2) (conj a.2) 0 :=
    Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 h0
  have hsq : (√(radius x.2))⁻¹ ^ 2 = (radius x.2)⁻¹ := by rw [inv_pow, sq_sqrt hr0.le]
  have he : ∀ (z : ℂ) (b : ℝ), z.re = 0 →
      ⟪Complex.exp z, Complex.I * (Complex.exp z * (b * Complex.I))⟫ = -b := fun z b hz => by
    have h3 : conj (Complex.exp z) * Complex.exp z = 1 := by
      rw [← Complex.exp_conj, ← Complex.exp_add, add_comm, Complex.add_conj, hz]
      simp
    rw [Complex.inner, show Complex.I * (Complex.exp z * (b * Complex.I)) * conj (Complex.exp z) =
      ((-b : ℝ) : ℂ) by
        push_cast
        linear_combination (Complex.I * (b * Complex.I)) * h3 + b * Complex.I_sq, Complex.ofReal_re]
  have key : ∀ {ρ : ℝ → ℝ} {m : ℝ → ℂ} {m' : ℂ} {i j : Fin 2}, DifferentiableAt ℝ ρ 0 →
      HasDerivAt m m' 0 → (∀ u, (circleTorus (c u)).2 i j = (ρ u : ℂ) * m u) →
        ⟪(circleTorus x).2 i j, Complex.I * (fderiv ℝ circleTorus x a).2 i j⟫ =
          ρ 0 ^ 2 * ⟪m 0, Complex.I * m'⟫ := fun {ρ m m' i j} hρ hm h => by
    have h3 := h 0
    rw [hc0] at h3
    rw [h3]
    exact inner_I_mul_deriv hρ hm ((hW i j).congr_of_eventuallyEq (.of_forall fun u => (h u).symm))
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [key (hq.mul (hr.add_const 1)) h1.cexp fun u => by simp [circleTorus_snd, mul_assoc]]
    simp only [Pi.mul_apply, hc0, mul_pow, hsq]
    rw [he _ _ (by simp)]
    field_simp
  · rw [key (hq.mul (hr.sub_const 1)) h1.neg.cexp fun u => by simp [circleTorus_snd, mul_assoc]]
    simp only [Pi.mul_apply, Pi.neg_apply, hc0, mul_pow, hsq]
    rw [← neg_mul (a.1 : ℂ), ← Complex.ofReal_neg, he _ _ (by simp)]
    field_simp
  · rw [key hq (h0.const_mul (-Complex.I)) fun u => by simp [circleTorus_snd]]
    simp only [hc0, hsq, Complex.inner]
    simp
    field_simp
    ring
  · rw [key hq (h2.const_mul Complex.I) fun u => by simp [circleTorus_snd]]
    simp only [hc0, hsq, Complex.inner]
    simp
    field_simp
  · have hE : ∀ z : ℂ, z.re = 0 → conj (Complex.exp z) * Complex.exp z = 1 := fun z hz => by
      rw [← Complex.exp_conj, ← Complex.exp_add, add_comm, Complex.add_conj, hz]
      simp
    have hm := (h2.const_mul Complex.I).mul h1.neg.cexp
    have h3 : HasDerivAt
        (fun u => ((circleTorus (c u)).1 0 : ℂ) + (circleTorus (c u)).1 1 * Complex.I)
        ((fderiv ℝ circleTorus x a).1 0 + (fderiv ℝ circleTorus x a).1 1 * Complex.I) 0 :=
      (hn 0).ofReal_comp.add ((hn 1).ofReal_comp.mul_const _)
    have h4 := inner_I_mul_deriv (hr.inv (by rw [hc0]; exact hr0.ne')) hm
      (h3.congr_of_eventuallyEq (.of_forall fun u => by
        simp only [circleTorus_fst, Matrix.cons_val_zero, Matrix.cons_val_one]
        exact (Complex.re_add_im _).symm))
    have h5 : (((radius x.2)⁻¹ : ℝ) * (Complex.I * conj x.2 * Complex.exp (-(x.1 * Complex.I)))) =
        (circleTorus x).1 0 + (circleTorus x).1 1 * Complex.I := by
      simp only [circleTorus_fst, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact (Complex.re_add_im _).symm
    simp only [Pi.inv_apply, Pi.mul_apply, Pi.neg_apply, hc0, h5] at h4
    have h6 := hE (-(x.1 * Complex.I)) (by simp)
    have h7 : ⟪Complex.I * conj x.2 * Complex.exp (-(x.1 * Complex.I)), Complex.I *
        (Complex.I * conj a.2 * Complex.exp (-(x.1 * Complex.I)) + Complex.I * conj x.2 *
          (Complex.exp (-(x.1 * Complex.I)) * -(a.1 * Complex.I)))⟫ =
        x.2.re * a.2.im - x.2.im * a.2.re + a.1 * (radius x.2 ^ 2 - 1) := by
      generalize Complex.exp (-(x.1 * Complex.I)) = E at h6
      rw [Complex.inner, show Complex.I * (Complex.I * conj a.2 * E + Complex.I * conj x.2 *
        (E * -(a.1 * Complex.I))) * conj (Complex.I * conj x.2 * E) =
          Complex.I * (conj a.2 * x.2) + a.1 * (conj x.2 * x.2) by
        simp only [map_mul, Complex.conj_I, Complex.conj_conj]
        linear_combination (-(Complex.I ^ 3 * conj a.2 * x.2) + a.1 * Complex.I ^ 4 * conj x.2 *
          x.2) * h6 + (-(Complex.I * conj a.2 * x.2) + a.1 * (Complex.I ^ 2 - 1) * conj x.2 * x.2) *
            Complex.I_sq]
      rw [radius_sq, Complex.sq_norm, Complex.normSq_apply]
      simp
      ring
    rw [h7, Complex.inner] at h4
    simp at h4
    rw [div_eq_inv_mul]
    linear_combination -h4

/-- A primitive of the area form of the line away from the south pole. -/
def northForm (x : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) :
    ((Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) [⋀^Fin 1]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.ofSubsingleton ℝ _ ℝ 0
    ((1 + x.1 2)⁻¹ • (x.1 0 • lineCoord 1 - x.1 1 • lineCoord 0))

/-- The value of the primitive. -/
theorem northForm_apply (x v : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) :
    northForm x ![v] = (1 + x.1 2)⁻¹ * (x.1 0 * v.1 1 - x.1 1 * v.1 0) := by
  simp [northForm, lineCoord]

/-- The primitive is smooth away from the south pole. -/
theorem differentiableAt_northForm {x : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)} (hx : 1 + x.1 2 ≠ 0) :
    DifferentiableAt ℝ northForm x := by
  have h1 : ∀ i, Differentiable ℝ fun y : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) => y.1 i := fun i => by
    fun_prop
  have h2 : DifferentiableAt ℝ (fun y : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) =>
      (1 + y.1 2)⁻¹ • (y.1 0 • lineCoord 1 - y.1 1 • lineCoord 0)) x :=
    (((h1 2 x).const_add 1).inv hx).smul (((h1 0 x).smul_const _).sub ((h1 1 x).smul_const _))
  exact ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ)
    (E := (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) (F := ℝ)
      (0 : Fin 1)).toContinuousLinearEquiv.toContinuousLinearMap).differentiableAt.comp x h2

/-- The primitive has the area form as its derivative, on tangent vectors. -/
theorem extDeriv_northForm {x u v : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)} (hx : 1 + x.1 2 ≠ 0)
    (hu : u ∈ resolvedConifoldTangent x) (hv : v ∈ resolvedConifoldTangent x) :
    extDeriv northForm x ![u, v] = areaForm x ![u, v] := by
  have h1 : ∀ i, HasFDerivAt (fun y : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) => y.1 i) (lineCoord i) x :=
    fun i => (lineCoord i).hasFDerivAt
  have h2 : ∀ w z : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ), fderiv ℝ (fun y => northForm y ![w]) x z =
      (1 + x.1 2)⁻¹ * (z.1 0 * w.1 1 - z.1 1 * w.1 0) -
        (1 + x.1 2)⁻¹ ^ 2 * z.1 2 * (x.1 0 * w.1 1 - x.1 1 * w.1 0) := fun w z => by
    simp only [northForm_apply]
    have h3 := ((hasDerivAt_inv hx).comp_hasFDerivAt x ((h1 2).const_add 1)).mul
      (((h1 0).mul_const (w.1 1)).sub ((h1 1).mul_const (w.1 0)))
    refine (DFunLike.congr_fun h3.fderiv z).trans ?_
    simp [lineCoord]
    ring
  rw [extDeriv_one_apply (differentiableAt_northForm hx), h2, h2, areaForm_apply]
  have hn := hu.1.1
  have hu' := hu.2.1
  have hv' := hv.2.1
  simp only [dotProduct, Fin.sum_univ_three] at hn hu' hv'
  have h3 : u.1 0 * v.1 1 - v.1 0 * u.1 1 = (x.1 0 * (u.1 1 * v.1 2 - v.1 1 * u.1 2) +
      x.1 1 * (u.1 2 * v.1 0 - v.1 2 * u.1 0) +
        x.1 2 * (u.1 0 * v.1 1 - v.1 0 * u.1 1)) * x.1 2 := by
    linear_combination -(u.1 0 * v.1 1 - v.1 0 * u.1 1) * hn +
      (x.1 1 * u.1 0 - x.1 0 * u.1 1) * hv' + (x.1 0 * v.1 1 - x.1 1 * v.1 0) * hu'
  field_simp
  linear_combination (2 + x.1 2) * h3

/-- On the torus the primitive of the corrected area form is `-dt`. -/
theorem primitive_circleTorus (x a : ℝ × ℂ) :
    northForm (circleTorus x) ![fderiv ℝ circleTorus x a] +
      potentialOneForm circlePotential (circleTorus x) ![fderiv ℝ circleTorus x a] = -a.1 := by
  have hr := radius_pos x.2
  obtain ⟨h1, h2, h3, h4, h5⟩ := circleTorus_velocities x a
  have hN := sum_normSq_circleTorus x
  simp only [Complex.normSq_eq_norm_sq] at hN
  have h6 : ‖(circleTorus x).2 0 1‖ ^ 2 = ‖(circleTorus x).2 1 0‖ ^ 2 := by
    simp [circleTorus_snd]
  have h7 : ‖(circleTorus x).2 0 0‖ ^ 2 - ‖(circleTorus x).2 1 1‖ ^ 2 = 4 := by
    have h8 : ‖(circleTorus x).2 0 0‖ ^ 2 = (√(radius x.2))⁻¹ ^ 2 * (radius x.2 + 1) ^ 2 := by
      simp [circleTorus_snd, mul_pow, Complex.norm_exp, -Complex.ofReal_add]
    have h9 : ‖(circleTorus x).2 1 1‖ ^ 2 = (√(radius x.2))⁻¹ ^ 2 * (radius x.2 - 1) ^ 2 := by
      simp [circleTorus_snd, mul_pow, Complex.norm_exp, -Complex.ofReal_sub]
    rw [h8, h9, inv_pow, sq_sqrt hr.le]
    field_simp
    ring
  have h8 : (circleTorus x).1 2 = (radius x.2)⁻¹ := by simp [circleTorus_fst]
  rw [northForm_apply, h5, h8, potentialOneForm_apply, fderiv_circlePotential h6 h7, hN]
  simp only [Pi.smul_apply, smul_eq_mul, h1, h2, h3, h4]
  field_simp
  ring

/-- The corrected area form vanishes on the torus. -/
theorem areaForm_add_potentialForm_circleTorus (x a b : ℝ × ℂ) :
    areaForm (circleTorus x) ![fderiv ℝ circleTorus x a, fderiv ℝ circleTorus x b] +
      potentialForm circlePotential (circleTorus x)
        ![fderiv ℝ circleTorus x a, fderiv ℝ circleTorus x b] = 0 := by
  have h0 : 1 + (circleTorus x).1 2 ≠ 0 := by
    have hr := radius_pos x.2
    simp only [circleTorus_fst, Matrix.cons_val]
    positivity
  have h1 := differentiableAt_northForm h0
  have h2 : DifferentiableAt ℝ (potentialOneForm circlePotential) (circleTorus x) :=
    (contDiff_potentialOneForm contDiff_circlePotential).differentiable (by simp) _
  have hT : ∀ c, fderiv ℝ circleTorus x c ∈ resolvedConifoldTangent (circleTorus x) :=
    fderiv_mem_resolvedConifoldTangent (contDiff_circleTorus.differentiable (by simp) x)
      (.of_forall fun y => (circleTorus_mem y).1)
  have h3 := extDeriv_pullback (h1.add h2) contDiff_circleTorus.contDiffAt (x := x)
    minSmoothness_two_le
  have h4 : (fun y => ((northForm + potentialOneForm circlePotential)
      (circleTorus y)).compContinuousLinearMap (fderiv ℝ circleTorus y)) = fun _ =>
        ContinuousAlternatingMap.ofSubsingleton ℝ _ ℝ 0 (-ContinuousLinearMap.fst ℝ ℝ ℂ) := by
    funext y
    ext v
    have h5 := primitive_circleTorus y (v 0)
    have h6 : (fderiv ℝ circleTorus y ∘ v) = ![fderiv ℝ circleTorus y (v 0)] := by
      funext i
      fin_cases i
      rfl
    simp [h6, h5]
  have h5 := DFunLike.congr_fun h3 ![a, b]
  rw [h4, extDeriv_one_apply (differentiableAt_const _), extDeriv_add h1 h2] at h5
  have h6 : (fderiv ℝ circleTorus x ∘ ![a, b]) =
      ![fderiv ℝ circleTorus x a, fderiv ℝ circleTorus x b] := by
    funext i
    fin_cases i <;> rfl
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, h6,
    ContinuousAlternatingMap.add_apply, extDeriv_northForm h0 (hT a) (hT b)] at h5
  rw [potentialForm, ← h5]
  simp

end FurtherProofs.OoguriVafa

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
