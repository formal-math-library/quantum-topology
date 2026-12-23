/-
One-forms with support near a point along a torus of representations.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Charts.FormSumFamily
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.PointForm
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.TorusSmooth

/-!
# Forms of a point along a torus of representations

Along a torus of monomial representations, every point of the surface and every pair of indices give
a one-form with values in the adjoint bundle and support near the point.  Its inner product with a
holomorphic form is the entry of the form at the point, up to a phase, and in the gauge of the torus
it depends holomorphically on the parameter.

## Main definitions

* `FurtherTheory.Faithful.InducedTorus.pointSum`: the forms.

## Main results

* `FurtherTheory.Faithful.InducedTorus.integral_inner_pointSum`: the inner products.
* `FurtherTheory.Faithful.InducedTorus.cderiv_pointSum`: holomorphic dependence on the parameter.
-/

open Complex Filter FlatConnection Function MeasureTheory QuantumRep.SUn Set Topology
open LowDimensionalTopology.TwistedHodge
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ComplexConjugate ContDiff Manifold MatrixGroups Matrix.Norms.L2Operator

noncomputable section

namespace FurtherTheory.Faithful

/-- The derivative of a family of matrices conjugated by unitary ones. -/
theorem cderiv_conj_unitary {n : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {ξ : X × X} {x : X} {u G : X → Matrix (Fin n) (Fin n) ℂ} (hu : DifferentiableAt ℝ u x)
    (hG : DifferentiableAt ℝ G x) (h1 : ∀ y, u y * star (u y) = 1) :
    cderiv ξ (fun y => u y * G y * star (u y)) x = u x * cderiv ξ G x * star (u x) +
      (cderiv ξ u x * star (u x) * (u x * G x * star (u x)) -
        u x * G x * star (u x) * (cderiv ξ u x * star (u x))) := by
  have hs : DifferentiableAt ℝ (fun y => star (u y)) x :=
    (starL' ℝ : Matrix (Fin n) (Fin n) ℂ ≃L[ℝ] _).differentiableAt.comp x hu
  have h2 : star (u x) * u x = 1 := mul_eq_one_comm.1 (h1 x)
  have h3 : cderiv ξ u x * star (u x) + u x * cderiv ξ (fun y => star (u y)) x = 0 := by
    rw [← cderiv_mul hu hs]
    simp only [h1]
    exact cderiv_const 1
  have h4 : cderiv ξ (fun y => star (u y)) x = -(star (u x) * (cderiv ξ u x * star (u x))) := by
    rw [eq_neg_iff_add_eq_zero, add_comm]
    have := congrArg (star (u x) * ·) h3
    simpa only [mul_add, ← mul_assoc, h2, one_mul, mul_zero] using this
  rw [cderiv_mul (hu.fun_mul hG) hs, cderiv_mul hu hG, h4]
  simp only [mul_neg, add_mul, ← mul_assoc]
  rw [mul_assoc (cderiv ξ u x) (star (u x)) (u x), h2, mul_one]
  abel

/-- The product with a matrix unit is an entry. -/
theorem inner_smul_toVec_single {n : ℕ} (Y : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) (c : ℂ) :
    inner ℂ (toVec Y) (c • toVec (Matrix.single i j 1)) = c * conj (Y i j) := by
  rw [inner_smul_right, PiLp.inner_apply, Finset.sum_eq_single (i, j)]
  · simp
  · rintro ⟨k, l⟩ - hkl
    have : ¬(i = k ∧ j = l) := fun h => hkl (by rw [h.1, h.2])
    simp [this]
  · simp

namespace InducedTorus

variable {g n : ℕ} {d : ZMod n} {ι : RelatorGroup g →* SL(2, ℝ)}
  {σ : RelatorGroup g →* Equiv.Perm (Fin n)} {ρ₀ : IrreducibleRep g n d} (T : InducedTorus ι σ ρ₀)
  (a : Fin T.dim → ℂ) {x z : ℂ} (i j : Fin n)

/-- The difference of two components of the potential. -/
def weight (z : ℂ) : ℂ :=
  T.potential a z i - T.potential a z j

/-- The one-form near the point `x` in the direction of a matrix unit. -/
def pointSource (x w : ℂ) : EuclideanSpace ℂ (Fin n × Fin n) :=
  (pointBump x w * exp (T.weight a i j x - conj (T.weight a i j w))) • toVec (Matrix.single i j 1)

/-- The sum of the translates of the one-form near the point `x`. -/
def pointSum (x z : ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  toVec.symm (formSum ι (adjointRep (T.rep a)) (T.pointSource a i j x) z)

theorem differentiableOn_weight : DifferentiableOn ℂ (T.weight a i j) upperHalfPlaneSet :=
  fun _ hz => ((T.hasDerivAt_potential a hz i).sub
    (T.hasDerivAt_potential a hz j)).differentiableAt.differentiableWithinAt

theorem support_pointSource_subset (x : ℂ) :
    support (T.pointSource a i j x) ⊆ support (pointBump x) := fun w hw h0 => hw (by
  rw [pointSource, h0, zero_mul, zero_smul])

theorem contDiffAt_pointSource (hx : x ∈ upperHalfPlaneSet) (hz : z ∈ upperHalfPlaneSet) :
    ContDiffAt ℝ ∞ (uncurry fun a => T.pointSource a i j x) (a, z) := by
  have h1 : ∀ w ∈ upperHalfPlaneSet, ContDiffAt ℝ ∞
      (fun p : (Fin T.dim → ℂ) × ℂ => T.weight p.1 i j p.2) (a, w) := fun w hw =>
    (T.contDiffAt_potential a hw i).sub (T.contDiffAt_potential a hw j)
  exact ContDiffAt.smul (((contDiff_pointBump hx).contDiffAt.comp (a, z) contDiffAt_snd).mul
    (((h1 x hx).comp (a, z) (f := fun p : (Fin T.dim → ℂ) × ℂ => (p.1, x)) (by fun_prop)).sub
      (conjCLE.contDiff.contDiffAt.comp (a, z) (h1 z hz))).cexp) contDiffAt_const

variable (h : IsProperCocompact ι) (hx : x ∈ upperHalfPlaneSet)

include h hx

/-- The sums are smooth in the parameter and the point together. -/
theorem contDiffAt_pointSum (hz : z ∈ upperHalfPlaneSet) :
    ContDiffAt ℝ ∞ (uncurry fun a => T.pointSum a i j x) (a, z) := by
  obtain ⟨L, hL, hLU, hsupp⟩ := exists_isCompact_pointBump hx
  have h1 := contDiffAt_formSum h hL hLU (F := fun a => T.pointSource a i j x)
    (fun γ => (T.isSmoothFamilyAt a).contDiffAt_repMap γ)
    (fun w hw => T.contDiffAt_pointSource a i j hx hw)
    (fun a => (T.support_pointSource_subset a i j x).trans hsupp) hz
  exact ((LinearMap.toContinuousLinearMap (toVec (n := n)).symm.toLinearMap).restrictScalars
    ℝ).contDiff.contDiffAt.comp (a, z) h1

/-- The sums are equivariant. -/
theorem isEquivariantForm_pointSum :
    IsEquivariantForm ι (adjointRep (T.rep a)) fun z => toVec (T.pointSum a i j x z) := by
  obtain ⟨L, hL, hLU, hsupp⟩ := exists_isCompact_pointBump hx
  simp only [pointSum, LinearEquiv.apply_symm_apply]
  exact isEquivariantForm_formSum h hL hLU ((T.support_pointSource_subset a i j x).trans hsupp)

/-- **The sums represent the entries at the point.** -/
theorem integral_inner_pointSum {χ : ℂ → ℝ} (hχ : IsCutoff ι χ) {ψ : ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hψ : IsEquivariantForm ι (adjointRep (T.rep a)) fun z => toVec (ψ z))
    (hψd : DifferentiableOn ℂ (fun z => toVec (ψ z)) upperHalfPlaneSet) :
    ∫ z, inner ℂ (toVec (ψ z)) (χ z • toVec (T.pointSum a i j x z)) =
      exp (T.weight a i j x - conj (T.weight a i j x)) * conj (ψ x i j) := by
  obtain ⟨L, hL, hLU, hsupp⟩ := exists_isCompact_pointBump hx
  have hs := (T.support_pointSource_subset a i j x).trans hsupp
  have hc : Continuous (T.pointSource a i j x) := ContinuousOn.continuous_of_tsupport_subset
    (fun z hz => ((T.contDiffAt_pointSource a i j hx hz).comp z (f := fun z => (a, z))
      (by fun_prop)).continuousAt.continuousWithinAt) isOpen_upperHalfPlaneSet
    ((closure_minimal hs hL.isClosed).trans hLU)
  simp only [pointSum, LinearEquiv.apply_symm_apply]
  rw [hχ.integral_inner_formSum h hL hLU hψ hψd.continuousOn
    (hc.integrable_of_hasCompactSupport (.intro hL fun w hw => by_contra fun h0 => hw (hs h0))) hs,
    ← inner_smul_toVec_single]
  have e := integral_inner_pointBump hx hψd (c := fun z => exp (conj (T.weight a i j x) -
    T.weight a i j z)) ((differentiableOn_const _).sub (T.differentiableOn_weight a i j)).cexp
      (toVec (Matrix.single i j 1))
  simpa only [pointSource, ← exp_conj, map_sub, conj_conj] using e

omit h hx

/-- The gauge transformations act on a matrix unit by a phase. -/
theorem gauge_mul_single_mul (c : ℂ) : T.gauge a z * Matrix.single i j c * star (T.gauge a z) =
    exp (T.weight a i j z - conj (T.weight a i j z)) • Matrix.single i j c := by
  rw [gauge, star_phaseMatrix, phaseMatrix, phaseMatrix]
  ext k l
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul]
  by_cases hkl : i = k ∧ j = l
  · obtain ⟨rfl, rfl⟩ := hkl
    rw [Matrix.single_apply_same, mul_right_comm, ← exp_add, sub_conj, weight, sub_im]
    push_cast
    ring_nf
  · simp [hkl]

include h hx

/-- The sums in the gauge of the torus. -/
theorem exists_pointSum_eq (hz : z ∈ upperHalfPlaneSet) :
    ∃ G : (Fin T.dim → ℂ) → Matrix (Fin n) (Fin n) ℂ, Differentiable ℂ G ∧
      (i ≠ j → ∀ a, Matrix.trace (G a) = 0) ∧
      ∀ a, T.pointSum a i j x z = T.gauge a z * G a * star (T.gauge a z) := by
  obtain ⟨L, hL, hLU, hsupp⟩ := exists_isCompact_pointBump hx
  set F : (Fin T.dim → ℂ) → ℂ → EuclideanSpace ℂ (Fin n × Fin n) := fun a w =>
    (pointBump x w * exp (T.weight a i j x - T.weight a i j w)) • toVec (Matrix.single i j 1)
    with hF
  have hFL : ∀ a, support (F a) ⊆ L := fun a w hw => hsupp fun h0 => hw (by
    simp only [hF, h0, zero_mul, zero_smul])
  have hd : ∀ w ∈ upperHalfPlaneSet, Differentiable ℂ fun a => T.weight a i j w := fun w hw a =>
    (T.differentiableAt_potential a hw i).sub (T.differentiableAt_potential a hw j)
  refine ⟨fun a => toVec.symm (formSum ι (adjointRep ρ₀) (F a) z), fun a => ?_, fun hij a => ?_,
    fun a => ?_⟩
  · refine (LinearMap.toContinuousLinearMap
      (toVec (n := n)).symm.toLinearMap).differentiableAt.comp a
        (differentiableAt_formSum h hL hLU (fun w hw => ?_) hFL hz)
    exact ((((hd x hx a).sub (hd w hw a)).cexp).const_mul _).smul_const _
  · have h1 := map_formSum (R := adjointRep ρ₀) (R' := 1)
      (A := fun _ => Matrix.traceLinearMap (Fin n) ℂ ℂ ∘ₗ toVec.symm.toLinearMap) h hL hLU
      (fun γ w _ v => by
        obtain ⟨γ, rfl⟩ := PresentedGroup.mk_surjective _ γ
        obtain ⟨Y, rfl⟩ := toVec.surjective v
        rw [adjointRep_mk]
        simp [Matrix.trace_mul_cycle, mul_eq_one_comm.1 (ρ₀.holonomy_mul_star γ)]) (hFL a) hz
    refine h1.trans ((finsum_congr fun γ => ?_).trans finsum_zero)
    simp [hF, Matrix.trace_single_eq_of_ne _ _ _ hij]
  · have hU : ∀ U Y : Matrix (Fin n) (Fin n) ℂ,
        adjointMap U (toVec Y) = toVec (U * Y * star U) := fun U Y => by
      simp [adjointMap, mul_assoc]
    have h1 := map_formSum (R := adjointRep ρ₀) (R' := adjointRep (T.rep a))
      (A := fun w => adjointMap (T.gauge a w)) h hL hLU (fun γ w hw v => by
        obtain ⟨γ, rfl⟩ := PresentedGroup.mk_surjective _ γ
        obtain ⟨Y, rfl⟩ := toVec.surjective v
        have h0 := mul_eq_one_comm.1 (ρ₀.holonomy_mul_star γ)
        rw [adjointRep_mk, hU, hU, adjointRep_mk, T.gauge_moebius a γ hw]
        simp only [star_mul, star_star, mul_assoc]
        rw [← mul_assoc _ (ρ₀.holonomy γ) (Y * _), h0, one_mul,
          ← mul_assoc (star _) (ρ₀.holonomy γ), h0, one_mul]) (hFL a) hz
    have h3 : ∀ w, adjointMap (T.gauge a w) (F a w) = T.pointSource a i j x w := fun w => by
      rw [hF, map_smul, hU, T.gauge_mul_single_mul, map_smul, smul_smul, mul_assoc, ← exp_add]
      simp only [pointSource, sub_add_sub_cancel]
    obtain ⟨Y, hY⟩ := toVec.surjective (formSum ι (adjointRep ρ₀) (F a) z)
    simp only [h3] at h1
    refine (congrArg toVec.symm h1).symm.trans ?_
    simp only [← hY, hU, LinearEquiv.symm_apply_apply]

/-- The sums off the diagonal have trace zero. -/
theorem trace_pointSum (hij : i ≠ j) (hz : z ∈ upperHalfPlaneSet) :
    Matrix.trace (T.pointSum a i j x z) = 0 := by
  obtain ⟨G, -, hG, e⟩ := T.exists_pointSum_eq i j h hx hz
  rw [e, Matrix.trace_mul_cycle, mul_eq_one_comm.1 (T.gauge_mul_star a z), one_mul, hG hij]

/-- **The sums are holomorphic in the parameter**, in the gauge of the torus. -/
theorem cderiv_pointSum (hz : z ∈ upperHalfPlaneSet) (v : Fin T.dim → ℂ) :
    cderiv (v, I • v) (fun a => T.pointSum a i j x z) a =
      cderiv (v, I • v) (fun a => T.gauge a z) a * star (T.gauge a z) * T.pointSum a i j x z -
        T.pointSum a i j x z *
          (cderiv (v, I • v) (fun a => T.gauge a z) a * star (T.gauge a z)) := by
  obtain ⟨G, hG, -, e⟩ := T.exists_pointSum_eq i j h hx hz
  simp only [e]
  have h0 : cderiv (v, I • v) G a = 0 := by
    rw [cderiv, (hG a).fderiv_restrictScalars ℝ]
    simp [← smul_assoc]
  have hu : DifferentiableAt ℝ (fun a => T.gauge a z) a := ((T.contDiffAt_gauge a hz).comp a
    (f := fun a => (a, z)) (by fun_prop)).differentiableAt (by simp)
  rw [cderiv_conj_unitary hu ((hG a).restrictScalars ℝ) fun b => T.gauge_mul_star b z, h0, mul_zero,
    zero_mul, zero_add]

end InducedTorus

end FurtherTheory.Faithful
