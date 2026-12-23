/-
Words whose velocity has simple poles at a general divisor move the bundle that they glue.
-/
import Canon.Lemmas.FurtherProofs.LaszloHitchin.Residue.GluingFamily
import Canon.Lemmas.FurtherProofs.LaszloLoops.Gluings
import Canon.Lemmas.FurtherProofs.LaszloRoute.Families
import Canon.Lemmas.FurtherProofs.LaszloVacuum.Discriminant.PolarFunctions
import Canon.Lemmas.FurtherProofs.LaszloVacuum.Heisenberg.Endomorphism
import Canon.Lemmas.FurtherProofs.LaszloVacuum.WordCurves

/-!
# Velocities with simple poles

Words that depend on a real time glue flat bundles on the conjugate curve.  The velocity of the
words is a loop of traceless matrices that extends to the curve with simple poles at some points.
If the bundles do not move to first order, the velocity of the matrices of the gluing gives an
endomorphism of the bundle with the same poles.  So the loop is zero if there is no such
endomorphism.

## Main definitions

* `LaszloVacuum.polarLoop`, `LaszloVacuum.polarSeries`: combinations of functions with traceless
  matrices for coefficients, and their expansions.

## Main result

* `LaszloVacuum.eq_zero_of_isWordFamilyAt`
-/

noncomputable section

open Set Filter
open scoped TensorProduct ContDiff MatrixGroups Topology Matrix.Norms.L2Operator
open CFT CFT.Propagation LieAlgebra LieAlgebra.AffineLaurent LieAlgebra.SpecialLinear
open FurtherTheory.Faithful FlatConnection LowDimensionalTopology.TwistedHodge LaszloHitchin LaszloLoops
open LaszloRoute QuantumRep.SUn FurtherProofs.LaszloSection UpperHalfPlane

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LaszloVacuum

variable {g N : ℕ} {h : SurfaceGroupExtension g →* SL(2, ℝ)} {ι : Type*} [Fintype ι]

section Loops

variable {f : ι → ℂ → ℂ} {c : ι → LaurentSeries ℂ} {y : ι → sl (Fin N) ℂ}

/-- The matrix function with the coefficients `y` at the functions `f`. -/
def polarLoop (f : ι → ℂ → ℂ) (y : ι → sl (Fin N) ℂ) (z : ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  ∑ l, f l z • (y l).1

/-- The matrix of series with the coefficients `y` at the series `c`. -/
def polarSeries (c : ι → LaurentSeries ℂ) (y : ι → sl (Fin N) ℂ) :
    Matrix (Fin N) (Fin N) (LaurentSeries ℂ) :=
  ∑ l, (y l).1.map fun a => a • c l

/-- The entries of the matrix of series. -/
theorem polarSeries_apply (i j : Fin N) : polarSeries c y i j = ∑ l, (y l).1 i j • c l := by
  rw [polarSeries, Matrix.sum_apply]
  rfl

/-- The entries of the matrix function. -/
theorem polarLoop_apply (z : ℂ) (i j : Fin N) :
    polarLoop f y z i j = ∑ l, (y l).1 i j * f l z := by
  rw [polarLoop, Matrix.sum_apply]
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

/-- The matrix of series expands the matrix function. -/
theorem isMatrixExpansion_polarSeries
    (hfc : ∀ l, (c l).IsExpansionAtZero fun s => f l (Complex.I + s)) :
    IsMatrixExpansion (polarSeries c y) fun s => polarLoop f y (Complex.I + s) := fun i j => by
  simp only [polarSeries_apply, polarLoop_apply]
  exact LaurentSeries.isExpansionAtZero_sum_smul _ _ _ _ fun l _ => hfc l

/-- The matrix of series has trace zero. -/
theorem trace_polarSeries : (polarSeries c y).trace = 0 := by
  simp only [Matrix.trace, Matrix.diag_apply, polarSeries_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun l _ => ?_
  rw [← Finset.sum_smul, show ∑ i, (y l).1 i i = 0 from (y l).2, zero_smul]

/-- The matrix function has trace zero. -/
theorem trace_polarLoop (z : ℂ) : (polarLoop f y z).trace = 0 := by
  rw [polarLoop, Matrix.trace_sum]
  refine Finset.sum_eq_zero fun l _ => ?_
  rw [Matrix.trace_smul, show (y l).1.trace = 0 from (y l).2, smul_zero]

/-- The action of the matrix of series on the vacuum module. -/
theorem matrixAction_polarSeries [NeZero N] (hN : 2 ≤ N) (m : ℕ) :
    matrixAction (vacuumRep hN m) (polarSeries c y) = ∑ l, op (vacuumRep hN m) (c l) (y l) := by
  rw [polarSeries, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [matrixAction, LinearMap.comp_apply, matrixLoop_map]
  rfl

end Loops

section Matrices

variable {A D : ℂ → Matrix (Fin N) (Fin N) ℂ} {z : ℂ}

/-- The entries of an analytic matrix function are analytic. -/
theorem analyticAt_entry (hA : AnalyticAt ℂ A z) (i j : Fin N) :
    AnalyticAt ℂ (fun w => A w i j) z :=
  ((LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℂ ℂ i j)).analyticAt _).comp hA

/-- The inverse of an analytic matrix function is analytic. -/
theorem analyticAt_inv (hA : AnalyticAt ℂ A z) (hdet : (A z).det = 1) :
    AnalyticAt ℂ (fun w => (A w)⁻¹) z := by
  obtain ⟨u, hu⟩ := (Matrix.isUnit_iff_isUnit_det (A z)).2 (hdet ▸ isUnit_one)
  simp only [Matrix.nonsing_inv_eq_ringInverse]
  exact AnalyticAt.comp (hu ▸ analyticAt_inverse u) hA

/-- The logarithmic derivative of matrices of determinant one has trace zero. -/
theorem trace_mul_inv_eq_zero {M : ℝ → Matrix (Fin N) (Fin N) ℂ} {D : Matrix (Fin N) (Fin N) ℂ}
    (hM : HasDerivAt M D 0) (hdet : ∀ᶠ t in 𝓝 0, (M t).det = 1) : (D * (M 0)⁻¹).trace = 0 := by
  have h1 := hM.mul_const (M 0)⁻¹
  have h2 := Velocity.hasDerivAt_det (M := fun t => M t * (M 0)⁻¹) (D := D * (M 0)⁻¹)
    (fun i j => hasDerivAt_pi.1 (hasDerivAt_pi.1 h1 i) j)
    (Matrix.mul_nonsing_inv _ (hdet.self_of_nhds ▸ isUnit_one))
  refine h2.unique ((hasDerivAt_const (0 : ℝ) (1 : ℂ)).congr_of_eventuallyEq ?_)
  filter_upwards [hdet] with t ht
  rw [Matrix.det_mul, Matrix.det_nonsing_inv, ht, hdet.self_of_nhds, Ring.inverse_one, one_mul]

/-- A conjugate of a matrix function with a simple pole, next to the pole. -/
theorem exists_analyticAt_sub_smul {X Z : ℂ → Matrix (Fin N) (Fin N) ℂ} (hD : AnalyticAt ℂ D z)
    (hA : AnalyticAt ℂ A z) (hdet : (A z).det = 1) (hZ : AnalyticAt ℂ Z z)
    (hX : ∀ᶠ w in 𝓝[≠] z, (w - z) • X w = Z w) :
    ∃ b : ℂ → Matrix (Fin N) (Fin N) ℂ, AnalyticAt ℂ b z ∧
      (∀ᶠ w in 𝓝[≠] z, (w - z) • (D w + A w * X w * (A w)⁻¹) = b w) ∧ (b z = 0 → Z z = 0) := by
  refine ⟨fun w => (w - z) • D w + A w * Z w * (A w)⁻¹,
    ((analyticAt_id.sub analyticAt_const).smul hD).add ((hA.mul hZ).mul (analyticAt_inv hA hdet)),
    ?_, fun h0 => ?_⟩
  · filter_upwards [hX] with w hw
    rw [← hw, smul_add, mul_smul_comm, smul_mul_assoc]
  · have h1 : IsUnit (A z).det := hdet ▸ isUnit_one
    simp only [sub_self, zero_smul, zero_add] at h0
    have h2 := congrArg (fun M => (A z)⁻¹ * (M * A z)) h0
    simpa only [mul_assoc, Matrix.nonsing_inv_mul _ h1, mul_one, ← mul_assoc (A z)⁻¹, one_mul,
      zero_mul, mul_zero] using h2

end Matrices

section Pole

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] {P : ℂ → X}
  {q : ι → ℍ} {f : ι → ℂ → ℂ}

omit [Fintype ι] in
/-- Functions with one simple pole each, next to one of the poles. -/
theorem exists_analyticAt_sub_mul (hP : IsUniformisation h P)
    (hf : ∀ l, IsPolarFunction h (q l) (f l)) (hq : ∀ l, (q l : ℂ) ∉ markedOrbit h)
    (hqq : ∀ l l' y, h y • q l = q l' → l = l') (l l' : ι) :
    ∃ u : ℂ → ℂ, AnalyticAt ℂ u (q l) ∧ (∀ᶠ z in 𝓝[≠] (q l : ℂ), (z - q l) * f l' z = u z) ∧
      (u (q l) = 0 ↔ l' ≠ l) := by
  by_cases hl : l' = l
  · subst hl
    obtain ⟨r, hr, hlim⟩ := (hf l').exists_tendsto
    refine ⟨Function.update (fun z => (z - q l') * f l' z) (q l') r, ?_, ?_, ?_⟩
    · refine Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_
        (continuousAt_update_same.2 hlim)
      filter_upwards [eventually_ne_orbit_self hP (q l') (q l'), self_mem_nhdsWithin,
        (eventually_notMem_markedOrbit hP (hq l')).filter_mono nhdsWithin_le_nhds] with z h1 h2 h3
      refine DifferentiableAt.congr_of_eventuallyEq (f := fun z => (z - q l') * f l' z)
        ((differentiableAt_id.sub_const _).mul
          ((hf l').differentiableAt ⟨z, h3.1⟩ h3.2 (h1 _ rfl))) ?_
      filter_upwards [isOpen_ne.mem_nhds h2] with w hw
      exact Function.update_of_ne hw _ _
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact (Function.update_of_ne (show z ≠ q l' from hz) r fun z => (z - q l') * f l' z).symm
    · simp [hr]
  · refine ⟨fun z => (z - q l) * f l' z, ?_, .of_forall fun _ => rfl, by simp [hl]⟩
    refine Complex.analyticAt_iff_eventually_differentiableAt.2 ?_
    filter_upwards [eventually_ne_orbit hP fun y hy => hl (hqq l' l y hy),
      eventually_notMem_markedOrbit hP (hq l)] with z h1 h2
    exact (differentiableAt_id.sub_const _).mul
      ((hf l').differentiableAt ⟨z, h2.1⟩ h2.2 (h1 _ rfl))

/-- The loop with these functions, next to one of the poles. -/
theorem exists_analyticAt_sub_smul_polarLoop (hP : IsUniformisation h P)
    (hf : ∀ l, IsPolarFunction h (q l) (f l)) (hq : ∀ l, (q l : ℂ) ∉ markedOrbit h)
    (hqq : ∀ l l' y, h y • q l = q l' → l = l') (y : ι → sl (Fin N) ℂ) (l : ι) :
    ∃ Z : ℂ → Matrix (Fin N) (Fin N) ℂ, AnalyticAt ℂ Z (q l) ∧
      (∀ᶠ z in 𝓝[≠] (q l : ℂ), (z - (q l : ℂ)) • polarLoop f y z = Z z) ∧
        (Z (q l) = 0 → y l = 0) := by
  choose u hu hfu hu0 using exists_analyticAt_sub_mul hP hf hq hqq l
  refine ⟨fun z => ∑ l', u l' z • (y l').1, ?_, ?_, fun h0 => ?_⟩
  · exact Finset.analyticAt_fun_sum _ fun l' _ => (hu l').smul analyticAt_const
  · filter_upwards [eventually_all.2 hfu] with z hz
    simp only [polarLoop, Finset.smul_sum, smul_smul, hz]
  · simp only at h0
    rw [Finset.sum_eq_single l (fun l' _ hl' => by rw [(hu0 l').2 hl', zero_smul])
      (fun h => absurd (Finset.mem_univ l) h)] at h0
    exact Subtype.ext ((smul_eq_zero.1 h0).resolve_left fun h => (hu0 l).1 h rfl)

end Pole

section Family

variable {γ : ℝ → IrreducibleRep g N 0} {r : ℝ}
  {L : List ({p : Fin N × Fin N // p.1 ≠ p.2} × ℤ × (ℝ → ℂ))}
  {A B : ℝ → ℂ → Matrix (Fin N) (Fin N) ℂ} {w : List (RootFactor N)}
  {f : ι → ℂ → ℂ} {c : ι → LaurentSeries ℂ} {y : ι → sl (Fin N) ℂ}

/-- The derivative in the parameter of the matrices on the disc. -/
theorem analyticAt_deriv_disc (hF : IsWordFamilyAt (fun _ => h) 0 L γ r A B) :
    AnalyticAt ℂ (fun s => deriv (fun t => B t s) 0) 0 := by
  refine Complex.analyticAt_iff_eventually_differentiableAt.2 ?_
  have h1 : ContDiffAt ℝ 2 (fun q : ℝ × ℂ => B q.1 q.2) (0, 0) :=
    contDiffAt_matrix_iff.2 fun i j => (hF.contDiffAt_disc i j).of_le ENat.LEInfty.out
  have hc : ContinuousAt (fun s : ℂ => ((0 : ℝ), s)) 0 := by fun_prop
  filter_upwards [hc.eventually (h1.eventually (by simp)), Metric.ball_mem_nhds (0 : ℂ) hF.pos]
    with s hs hsr
  exact differentiableAt_deriv_param hs (hF.isGluingData.mono fun t ht =>
    differentiableAt_of_entries fun i j => (ht.differentiableOn_disc i j).differentiableAt
      (Metric.isOpen_ball.mem_nhds hsr))

/-- The velocity of the matrices of a gluing, with the loop of the velocity of the words added, is
holomorphic at the marked point. -/
theorem exists_analyticAt_velocity [NeZero N] {hN : 2 ≤ N} (hg : 2 ≤ g)
    (hh : IsTeichmullerPoint h) (hF : IsWordFamilyAt (fun _ => h) 0 L γ r A B)
    (C : Matrix (Fin N) (Fin N) ℂ) (hL : IsWordCurve hN w (polarSeries c y) L)
    (hfc : ∀ l, (c l).IsExpansionAtZero fun s => f l (Complex.I + s)) :
    ∃ b : ℂ → Matrix (Fin N) (Fin N) ℂ, AnalyticAt ℂ b 0 ∧ ∀ᶠ s in 𝓝[≠] (0 : ℂ),
      paramLogDeriv A 0 (Complex.I + s) - C + A 0 (Complex.I + s) *
        polarLoop f y (Complex.I + s) * (A 0 (Complex.I + s))⁻¹ = b s := by
  have h1 := hF.isGluingData.self_of_nhds
  have hA : ∀ z : ℂ, 0 < z.im → z ∉ markedOrbit (mirrorMarking h) →
      ∀ i j, ContDiffAt ℝ 2 (fun q : ℝ × ℂ => A q.1 q.2 i j) (0, z) := fun z hz hz' i j =>
    (hF.contDiffAt_upperHalfPlane z hz hz' i j).of_le ENat.LEInfty.out
  obtain ⟨Y, M, hYM, hY, hM⟩ := hL.exists_hasDerivAt_loopMatrix
  have hT : ∀ i j, ((((seriesMatrix (w.map monomialFactor))⁻¹).1 * polarSeries c y *
      (seriesMatrix (w.map monomialFactor)).1 - Y) i j).IsExpansionAtZero fun s =>
        ((loopMatrix w s).adjugate * polarLoop f y (Complex.I + s) * loopMatrix w s - M s) i j :=
    fun i j => by
      have h2 := ((isMatrixExpansion_loopMatrix w).adjugate.mul
        (isMatrixExpansion_polarSeries (y := y) hfc)).mul (isMatrixExpansion_loopMatrix w) i j
      rw [← Matrix.SpecialLinearGroup.coe_inv] at h2
      exact expansionPairs.sub_mem (x := (_, _)) (y := (_, _)) h2 (hYM i j)
  choose t ht htT _ using fun i j => (hT i j).exists_eq_zpow_mul (hY i j)
  have hB : AnalyticAt ℂ (B 0) 0 := analyticAt_of_entries fun i j =>
    (h1.differentiableOn_disc i j).analyticAt (Metric.ball_mem_nhds 0 hF.pos)
  have hBi := analyticAt_inv hB (h1.det_disc 0 (Metric.mem_ball_self hF.pos))
  refine ⟨fun s => deriv (fun t => B t s) 0 * (B 0 s)⁻¹ - C +
    B 0 s * (Matrix.of fun i j => t i j s) * (B 0 s)⁻¹,
    (((analyticAt_deriv_disc hF).mul hBi).sub analyticAt_const).add
      ((hB.mul (analyticAt_of_entries ht)).mul hBi), ?_⟩
  have hX : ∀ᶠ s in 𝓝[≠] (0 : ℂ), HasDerivAt (fun t => loopMatrix (wordAt L t) s)
      (loopMatrix (wordAt L 0) s * M s) 0 := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [hL.loopMatrix_zero s hs]
    exact hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 (hM s hs i)
  filter_upwards [eventually_paramLogDeriv_eq hg hh hF.isGluingData hA hF.pos hX,
    self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hF.pos),
    eventually_all.2 fun i => eventually_all.2 (htT i)] with s h2 hs hsr h3
  have h4 : (Matrix.of fun i j => t i j s) = (loopMatrix w s).adjugate *
      polarLoop f y (Complex.I + s) * loopMatrix w s - M s := by
    ext i j
    rw [h3, zpow_zero, one_mul, Matrix.of_apply]
  have h5 : B 0 s = A 0 (Complex.I + s) * loopMatrix w s := by
    rw [h1.eq_mul s hsr hs, hL.loopMatrix_zero s hs]
  have h6 : loopMatrix w s * (loopMatrix w s).adjugate = 1 := by
    rw [Matrix.mul_adjugate, det_loopMatrix, one_smul]
  have h7 : loopMatrix w s * (loopMatrix w s)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (det_loopMatrix w s ▸ isUnit_one)
  generalize A 0 (Complex.I + s) = E at h5 ⊢
  generalize polarLoop f y (Complex.I + s) = X at h4 ⊢
  have h8 : E * loopMatrix w s * ((loopMatrix w s).adjugate * X * loopMatrix w s) *
      ((loopMatrix w s)⁻¹ * E⁻¹) = E * X * E⁻¹ := by
    rw [show E * loopMatrix w s * ((loopMatrix w s).adjugate * X * loopMatrix w s) *
      ((loopMatrix w s)⁻¹ * E⁻¹) = E * (loopMatrix w s * (loopMatrix w s).adjugate) * X *
        (loopMatrix w s * (loopMatrix w s)⁻¹) * E⁻¹ by simp only [mul_assoc], h6, h7, mul_one,
      mul_one]
  rw [h2, h4, h5, Matrix.mul_inv_rev, mul_sub, sub_mul, sub_mul, h8]
  abel

/-- **Velocities with simple poles.**  A loop with simple poles at a general divisor is zero if it
is the velocity of words that glue representations which are conjugate to first order: the velocity
of the matrices of the gluing is then an endomorphism of the bundle with the same poles. -/
theorem eq_zero_of_isWordFamilyAt [NeZero N] {hN : 2 ≤ N} (hg : 2 ≤ g)
    (hh : IsTeichmullerPoint h) (hF : IsWordFamilyAt (fun _ => h) 0 L γ r A B)
    {C : Matrix (Fin N) (Fin N) ℂ} (hC0 : C.trace = 0)
    (hC : ∀ x, HasDerivAt (fun t => Rep.value (γ t).1 x) ((C - (γ 0).holonomy (FreeGroup.of x) *
      C * star ((γ 0).holonomy (FreeGroup.of x))) * Rep.value (γ 0).1 x) 0)
    (hL : IsWordCurve hN w (polarSeries c y) L) {q : ι → ℍ}
    (hf : ∀ l, IsPolarFunction (mirrorMarking h) (q l) (f l))
    (hfc : ∀ l, (c l).IsExpansionAtZero fun s => f l (Complex.I + s))
    (hq : ∀ l, (q l : ℂ) ∉ markedOrbit (mirrorMarking h))
    (hqq : ∀ l l' y, mirrorMarking h y • q l = q l' → l = l')
    (hno : HasNoPolarEndomorphism (mirrorMarking h) (Rep.value (γ 0).1) q) : y = 0 := by
  obtain ⟨X, _, _, P, _, _, _, hX⟩ := exists_isUniformisation_mirrorMarking hg hh
  have hO := isOpen_offMarked (isProperCocompact_mirrorHom hg hh)
  rw [offMarked_mirrorHom hg hh] at hO
  have hA : ∀ z : ℂ, 0 < z.im → z ∉ markedOrbit (mirrorMarking h) →
      ∀ i j, ContDiffAt ℝ 2 (fun q : ℝ × ℂ => A q.1 q.2 i j) (0, z) := fun z hz hz' i j =>
    (hF.contDiffAt_upperHalfPlane z hz hz' i j).of_le ENat.LEInfty.out
  have hρ : ∀ x, Rep.value (γ 0).1 x = (γ 0).holonomy (FreeGroup.of x) := values_tuple (γ 0)
  have hP := hasPeriods_paramLogDeriv hg hh hF.isGluingData hA hρ hC
  have h1 := hF.isGluingData.self_of_nhds
  have hdet : ∀ z : ℍ, (z : ℂ) ∉ markedOrbit (mirrorMarking h) → IsUnit (A 0 z).det := fun z hz =>
    h1.det_eq_one z hz ▸ isUnit_one
  have hAd : ∀ z : ℍ, (z : ℂ) ∉ markedOrbit (mirrorMarking h) → AnalyticAt ℂ (A 0) z := fun z hz =>
    analyticAt_of_entries fun i j => (h1.isHolomorphicOffOrbit i j).analyticAt
      (hO.mem_nhds ⟨z.im_pos, hz⟩)
  have hPd : ∀ z : ℍ, (z : ℂ) ∉ markedOrbit (mirrorMarking h) →
      AnalyticAt ℂ (paramLogDeriv A 0) z := fun z hz =>
    analyticAt_of_entries fun i j => (hP.isHolomorphicOffOrbit i j).analyticAt
      (hO.mem_nhds ⟨z.im_pos, hz⟩)
  have hpole : ∀ l, ∃ b : ℂ → Matrix (Fin N) (Fin N) ℂ, AnalyticAt ℂ b (q l) ∧
      (∀ᶠ z in 𝓝[≠] (q l : ℂ), (z - (q l : ℂ)) • (paramLogDeriv A 0 z - C +
        A 0 z * polarLoop f y z * (A 0 z)⁻¹) = b z) ∧ (b (q l) = 0 → y l = 0) := fun l => by
    obtain ⟨Z, hZ, hZf, hZ0⟩ := exists_analyticAt_sub_smul_polarLoop hX hf hq hqq y l
    obtain ⟨b, hb, hb', hb0⟩ := exists_analyticAt_sub_smul ((hPd _ (hq l)).sub
      (analyticAt_const (v := C))) (hAd _ (hq l)) (h1.det_eq_one _ (hq l)) hZ hZf
    exact ⟨b, hb, hb', hZ0 ∘ hb0⟩
  have hzero := hno (fun z => paramLogDeriv A 0 z - C + A 0 z * polarLoop f y z * (A 0 z)⁻¹)
    ⟨fun z hz hzq i j => ?_, fun x z hz hzq => ?_, fun z hz hzq => ?_, fun i j => ?_,
      fun l i j => ?_⟩
  · refine funext fun l => ?_
    obtain ⟨b, hb, hb', hb0⟩ := hpole l
    refine hb0 (tendsto_nhds_unique (l := 𝓝[≠] (q l : ℂ))
      (hb.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) (tendsto_const_nhds.congr' ?_))
    filter_upwards [hb', eventually_all.2 fun l' => eventually_ne_orbit_self hX (q l') (q l),
      (eventually_notMem_markedOrbit hX (hq l)).filter_mono nhdsWithin_le_nhds] with z h2 h3 h4
    rw [← h2]
    exact ((congrArg ((z - (q l : ℂ)) • ·) (hzero ⟨z, h4.1⟩ h4.2 fun l' => h3 l' _ rfl)).trans
      (smul_zero _)).symm
  · have h2 : DifferentiableAt ℂ (polarLoop f y) z := DifferentiableAt.fun_sum fun l _ =>
      ((hf l).differentiableAt z hz (hzq l)).smul_const _
    have h3 := ((hPd z hz).differentiableAt.sub_const C).add (((hAd z hz).differentiableAt.mul
      h2).mul (analyticAt_inv (hAd z hz) (h1.det_eq_one z hz)).differentiableAt)
    exact differentiableAt_pi.1 (differentiableAt_pi.1 h3 i) j
  · have h2 : polarLoop f y ((markedGenerator (mirrorMarking h) x • z : ℍ) : ℂ) =
        polarLoop f y z := Finset.sum_congr rfl fun l _ => by
      rw [(hf l).apply_generator x z hz (hzq l)]
    have h3 : ((γ 0).holonomy (FreeGroup.of x))⁻¹ = star ((γ 0).holonomy (FreeGroup.of x)) :=
      Matrix.inv_eq_right_inv ((γ 0).holonomy_mul_star _)
    simp only [h2, hP.map_generator x z hz, h1.map_generator x z hz, Matrix.mul_inv_rev, hρ, h3]
    simp only [mul_add, add_mul, mul_sub, sub_mul, mul_assoc]
    abel
  · have h2 : (paramLogDeriv A 0 z).trace = 0 := trace_mul_inv_eq_zero (M := fun t => A t z)
      (hasDerivAt_param (hA z z.im_pos hz)) (hF.isGluingData.mono fun t ht => ht.det_eq_one z hz)
    rw [Matrix.trace_add, Matrix.trace_sub, h2, hC0, Matrix.trace_mul_comm,
      Matrix.nonsing_inv_mul_cancel_left _ _ (hdet z hz), trace_polarLoop, sub_zero, add_zero]
  · obtain ⟨b, hb, hb'⟩ := exists_analyticAt_velocity hg hh hF C hL hfc
    exact ⟨fun s => b s i j, analyticAt_entry hb i j,
      hb'.mono fun s hs => congrFun (congrFun hs i) j⟩
  · obtain ⟨b, hb, hb', -⟩ := hpole l
    exact ⟨fun z => b z i j, analyticAt_entry hb i j,
      hb'.mono fun z hz => congrFun (congrFun hz i) j⟩

end Family

end LaszloVacuum
