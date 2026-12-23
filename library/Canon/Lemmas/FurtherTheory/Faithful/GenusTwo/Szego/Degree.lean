/-
The degree of a meromorphic spinor.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Szego.Removable
import Canon.Lemmas.LowDimensionalTopology.TwistedHodge.Area
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Szego.Symmetry

/-!
# The degree of a meromorphic spinor

A meromorphic spinor of a unitary flat bundle spans a line in the bundle at all points.  The number
of its zeros, less the number of its poles, is the area of the surface divided by `4π`, less the
integral of the square of the second fundamental form of the line: curvature decreases in
subbundles.

## Main definitions and results

* `FurtherTheory.Faithful.IsMeromorphicSpinor`
* `FurtherTheory.Faithful.IsMeromorphicSpinor.sum_zeroOrder`
-/

open Complex MeasureTheory Set Filter Topology
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open LowDimensionalTopology.TwistedHodge StableMappingClass.Moduli QuantumRep.SUn
open scoped ComplexConjugate ContDiff MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

/-! ### The form of a line -/

/-- The logarithmic derivative of the norm of a vector `v` that moves with velocity `v'`. -/
def logVelocity (v v' : Fin 2 → ℂ) : ℂ :=
  (v' 0 * conj (v 0) + v' 1 * conj (v 1)) / (v 0 * conj (v 0) + v 1 * conj (v 1))

/-- The square of the speed of the line spanned by a vector `v` that moves with velocity `v'`. -/
def lineSpeed (v v' : Fin 2 → ℂ) : ℝ :=
  normSq (wedge v v') / (normSq (v 0) + normSq (v 1)) ^ 2

/-- The norm of a vector other than zero. -/
theorem sum_mul_conj_ne_zero {v : Fin 2 → ℂ} (hv : v ≠ 0) :
    v 0 * conj (v 0) + v 1 * conj (v 1) ≠ 0 := by
  intro h
  rw [mul_conj, mul_conj, ← ofReal_add, ofReal_eq_zero] at h
  have h0 : normSq (v 0) = 0 := by linarith [normSq_nonneg (v 0), normSq_nonneg (v 1)]
  have h1 : normSq (v 1) = 0 := by linarith [normSq_nonneg (v 0), normSq_nonneg (v 1)]
  refine hv (funext fun i => ?_)
  fin_cases i
  exacts [normSq_eq_zero.1 h0, normSq_eq_zero.1 h1]

theorem logVelocity_smul {v v' : Fin 2 → ℂ} (hv : v ≠ 0) {a b : ℂ} (ha : a ≠ 0) :
    logVelocity (a • v) (b • v + a • v') = b / a + logVelocity v v' := by
  have h1 := sum_mul_conj_ne_zero hv
  have h2 := sum_mul_conj_ne_zero (smul_ne_zero ha hv)
  simp only [logVelocity, Pi.smul_apply, Pi.add_apply, smul_eq_mul, map_mul] at h2 ⊢
  rw [div_add_div _ _ ha h1, div_eq_div_iff h2 (mul_ne_zero ha h1)]
  ring

theorem lineSpeed_smul {v v' : Fin 2 → ℂ} {a b : ℂ} (ha : a ≠ 0) :
    lineSpeed (a • v) (b • v + a • v') = lineSpeed v v' := by
  have h1 : wedge (a • v) (b • v + a • v') = a ^ 2 * wedge v v' := by
    simp only [wedge, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    ring
  have h2 : normSq a ≠ 0 := normSq_eq_zero.not.2 ha
  simp only [lineSpeed, h1, Pi.smul_apply, smul_eq_mul, normSq_mul, map_pow]
  rw [← mul_add, mul_pow, mul_div_mul_left _ _ (pow_ne_zero 2 h2)]

theorem logVelocity_mulVec (U : Matrix.specialUnitaryGroup (Fin 2) ℂ) (v v' : Fin 2 → ℂ) :
    logVelocity (U.1.mulVec v) (U.1.mulVec v') = logVelocity v v' := by
  have key : ∀ v v' : Fin 2 → ℂ, (U.1.mulVec v') 0 * conj ((U.1.mulVec v) 0) +
      (U.1.mulVec v') 1 * conj ((U.1.mulVec v) 1) = v' 0 * conj (v 0) + v' 1 * conj (v 1) := by
    intro v v'
    have h := Matrix.mem_unitaryGroup_iff'.1 (Matrix.mem_specialUnitaryGroup_iff.1 U.2).1
    have e : ∀ i j : Fin 2, conj (U.1 0 i) * U.1 0 j + conj (U.1 1 i) * U.1 1 j =
        (1 : Matrix (Fin 2) (Fin 2) ℂ) i j := fun i j => by
      rw [← h, Matrix.mul_apply, Fin.sum_univ_two]
      rfl
    have e00 := e 0 0
    have e01 := e 0 1
    have e10 := e 1 0
    have e11 := e 1 1
    simp only [Matrix.one_apply_eq, ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true,
      Matrix.one_apply_ne] at e00 e01 e10 e11
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, map_add, map_mul]
    linear_combination conj (v 0) * v' 0 * e00 + conj (v 0) * v' 1 * e01 +
      conj (v 1) * v' 0 * e10 + conj (v 1) * v' 1 * e11
  rw [logVelocity, key, key, logVelocity]

section Analytic

variable {l : ℂ → Fin 2 → ℂ} {x : ℂ}

/-- The logarithmic velocity of a holomorphic vector is smooth. -/
theorem contDiffAt_logVelocity (hl : AnalyticAt ℂ l x) (h0 : l x ≠ 0) :
    ContDiffAt ℝ 1 (fun z => logVelocity (l z) (deriv l z)) x := by
  have h1 : ∀ i, ContDiffAt ℝ 1 (fun z => l z i) x := fun i =>
    (contDiffAt_pi.1 hl.contDiffAt i).restrict_scalars ℝ
  have h2 : ∀ i, ContDiffAt ℝ 1 (fun z => deriv l z i) x := fun i =>
    (contDiffAt_pi.1 hl.deriv.contDiffAt i).restrict_scalars ℝ
  have h3 : ∀ i, ContDiffAt ℝ 1 (fun z => conj (l z i)) x := fun i =>
    conjCLE.contDiff.contDiffAt.comp x (h1 i)
  simp only [logVelocity, div_eq_mul_inv]
  exact (((h2 0).mul (h3 0)).add ((h2 1).mul (h3 1))).mul
    ((((h1 0).mul (h3 0)).add ((h1 1).mul (h3 1))).inv (sum_mul_conj_ne_zero h0))

/-- The `∂̄` of the logarithmic velocity of a holomorphic vector is the square of the speed of its
line. -/
theorem dzbar_logVelocity (hl : AnalyticAt ℂ l x) (h0 : l x ≠ 0) :
    dzbar (fun z => logVelocity (l z) (deriv l z)) x = lineSpeed (l x) (deriv l x) := by
  have hd : ∀ i, DifferentiableAt ℂ (fun z => l z i) x := fun i =>
    differentiableAt_pi.1 hl.differentiableAt i
  have hd' : ∀ i, DifferentiableAt ℂ (fun z => deriv l z i) x := fun i =>
    differentiableAt_pi.1 hl.deriv.differentiableAt i
  have hr : ∀ i, DifferentiableAt ℝ (fun z => l z i) x := fun i => (hd i).restrictScalars ℝ
  have hr' : ∀ i, DifferentiableAt ℝ (fun z => deriv l z i) x := fun i => (hd' i).restrictScalars ℝ
  have hc : ∀ i, DifferentiableAt ℝ (fun z => conj (l z i)) x := fun i =>
    conjCLE.differentiableAt.comp x (hr i)
  have e1 : ∀ i, deriv (fun z => l z i) x = deriv l x i := fun i =>
    ((hasDerivAt_pi.1 hl.differentiableAt.hasDerivAt i)).deriv
  have w1 : ∀ i, wirtingerBar (fun z => deriv l z i * conj (l z i)) x =
      deriv l x i * conj (deriv l x i) := fun i => by
    rw [(wirtinger_mul (hr' i) (hc i)).2, (wirtinger_of_differentiableAt (hd' i)).2,
      (wirtinger_conj (hr i)).2, (wirtinger_of_differentiableAt (hd i)).1, e1, zero_mul, zero_add]
  have w2 : ∀ i, wirtingerBar (fun z => l z i * conj (l z i)) x =
      l x i * conj (deriv l x i) := fun i => by
    rw [(wirtinger_mul (hr i) (hc i)).2, (wirtinger_of_differentiableAt (hd i)).2,
      (wirtinger_conj (hr i)).2, (wirtinger_of_differentiableAt (hd i)).1, e1, zero_mul, zero_add]
  have hN := sum_mul_conj_ne_zero h0
  have key : wirtingerBar (fun z => logVelocity (l z) (deriv l z) *
      (l z 0 * conj (l z 0) + l z 1 * conj (l z 1))) x =
      wirtingerBar (fun z => deriv l z 0 * conj (l z 0) + deriv l z 1 * conj (l z 1)) x := by
    refine (wirtinger_congr ?_).2
    filter_upwards [hl.continuousAt.eventually_ne h0] with z hz
    exact div_mul_cancel₀ _ (sum_mul_conj_ne_zero hz)
  rw [(wirtinger_mul ((contDiffAt_logVelocity hl h0).differentiableAt one_ne_zero)
    (((hr 0).fun_mul (hc 0)).fun_add ((hr 1).fun_mul (hc 1)))).2,
    (wirtinger_add ((hr 0).fun_mul (hc 0)) ((hr 1).fun_mul (hc 1))).2,
    (wirtinger_add ((hr' 0).fun_mul (hc 0)) ((hr' 1).fun_mul (hc 1))).2, w1, w1, w2, w2] at key
  rw [dzbar_eq_wirtingerBar]
  have e2 : ((lineSpeed (l x) (deriv l x) : ℝ) : ℂ) =
      wedge (l x) (deriv l x) * conj (wedge (l x) (deriv l x)) /
        (l x 0 * conj (l x 0) + l x 1 * conj (l x 1)) ^ 2 := by
    simp only [lineSpeed, mul_conj]
    push_cast
    rfl
  have e3 : logVelocity (l x) (deriv l x) * (l x 0 * conj (l x 0) + l x 1 * conj (l x 1)) =
      deriv l x 0 * conj (l x 0) + deriv l x 1 * conj (l x 1) := div_mul_cancel₀ _ hN
  rw [e2, eq_div_iff (pow_ne_zero 2 hN)]
  simp only [wedge, map_sub, map_mul]
  linear_combination (l x 0 * conj (l x 0) + l x 1 * conj (l x 1)) * key -
    (l x 0 * conj (deriv l x 0) + l x 1 * conj (deriv l x 1)) * e3

end Analytic

/-! ### Meromorphic spinors -/

variable {Γ : Type*} [Group Γ]

/-- A meromorphic spinor of the flat bundle of `ρ`, other than zero: a meromorphic form of weight
one with values in it. -/
structure IsMeromorphicSpinor (ι : Γ →* SL(2, ℝ)) (ρ : Γ →* Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (u : ℂ → Fin 2 → ℂ) : Prop where
  meromorphicOn : MeromorphicOn u upperHalfPlaneSet
  equivariant : ∀ γ, ∀ x ∈ upperHalfPlaneSet, ∀ᶠ z in 𝓝[≠] x,
    u (moebius (ι γ) z) = automorphyFactor (ι γ) z • (ρ γ).1.mulVec (u z)
  ne_zero : ∀ x ∈ upperHalfPlaneSet, ∀ᶠ z in 𝓝[≠] x, u z ≠ 0

variable {ι : Γ →* SL(2, ℝ)} {ρ : Γ →* Matrix.specialUnitaryGroup (Fin 2) ℂ} {u : ℂ → Fin 2 → ℂ}
  {χ : ℂ → ℝ} {F : Finset ℂ} {x z : ℂ}

/-- The order of a zero, or minus that of a pole. -/
def zeroOrder (u : ℂ → Fin 2 → ℂ) (x : ℂ) : ℤ :=
  (meromorphicOrderAt u x).untop₀

/-- The order of a meromorphic spinor is finite. -/
theorem IsMeromorphicSpinor.meromorphicOrderAt_eq (hu : IsMeromorphicSpinor ι ρ u)
    (hx : x ∈ upperHalfPlaneSet) : meromorphicOrderAt u x = zeroOrder u x :=
  (WithTop.coe_untop₀_of_ne_top ((meromorphicOrderAt_ne_top_iff_eventually_ne_zero
    (hu.meromorphicOn x hx)).2 (hu.ne_zero x hx))).symm

/-- Near a point a meromorphic spinor is a power times a holomorphic vector other than zero. -/
theorem IsMeromorphicSpinor.exists_eq_zpow_smul (hu : IsMeromorphicSpinor ι ρ u)
    (hx : x ∈ upperHalfPlaneSet) : ∃ l : ℂ → Fin 2 → ℂ, AnalyticAt ℂ l x ∧ l x ≠ 0 ∧
      ∀ᶠ z in 𝓝[≠] x, u z = (z - x) ^ zeroOrder u x • l z :=
  (meromorphicOrderAt_eq_int_iff (hu.meromorphicOn x hx)).1 (hu.meromorphicOrderAt_eq hx)

/-- Points of the half-plane are not real. -/
theorem sub_conj_ne_zero (hz : z ∈ upperHalfPlaneSet) : z - conj z ≠ 0 := by
  rw [sub_conj]
  have : z.im ≠ 0 := ne_of_gt hz
  simpa using this

/-- The connection form of the line spanned by a spinor. -/
def spinorForm (u : ℂ → Fin 2 → ℂ) (z : ℂ) : ℂ :=
  logVelocity (u z) (deriv u z) + (z - conj z)⁻¹

/-- The connection form has simple poles at the zeros and poles of the spinor. -/
theorem IsMeromorphicSpinor.spinorForm_eq (hu : IsMeromorphicSpinor ι ρ u)
    (hx : x ∈ upperHalfPlaneSet) : ∃ s, ContDiffAt ℝ 1 s x ∧
      ∀ᶠ z in 𝓝[≠] x, spinorForm u z = zeroOrder u x / (z - x) + s z := by
  obtain ⟨l, hl, h0, hlu⟩ := hu.exists_eq_zpow_smul hx
  set n := zeroOrder u x
  refine ⟨fun z => logVelocity (l z) (deriv l z) + (z - conj z)⁻¹,
    (contDiffAt_logVelocity hl h0).add ((contDiffAt_id.sub conjCLE.contDiff.contDiffAt).inv
      (sub_conj_ne_zero hx)), ?_⟩
  · filter_upwards [eventually_nhdsNE_eventually_nhds_iff.2 hlu, self_mem_nhdsWithin,
      nhdsWithin_le_nhds hl.eventually_analyticAt,
      nhdsWithin_le_nhds (hl.continuousAt.eventually_ne h0)] with z hz hne hlz hz0
    have hne := sub_ne_zero.2 hne
    have h1 : deriv u z = (n * (z - x) ^ (n - 1)) • l z + (z - x) ^ n • deriv l z := by
      have h2 : HasDerivAt (fun w => (w - x) ^ n) (n * (z - x) ^ (n - 1)) z :=
        (hasDerivAt_zpow n (z - x) (Or.inl hne)).comp_sub_const z x
      rw [EventuallyEq.deriv_eq hz, (h2.fun_smul hlz.differentiableAt.hasDerivAt).deriv, add_comm]
    rw [spinorForm, h1, hz.self_of_nhds, logVelocity_smul hz0 (zpow_ne_zero _ hne),
      zpow_sub_one₀ hne, ← add_assoc]
    congr 2
    field_simp [zpow_ne_zero n hne]

/-- The connection form is invariant. -/
theorem IsMeromorphicSpinor.spinorForm_moebius (hu : IsMeromorphicSpinor ι ρ u) (γ : Γ)
    (hx : x ∈ upperHalfPlaneSet) : ∀ᶠ z in 𝓝[≠] x,
      spinorForm u (moebius (ι γ) z) * deriv (moebius (ι γ)) z = spinorForm u z := by
  have ha := (hu.meromorphicOn x hx).eventually_analyticAt
  have ha' := (hu.meromorphicOn _ (moebius_mem (ι γ) hx)).eventually_analyticAt
  filter_upwards [eventually_nhdsNE_eventually_nhds_iff.2 (hu.equivariant γ x hx), ha,
    (tendsto_moebius_nhdsNE (ι γ) hx).eventually ha', hu.ne_zero x hx,
    nhdsWithin_le_nhds (isOpen_upperHalfPlaneSet.mem_nhds hx)] with z hz h1 h2 h0 hzU
  set j := automorphyFactor (ι γ) z with hj
  have hj0 : j ≠ 0 := automorphyFactor_ne_zero (ι γ) hzU
  set c := ofReal ((ι γ) 1 0) with hc
  have hjd : HasDerivAt (automorphyFactor (ι γ)) c z :=
    (((hasDerivAt_id z).const_mul _).add_const _).congr_deriv (by simp [hc])
  have hM : HasDerivAt (fun w => (ρ γ).1.mulVec (u w)) ((ρ γ).1.mulVec (deriv u z)) z :=
    (Matrix.mulVecLin (ρ γ).1).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt z
      h1.differentiableAt.hasDerivAt
  have h3 : deriv (moebius (ι γ)) z • deriv u (moebius (ι γ) z) =
      c • (ρ γ).1.mulVec (u z) + j • (ρ γ).1.mulVec (deriv u z) := by
    rw [add_comm, ← (hjd.fun_smul hM).deriv, ← EventuallyEq.deriv_eq hz,
      ← (h2.differentiableAt.hasDerivAt.scomp z (analyticAt_moebius (ι γ)
        hzU).1.differentiableAt.hasDerivAt).deriv]
    rfl
  have h4 : ∀ v v' (a : ℂ), logVelocity v v' * a = logVelocity v (a • v') := fun v v' a => by
    simp only [logVelocity, Pi.smul_apply, smul_eq_mul]
    ring
  have h5 : (ρ γ).1.mulVec (u z) ≠ 0 := fun h => h0 (Matrix.eq_zero_of_mulVec_eq_zero (by
    rw [(Matrix.mem_specialUnitaryGroup_iff.1 (ρ γ).2).2]
    exact one_ne_zero) h)
  rw [spinorForm, add_mul, h4, h3, hz.self_of_nhds, logVelocity_smul h5 hj0, logVelocity_mulVec,
    conj_moebius, moebius_sub _ hj0 (by rw [denom_conj]; exact (map_ne_zero _).2 hj0),
    deriv_moebius_eq _ hzU, ← hj, denom_conj]
  change c / j + logVelocity (u z) (deriv u z) + ((z - conj z) / (j * conj j))⁻¹ * (j ^ 2)⁻¹ = _
  have h6 : conj j = j - c * (z - conj z) := by
    rw [hj, automorphyFactor, ← denom_conj]
    ring
  have h7 := sub_conj_ne_zero hzU
  rw [h6, inv_div, spinorForm]
  field_simp
  ring

/-- The `∂̄` of the connection form of the hyperbolic metric. -/
theorem dzbar_inv_sub_conj (hz : z ∈ upperHalfPlaneSet) :
    dzbar (fun z => (z - conj z)⁻¹) z = -((4 * z.im ^ 2)⁻¹ : ℝ) := by
  have h0 := sub_conj_ne_zero hz
  have hi : DifferentiableAt ℝ (fun z : ℂ => z) z := differentiableAt_id
  have hc : DifferentiableAt ℝ (fun z : ℂ => conj z) z := conjCLE.differentiableAt
  have hs : DifferentiableAt ℝ (fun z : ℂ => z - conj z) z := hi.fun_sub hc
  have h1 : wirtingerBar (fun z : ℂ => z - conj z) z = -1 := by
    have e : (fun z : ℂ => z - conj z) = fun z => z + -1 * conj z := funext fun z => by ring
    have hi' : DifferentiableAt ℂ (fun z : ℂ => z) z := differentiableAt_id
    rw [e, (wirtinger_add hi (hc.const_mul _)).2, (wirtinger_const_mul _ hc).2,
      (wirtinger_conj hi).2, (wirtinger_of_differentiableAt hi').1,
      (wirtinger_of_differentiableAt hi').2]
    simp
  have h2 : wirtingerBar (fun z : ℂ => (z - conj z)⁻¹ * (z - conj z)) z = 0 := by
    rw [(wirtinger_congr (g := fun _ => (1 : ℂ)) (by
      filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds hz] with w hw
      exact inv_mul_cancel₀ (sub_conj_ne_zero hw))).2]
    exact (wirtinger_of_differentiableAt (differentiableAt_const _)).2
  rw [(wirtinger_mul (hs.fun_inv h0) hs).2, h1] at h2
  rw [dzbar_eq_wirtingerBar]
  have h3 : wirtingerBar (fun z : ℂ => (z - conj z)⁻¹) z = ((z - conj z) ^ 2)⁻¹ := by
    field_simp at h2 ⊢
    linear_combination h2
  rw [h3, sub_conj]
  push_cast
  rw [← inv_neg]
  congr 1
  linear_combination (4 * (z.im : ℂ) ^ 2) * I_sq

/-- **The degree of a meromorphic spinor**: the number of its zeros less that of its poles is the
area of the surface divided by `4π`, less the integral of the square of the speed of its line. -/
theorem IsMeromorphicSpinor.sum_zeroOrder (hu : IsMeromorphicSpinor ι ρ u) (h : IsProperCocompact ι)
    (hχ : IsCutoff ι χ) (hU : ∀ x ∈ F, x ∈ upperHalfPlaneSet)
    (hF : ∀ x ∈ F, ∀ y ∈ F, ∀ γ, moebius (ι γ) x = y → γ = 1)
    (hord : ∀ x ∈ upperHalfPlaneSet, zeroOrder u x ≠ 0 → ∃ y ∈ F, ∃ γ, moebius (ι γ) y = x) :
    Integrable (fun z => χ z * lineSpeed (u z) (deriv u z)) ∧
      Real.pi * ∑ x ∈ F, (zeroOrder u x : ℝ) =
        (∫ z, χ z * (4 * z.im ^ 2)⁻¹) - ∫ z, χ z * lineSpeed (u z) (deriv u z) := by
  have hq := fun x hx => hu.spinorForm_eq (x := x) hx
  have key := hχ.integral_dzbar_eq h hU hF hq (fun x hx hr => hord x hx (by exact_mod_cast hr))
    fun γ x hx => hu.spinorForm_moebius γ hx
  obtain ⟨hi, -, -⟩ := hχ.integrable_dzbar hq
  have hae := hχ.smul_ae_eq (f := dzbar (spinorForm u))
    (g := fun z => ((lineSpeed (u z) (deriv u z) - (4 * z.im ^ 2)⁻¹ : ℝ) : ℂ)) fun x hx => by
      filter_upwards [(hu.meromorphicOn x hx).eventually_analyticAt, hu.ne_zero x hx,
        nhdsWithin_le_nhds (isOpen_upperHalfPlaneSet.mem_nhds hx)] with z h1 h2 h3
      have h4 : DifferentiableAt ℝ (fun z : ℂ => (z - conj z)⁻¹) z :=
        (differentiableAt_id.fun_sub conjCLE.differentiableAt).fun_inv (sub_conj_ne_zero h3)
      have h5 := (wirtinger_add ((contDiffAt_logVelocity h1 h2).differentiableAt one_ne_zero) h4).2
      rw [← dzbar_eq_wirtingerBar, ← dzbar_eq_wirtingerBar, ← dzbar_eq_wirtingerBar,
        dzbar_logVelocity h1 h2, dzbar_inv_sub_conj h3] at h5
      rw [ofReal_sub, sub_eq_add_neg, ← h5]
      rfl
  have e : (fun z => χ z • ((lineSpeed (u z) (deriv u z) - (4 * z.im ^ 2)⁻¹ : ℝ) : ℂ)) =
      fun z => ((χ z * (lineSpeed (u z) (deriv u z) - (4 * z.im ^ 2)⁻¹) : ℝ) : ℂ) :=
    funext fun z => by rw [real_smul, ← ofReal_mul]
  rw [e] at hae
  have hi' : Integrable fun z => χ z * (lineSpeed (u z) (deriv u z) - (4 * z.im ^ 2)⁻¹) :=
    (hi.congr hae).re
  have hia : Integrable fun z => χ z * (4 * z.im ^ 2)⁻¹ :=
    (ContinuousOn.continuous_of_tsupport_subset (hχ.contDiff.continuous.continuousOn.mul
      (ContinuousOn.inv₀ (by fun_prop) fun z (hz : 0 < z.im) => by positivity))
      isOpen_upperHalfPlaneSet (tsupport_mul_subset_left.trans
        hχ.tsupport_subset)).integrable_of_hasCompactSupport hχ.hasCompactSupport.mul_right
  have hil : Integrable fun z => χ z * lineSpeed (u z) (deriv u z) :=
    (hi'.add hia).congr (Eventually.of_forall fun z => by
      show χ z * (lineSpeed (u z) (deriv u z) - (4 * z.im ^ 2)⁻¹) + χ z * (4 * z.im ^ 2)⁻¹ = _
      ring)
  refine ⟨hil, ?_⟩
  rw [integral_congr_ae hae, integral_complex_ofReal] at key
  have key' : ∫ z, χ z * (lineSpeed (u z) (deriv u z) - (4 * z.im ^ 2)⁻¹) =
      -Real.pi * ∑ x ∈ F, (zeroOrder u x : ℝ) := by exact_mod_cast key
  simp only [mul_sub] at key'
  rw [integral_sub hil hia] at key'
  linear_combination key'

end FurtherTheory.Faithful
