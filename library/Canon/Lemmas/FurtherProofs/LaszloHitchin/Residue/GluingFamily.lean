/-
Tangent vectors of families of glued bundles, paired with holomorphic forms.
-/
import Canon.Lemmas.FurtherProofs.LaszloHitchin.Residue.TangentForm
import Canon.Lemmas.FurtherProofs.LaszloRoute.Modifications
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Velocities of families of gluings

The bundles of a family of representations are glued on the conjugate curve by words that depend on
a parameter.  The velocity of the family is a tangent vector of the moduli space.  Its inner product
with a holomorphic form is the residue at the marked point of the pairing of the form with the
logarithmic derivative of the loops of the words.

## Main definition

* `LaszloHitchin.paramLogDeriv`: the logarithmic derivative in the parameter.

## Main results

* `LaszloHitchin.differentiableAt_deriv_param`: derivatives in a parameter are holomorphic.
* `LaszloHitchin.formInner_eq_residue`: the inner product of the velocity with a holomorphic form.
-/

open Complex Set Filter Topology Metric FlatConnection QuantumRep.SUn LaszloRoute
open FurtherTheory.Faithful LowDimensionalTopology.TwistedHodge FurtherProofs.LaszloSection
open TopologicalRecursion (residue)
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ContDiff MatrixGroups Matrix.Norms.L2Operator Real

noncomputable section

namespace LaszloHitchin

/-- **The derivative in a parameter of a family of holomorphic functions is holomorphic.** -/
theorem differentiableAt_deriv_param {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {f : ℝ × ℂ → V} {t : ℝ} {z : ℂ} (hf : ContDiffAt ℝ 2 f (t, z))
    (hd : ∀ᶠ τ in 𝓝 t, DifferentiableAt ℂ (fun w => f (τ, w)) z) :
    DifferentiableAt ℂ (fun w => deriv (fun τ => f (τ, w)) t) z := by
  have hL := ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  set L := fderiv ℝ (fderiv ℝ f) (t, z)
  have hdf : ∀ᶠ q in 𝓝 (t, z), DifferentiableAt ℝ f q :=
    (hf.eventually (by simp)).mono fun q hq => hq.differentiableAt two_ne_zero
  have h1 : ∀ a : ℝ × ℂ, HasFDerivAt (fun q => fderiv ℝ f q a)
      ((ContinuousLinearMap.apply ℝ V a).comp L) (t, z) := fun a =>
    (ContinuousLinearMap.apply ℝ V a).hasFDerivAt.comp (t, z) hL
  have hl : ∀ w, HasDerivAt (fun τ : ℝ => (τ, w)) ((1 : ℝ), (0 : ℂ)) t := fun w =>
    (hasDerivAt_id' t).prodMk (hasDerivAt_const t w)
  have hr : ContinuousAt (fun w : ℂ => (t, w)) z := by fun_prop
  have h2 := ((h1 (1, 0)).comp z (hasFDerivAt_prodMk_right t z)).congr_of_eventuallyEq
    ((hr.eventually hdf).mono fun w hw => (hw.hasFDerivAt.comp_hasDerivAt t (hl w)).deriv)
  have h3 := fun v : ℂ => (h1 (0, v)).comp_hasDerivAt t (hl z)
  have h4 := (h3 I).unique (((h3 1).const_smul I).congr_of_eventuallyEq (by
    filter_upwards [hd, (hl z).continuousAt.eventually hdf] with τ hτ hq
    have h5 := (hq.hasFDerivAt.comp z (hasFDerivAt_prodMk_right τ z)).fderiv
    exact (congrArg (fun A => A I) h5).symm.trans
      ((differentiableAt_complex_iff_differentiableAt_real.1 hτ).2.trans
        (congrArg (fun A => I • A 1) h5))))
  have hs := hf.isSymmSndFDerivAt (by simp)
  refine differentiableAt_complex_iff_differentiableAt_real.2 ⟨h2.differentiableAt, ?_⟩
  exact (congrArg (fun A => A I) h2.fderiv).trans ((hs.eq _ _).trans (h4.trans
    (congrArg (I • ·) ((hs.eq _ _).trans (congrArg (fun A => A 1) h2.fderiv).symm))))

variable {g n : ℕ} {d : ZMod n} {h : SurfaceGroupExtension g →* SL(2, ℝ)} {ρ : IrreducibleRep g n d}
  {R : ℝ → Fin g × Fin 2 → Matrix (Fin n) (Fin n) ℂ} {w : ℝ → List (RootFactor n)}
  {A B : ℝ → ℂ → Matrix (Fin n) (Fin n) ℂ} {t r : ℝ} {M X : ℂ → Matrix (Fin n) (Fin n) ℂ} {z : ℂ}

/-- A matrix function with holomorphic entries is holomorphic. -/
theorem differentiableAt_of_entries (hM : ∀ i j, DifferentiableAt ℂ (fun w => M w i j) z) :
    DifferentiableAt ℂ M z :=
  differentiableAt_pi.2 fun i => differentiableAt_pi.2 (hM i)

/-- A matrix function with analytic entries is analytic. -/
theorem analyticAt_of_entries (hM : ∀ i j, AnalyticAt ℂ (fun w => M w i j) z) : AnalyticAt ℂ M z :=
  analyticAt_iff_eventually_differentiableAt.2 <| by
    filter_upwards [eventually_all.2 fun i => eventually_all.2 fun j =>
      (hM i j).eventually_analyticAt] with w hw
    exact differentiableAt_of_entries fun i j => (hw i j).differentiableAt

/-- The trace of a product of an analytic and a meromorphic matrix function is meromorphic. -/
theorem meromorphicAt_trace_mul (hM : AnalyticAt ℂ M z)
    (hX : ∀ i j, MeromorphicAt (fun w => X w i j) z) :
    MeromorphicAt (fun w => (M w * X w).trace) z := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  exact .fun_sum fun i _ => .fun_sum fun j _ => (((LinearMap.toContinuousLinearMap
    (Matrix.entryLinearMap ℂ ℂ i j)).analyticAt _).comp hM).meromorphicAt.mul (hX j i)

/-- The matrices of a modification next to the marked point and their inverses are analytic. -/
theorem _root_.LaszloRoute.IsModificationData.analyticAt_disc
    {h' : SurfaceGroupExtension g →* SL(2, ℝ)} {U R : Fin g × Fin 2 → Matrix (Fin n) (Fin n) ℂ}
    {w : List (RootFactor n)} {A B : ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hAB : IsModificationData h' U R w r A B) (hr : 0 < r) :
    AnalyticAt ℂ B 0 ∧ AnalyticAt ℂ (fun s => (B s)⁻¹) 0 := by
  have hB : AnalyticAt ℂ B 0 := analyticAt_of_entries fun i j =>
    (hAB.differentiableOn_disc i j).analyticAt (ball_mem_nhds 0 hr)
  obtain ⟨u, hu⟩ := (Matrix.isUnit_iff_isUnit_det (B 0)).2
    (by rw [hAB.det_disc 0 (mem_ball_self hr)]; exact isUnit_one)
  refine ⟨hB, ?_⟩
  simp only [Matrix.nonsing_inv_eq_ringInverse]
  exact AnalyticAt.comp (hu ▸ analyticAt_inverse u) hB

/-- The matrices of a gluing next to the marked point and their inverses are analytic. -/
theorem analyticAt_disc {h' : SurfaceGroupExtension g →* SL(2, ℝ)}
    {R : Fin g × Fin 2 → Matrix (Fin n) (Fin n) ℂ} {w : List (RootFactor n)}
    {A B : ℂ → Matrix (Fin n) (Fin n) ℂ} (hAB : IsGluingData h' R w r A B) (hr : 0 < r) :
    AnalyticAt ℂ B 0 ∧ AnalyticAt ℂ (fun s => (B s)⁻¹) 0 :=
  (isModificationData_one.2 hAB).analyticAt_disc hr

/-- The adjoint of a holomorphic form, read on the conjugate curve, is analytic. -/
theorem analyticAt_star_mirror {ψ : ℂ → Matrix (Fin n) (Fin n) ℂ}
    (hψ : IsAdjointDifferential h ρ ψ) : AnalyticAt ℂ (fun s => star (ψ (mirror (I + s)))) 0 :=
  analyticAt_of_entries fun i j => AnalyticAt.comp_of_eq (analyticAt_conj_mirror
    ((hψ.1 j i).analyticAt (isOpen_upperHalfPlaneSet.mem_nhds (by simp [upperHalfPlaneSet]))))
    (by fun_prop) (add_zero I)

/-- The pairing of a holomorphic form with the logarithmic derivative of loops is meromorphic. -/
theorem meromorphicAt_trace_conj {h' : SurfaceGroupExtension g →* SL(2, ℝ)}
    {R : Fin g × Fin 2 → Matrix (Fin n) (Fin n) ℂ} {w : List (RootFactor n)}
    {A B ψ : ℂ → Matrix (Fin n) (Fin n) ℂ} (hAB : IsGluingData h' R w r A B) (hr : 0 < r)
    (hψ : IsAdjointDifferential h ρ ψ) (hX : ∀ i j, MeromorphicAt (fun s => X s i j) 0) :
    MeromorphicAt (fun s => ((B s)⁻¹ * star (ψ (mirror (I + s))) * B s * X s).trace) 0 :=
  meromorphicAt_trace_mul (((analyticAt_disc hAB hr).2.mul (analyticAt_star_mirror hψ)).mul
    (analyticAt_disc hAB hr).1) hX

/-- A smooth family of matrix functions has derivatives in the parameter. -/
theorem hasDerivAt_param (hA : ∀ i j, ContDiffAt ℝ 2 (fun q : ℝ × ℂ => A q.1 q.2 i j) (t, z)) :
    HasDerivAt (fun τ => A τ z) (deriv (fun τ => A τ z) t) t :=
  (DifferentiableAt.comp (f := fun τ : ℝ => (τ, z)) (g := fun q : ℝ × ℂ => A q.1 q.2) t
    ((contDiffAt_matrix_iff.2 hA).differentiableAt two_ne_zero) (by fun_prop)).hasDerivAt

/-- The logarithmic derivative of a family of matrix functions in the parameter. -/
def paramLogDeriv (A : ℝ → ℂ → Matrix (Fin n) (Fin n) ℂ) (t : ℝ) (z : ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  deriv (fun τ => A τ z) t * (A t z)⁻¹

section Modification

variable {U : Fin g × Fin 2 → Matrix (Fin n) (Fin n) ℂ} (hg : 2 ≤ g) (hh : IsTeichmullerPoint h)
  (hAB : ∀ᶠ τ in 𝓝 t, IsModificationData (mirrorMarking h) U (R τ) (w τ) r (A τ) (B τ))
  (hA : ∀ z : ℂ, 0 < z.im → z ∉ markedOrbit (mirrorMarking h) →
    ∀ i j, ContDiffAt ℝ 2 (fun q : ℝ × ℂ => A q.1 q.2 i j) (t, z))

include hg hh hAB hA

/-- The logarithmic derivative of the matrices of a family of modifications of one bundle has the
logarithmic derivative `c` of the unitary multipliers as periods. -/
theorem hasPeriods_paramLogDeriv_of_isModificationData
    {c : Fin g × Fin 2 → Matrix (Fin n) (Fin n) ℂ} (hU : ∀ x, IsUnit (U x).det)
    (hu : ∀ x, R t x * star (R t x) = 1)
    (hR : ∀ x, HasDerivAt (fun τ => R τ x) (c x * R t x) t) :
    HasPeriods h (R t) c (paramLogDeriv A t) := by
  have hO := isOpen_offMarked (isProperCocompact_mirrorHom hg hh)
  rw [offMarked_mirrorHom hg hh] at hO
  have hd : ∀ᶠ τ in 𝓝 t, ∀ z ∈ {z | 0 < z.im} \ markedOrbit (mirrorMarking h),
      DifferentiableAt ℂ (A τ) z := hAB.mono fun τ hτ z hz => differentiableAt_of_entries fun i j =>
    (hτ.isHolomorphicOffOrbit i j).differentiableAt (hO.mem_nhds hz)
  have hdet : ∀ z : UpperHalfPlane, (z : ℂ) ∉ markedOrbit (mirrorMarking h) → IsUnit (A t z).det :=
    fun z hz => by rw [hAB.self_of_nhds.det_eq_one z hz]; exact isUnit_one
  refine ⟨fun i j z hz => ?_, fun x z hz => ?_⟩
  · have h1 : DifferentiableAt ℂ (paramLogDeriv A t) z := by
      refine (differentiableAt_deriv_param (contDiffAt_matrix_iff.2 (hA z hz.1 hz.2))
        (hd.mono fun τ hτ => hτ z hz)).mul ?_
      simp only [Matrix.nonsing_inv_eq_ringInverse]
      exact (hd.self_of_nhds z hz).inverse
        ((Matrix.isUnit_iff_isUnit_det _).2 (hdet ⟨z, hz.1⟩ hz.2))
    exact (differentiableAt_pi.1 (differentiableAt_pi.1 h1 i) j).differentiableWithinAt
  · have hm : ((markedGenerator (mirrorMarking h) x • z : UpperHalfPlane) : ℂ) ∉
        markedOrbit (mirrorMarking h) := by
      have h1 : (z : ℂ) ∈ offMarked (mirrorHom h) :=
        offMarked_mirrorHom hg hh ▸ ⟨z.im_pos, hz⟩
      have h2 := moebius_mem_offMarked (PresentedGroup.of x) h1
      rw [mirrorHom_of hg hh, moebius_coe, offMarked_mirrorHom hg hh] at h2
      exact h2.2
    have h1 := (((hasDerivAt_param (hA _ (UpperHalfPlane.im_pos _) hm)).mul_const (U x)).unique
      (((hR x).mul (hasDerivAt_param (hA z z.im_pos hz))).congr_of_eventuallyEq
        (hAB.mono fun τ hτ => hτ.map_generator x z hz)))
    have h2 : (A t ((markedGenerator (mirrorMarking h) x • z : UpperHalfPlane) : ℂ))⁻¹ =
        U x * ((A t z)⁻¹ * (R t x)⁻¹) := by
      rw [← Matrix.mul_inv_rev, ← hAB.self_of_nhds.map_generator x z hz, Matrix.mul_inv_rev,
        Matrix.mul_nonsing_inv_cancel_left _ _ (hU x)]
    rw [paramLogDeriv, h2, ← mul_assoc, h1, Matrix.inv_eq_right_inv (hu x), paramLogDeriv]
    simp only [add_mul, mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ (hdet z hz), hu, mul_one]

/-- The logarithmic derivative of the matrices of a family of modifications next to the marked
point. -/
theorem eventually_paramLogDeriv_eq_of_isModificationData (hr : 0 < r)
    (hX : ∀ᶠ s in 𝓝[≠] (0 : ℂ),
      HasDerivAt (fun τ => loopMatrix (w τ) s) (loopMatrix (w t) s * X s) t) :
    ∀ᶠ s in 𝓝[≠] (0 : ℂ), paramLogDeriv A t (I + s) =
      (deriv (fun τ => B τ s) t - B t s * X s) * (B t s)⁻¹ := by
  obtain ⟨r', hr'⟩ := (eventually_isMarkedDisc_mirrorHom hg hh).exists
  filter_upwards [hX, self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds 0 hr),
    nhdsWithin_le_nhds (ball_mem_nhds 0 hr'.pos)] with s hs hs0 hsr hsr'
  have h1 : I + s ∈ {z | 0 < z.im} \ markedOrbit (mirrorMarking h) := by
    rw [← offMarked_mirrorHom hg hh]
    exact hr'.sdiff_subset ⟨by simpa using hsr', by simpa using hs0⟩
  have h2 := hAB.self_of_nhds
  have h3 := ((hasDerivAt_param (hA _ h1.1 h1.2)).mul hs).congr_of_eventuallyEq
    (hAB.mono fun τ hτ => hτ.eq_mul s hsr hs0)
  have h4 := h2.det_disc s hsr
  rw [h2.eq_mul s hsr hs0, Matrix.det_mul, h2.det_eq_one ⟨I + s, h1.1⟩ h1.2, one_mul] at h4
  rw [h3.deriv, h2.eq_mul s hsr hs0, ← mul_assoc, add_sub_cancel_right, Matrix.mul_inv_rev,
    mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ (h4 ▸ isUnit_one), paramLogDeriv]

end Modification

variable (hg : 2 ≤ g) (hh : IsTeichmullerPoint h)
  (hAB : ∀ᶠ τ in 𝓝 t, IsGluingData (mirrorMarking h) (R τ) (w τ) r (A τ) (B τ))
  (hA : ∀ z : ℂ, 0 < z.im → z ∉ markedOrbit (mirrorMarking h) →
    ∀ i j, ContDiffAt ℝ 2 (fun q : ℝ × ℂ => A q.1 q.2 i j) (t, z))

include hg hh hAB hA

/-- The logarithmic derivative of the matrices of a family of gluings has the logarithmic derivative
`c` of the unitary multipliers as periods. -/
theorem hasPeriods_paramLogDeriv_of_unitary {c : Fin g × Fin 2 → Matrix (Fin n) (Fin n) ℂ}
    (hu : ∀ x, R t x * star (R t x) = 1)
    (hR : ∀ x, HasDerivAt (fun τ => R τ x) (c x * R t x) t) :
    HasPeriods h (R t) c (paramLogDeriv A t) :=
  hasPeriods_paramLogDeriv_of_isModificationData hg hh
    (hAB.mono fun _ hτ => isModificationData_one.2 hτ) hA (fun _ => by simp) hu hR

/-- The logarithmic derivative of the matrices of a family of gluings of irreducible bundles has the
logarithmic derivative `c` of the holonomies as periods. -/
theorem hasPeriods_paramLogDeriv {c : Fin g × Fin 2 → Matrix (Fin n) (Fin n) ℂ}
    (hρ : ∀ x, R t x = ρ.holonomy (FreeGroup.of x))
    (hR : ∀ x, HasDerivAt (fun τ => R τ x) (c x * R t x) t) :
    HasPeriods h (fun x => ρ.holonomy (FreeGroup.of x)) c (paramLogDeriv A t) :=
  funext hρ ▸ hasPeriods_paramLogDeriv_of_unitary hg hh hAB hA
    (fun x => by rw [hρ, ρ.holonomy_mul_star]) hR

variable (hr : 0 < r)
  (hX : ∀ᶠ s in 𝓝[≠] (0 : ℂ),
    HasDerivAt (fun τ => loopMatrix (w τ) s) (loopMatrix (w t) s * X s) t)

include hr hX

/-- The logarithmic derivative of the matrices of a family of gluings next to the marked point. -/
theorem eventually_paramLogDeriv_eq : ∀ᶠ s in 𝓝[≠] (0 : ℂ), paramLogDeriv A t (I + s) =
    (deriv (fun τ => B τ s) t - B t s * X s) * (B t s)⁻¹ :=
  eventually_paramLogDeriv_eq_of_isModificationData hg hh
    (hAB.mono fun _ hτ => isModificationData_one.2 hτ) hA hr hX

variable [ChartedSpace (EuclideanSpace ℝ (Fin (moduliDim g n))) (irreducibleModuli g n d)]
  {L : ρ.tangentCocycles →ₗ[ℝ] EuclideanSpace ℝ (Fin (moduliDim g n))} {k : ρ.tangentCocycles}
  {χ : ℂ → ℝ} {ψ b : ℂ → Matrix (Fin n) (Fin n) ℂ}

/-- **The inner product of the velocity of a family of gluings with a holomorphic form.**  The
bundles of the representations `R τ` are glued by words whose loops have the logarithmic derivative
`X`, and the form `b` represents the velocity of `R τ`, which is the class of the cocycle `k`. -/
theorem formInner_eq_residue (hχ : IsCutoff (markingHom h) χ) (hψ : IsAdjointDifferential h ρ ψ)
    (hL : IsTangentMap ρ L) (hb : IsTangentForm h ρ (L k) b)
    (hρ : ∀ x, R t x = ρ.holonomy (FreeGroup.of x))
    (hR : ∀ x, HasDerivAt (fun τ => R τ x) (k.1 (FreeGroup.of x) * R t x) t)
    (hB : ∀ i j, ContDiffAt ℝ 2 (fun q : ℝ × ℂ => B q.1 q.2 i j) (t, 0))
    (hXm : ∀ i j, MeromorphicAt (fun s => X s i j) 0) :
    formInner χ ψ b =
      π * residue (fun s => ((B t s)⁻¹ * star (ψ (mirror (I + s))) * B t s * X s).trace) 0 := by
  have hB' : AnalyticAt ℂ (fun s => deriv (fun τ => B τ s) t) 0 := by
    refine analyticAt_iff_eventually_differentiableAt.2 ?_
    have hc : ContinuousAt (fun s : ℂ => (t, s)) 0 := by fun_prop
    filter_upwards [hc.eventually ((contDiffAt_matrix_iff.2 hB).eventually (by simp)),
      ball_mem_nhds (0 : ℂ) hr] with s hs hsr
    exact differentiableAt_deriv_param hs (hAB.mono fun τ hτ => differentiableAt_of_entries
      fun i j => (hτ.differentiableOn_disc i j).differentiableAt (isOpen_ball.mem_nhds hsr))
  have h1 := meromorphicAt_trace_conj hAB.self_of_nhds hr hψ hXm
  have h2 : AnalyticAt ℂ (fun s => (star (ψ (mirror (I + s))) * deriv (fun τ => B τ s) t *
      (B t s)⁻¹).trace) 0 :=
    ((LinearMap.toContinuousLinearMap (Matrix.traceLinearMap (Fin n) ℂ ℂ)).analyticAt _).comp
      (((analyticAt_star_mirror hψ).mul hB').mul (analyticAt_disc hAB.self_of_nhds hr).2)
  set K : ℂ → ℂ := fun z => (star (ψ (mirror z)) * paramLogDeriv A t z).trace with hKd
  have h3 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), K (I + s) =
      (star (ψ (mirror (I + s))) * deriv (fun τ => B τ s) t * (B t s)⁻¹).trace -
        ((B t s)⁻¹ * star (ψ (mirror (I + s))) * B t s * X s).trace := by
    filter_upwards [eventually_paramLogDeriv_eq hg hh hAB hA hr hX] with s hs
    simp only [hKd, hs, sub_mul, mul_sub, Matrix.trace_sub, mul_assoc]
    rw [Matrix.trace_mul_comm (B t s)⁻¹]
    simp only [mul_assoc]
  have h4 : MeromorphicAt (fun s => K (I + s)) 0 :=
    (h2.meromorphicAt.sub h1).congr (h3.mono fun _ hs => hs.symm)
  have h5 : ∀ z, K (I + (z - I)) = K z := fun z => by rw [add_sub_cancel]
  have h6 : MeromorphicAt K I := by
    have := (sub_self I ▸ h4 : MeromorphicAt _ (I - I)).comp_analyticAt (g := fun z => z - I)
      (by fun_prop)
    simpa only [Function.comp_def, h5] using this
  have h7 := TopologicalRecursion.residue_comp_mul_deriv (ψ := fun z => z - I) (b := I)
    (by fun_prop) (sub_self I) (by simp) h4
  simp only [h5, deriv_sub_const, deriv_id'', mul_one] at h7
  rw [formInner_eq_neg_residue hg hh hχ hψ hL hb (hasPeriods_paramLogDeriv hg hh hAB hA hρ hR) h6,
    h7, TopologicalRecursion.residue_congr h3, TopologicalRecursion.residue_sub h2.meromorphicAt h1,
    TopologicalRecursion.residue_eq_zero_of_analyticAt h2]
  ring

end LaszloHitchin
