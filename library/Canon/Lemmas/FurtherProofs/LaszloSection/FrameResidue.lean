/-
The residue theorem for the logarithmic derivative of the frame of a flat bundle.
-/
import Canon.Lemmas.FurtherProofs.LaszloLoops.Gluings
import Canon.Lemmas.FurtherProofs.LaszloSection.Periods

/-!
# Residues of frames

A flat bundle on the conjugate of the curve of a point of Teichmüller space has a frame off the
marked point.  The trace of its logarithmic derivative with a matrix of functions regular off the
marked point is a one-form with one pole, so its residue vanishes.

## Main result

* `FurtherProofs.LaszloSection.conjugationResidue_eq_zero_of_isRegular`
-/

open FlatConnection LaszloLoops LaszloRoute Matrix QuantumRep.SUn Filter Topology
open LowDimensionalTopology.TwistedHodge FurtherTheory.Faithful
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped MatrixGroups

noncomputable section

namespace FurtherProofs.LaszloSection

variable {N : ℕ}

/-- Traces expand traces. -/
theorem isExpansionAtZero_trace {M : Matrix (Fin N) (Fin N) (LaurentSeries ℂ)}
    {F : ℂ → Matrix (Fin N) (Fin N) ℂ} (h : IsMatrixExpansion M F) :
    M.trace.IsExpansionAtZero fun s => (F s).trace := by
  have h1 : ∑ i, ((M i i, fun s => F s i i) : LaurentSeries ℂ × (ℂ → ℂ)) ∈ expansionPairs :=
    sum_mem fun i _ => h i i
  have h2 : (∑ i, ((M i i, fun s => F s i i) : LaurentSeries ℂ × (ℂ → ℂ))) =
      (M.trace, fun s => (F s).trace) := by
    refine Prod.ext (by rw [Prod.fst_sum]; rfl) ?_
    rw [Prod.snd_sum]
    funext s
    simp [Matrix.trace]
  rw [h2] at h1
  exact h1

variable {g : ℕ} {h : SurfaceGroupExtension g →* SL(2, ℝ)}

/-- **The residue theorem** for the logarithmic derivative of the frame of a gluing. -/
theorem conjugationResidue_eq_zero_of_isRegular (hg : 2 ≤ g) (hh : IsTeichmullerPoint h)
    {R : Fin g × Fin 2 → Matrix (Fin N) (Fin N) ℂ} {w : List (RootFactor N)} {r : ℝ}
    {A B : ℂ → Matrix (Fin N) (Fin N) ℂ} (hAB : IsGluingData (mirrorMarking h) R w r A B)
    {P : SpecialLinearGroup (Fin N) (LaurentSeries ℂ)}
    (hP : IsMatrixExpansion P.1 fun s => A (Complex.I + s)) {f : ℂ → Matrix (Fin N) (Fin N) ℂ}
    (hf : ∀ i j, IsRegularOffOrbit (mirrorMarking h) fun z => f z i j)
    {X : Matrix (Fin N) (Fin N) (LaurentSeries ℂ)}
    (hX : IsMatrixExpansion X fun s => f (Complex.I + s)) : conjugationResidue P X = 0 := by
  have hO : IsOpen ({z : ℂ | 0 < z.im} \ markedOrbit (mirrorMarking h)) := by
    rw [← offMarked_mirrorHom hg hh]
    exact isOpen_offMarked (isProperCocompact_mirrorHom hg hh)
  let A' : ℂ → Matrix (Fin N) (Fin N) ℂ := fun z => Matrix.of fun i j => deriv (fun z => A z i j) z
  let F : ℂ → ℂ := fun z => ((A z).adjugate * A' z * f z).trace
  have hF : IsHolomorphicOffOrbit (mirrorMarking h) F := by
    have h1 := fun i j => differentiableOn_adjugate hAB.isHolomorphicOffOrbit i j
    have h2 := fun i j => (hAB.isHolomorphicOffOrbit i j).deriv hO
    simp only [IsHolomorphicOffOrbit, F, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    exact DifferentiableOn.fun_sum fun i _ => DifferentiableOn.fun_sum fun j _ =>
      (DifferentiableOn.fun_sum fun k _ => (h1 i k).fun_mul (h2 k j)).fun_mul (hf j i).1
  have h1 := circleIntegral_eq_zero_of_generators hg hh hF fun x z hz => by
    set γ := markedGenerator (mirrorMarking h) x
    have hz' : ((γ • z : UpperHalfPlane) : ℂ) ∉ markedOrbit (mirrorMarking h) := fun hm =>
      hz ((smul_mem_markedOrbit_iff _ (PresentedGroup.of (some x)) z).1 hm)
    have hR : (R x).adjugate * R x = 1 := by
      have h2 := hAB.det_eq_one _ hz'
      rw [hAB.map_generator x z hz, Matrix.det_mul, hAB.det_eq_one z hz, mul_one] at h2
      rw [Matrix.adjugate_mul, h2, one_smul]
    have hd : A' ((γ • z : UpperHalfPlane) : ℂ) = automorphyFactor γ z ^ 2 • (R x * A' z) := by
      ext i j
      have h2 : (fun w => A (moebius γ w) i j) =ᶠ[𝓝 (z : ℂ)] fun w => ∑ k, R x i k * A w k j := by
        filter_upwards [hO.mem_nhds ⟨z.im_pos, hz⟩] with w hw
        have h3 := congrFun (congrFun (hAB.map_generator x ⟨w, hw.1⟩ hw.2) i) j
        rw [← moebius_coe, Matrix.mul_apply] at h3
        exact h3
      have h3 := (((hAB.isHolomorphicOffOrbit i j).differentiableAt
        (hO.mem_nhds ⟨(γ • z).im_pos, hz'⟩)).hasDerivAt)
      rw [← moebius_coe] at h3
      have h4 := (h3.comp (z : ℂ) (hasDerivAt_moebius γ z.im_pos)).congr_of_eventuallyEq h2.symm
      have h5 := h4.unique (HasDerivAt.fun_sum fun k _ => (((hAB.isHolomorphicOffOrbit k
        j).differentiableAt (hO.mem_nhds ⟨z.im_pos, hz⟩)).hasDerivAt.const_mul (R x i k)))
      rw [moebius_coe, mul_inv_eq_iff_eq_mul₀ (pow_ne_zero 2 (denom_moebius_ne_zero γ z.im_pos))]
        at h5
      simp only [A', Matrix.smul_apply, Matrix.mul_apply, Matrix.of_apply, smul_eq_mul]
      rw [h5, mul_comm]
      rfl
    have hfz : f ((γ • z : UpperHalfPlane) : ℂ) = f z := Matrix.ext fun i j => (hf i j).2 x z hz
    simp only [F]
    rw [hAB.map_generator x z hz, hd, hfz, Matrix.adjugate_mul_distrib, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, mul_assoc (A z).adjugate,
      ← mul_assoc (R x).adjugate, hR, one_mul]
  have h2 : ((P⁻¹).1 * eulerMatrix P.1 * X).trace.IsExpansionAtZero
      fun s => s * F (Complex.I + s) := by
    have h3 : IsMatrixExpansion (eulerMatrix P.1) fun s => s • A' (Complex.I + s) := fun i j => by
      refine (hP i j).eulerDerivation.of_eventuallyEq (.of_forall fun s => ?_)
      change s * deriv (fun s => A (Complex.I + s) i j) s = s * deriv (fun z => A z i j) _
      rw [deriv_comp_const_add (f := fun z => A z i j)]
    rw [show (P⁻¹).1 = P.1.adjugate from Matrix.SpecialLinearGroup.coe_inv P]
    refine (isExpansionAtZero_trace ((hP.adjugate.mul h3).mul hX)).of_eventuallyEq
      (.of_forall fun s => ?_)
    simp only [F]
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  obtain ⟨c, hc⟩ : ∃ c, c = ((P⁻¹).1 * eulerMatrix P.1 * X).trace := ⟨_, rfl⟩
  rw [← hc] at h2
  have h3 : LaurentSeries.IsExpansionAtZero (HahnSeries.single (-1) (1 : ℂ) * c)
      fun s => F (Complex.I + s) := by
    refine ((LaurentSeries.isExpansionAtZero_monomial (-1) 1).mul_series h2).of_eventuallyEq ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [Pi.mul_apply, one_mul, _root_.zpow_neg_one, inv_mul_cancel_left₀ hs]
  obtain ⟨Y, _, _, Q, _, _, _, hQ⟩ := exists_isUniformisation_mirrorMarking hg hh
  obtain ⟨δ, hδ, h4⟩ := Metric.eventually_nhds_iff_ball.1
    (eventually_nhdsWithin_iff.1 hQ.eventually_notMem_markedOrbit)
  have h5 : TopologicalRecursion.HasCircleResidue (fun s => F (Complex.I + s)) 0 0 := by
    filter_upwards [h1, Ioo_mem_nhdsGT hδ] with ε h5 hε
    have h7 : (∮ s in C(0, ε), F (Complex.I + s)) = ∮ z in C(Complex.I, ε), F z := by
      simp only [circleIntegral, deriv_circleMap, circleMap, zero_add]
    refine ⟨ContinuousOn.circleIntegrable hε.1.le fun s hs => ?_, by rw [h7, h5, mul_zero]⟩
    have hs' := h4 s (Metric.sphere_subset_closedBall.trans
      (Metric.closedBall_subset_ball hε.2) hs) (ne_of_mem_of_not_mem hs (by simp [hε.1.ne]))
    exact ((hF.differentiableAt (hO.mem_nhds hs')).comp s
      (by fun_prop)).continuousAt.continuousWithinAt
  have h8 := HahnSeries.coeff_single_mul_add (r := (1 : ℂ)) (x := c) (a := 0) (b := -1)
  rw [zero_add, one_mul] at h8
  rw [conjugationResidue, ← hc, ← h8, ← h3.residue_eq, h5.residue_eq]

end FurtherProofs.LaszloSection
