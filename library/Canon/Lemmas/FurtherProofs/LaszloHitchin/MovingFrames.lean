/-
Frames of a flat bundle over a moving curve.
-/
import Canon.Lemmas.FurtherProofs.LaszloGluing.Families
import Canon.Lemmas.FurtherProofs.LaszloHitchin.Residue.GluingFamily
import Canon.Lemmas.FurtherProofs.LaszloLoops.Gluings

/-!
# Frames of a flat bundle over a moving curve

A vector field that says how the curves of a path move differentiates the frames of the bundle of
one representation.  The result is, in the frame, a matrix of functions that are regular off the
marked point.

## Main results

* `LaszloHitchin.eventually_notMem_markedOrbit`: the points off the orbits form an open set.
* `LaszloHitchin.isRegularOffOrbit_frameVelocity`: the derivative of the frames.
-/

open Complex Set Filter Topology Metric FlatConnection QuantumRep.SUn LaszloRoute
open FurtherTheory.Faithful LowDimensionalTopology.TwistedHodge FurtherProofs.LaszloSection
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ContDiff MatrixGroups Matrix.Norms.L2Operator

noncomputable section

namespace LaszloHitchin

variable {g N : ℕ} {c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ)} {t : ℝ}

/-- Near a point off the marked orbit of one curve of a path there are no points of the marked
orbits of the curves nearby. -/
theorem eventually_notMem_markedOrbit (hg : 2 ≤ g) (hc : IsSmoothMarkingCurve c) {z : ℂ}
    (hz : 0 < z.im) (hz' : z ∉ markedOrbit (mirrorMarking (c t))) :
    ∀ᶠ q : ℝ × ℂ in 𝓝 (t, z), 0 < q.2.im ∧ q.2 ∉ markedOrbit (mirrorMarking (c q.1)) := by
  have : Subsingleton (Matrix.specialUnitaryGroup (Fin 1) ℂ) := ⟨fun a b => Subtype.ext <|
    Matrix.ext fun i j => by
      have h1 := fun a : Matrix.specialUnitaryGroup (Fin 1) ℂ =>
        (Matrix.det_fin_one a.1).symm.trans (Matrix.mem_specialUnitaryGroup_iff.1 a.2).2
      rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
      exact (h1 a).trans (h1 b).symm⟩
  let ρ₀ : Rep g 1 := ⟨1, fun r _ => Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  have h1 : z ∈ offMarked (mirrorHom (c t)) := offMarked_mirrorHom hg (hc.1 t) ▸ ⟨hz, hz'⟩
  have h2 := eventually_off_orbit (isFactorFamily_surfaceFactor (t₀ := t) hg hc.1
    (fun x i k => (hc.2 x i k).contDiffAt) ρ₀) (by simp [upperHalfPlaneSet]) h1.1 h1.2
  have h3 : Tendsto (fun q : ℝ × ℂ => ((q.1, ρ₀.value), q.2)) (𝓝 (t, z))
      (𝓝[(univ ×ˢ range Rep.value) ×ˢ univ] ((t, ρ₀.value), z)) :=
    tendsto_nhdsWithin_iff.2 ⟨((continuous_fst.prodMk continuous_const).prodMk
      continuous_snd).continuousAt, .of_forall fun q => ⟨⟨mem_univ _, mem_range_self ρ₀⟩,
        mem_univ _⟩⟩
  filter_upwards [h3.eventually h2, continuousAt_snd.eventually
    (isOpen_upperHalfPlaneSet.mem_nhds h1.1)] with q hq hq'
  have h4 : q.2 ∈ offMarked (mirrorHom (c q.1)) := ⟨hq', hq⟩
  rw [offMarked_mirrorHom hg (hc.1 q.1)] at h4
  exact h4

/-- **The derivative of the frames of a fixed representation along a vector field that moves the
curves** is, in the frame, regular off the marked point. -/
theorem isRegularOffOrbit_frameVelocity (hg : 2 ≤ g) (hc : IsSmoothMarkingCurve c)
    {R : Fin g × Fin 2 → Matrix (Fin N) (Fin N) ℂ} {w : ℝ → List (RootFactor N)} {r : ℝ}
    {A B : ℝ → ℂ → Matrix (Fin N) (Fin N) ℂ}
    (hAB : ∀ᶠ τ in 𝓝 t, IsGluingData (mirrorMarking (c τ)) R (w τ) r (A τ) (B τ))
    (hA : ∀ z : ℂ, 0 < z.im → z ∉ markedOrbit (mirrorMarking (c t)) → ∀ i j,
      ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => A q.1 q.2 i j) (t, z))
    {v : ℂ → ℂ} (hv : IsVectorFieldLift (fun τ => mirrorMarking (c τ)) t v) (i j : Fin N) :
    IsRegularOffOrbit (mirrorMarking (c t)) fun z =>
      ((A t z).adjugate * (deriv (fun τ => A τ z) t + v z • deriv (A t) z)) i j := by
  have hO := isOpen_offMarked (isProperCocompact_mirrorHom hg (hc.1 t))
  rw [offMarked_mirrorHom hg (hc.1 t)] at hO
  have h0 := hAB.self_of_nhds
  have hA' : ∀ z : ℂ, 0 < z.im → z ∉ markedOrbit (mirrorMarking (c t)) →
      ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => A q.1 q.2) (t, z) := fun z hz hz' =>
    contDiffAt_matrix_iff.2 (hA z hz hz')
  have hoff : ∀ z : ℂ, 0 < z.im → z ∉ markedOrbit (mirrorMarking (c t)) →
      ∀ᶠ τ in 𝓝 t, z ∉ markedOrbit (mirrorMarking (c τ)) := fun z hz hz' =>
    ((Continuous.prodMk_left z).continuousAt.eventually
      (eventually_notMem_markedOrbit hg hc hz hz')).mono fun τ hτ => hτ.2
  have hd : ∀ z : ℂ, 0 < z.im → z ∉ markedOrbit (mirrorMarking (c t)) →
      ∀ᶠ τ in 𝓝 t, DifferentiableAt ℂ (A τ) z := fun z hz hz' => by
    filter_upwards [hAB, hoff z hz hz'] with τ hτ hzτ
    have hOτ := isOpen_offMarked (isProperCocompact_mirrorHom hg (hc.1 τ))
    rw [offMarked_mirrorHom hg (hc.1 τ)] at hOτ
    exact differentiableAt_of_entries fun i j =>
      (hτ.isHolomorphicOffOrbit i j).differentiableAt (hOτ.mem_nhds ⟨hz, hzτ⟩)
  have hdt : DifferentiableOn ℂ (A t) ({z : ℂ | 0 < z.im} \ markedOrbit (mirrorMarking (c t))) :=
    fun z hz => (hd z hz.1 hz.2).self_of_nhds.differentiableWithinAt
  refine ⟨fun z hz => ?_, fun x z hz => ?_⟩
  · have h1 : DifferentiableAt ℂ
        (fun z => deriv (fun τ => A τ z) t + v z • deriv (A t) z) z :=
      (differentiableAt_deriv_param ((hA' z hz.1 hz.2).of_le (m := 2)
        (WithTop.coe_le_coe.2 le_top))
        (hd z hz.1 hz.2)).add ((hv.1.differentiableAt (hO.mem_nhds hz)).smul
          ((hdt.deriv hO).differentiableAt (hO.mem_nhds hz)))
    simp only [Matrix.mul_apply]
    exact DifferentiableWithinAt.fun_sum fun l _ =>
      (LaszloLoops.differentiableOn_adjugate h0.isHolomorphicOffOrbit i l z hz).fun_mul
        (differentiableAt_pi.1 (differentiableAt_pi.1 h1 l) j).differentiableWithinAt
  · set γ : ℝ → SL(2, ℝ) := fun τ => markedGenerator (mirrorMarking (c τ)) x with hγ
    have hz' : ((γ t • z : UpperHalfPlane) : ℂ) ∉ markedOrbit (mirrorMarking (c t)) := fun hm =>
      hz ((LaszloLoops.smul_mem_markedOrbit_iff _ (PresentedGroup.of (some x)) z).1 hm)
    have hj : automorphyFactor (γ t) z ≠ 0 := denom_moebius_ne_zero (γ t) z.im_pos
    have h1 : deriv (A t) ((γ t • z : UpperHalfPlane) : ℂ) =
        automorphyFactor (γ t) z ^ 2 • (R x * deriv (A t) z) := by
      have h2 : (fun w => A t (moebius (γ t) w)) =ᶠ[𝓝 (z : ℂ)] fun w => R x * A t w := by
        filter_upwards [hO.mem_nhds ⟨z.im_pos, hz⟩] with w hw
        have h3 := h0.map_generator x ⟨w, hw.1⟩ hw.2
        rwa [← moebius_coe] at h3
      have h3 := (hdt.differentiableAt (hO.mem_nhds ⟨(γ t • z).im_pos, hz'⟩)).hasDerivAt
      rw [← moebius_coe] at h3
      have h4 := (h3.scomp (z : ℂ) (hasDerivAt_moebius (γ t) z.im_pos)).congr_of_eventuallyEq
        h2.symm
      have h5 := h4.unique ((hdt.differentiableAt (hO.mem_nhds ⟨z.im_pos, hz⟩)).hasDerivAt.const_mul
        (R x))
      rw [moebius_coe] at h5
      rw [← h5]
      exact (smul_inv_smul₀ (pow_ne_zero 2 hj) _).symm
    obtain ⟨a, ha⟩ : ∃ a, a = v ((γ t • z : UpperHalfPlane) : ℂ) -
      v z / automorphyFactor (γ t) z ^ 2 := ⟨_, rfl⟩
    have h2 : HasDerivAt (fun τ => ((γ τ • z : UpperHalfPlane) : ℂ)) a t := ha ▸ hv.2 x z hz
    have h3 := ((hA' _ (γ t • z).im_pos hz').differentiableAt (by simp)).hasFDerivAt
    have h4 := HasFDerivAt.comp_hasDerivAt
      (f := fun τ => (τ, ((γ τ • z : UpperHalfPlane) : ℂ))) t h3 ((hasDerivAt_id' t).prodMk h2)
    have h5 := (HasFDerivAt.comp_hasDerivAt
      (f := fun τ : ℝ => (τ, ((γ t • z : UpperHalfPlane) : ℂ))) t h3
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const t _))).deriv
    have h6 := (h3.comp _ (hasFDerivAt_prodMk_right t _)).unique
      ((hdt.differentiableAt (hO.mem_nhds ⟨(γ t • z).im_pos,
        hz'⟩)).hasDerivAt.hasFDerivAt.restrictScalars ℝ)
    have h7 := (((hasDerivAt_param fun i j => (hA z z.im_pos hz i j).of_le (m := 2)
      (WithTop.coe_le_coe.2 le_top)).const_mul (R x)).congr_of_eventuallyEq (by
        filter_upwards [hAB, hoff z z.im_pos hz] with τ hτ hτ'
        exact hτ.map_generator x z hτ')).unique h4
    have h8 : R x * deriv (fun τ => A τ z) t =
        deriv (fun τ => A τ ((γ t • z : UpperHalfPlane) : ℂ)) t +
          a • deriv (A t) ((γ t • z : UpperHalfPlane) : ℂ) := by
      have h9 := congrArg (fun L => L a) h6
      refine h7.trans ?_
      rw [show ((1 : ℝ), a) = (1, 0) + (0, a) by simp, map_add]
      exact congrArg₂ (· + ·) h5.symm h9
    have h9 : (R x).adjugate * R x = 1 := by
      have h10 := h0.det_eq_one _ hz'
      rw [h0.map_generator x z hz, Matrix.det_mul, h0.det_eq_one z hz, mul_one] at h10
      rw [Matrix.adjugate_mul, h10, one_smul]
    have h10 : deriv (fun τ => A τ ((γ t • z : UpperHalfPlane) : ℂ)) t +
        v ((γ t • z : UpperHalfPlane) : ℂ) • deriv (A t) ((γ t • z : UpperHalfPlane) : ℂ) =
          R x * (deriv (fun τ => A τ z) t + v z • deriv (A t) z) := by
      rw [eq_sub_of_add_eq h8.symm, sub_add, ← sub_smul, ha, sub_sub_cancel_left, neg_smul,
        sub_neg_eq_add, h1, smul_smul, div_mul_cancel₀ _ (pow_ne_zero 2 hj), mul_add,
        Matrix.mul_smul]
    beta_reduce
    rw [h10, h0.map_generator x z hz, Matrix.adjugate_mul_distrib, mul_assoc,
      ← mul_assoc (R x).adjugate, h9, one_mul]

end LaszloHitchin
