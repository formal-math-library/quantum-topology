/-
Connections which tend to the trivial connection on the torus ends.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.ChargeLoss
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.GaugeGerm
import Canon.Lemmas.FurtherProofs.PropertyP.Count.TrivialFarOut

/-!
# Connections with trivial ends

A connection of finite energy has one of two limits on a torus end: the trivial connection of the
covering, or the one with the holonomy `-1` along the circle which the covering does not see.  The
classes in which solutions are counted are those of connections with the first limit on all ends.

## Main definition

* `FurtherProofs.PropertyP.HasTrivialEnds e q τ A`: the connection `A` has trivial ends.

## Main results

* `FurtherProofs.PropertyP.TwistedSpace.exists_isTrivialFarOut`: connections with trivial ends are
  in the class of a connection which is trivial far out.
* `FurtherProofs.PropertyP.IsTrivialFarOut.inClass_iff`: the connections in this class.
-/

open scoped Manifold ContDiff Quaternion Topology
open MeasureTheory Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

section Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {G : Type*} [Group G] [MulAction G M]

/-- Where `τ` is large the connection `A` has a transform which is bounded and in `L²`: there it
tends to the trivial connection of the covering. -/
def HasTrivialEnds (e : Fin 4 → (x : M) → TangentSpace I x) (q : G → ℍ[ℝ]) (τ : M → ℝ)
    (A : Fin 4 → M → ℍ[ℝ]) : Prop :=
  ∃ (u : M → ℍ[ℝ]) (R : ℝ), (∀ x, R < τ x → ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ u x ∧ ‖u x‖ = 1 ∧
      ∀ g : G, u (g • x) * q g = q g * u x) ∧
    MemLp (toForm (gaugeTransform e u A)) 2 ((frameVolume e).restrict {x | R < τ x}) ∧
      ∃ C : ℝ, ∀ x, R < τ x → ‖toForm (gaugeTransform e u A) x‖ ≤ C

variable {e : Fin 4 → (x : M) → TangentSpace I x} {q : G → ℍ[ℝ]} {τ : M → ℝ}
  {A B : Fin 4 → M → ℍ[ℝ]}

namespace HasTrivialEnds

/-- Connections near one with trivial ends have trivial ends. -/
theorem of_isNear (h : HasTrivialEnds e q τ A) (hτ : Continuous τ) (hB : IsNear e B A) :
    HasTrivialEnds e q τ B := by
  obtain ⟨u, R, hu, h2, C, hC⟩ := h
  obtain ⟨C', hC'⟩ := hB.exists_norm_le
  have hO : MeasurableSet {x | R < τ x} := (isOpen_lt continuous_const hτ).measurableSet
  have huc : ContinuousOn u {x | R < τ x} := fun x hx => (hu x hx).1.continuousAt.continuousWithinAt
  have hui : ContinuousOn (fun x => (u x)⁻¹) {x | R < τ x} :=
    huc.inv₀ fun x hx => norm_ne_zero_iff.1 ((hu x hx).2.1.symm ▸ one_ne_zero)
  have key : toForm (gaugeTransform e u B) = toForm (gaugeTransform e u A) +
      toForm (gaugeTransform e u B - gaugeTransform e u A) := by
    rw [toForm_sub, add_sub_cancel]
  have h3 {x : M} (hx : R < τ x) :
      ‖toForm (gaugeTransform e u B - gaugeTransform e u A) x‖ = ‖toForm (B - A) x‖ := by
    rw [toForm_gaugeTransform_sub, PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
    simp [(hu x hx).2.1]
  refine ⟨u, R, hu, key ▸ h2.add (memLp_piLp_iff.2 fun i => ?_), C + C', fun x hx => ?_⟩
  · have hi : MemLp (fun x => B i x - A i x) 2 ((frameVolume e).restrict {x | R < τ x}) :=
      (memLp_piLp_iff.1 hB.memLp_two i).restrict _
    have h1 : ∀ x, toForm (gaugeTransform e u B - gaugeTransform e u A) x i =
        (u x)⁻¹ * (B i x - A i x) * u x :=
      fun x => congrArg (fun a : FormSpace => a i) (toForm_gaugeTransform_sub x)
    simp only [h1]
    refine hi.of_le (((hui.aestronglyMeasurable hO).mul hi.1).mul (huc.aestronglyMeasurable hO))
      (ae_restrict_of_forall_mem hO fun x hx => ?_)
    simp [(hu x hx).2.1]
  · rw [key, Pi.add_apply]
    exact (norm_add_le _ _).trans (add_le_add (hC x hx) ((h3 hx).trans_le (hC' x)))

/-- **Gauge transformations** preserve trivial ends. -/
theorem gaugeTransform (h : HasTrivialEnds e q τ A) (hτ : Continuous τ) {v : M → ℍ[ℝ]}
    (hv : v ∈ gaugeGroup I q) :
    HasTrivialEnds e q τ (FurtherProofs.PropertyP.gaugeTransform e v A) := by
  obtain ⟨u, R, hu, h2, C, hC⟩ := h
  obtain ⟨hv1, hv2, hv3⟩ := inv_mem_gaugeGroup hv
  have hv0 := ne_zero_of_mem_gaugeGroup hv
  set w : M → ℍ[ℝ] := fun x => (v x)⁻¹ * u x
  have hw : ∀ x, R < τ x → ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ w x := fun x hx =>
    contDiff_mul.comp_contMDiffAt ((hv1 x).prodMk_space (hu x hx).1)
  have key : ∀ x ∈ {x | R < τ x}, toForm (FurtherProofs.PropertyP.gaugeTransform e w
      (FurtherProofs.PropertyP.gaugeTransform e v A)) x =
        toForm (FurtherProofs.PropertyP.gaugeTransform e u A) x := fun x hx => by
    have h3 : v * w = u := funext fun x => mul_inv_cancel_left₀ (hv0 x) _
    ext i : 1
    rw [toForm_apply, toForm_apply, ← gaugeTransform_mul_apply (hv.1.mdifferentiable (by simp) x)
      ((hw x hx).mdifferentiableAt (by simp)) (hv0 x), h3]
  refine ⟨w, R, fun x hx => ⟨hw x hx, ?_, fun g => ?_⟩,
    (memLp_congr_ae (ae_restrict_of_forall_mem ?_ key)).2 h2, C, fun x hx => ?_⟩
  · rw [norm_mul, hv2, (hu x hx).2.1, one_mul]
  · rw [mul_assoc, (hu x hx).2.2, ← mul_assoc, hv3, mul_assoc]
  · exact (isOpen_lt continuous_const hτ).measurableSet
  · rw [key x hx]
    exact hC x hx

/-- The connections in a class all have trivial ends or none has. -/
theorem of_inClass (h : HasTrivialEnds e q τ A) (hτ : Continuous τ) (hB : InClass e q A B) :
    HasTrivialEnds e q τ B := by
  obtain ⟨u, hu, h1⟩ := hB
  obtain ⟨v, hv, h2⟩ := IsGaugeEquivalent.symm ⟨u, hu, rfl⟩
  have h3 := (h.of_isNear hτ h1).gaugeTransform hτ hv
  rwa [h2] at h3

end HasTrivialEnds

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] in
/-- The part of a connection which is not flat far out is a one-form. -/
private theorem isConnection_cut [I.Boundaryless] [T2Space M] [SigmaCompactSpace M]
    (he : IsLocalFrameOn I E ∞ e univ) (ht : IsTwist e q) (hτ : ContMDiff I 𝓘(ℝ) ∞ τ)
    (hτG : ∀ (g : G) x, τ (g • x) = τ x) (hA : IsConnection I q A) {u : M → ℍ[ℝ]} {R : ℝ}
    (hu : ∀ x, R < τ x → ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ u x ∧ ‖u x‖ = 1 ∧
      ∀ g : G, u (g • x) * q g = q g * u x) :
    IsConnection I q fun i x => Real.smoothTransition (τ x - R - 1) •
      (u x * gaugeTransform e u A i x * (u x)⁻¹) := by
  have hO : IsOpen {x | R < τ x} := isOpen_lt continuous_const hτ.continuous
  have h0 {x : M} (hx : R < τ x) : u x ≠ 0 := norm_ne_zero_iff.1 ((hu x hx).2.1.symm ▸ one_ne_zero)
  have hs0 {x : M} (hx : τ x < R + 1) : Real.smoothTransition (τ x - R - 1) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  refine fun i => ⟨fun x => ?_, fun x => ?_, fun g x => ?_⟩
  · by_cases hx : R < τ x
    · have h1 : ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ (gaugeTransform e u A i) x :=
        contMDiffAt_gaugeTransform he ((hA i).1 x) (by
          filter_upwards [hO.mem_nhds hx] with y hy using ⟨(hu y hy).1, (hu y hy).2.1⟩)
      exact ((Real.smoothTransition.contDiff.contMDiff.comp
        ((hτ.sub contMDiff_const).sub contMDiff_const)) x).smul (contDiff_mul.comp_contMDiffAt
          ((contDiff_mul.comp_contMDiffAt ((hu x hx).1.prodMk_space h1)).prodMk_space
            (contMDiffAt_inv (hu x hx).1 (h0 hx))))
    · refine (contMDiffAt_const (c := (0 : ℍ[ℝ]))).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt hτ.continuous continuous_const).mem_nhds
        (show τ x < R + 1 by linarith)] with y hy
      rw [hs0 hy, zero_smul]
  · dsimp only
    by_cases hx : R < τ x
    · rw [Quaternion.re_smul, mul_assoc, re_mul_comm, mul_assoc, inv_mul_cancel₀ (h0 hx), mul_one,
        re_gaugeTransform_of_contMDiffOn hO (fun y hy => (hu y hy).1.contMDiffWithinAt)
          (fun y hy => (hu y hy).2.1) hx i ((hA i).2.1 x), smul_zero]
    · rw [hs0 (x := x) (by linarith), zero_smul, Quaternion.re_zero]
  · dsimp only
    by_cases hx : R < τ x
    · have hg0 := ht.ne_zero g
      have h1 {y : M} (hy : R < τ y) : u y * gaugeTransform e u A i y * (u y)⁻¹ =
          A i y + frameDeriv e i u y * (u y)⁻¹ := by
        rw [gaugeTransform, mul_add, add_mul, mul_assoc (u y)⁻¹, mul_inv_cancel_left₀ (h0 hy),
          mul_inv_cancel_left₀ (h0 hy), mul_inv_cancel_right₀ (h0 hy)]
      have h2 {y : M} (hy : R < τ y) : u (g • y) = q g * u y * (q g)⁻¹ :=
        (eq_mul_inv_iff_mul_eq₀ hg0).2 ((hu y hy).2.2 g)
      have h3 : frameDeriv e i u (g • x) = q g * frameDeriv e i u x * (q g)⁻¹ := by
        have h4 : u =ᶠ[𝓝 (g • x)] fun y => q g * u (g⁻¹ • y) * (q g)⁻¹ := by
          filter_upwards [hO.mem_nhds (show R < τ (g • x) by rwa [hτG])] with y hy
          rw [← h2 (by rwa [hτG]), smul_inv_smul]
        rw [← ht.frameDeriv_conj ((hu x hx).1.mdifferentiableAt (by simp)) g i]
        unfold frameDeriv
        rw [h4.mfderiv_eq]
        rfl
      rw [h1 hx, h1 (by rwa [hτG]), hτG, (hA i).2.2 g x, h2 hx, h3, mul_smul_comm, smul_mul_assoc]
      congr 1
      rw [mul_inv_rev, mul_inv_rev, inv_inv, mul_add, add_mul]
      simp only [mul_assoc, inv_mul_cancel_left₀ hg0]
    · rw [hτG, hs0 (x := x) (by linarith), zero_smul, zero_smul, mul_zero, zero_mul]

end Ends

variable {X : TwistedSpace} {A A₀ : Fin 4 → X → ℍ[ℝ]}

/-- Connections which are trivial far out have trivial ends. -/
theorem IsTrivialFarOut.hasTrivialEnds (hA : IsTrivialFarOut X A) :
    HasTrivialEnds X.frame pairTwist X.time A := by
  obtain ⟨u, R, hu⟩ := hA.exists_gaugeTransform
  have h0 : ∀ x ∈ {x | R < X.time x}, toForm (gaugeTransform X.frame u A) x = 0 := fun x hx => by
    ext i : 1
    exact (hu x hx).2.2.2 i
  have hO : MeasurableSet {x | R < X.time x} :=
    (isOpen_lt continuous_const X.isEndSystem.contMDiff.continuous).measurableSet
  exact ⟨u, R, fun x hx => ⟨(hu x hx).1, (hu x hx).2.1, (hu x hx).2.2.1⟩,
    (memLp_congr_ae (ae_restrict_of_forall_mem hO h0)).2 MemLp.zero, 0, fun x hx => by
      rw [h0 x hx, norm_zero]⟩

/-- **A connection with trivial ends** is in the class of a connection which is trivial far out and
has the same charge. -/
theorem TwistedSpace.exists_isTrivialFarOut (hA : IsConnection (𝓡 4) pairTwist A)
    (hAb : ∃ K, ∀ i x, ‖A i x‖ ≤ K)
    (hE : Integrable (energyDensity X.isLocalFrameOn A) (frameVolume X.frame))
    (h : HasTrivialEnds X.frame pairTwist X.time A) :
    ∃ A₀, IsTrivialFarOut X A₀ ∧ InClass X.frame pairTwist A₀ A ∧
      charge X.isLocalFrameOn A₀ = charge X.isLocalFrameOn A := by
  obtain ⟨u, R, hu, h2, C, hC⟩ := h
  have hτ := X.isEndSystem.contMDiff
  have hO : MeasurableSet {x | R < X.time x} :=
    (isOpen_lt continuous_const hτ.continuous).measurableSet
  have hu0 {x : X} (hx : R < X.time x) : u x ≠ 0 :=
    norm_ne_zero_iff.1 ((hu x hx).2.1.symm ▸ one_ne_zero)
  have ha := isConnection_cut X.isLocalFrameOn X.isTwist hτ X.isEndSystem.smul hA hu
  set a : Fin 4 → X → ℍ[ℝ] := fun i x => Real.smoothTransition (X.time x - R - 1) •
    (u x * gaugeTransform X.frame u A i x * (u x)⁻¹) with ha_def
  have hn (x : X) : ‖toForm a x‖ ≤
      ‖{x | R < X.time x}.indicator (toForm (gaugeTransform X.frame u A)) x‖ := by
    by_cases hx : R < X.time x
    · have h5 : toForm a x = Real.smoothTransition (X.time x - R - 1) •
          mapForm (ContinuousLinearMap.mulLeftRight ℝ ℍ[ℝ] (u x) (u x)⁻¹)
            (toForm (gaugeTransform X.frame u A) x) := by
        ext i : 1
        simp [ha_def]
      rw [indicator_of_mem (by exact hx), h5, norm_smul, Real.norm_of_nonneg
        (Real.smoothTransition.nonneg _)]
      refine (mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)).trans_eq ?_
      rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
      simp [(hu x hx).2.1]
    · have h5 : toForm a x = 0 := by
        ext i : 1
        simp only [toForm_apply, ha_def]
        rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_smul]
        rfl
      rw [h5, norm_zero]
      exact norm_nonneg _
  have hac (x : X) : ‖toForm a x‖ ≤ max C 0 := by
    refine (hn x).trans ?_
    by_cases hx : R < X.time x
    · rw [indicator_of_mem (by exact hx)]
      exact (hC x hx).trans (le_max_left _ _)
    · rw [indicator_of_notMem (by exact hx), norm_zero]
      exact le_max_right _ _
  have h3 : IsNear X.frame A (A - a) := by
    have h5 : toForm (A - (A - a)) = toForm a := by rw [sub_sub_cancel]
    have h6 : AEStronglyMeasurable (toForm a) (frameVolume X.frame) :=
      ((PiLp.continuous_toLp 2 _).comp
        (continuous_pi fun i => (ha i).1.continuous)).aestronglyMeasurable
    exact ⟨h5 ▸ ((memLp_indicator_iff_restrict hO).2 h2).of_le h6 (ae_of_all _ hn),
      max C 0, fun x => h5 ▸ hac x⟩
  have h4 : IsTrivialFarOut X (A - a) := by
    obtain ⟨K, hK⟩ := hAb
    refine ⟨hA.sub ha, ⟨K + max C 0, fun i x => ?_⟩, u, R + 2, fun x hx => ?_⟩
    · exact (norm_sub_le _ _).trans
        (add_le_add (hK i x) ((PiLp.norm_apply_le (toForm a x) i).trans (hac x)))
    · have hx' : R < X.time x := by linarith
      refine ⟨(hu x hx').1, (hu x hx').2.1, (hu x hx').2.2, fun i => ?_⟩
      have h5 : a i x = u x * gaugeTransform X.frame u A i x * (u x)⁻¹ := by
        rw [ha_def]
        dsimp only
        rw [Real.smoothTransition.one_of_one_le (by linarith), one_smul]
      have h6 : gaugeTransform X.frame u (A - a) i x =
          gaugeTransform X.frame u A i x - (u x)⁻¹ * a i x * u x := by
        simp only [gaugeTransform, Pi.sub_apply]
        noncomm_ring
      rw [h6, h5, mul_assoc, mul_assoc, mul_assoc, inv_mul_cancel₀ (hu0 hx'), mul_one,
        inv_mul_cancel_left₀ (hu0 hx'), sub_self]
  exact ⟨A - a, h4, .of_isNear h3, (h3.charge_eq (X.isEndSystem.isExhaustion X.isLocalFrameOn) hA
    h4.isConnection hE h4.integrable_energyDensity).symm⟩

/-- **The class of a connection which is trivial far out** consists of the connections with trivial
ends and the same charge. -/
theorem IsTrivialFarOut.inClass_iff (h₀ : IsTrivialFarOut X A₀) (hX : X.IsConnected)
    (hA : IsConnection (𝓡 4) pairTwist A) (hAb : ∃ K, ∀ i x, ‖A i x‖ ≤ K)
    (hE : Integrable (energyDensity X.isLocalFrameOn A) (frameVolume X.frame)) :
    InClass X.frame pairTwist A₀ A ↔ HasTrivialEnds X.frame pairTwist X.time A ∧
      charge X.isLocalFrameOn A = charge X.isLocalFrameOn A₀ := by
  refine ⟨fun h => ⟨h₀.hasTrivialEnds.of_inClass X.isEndSystem.contMDiff.continuous h, ?_⟩,
    fun h => ?_⟩
  · obtain ⟨u, hu, h1⟩ := h
    rw [← charge_gaugeTransform hu hA]
    exact h1.charge_eq (X.isEndSystem.isExhaustion X.isLocalFrameOn)
      (hA.gaugeTransform X.isTwist X.isLocalFrameOn hu) h₀.isConnection
      (by rwa [funext (energyDensity_gaugeTransform hu hA)]) h₀.integrable_energyDensity
  · obtain ⟨A₁, h1, h2, h3⟩ := TwistedSpace.exists_isTrivialFarOut hA hAb hE h.1
    exact h2.trans (h1.inClass hX h₀ (h3.trans h.2))

end FurtherProofs.PropertyP
