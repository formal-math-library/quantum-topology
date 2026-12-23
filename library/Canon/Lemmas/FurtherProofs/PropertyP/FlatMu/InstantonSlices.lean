/-
Slices of anti-self-dual connections on the product of the line with a three-manifold.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Generic.BackwardUniqueness
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.GaugeJets
import Canon.Lemmas.FurtherProofs.PropertyP.Charge.Invariance
import Canon.Lemmas.FurtherProofs.PropertyP.EndTerm.Energy
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.LineTime
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.ProductTransform
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.ParallelLine
import Canon.Lemmas.FurtherProofs.PropertyP.Held.Harmonic
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.Span
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.ClosedGap
import Canon.Lemmas.FurtherProofs.PropertyP.Trajectory.CylinderLine
import Canon.Lemmas.FurtherProofs.PropertyP.Trajectory.TwistedGauge

/-!
# Slices of anti-self-dual connections

An anti-self-dual connection on the product of the line with a closed three-manifold is a gradient
line of the Chern-Simons function, and such a line is determined by one of its values.  So the
connection is flat if it is flat on one slice, and the stabilisers of the connections on the slices
are conjugate.  If the limit at one end has no parallel functions, no slice has any.

## Main results

* `FurtherProofs.PropertyP.IsProductPart.exists_curvature_sliceForm_ne_zero`: flat slices.
* `FurtherProofs.PropertyP.IsProductPart.isIrreducibleOn_sliceForm`: reducible slices.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Filter Manifold MeasureTheory FarTopology.InstantonClosed
open InstantonFloer (isLocalFrameOn_cylinderFrame)
open InstantonFloer.Closed (Form OrientedFrame loopFreeFamily vectorField starCurvature)

noncomputable section

namespace FurtherProofs.PropertyP

section Gap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {G : Type*} [Group G] [Countable G] [MulAction G M] {q : G → ℍ[ℝ]}
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x} {A : ι → M → ℍ[ℝ]}

/-- Connections near one without parallel functions on a closed manifold have none. -/
theorem exists_forall_parallel_eq_zero (he : IsLocalFrameOn I E ∞ e univ) (ht : IsTwist e q)
    (hA : IsConnection I q A)
    (h0 : ∀ g, IsTwistedTest I q g → (∀ i x, covDeriv e A g i x = 0) → g = 0) :
    ∃ δ > 0, ∀ B : ι → M → ℍ[ℝ], (∀ i x, ‖B i x - A i x‖ ≤ δ) → ∀ g, IsTwistedTest I q g →
      (∀ i x, covDeriv e B g i x = 0) → g = 0 := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_le_sum_covDeriv he ht hA h0
  set D : ℝ := C * (Fintype.card ι * 2)
  have hD : 0 ≤ D := by positivity
  refine ⟨(D + 1)⁻¹, by positivity, fun B hB g hg hgB => ?_⟩
  have := isLocallyFiniteMeasure_frameVolume he
  have := isOpenPosMeasure_frameVolume he
  have hgc := hg.contMDiff.continuous
  set X := eLpNorm g 2 (frameVolume e)
  have hX : X ≠ ⊤ := (hgc.memLp_of_hasCompactSupport hg.hasCompactSupport).2.ne
  have h1 (i) : eLpNorm (covDeriv e A g i) 2 (frameVolume e) ≤
      ENNReal.ofReal (2 * (D + 1)⁻¹) * X := by
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (ae_of_all _ fun x => ?_) 2
    have h2 : covDeriv e A g i x = ⁅A i x - B i x, g x⁆ := by
      have h3 := hgB i x
      rw [covDeriv, Ring.lie_def] at h3
      rw [covDeriv, eq_neg_of_add_eq_zero_left h3, Ring.lie_def, Ring.lie_def]
      noncomm_ring
    rw [h2]
    refine (norm_lie_le _ _).trans ?_
    rw [← mul_assoc, norm_sub_rev]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hB i x) zero_le_two)
      (norm_nonneg _)
  have h2 : X ≤ ENNReal.ofReal (D * (D + 1)⁻¹) * X := by
    refine ((hC g hg).trans (mul_le_mul' le_rfl (Finset.sum_le_sum fun i _ => h1 i))).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, ← mul_assoc,
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    ring
  have h3 : X = 0 := by
    by_contra h3
    have h4 : ENNReal.ofReal (D * (D + 1)⁻¹) < 1 := by
      rw [ENNReal.ofReal_lt_one, mul_inv_lt_iff₀ (by positivity), one_mul]
      exact lt_add_one D
    exact (h2.trans_lt (ENNReal.mul_lt_mul_left h3 hX h4)).ne (one_mul X).symm
  exact (hgc.ae_eq_iff_eq _ continuous_zero).1
    ((eLpNorm_eq_zero_iff hgc.aestronglyMeasurable two_ne_zero).1 h3)

end Gap

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o : Manifold.Orientation (𝓡 3) N} {f : OrientedFrame o}
  {G : Type*} [Group G] [MulAction G N] {q : G → ℍ[ℝ]}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MulAction G M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ} {τ : M → ℝ}
  {R : N → Matrix (Fin 4) (Fin 4) ℝ} {j : OpenPartialHomeomorph (ℝ × N) M}
  {A A₀ : Fin 4 → M → ℍ[ℝ]} {γ : Form N}

/-- The equation of anti-self-duality in the frame of the cylinder. -/
theorem IsProductPart.curvature_add_of_selfDualCurvature_eq_zero
    (h : IsProductPart G f.toFun e univ τ R j) (hA : IsConnection I q A)
    (hF : ∀ i x, selfDualCurvature he A i x = 0) (i : Fin 3) (p : ℝ × N) :
    curvature (isLocalFrameOn_cylinderFrame f.isFrame) (productForm R j A) 0 i.succ p +
      curvature (isLocalFrameOn_cylinderFrame f.isFrame) (productForm R j A) (i + 1).succ
        (i + 2).succ p = 0 := by
  refine (h.selfDualCurvature_productForm f.isFrame he (mem_univ _)
    (fun k => (hA k).1.mdifferentiable (by simp) _) i).trans (Finset.sum_eq_zero fun k _ => ?_)
  rw [hF, smul_zero]

variable [MeasurableSpace N] [BorelSpace N] [CompactSpace N] [T2Space N]

/-- **Anti-self-dual connections are gradient lines** of the Chern-Simons function. -/
theorem IsProductPart.exists_chernSimonsLine (h : IsProductPart G f.toFun e univ τ R j)
    (ht : IsTwist e q) (ht' : IsTwist f.toFun q) (hA : IsConnection I q A)
    (hF : ∀ i x, selfDualCurvature he A i x = 0) :
    ∃ (u : ℝ → N → ℍ[ℝ]) (C : ℝ → Form N), (∀ t, u t ∈ gaugeGroup (𝓡 3) q) ∧
      IsConnectionPath (𝓡 3) q C ∧
      (∀ t, formVelocity C t = vectorField (loopFreeFamily f) 0 (C t)) ∧
      ∀ t, C (-t) = gaugeTransform f.toFun (u t) (sliceForm R j A t) ∧
        ∀ i y, ‖formVelocity C (-t) i y‖ = ‖curvature (isLocalFrameOn_cylinderFrame f.isFrame)
          (productForm R j A) 0 i.succ (t, y)‖ := by
  obtain ⟨u, C, -, hu, hC, h1⟩ := (h.isConnectionOver he ht ht' hA).exists_gradientLine
    (P := loopFreeFamily f) (π := 0) ht' isOpen_univ isClosed_univ subset_rfl fun t _ i y => by
      rw [gradient_loopFreeFamily, Pi.zero_apply, Pi.zero_apply, add_zero]
      exact h.curvature_add_of_selfDualCurvature_eq_zero hA hF i (t, y)
  exact ⟨u, C, hu, hC, fun t => by simpa using (h1 (-t) (mem_univ _)).2.2.1,
    fun t => ⟨(h1 t (mem_univ t)).2.1, (h1 t (mem_univ t)).2.2.2⟩⟩

/-- An anti-self-dual connection on the product with the line is flat if it is flat on a slice. -/
theorem IsProductPart.exists_curvature_sliceForm_ne_zero (h : IsProductPart G f.toFun e univ τ R j)
    (ht : IsTwist e q) (ht' : IsTwist f.toFun q) (hA : IsConnection I q A)
    (hF : ∀ i x, selfDualCurvature he A i x = 0) (hne : ∃ x i k, curvature he A i k x ≠ 0) (t : ℝ) :
    ∃ i k y, curvature f.isFrame (sliceForm R j A t) i k y ≠ 0 := by
  by_contra! h0
  obtain ⟨u, C, hu, hC, hflow, h1⟩ := h.exists_chernSimonsLine ht ht' hA hF
  have hAt := (h.isConnectionOver he ht ht' hA).isConnectionPath contDiff_id fun _ => mem_univ _
  have h2 : vectorField (loopFreeFamily f) 0 (C (-t)) = 0 := by
    funext i y
    have h3 : starCurvature f (gaugeTransform f.toFun (u t) (sliceForm R j A t)) i y =
        (u t y)⁻¹ * starCurvature f (sliceForm R j A t) i y * u t y :=
      curvature_gaugeTransform f.isFrame (hu t).1 (ne_zero_of_mem_gaugeGroup (hu t))
        (fun i => (hAt.isConnection t i).1) _ _ y
    have h4 : starCurvature f (sliceForm R j A t) i y = 0 := h0 _ _ y
    rw [vectorField, gradient_loopFreeFamily, add_zero, (h1 t).1, h3, h4, mul_zero, zero_mul]
    rfl
  have h3 : C = fun _ => C (-t) := eq_of_flow_of_eq (P := loopFreeFamily f) (π := 0) (c := -t)
    hC.contMDiff (fun s => (hC.isConnection s).closed) hflow
    (fun i => (hC.isConnection (-t) i).1.comp contMDiff_snd)
    (fun _ => (hC.isConnection (-t)).closed) (fun s => h2 ▸ funext fun i => funext fun y =>
      deriv_const _ _) rfl
  obtain ⟨x, i, k, hx⟩ := hne
  refine hx (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm
    ((sq_norm_curvature_le he A i k x).trans_eq ?_) (sq_nonneg _))))
  obtain ⟨y, hy⟩ := h.exists_eq (mem_univ (τ x))
  rw [← hy, ← h.energyDensity_productForm (p := (τ x, y)) f.isFrame he (mem_univ _)
    fun k => (hA k).1.mdifferentiable (by simp) _]
  refine Finset.sum_eq_zero fun i _ => ?_
  have h4 := (h1 (τ x)).2 i y
  have h5 := h.curvature_add_of_selfDualCurvature_eq_zero hA hF i (τ x, y)
  rw [h3, formVelocity, deriv_const, norm_zero, eq_comm, norm_eq_zero] at h4
  rw [h4, zero_add] at h5
  simp [h4, h5]

/-- **Stabilisers of the slices** of an anti-self-dual connection are conjugate. -/
theorem IsProductPart.exists_gaugeTransform_sliceForm_eq
    (h : IsProductPart G f.toFun e univ τ R j) (ht : IsTwist e q) (ht' : IsTwist f.toFun q)
    (hA : IsConnection I q A) (hF : ∀ i x, selfDualCurvature he A i x = 0) {w : N → ℍ[ℝ]}
    (hw : w ∈ gaugeGroup (𝓡 3) q) {t : ℝ}
    (hwA : gaugeTransform f.toFun w (sliceForm R j A t) = sliceForm R j A t) (s : ℝ) :
    ∃ z ∈ gaugeGroup (𝓡 3) q, gaugeTransform f.toFun (z * w * fun y => (z y)⁻¹)
      (sliceForm R j A s) = sliceForm R j A s := by
  obtain ⟨u, C, hu, hC, hflow, h1⟩ := h.exists_chernSimonsLine ht ht' hA hF
  have hi {u : N → ℍ[ℝ]} (hu : u ∈ gaugeGroup (𝓡 3) q) := inv_mem_gaugeGroup hu
  have hmul {u v : N → ℍ[ℝ]} (hu : u ∈ gaugeGroup (𝓡 3) q) (hv : v ∈ gaugeGroup (𝓡 3) q)
      (A : Fin 3 → N → ℍ[ℝ]) : gaugeTransform f.toFun v (gaugeTransform f.toFun u A) =
        gaugeTransform f.toFun (u * v) A :=
    (gaugeTransform_mul (hu.1.mdifferentiable (by simp)) (hv.1.mdifferentiable (by simp))
      (ne_zero_of_mem_gaugeGroup hu) A).symm
  set v : N → ℍ[ℝ] := (fun y => (u t y)⁻¹) * (w * u t)
  have hv : v ∈ gaugeGroup (𝓡 3) q := mul_mem (hi (hu t)) (mul_mem hw (hu t))
  have hvg : v ∈ InstantonFloer.Closed.gaugeGroup N := ⟨hv.1, hv.2.1⟩
  have h2 : gaugeTransform f.toFun v (C (-t)) = C (-t) := by
    have h3 : u t * v = w * u t := funext fun y =>
      mul_inv_cancel_left₀ (ne_zero_of_mem_gaugeGroup (hu t) y) _
    rw [(h1 t).1, hmul (hu t) hv, h3, ← hmul hw (hu t), hwA]
  have h3 : (fun r => gaugeTransform f.toFun v (C r)) = C :=
    eq_of_flow_of_eq (P := loopFreeFamily f) (π := 0) (c := -t)
      (isSmoothPath_gaugeTransform (e := f) hC.contMDiff hvg).1
      (fun r => ((hC.isConnection r).gaugeTransform ht' f.isFrame hv).closed)
      (fun r => (formVelocity_gaugeTransform hC.contMDiff (fun s => (hC.isConnection s).closed) hvg
        (hflow r)).1) hC.contMDiff (fun s => (hC.isConnection s).closed) hflow h2
  refine ⟨u s * fun y => (u t y)⁻¹, mul_mem (hu s) (hi (hu t)), ?_⟩
  have h4 : (u s * fun y => (u t y)⁻¹) * w * (fun y => ((u s * fun y => (u t y)⁻¹) y)⁻¹) =
      u s * v * fun y => (u s y)⁻¹ := funext fun y => by simp [v, mul_assoc]
  have h5 : (u s * fun y => (u s y)⁻¹) = 1 :=
    funext fun y => mul_inv_cancel₀ (ne_zero_of_mem_gaugeGroup (hu s) y)
  have h6 := congrFun h3 (-s)
  beta_reduce at h6
  rw [(h1 s).1] at h6
  rw [h4, ← hmul (mul_mem (hu s) hv) (hi (hu s)), ← hmul (hu s) hv, h6, hmul (hu s) (hi (hu s)), h5,
    gaugeTransform_one]

variable [ConnectedSpace N] [Countable G]

/-- An anti-self-dual connection on the product with the line is irreducible on all slices if its
limit is. -/
theorem IsProductPart.isIrreducibleOn_sliceForm (h : IsProductPart G f.toFun e univ τ R j)
    (ht : IsTwist e q) (ht' : IsTwist f.toFun q) (hA : IsConnection I q A)
    (hF : ∀ i x, selfDualCurvature he A i x = 0) (hA₀ : IsConnection I q A₀)
    (hγ : ∀ᶠ t in atTop, IsConstantAt R j A₀ γ t)
    (hlim : ∀ i, Tendsto (fun x => A i x - A₀ i x) (cocompact M) (𝓝 0))
    (h0 : ∀ g, IsTwistedTest (𝓡 3) q g → (∀ i y, covDeriv f.toFun γ g i y = 0) → g = 0) (t : ℝ) :
    IsIrreducibleOn (𝓡 3) f.toFun q (sliceForm R j A t) univ := by
  intro g hg hgt hg0 hgA x _
  by_contra hx
  have hAt := (h.isConnectionOver he ht ht' hA).isConnectionPath contDiff_id fun _ => mem_univ _
  have hA₀t := (h.isConnectionOver he ht ht' hA₀).isConnectionPath contDiff_id fun _ => mem_univ _
  have hpar : IsParallelFunction f.toFun (sliceForm R j A t) g :=
    ⟨contMDiffOn_univ.1 hg, fun i y => hgA i y trivial⟩
  have hn (y) : ‖g y‖ = ‖g x‖ :=
    hpar.norm_eq f.isFrame (fun i y => (hAt.isConnection t i).2.1 y) y x
  have hw := hpar.smul ‖g x‖⁻¹
  set w : N → ℍ[ℝ] := fun y => ‖g x‖⁻¹ • g y with hw_def
  have hwg : w ∈ gaugeGroup (𝓡 3) q := by
    refine ⟨hw.contMDiff, fun y => ?_, fun k y => ?_⟩
    · rw [hw_def, norm_smul, norm_inv, norm_norm, hn y, inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]
    · simp only [hw_def, hgt k y trivial, smul_mul_assoc, mul_smul_comm]
      rw [inv_mul_cancel_right₀ (ht'.ne_zero k)]
  have hwA : gaugeTransform f.toFun w (sliceForm R j A t) = sliceForm R j A t :=
    funext fun i => funext fun y => by
      rw [gaugeTransform, hw.frameDeriv_eq, mul_sub, inv_mul_cancel_left₀
        (ne_zero_of_mem_gaugeGroup hwg y), mul_assoc, add_sub_cancel]
  have hγc : IsConnection (𝓡 3) q γ := by
    obtain ⟨s, hs⟩ := hγ.exists
    have h1 : sliceForm R j A₀ s = γ := funext fun i => funext fun y => (hs y).2 i
    exact h1 ▸ hA₀t.isConnection s
  obtain ⟨δ, hδ, hδ0⟩ := exists_forall_parallel_eq_zero f.isFrame ht' hγc h0
  -- a slice near the limit
  obtain ⟨s, hs⟩ : ∃ s, ∀ i y, ‖sliceForm R j A s i y - γ i y‖ ≤ δ := by
    have h1 : Tendsto (toForm (A - A₀)) (cocompact M) (𝓝 0) :=
      ((PiLp.continuous_toLp 2 _).tendsto 0).comp (tendsto_pi_nhds.2 hlim)
    obtain ⟨K, hK, hKδ⟩ := mem_cocompact.1 (h1.norm.eventually (ge_mem_nhds
      (show ‖(0 : FormSpace)‖ < δ by rwa [norm_zero])))
    obtain ⟨T, hT⟩ := (hK.image h.contMDiff_time.continuous).bddAbove
    obtain ⟨s, hs, hTs⟩ := (hγ.and (eventually_gt_atTop T)).exists
    refine ⟨s, fun i y => ?_⟩
    have h2 : ‖toForm (A - A₀) (j (s, y))‖ ≤ δ := hKδ fun h3 => hTs.not_ge
      ((h.height (s, y) (mem_univ _)).symm.trans_le (hT (mem_image_of_mem τ h3)))
    rw [← h.norm_toForm_productForm] at h2
    refine le_trans (le_of_eq (congrArg norm ?_)) ((PiLp.norm_apply_le
      (toForm (productForm R j (A - A₀)) (s, y)) i.succ).trans h2)
    rw [← (hs y).2 i]
    simp [sliceForm, productForm, smul_sub]
  obtain ⟨z, hz, hzA⟩ := h.exists_gaugeTransform_sliceForm_eq ht ht' hA hF hwg hwA s
  have hv := mul_mem (mul_mem hz hwg) (inv_mem_gaugeGroup hz)
  have h1 := hδ0 _ hs (z * w * fun y => (z y)⁻¹) ⟨hv.1, HasCompactSupport.of_compactSpace _,
    fun y => ?_, isTwisted_of_mem_gaugeGroup ht' hv⟩ fun i y => ?_
  · have h2 := hv.2.1 x
    rw [h1, Pi.zero_apply, norm_zero] at h2
    exact zero_ne_one h2
  · show (z y * w y * (z y)⁻¹).re = 0
    rw [re_mul_comm, inv_mul_cancel_left₀ (ne_zero_of_mem_gaugeGroup hz y), hw_def,
      Quaternion.re_smul, hg0 y trivial, smul_zero]
  · rw [covDeriv, frameDeriv_eq_of_gaugeTransform (ne_zero_of_mem_gaugeGroup hv y), hzA,
      Ring.lie_def, sub_add_sub_cancel, sub_self]

end FurtherProofs.PropertyP
