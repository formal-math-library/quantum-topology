/-
The discs of the saddles of a flow are made transverse.
-/
import Canon.Lemmas.FurtherProofs.TautFoliation.FlowDiagram.Proofs.FeetFunction
import Canon.Lemmas.FurtherProofs.TautFoliation.FlowDiagram.Proofs.Foot
import Canon.Lemmas.FurtherProofs.TautFoliation.FlowDiagram.Proofs.LineIntegral
import Canon.Lemmas.FurtherProofs.TautFoliation.FlowDiagram.Proofs.TransverseCurves
import Canon.Lemmas.FurtherProofs.TautFoliation.FlowDiagram.Proofs.TransverseFeet
import Canon.Lemmas.FurtherProofs.TautFoliation.FlowDiagram.Proofs.TwistedCollar

/-!
# Transverse discs

A flow with branches to extrema is changed a little between two levels of the surface between its
graphs, so that the discs of its saddles become transverse.  The lines over a closed set of this
surface on which they are transverse already are kept.

## Main results

* `FurtherProofs.TautFoliation.IsFlowCollar.exists_change`.
-/

noncomputable section

open Set Filter Function Module Topology
open Canon (LinearZeroFlow ClosedOrientedManifold collarTwistMap)
open scoped Manifold ContDiff

namespace FurtherProofs.TautFoliation

/-- A vector of the plane is zero if two independent functions vanish on it. -/
theorem eq_zero_of_apply_eq_zero {A B : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ}
    {w v : EuclideanSpace ℝ (Fin 2)} (hA : A w ≠ 0) (hw : B w = 0) (hB : B ≠ 0) (hAv : A v = 0)
    (hBv : B v = 0) : v = 0 := by
  obtain ⟨u, hu⟩ := DFunLike.ne_iff.1 hB
  have hs : Surjective (A.prod B).toLinearMap := fun ⟨a, b⟩ => by
    refine ⟨((a - b / B u * A u) / A w) • w + (b / B u) • u, Prod.ext ?_ ?_⟩
    · simp [hA]
    · simp [hw, show B u ≠ 0 from hu]
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).2 hs
    ((Prod.ext hAv hBv).trans (map_zero _).symm)

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]

/-- The derivative of a function along a curve. -/
theorem deriv_comp_curve {f : X → ℝ} {γ : ℝ → X} {t : ℝ} {z : X} (hz : γ t = z)
    (hf : MDifferentiableAt (𝓡 2) 𝓘(ℝ) f z) (hγ : MDifferentiableAt 𝓘(ℝ) (𝓡 2) γ t) :
    deriv (fun s => f (γ s)) t = mfderiv (𝓡 2) 𝓘(ℝ) f z
      (show EuclideanSpace ℝ (Fin 2) from mfderiv 𝓘(ℝ) (𝓡 2) γ t (1 : ℝ)) := by
  subst hz
  have h := hf.hasMFDerivAt.comp t hγ.hasMFDerivAt
  rw [hasMFDerivAt_iff_hasFDerivAt] at h
  have h' : HasFDerivAt (fun s => f (γ s)) (show ℝ →L[ℝ] ℝ from
    (mfderiv (𝓡 2) 𝓘(ℝ) f (γ t)).comp (mfderiv 𝓘(ℝ) (𝓡 2) γ t)) t := h
  exact h'.hasDerivAt.deriv

/-- Two functions on a surface have independent differentials if one of them vanishes on a curve
along which the other has a nonzero derivative. -/
theorem eq_zero_of_deriv_ne_zero {f g : X → ℝ} {γ : ℝ → X} {t : ℝ} {z : X} (hz : γ t = z)
    (hf : MDifferentiableAt (𝓡 2) 𝓘(ℝ) f z) (hg : MDifferentiableAt (𝓡 2) 𝓘(ℝ) g z)
    (hγ : MDifferentiableAt 𝓘(ℝ) (𝓡 2) γ t) (hfγ : deriv (fun s => f (γ s)) t ≠ 0)
    (hgγ : ∀ᶠ s in 𝓝 t, g (γ s) = 0) (hgd : mfderiv (𝓡 2) 𝓘(ℝ) g z ≠ 0)
    {v : TangentSpace (𝓡 2) z} (hfv : mfderiv (𝓡 2) 𝓘(ℝ) f z v = (0 : ℝ))
    (hgv : mfderiv (𝓡 2) 𝓘(ℝ) g z v = (0 : ℝ)) : v = 0 := by
  rw [deriv_comp_curve hz hf hγ] at hfγ
  refine eq_zero_of_apply_eq_zero hfγ ?_ hgd hfv hgv
  exact (deriv_comp_curve hz hg hγ).symm.trans
    ((EventuallyEq.deriv_eq (f := fun _ => (0 : ℝ)) hgγ).trans (deriv_const t 0))

variable {M : ClosedOrientedManifold 3} {H : LinearZeroFlow M} {C : X × ℝ → M.carrier}

namespace IsFlowCollar

variable (hC : IsFlowCollar (EuclideanSpace ℝ (Fin 2)) H C)
include hC

/-- The derivative of the collar along a line is the field. -/
theorem hasMFDerivAt_line (z : X) (t : ℝ) : HasMFDerivAt 𝓘(ℝ) (𝓡 3) (fun s => C (z, s)) t
    ((1 : ℝ →L[ℝ] ℝ).smulRight (H.field (C (z, t)))) := by
  have h := H.isFlow.isIntegralCurve (C (z, 0)) t
  rw [show (fun t => H.flow t (C (z, 0))) = fun t => C (z, t) from funext (hC.flow_eq z)] at h
  exact h

variable [IsManifold (𝓡 2) ∞ X]

/-- In a crossing box the feet of the lower saddle cross those of the upper one. -/
theorem deriv_ne_zero_of_isCrossingBox {q q' : M.carrier} (hq : q ∈ H.zeros 1)
    (hq' : q' ∈ H.zeros 2) {z : X} {r : ℝ}
    {e : OpenPartialHomeomorph M.carrier (EuclideanSpace ℝ (Fin 3))}
    (he : IsCrossingBox H q q' (C (z, r)) e) {f : X → ℝ} (hf : MDifferentiableAt (𝓡 2) 𝓘(ℝ) f z)
    (hf0 : ∀ᶠ y in 𝓝 z, y ∈ upperFeet H C → f y = 0) (hfd : mfderiv (𝓡 2) 𝓘(ℝ) f z ≠ 0)
    {γ : ℝ → X} {t : ℝ} (hz : γ t = z) (hγ : MDifferentiableAt 𝓘(ℝ) (𝓡 2) γ t)
    (hγ0 : mfderiv 𝓘(ℝ) (𝓡 2) γ t (1 : ℝ) ≠ 0) (hγl : ∀ᶠ s in 𝓝 t, γ s ∈ lowerFeet H C) :
    deriv (fun s => f (γ s)) t ≠ 0 := by
  intro h0
  obtain ⟨c, hc, hzc, hcz, h1, h2⟩ := hC.exists_chart hq hq' he
  -- the curve in which the upper feet run
  set u : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let δ : ℝ → X := fun s => c.symm (s • u)
  have hu : (0 : ℝ) • u ∈ c.target := by
    rw [zero_smul, ← hcz]
    exact c.map_source hzc
  have hδz : δ 0 = z := by
    simp only [δ, zero_smul]
    rw [← hcz, c.left_inv hzc]
  have hsu : Continuous fun s : ℝ => s • u := continuous_id.smul continuous_const
  have hδ : MDifferentiableAt 𝓘(ℝ) (𝓡 2) δ 0 :=
    (((contMDiffOn_symm_of_mem_maximalAtlas hc).contMDiffAt (c.open_target.mem_nhds hu)).comp
      (0 : ℝ) (contDiff_id.smul contDiff_const).contMDiff.contMDiffAt).mdifferentiableAt (by simp)
  have hδs : ∀ᶠ s in 𝓝 (0 : ℝ), δ s ∈ c.source ∧ c (δ s) = s • u := by
    filter_upwards [hsu.continuousAt.preimage_mem_nhds (c.open_target.mem_nhds hu)] with s hs
    exact ⟨c.map_target hs, c.right_inv hs⟩
  have hk : MDifferentiableAt (𝓡 2) 𝓘(ℝ) (fun y => c y 1) z :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contMDiff.contMDiffAt.comp z
      ((contMDiffOn_of_mem_maximalAtlas hc).contMDiffAt (c.open_source.mem_nhds hzc))
        |>.mdifferentiableAt (by simp)
  refine hγ0 (eq_zero_of_deriv_ne_zero hδz hk hf hδ ?_ ?_ hfd ?_ ?_)
  · have h : (fun s => c (δ s) 1) =ᶠ[𝓝 0] id := hδs.mono fun s hs => by simp [hs.2, u]
    rw [h.deriv_eq, deriv_id]
    exact one_ne_zero
  · filter_upwards [hδs, (hδz ▸ hδ.continuousAt : Tendsto δ (𝓝 0) (𝓝 z)).eventually hf0] with s hs h
    exact h ((h2 _ hs.1).2 (by simp [hs.2, u]))
  · refine (deriv_comp_curve hz hk hγ).symm.trans ?_
    have h : (fun s => c (γ s) 1) =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [hγl,
        hγ.continuousAt.preimage_mem_nhds (c.open_source.mem_nhds (hz ▸ hzc))] with s hs hs'
      exact (h1 _ hs').1 hs
    rw [h.deriv_eq, deriv_const]
  · exact (deriv_comp_curve hz hf hγ).symm.trans h0

variable [T2Space X] [CompactSpace X] [Nonempty X]

/-- **The discs of the saddles are made transverse** by a small change between two levels, which
keeps the lines over a closed set on which they are transverse already. -/
theorem exists_change (hH : H.HasBranchesToExtrema) {S : Set X} (hS : IsClosed S)
    (hbox : ∀ z ∈ S, ∀ q ∈ H.zeros 1, ∀ q' ∈ H.zeros 2, z ∈ comingFrom C q → z ∈ goingTo C q' →
      ∃ r e, IsCrossingBox H q q' (C (z, r)) e)
    {U : Set (X × X)} (hU : U ∈ 𝓝ˢ (diagonal X))
    {l : (x : M.carrier) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    (hl : Manifold.IsSmoothForm (𝓡 3) l) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ (H' : LinearZeroFlow M) (Φ : ℝ → X → X), H'.zeros = H.zeros ∧ H'.HasBranchesToExtrema ∧
      HasCrossingBoxes H' ∧
      IsFlowCollar (EuclideanSpace ℝ (Fin 2)) H' (fun p => C (Φ p.2 p.1, p.2)) ∧
      (∀ t ≤ 0, ∀ z, Φ t z = z) ∧ (∀ t ≥ 1, Φ t = Φ 1) ∧ (∀ t z, (z, Φ t z) ∈ U) ∧
      (∀ t, ∀ z ∈ S, Φ t z = z) ∧ (∀ t, Bijective (Φ t)) ∧
      EqOn H'.field H.field (C '' (Sᶜ ×ˢ Icc 0 1))ᶜ ∧
      ∀ z, |(∫ t in (0 : ℝ)..1, l (C (Φ t z, t)) ![H'.field (C (Φ t z, t))]) -
        ∫ t in (0 : ℝ)..1, l (C (z, t)) ![H.field (C (z, t))]| ≤ ρ := by
  choose! a ha har _ using fun q (hq : q ∈ H.zeros 1) => hC.exists_circle hH hq
  have hupp := lowerFeet_reverse (C := C) ▸ hC.reverse.isClosed_lowerFeet hH.reverse
  obtain ⟨F, hF, hFz⟩ := hC.reverse.exists_feetFunction hH.reverse
  rw [lowerFeet_reverse] at hFz
  obtain ⟨G, hG, hGz⟩ := hC.exists_feetFunction hH
  have hcur := fun q : H.zeros 1 => (ha q q.2).comp_circleExp (by simp)
  have hmem : ∀ (q : H.zeros 1) t, (a q ∘ Circle.exp) t ∈ comingFrom C q := fun q t =>
    har q q.2 ▸ mem_range_self _
  -- the isotopy of the surface
  obtain ⟨Y, ψ, hψ, hfix, hr⟩ := exists_flow_crossing (c := fun q : H.zeros 1 => a q ∘ Circle.exp)
    (K := Icc 0 (2 * Real.pi)) (fun q => (hcur q).1) isCompact_Icc hF hupp
    (fun z hz => (hFz z hz).1.self_of_nhds.1 hz) (fun z hz => (hFz z hz).2) hS
    fun q t _ hz ⟨q', hq', hz'⟩ => by
      obtain ⟨r, e, he⟩ := hbox _ hz q q.2 q' hq' (hmem q t) hz'
      exact hC.deriv_ne_zero_of_isCrossingBox q.2 hq' he (hF.mdifferentiable (by simp) _)
        ((hFz _ ⟨q', hq', hz'⟩).1.mono fun y hy => hy.1) (hFz _ ⟨q', hq', hz'⟩).2 rfl
        ((hcur q).1.mdifferentiable (by simp) t)
        (fun h => (hcur q).2.2.1 t (ContinuousLinearMap.ext_ring h))
        (.of_forall fun u => ⟨q, q.2, hmem q u⟩)
  -- a short time
  have hUψ : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set X),
      (p.2, ψ (p.1 * r) p.2) ∈ U :=
    (isCompact_Icc.prod isCompact_univ).eventually_forall_of_forall_eventually fun p _ => by
      have h : Continuous fun w : ℝ × ℝ × X => (w.2.2, ψ (w.2.1 * w.1) w.2.2) :=
        continuous_snd.snd.prodMk (hψ.contMDiff.continuous.comp
          ((continuous_snd.fst.mul continuous_fst).prodMk continuous_snd.snd))
      have hp : U ∈ 𝓝 (p.2, p.2) := nhds_le_nhdsSet (mem_diagonal p.2) hU
      exact h.continuousAt.eventually_mem (by simpa only [mul_zero, hψ.map_zero] using hp)
  set D : (ℝ × X) × ℝ → M.carrier := fun p => C (ψ (Real.smoothTransition p.2 * p.1.1) p.1.2, p.2)
  have hD : ContMDiff ((𝓘(ℝ).prod (𝓡 2)).prod 𝓘(ℝ)) (𝓡 3) ∞ D :=
    hC.isLocalDiffeomorph.contMDiff.comp ((hψ.contMDiff.comp
      (((Real.smoothTransition.contDiff.contMDiff.comp contMDiff_snd).mul
        (contMDiff_fst.comp contMDiff_fst)).prodMk (contMDiff_snd.comp contMDiff_fst))).prodMk
          contMDiff_snd)
  have : SecondCountableTopology X :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) X
  have hI := eventually_abs_integral_sub_lt (contMDiff_form_vertical hD hl).continuous 0 1 hρ
  obtain ⟨r, hr, hUr, hIr⟩ := (hr.and_eventually
    ((hUψ.and hI).filter_mono nhdsWithin_le_nhds)).exists
  -- the twisted flow
  let Φ : ℝ → (X ≃ₘ⟮𝓡 2, 𝓡 2⟯ X) := fun u => hψ.timeDiffeo (-(u * r))
  have hΦ : ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞ fun p : ℝ × X => Φ p.1 p.2 :=
    hψ.contMDiff.comp (((contDiff_id.mul contDiff_const).neg.contMDiff.comp contMDiff_fst).prodMk
      contMDiff_snd)
  have hΦ' : ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞ fun p : ℝ × X => (Φ p.1).symm p.2 :=
    hψ.contMDiff.comp (((contDiff_id.mul contDiff_const).neg.neg.contMDiff.comp
      contMDiff_fst).prodMk contMDiff_snd)
  have hΦs : ∀ u z, (Φ u).symm z = ψ (u * r) z := fun u z =>
    congrArg (fun v => ψ v z) (neg_neg (u * r))
  obtain ⟨H', hz, hH', hC', hf⟩ := hC.exists_twist hH hΦ hΦ'
    (fun z => (congrArg (fun v => ψ v z) (by simp)).trans (hψ.map_zero z)) isCompact_univ
    fun t z hz => (hz (mem_univ z)).elim
  have hCC : C ∘ collarTwistMap Φ hΦ hΦ' =
      fun p => C (ψ (Real.smoothTransition p.2 * r) p.1, p.2) := funext fun p => by
    simp only [comp_apply, Canon.collarTwistMap_apply, hΦs]
  rw [hCC] at hC'
  set C' : X × ℝ → M.carrier := fun p => C (ψ (Real.smoothTransition p.2 * r) p.1, p.2)
  have hcome : ∀ z k, z ∈ comingFrom C' k ↔ z ∈ comingFrom C k := fun z k => tendsto_congr' (by
    filter_upwards [eventually_le_atBot 0] with t ht
    simp only [C', Real.smoothTransition.zero_of_nonpos ht, zero_mul, hψ.map_zero])
  have hgo : ∀ z k, z ∈ goingTo C' k ↔ ψ r z ∈ goingTo C k := fun z k => tendsto_congr' (by
    filter_upwards [eventually_ge_atTop 1] with t ht
    simp only [C', Real.smoothTransition.one_of_one_le ht, one_mul])
  refine ⟨H', fun t z => ψ (Real.smoothTransition t * r) z, hz, hH', fun q hq q' hq' p hp hp' => ?_,
    hC', fun t ht z => ?_, fun t ht => ?_, fun t z => hUr (_, z)
      ⟨⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩, mem_univ z⟩,
    fun t z hz => hfix z hz _, fun t => (hψ.timeDiffeo (Real.smoothTransition t * r)).bijective,
    fun x hx => ?_, fun z => ?_⟩
  · obtain ⟨⟨z, t⟩, rfl⟩ := hC'.mem_range_of_tendsto hq le_rfl hq' le_rfl hp hp'
    have hzq := hC'.tendsto_atBot_iff.1 hp
    have hzq' := hC'.tendsto_atTop_iff.1 hp'
    have hψr := hψ.contMDiff_time r
    have hq₀ := hz ▸ hq
    have hupp' : ∀ z, z ∈ upperFeet H' C' ↔ ψ r z ∈ upperFeet H C := fun z => by
      simp only [upperFeet, hz, mem_ofPred_eq, hgo]
    have hlow' : lowerFeet H' C' = lowerFeet H C := by
      ext z
      simp only [lowerFeet, hz, hcome]
    have hu : ψ r z ∈ upperFeet H C := (hupp' z).1 ⟨q', hq', hzq'⟩
    obtain ⟨u, hu₀⟩ := (har q hq₀).symm.subset ((hcome z q).1 hzq)
    obtain ⟨y, hy, hy'⟩ := (hcur ⟨q, hq₀⟩).2.1.exists_mem_Ico₀ Real.two_pi_pos (Complex.arg u)
    have hyz : (a q ∘ Circle.exp) y = z := by
      rw [← hy', comp_apply, Circle.exp_arg, hu₀]
    refine hC'.exists_isCrossingBox hH' (hF.comp hψr) hG ?_ (hlow'.symm ▸ (hGz z
      ⟨q, hq₀, (hcome z q).1 hzq⟩).1) (fun v hv hv' => ?_) hq hzq hq' hzq' t
    · filter_upwards [hψr.continuous.continuousAt.eventually (hFz _ hu).1] with w hw
      exact (hupp' w).trans hw
    · refine eq_zero_of_deriv_ne_zero hyz ((hF.comp hψr).mdifferentiable (by simp) z)
        (hG.mdifferentiable (by simp) z) ((hcur ⟨q, hq₀⟩).1.mdifferentiable (by simp) y)
        (hr ⟨q, hq₀⟩ y (Ico_subset_Icc_self hy) (hyz.symm ▸ hu)) (.of_forall fun w => ?_)
        (hGz z ⟨q, hq₀, (hcome z q).1 hzq⟩).2 hv hv'
      have h : (a q ∘ Circle.exp) w ∈ lowerFeet H C := ⟨q, hq₀, hmem ⟨q, hq₀⟩ w⟩
      exact (hGz _ h).1.self_of_nhds.1 h
  · simp only [Real.smoothTransition.zero_of_nonpos ht, zero_mul, hψ.map_zero]
  · simp only [Real.smoothTransition.one_of_one_le ht, Real.smoothTransition.one]
  · by_cases hx' : x ∈ C '' (univ ×ˢ Icc (0 : ℝ) 1)
    · obtain ⟨⟨z, t⟩, ⟨-, ht⟩, rfl⟩ := hx'
      have hzS : z ∈ S := by_contra fun h => hx ⟨(z, t), ⟨h, ht⟩, rfl⟩
      have h0 : ∀ s, C' (z, s) = C (z, s) := fun s => by simp only [C', hfix z hzS]
      have h1 := congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => L 1)
        (hasMFDerivAt_unique (hC'.hasMFDerivAt_line z t)
          ((hC.hasMFDerivAt_line z t).congr_of_eventuallyEq (.of_forall h0)))
      rw [← h0]
      exact (one_smul ℝ _).symm.trans ((h1.trans (one_smul ℝ _)).trans (by rw [h0]))
    · exact hf hx'
  · have h1 : ∀ t, mfderiv ((𝓘(ℝ).prod (𝓡 2)).prod 𝓘(ℝ)) (𝓡 3) D ((r, z), t)
        ((0 : ℝ × EuclideanSpace ℝ (Fin 2)), (1 : ℝ)) = H'.field (C' (z, t)) := fun t =>
      (mfderiv_vertical_eq hD (hC'.hasMFDerivAt_line z t)).trans (one_smul ℝ _)
    have h0 : ∀ s, D ((0, z), s) = C (z, s) := fun s => by
      simp only [D, mul_zero, hψ.map_zero]
    have h2 : ∀ t, mfderiv ((𝓘(ℝ).prod (𝓡 2)).prod 𝓘(ℝ)) (𝓡 3) D ((0, z), t)
        ((0 : ℝ × EuclideanSpace ℝ (Fin 2)), (1 : ℝ)) = H.field (C (z, t)) := fun t =>
      (mfderiv_vertical_eq hD ((hC.hasMFDerivAt_line z t).congr_of_eventuallyEq
        (.of_forall h0))).trans (one_smul ℝ _)
    have h3 : ∀ {x y : M.carrier}, x = y → ∀ v : EuclideanSpace ℝ (Fin 3), l x ![v] = l y ![v] :=
      fun h v => by rw [h]
    refine le_of_eq_of_le (congrArg abs (congrArg₂ (· - ·) (intervalIntegral.integral_congr
      fun t _ => ?_) (intervalIntegral.integral_congr fun t _ => ?_))) (hIr z).le
    · exact congrArg (fun v : EuclideanSpace ℝ (Fin 3) => l (C' (z, t)) ![v]) (h1 t).symm
    · exact (congrArg (fun v : EuclideanSpace ℝ (Fin 3) => l (C (z, t)) ![v]) (h2 t).symm).trans
        (h3 (h0 t).symm _)

end IsFlowCollar

end FurtherProofs.TautFoliation

end
