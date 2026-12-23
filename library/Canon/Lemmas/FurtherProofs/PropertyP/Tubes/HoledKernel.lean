/-
Closed and coclosed forms on tubes from which an odd torus is removed.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.ConjugateFrames
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.OpenRigidity
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.HalfAnalysis
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.FarOut
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.SobolevGap
import Canon.Lemmas.FurtherProofs.PropertyP.Tubes.HoledFlat

/-!
# Harmonic forms on tubes with a hole

An odd torus is removed from a tube.  Let `D` be a flat connection with trivial ends whose limit is
equivalent to its conjugates by the quaternions of the twist.  Then so is `D`, and it has a parallel
frame.  If the one-form `w` is closed, coclosed and square integrable, then adding its parts along
the parallel functions to `D` gives flat connections with the same limits, which are equivalent to
`D`.  So `w` vanishes.

## Main results

* `FurtherProofs.PropertyP.TwistedHalf.IsHoledTube.isGaugeEquivalent_conj`: the conjugates.
* `FurtherProofs.PropertyP.TwistedHalf.IsHoledTube.eq_zero_of_closed_of_coclosed`: harmonic forms.
-/

open scoped Manifold ContDiff Quaternion Topology NNReal
open Set Manifold Filter MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP.TwistedHalf.IsHoledTube

variable {N M E' H' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N] [TopologicalSpace M]
  [ChartedSpace H' M] [MulAction (Fin 2 → ℤˣ) N] [MulAction (Fin 2 → ℤˣ) M] [Nonempty N]
  {g : Fin 3 → (y : N) → TangentSpace J y} {B : N → Matrix (Fin 4) (Fin 4) ℝ} {b : N → ℍ[ℝ]}
  {f : Fin 3 → (y : M) → TangentSpace J y} {A : M → Matrix (Fin 4) (Fin 4) ℝ} {c : M → ℍ[ℝ]}
  {φ : ℤˣ → M → N} {R : TwistedHalf g B b} {τ : R.toPiece → ℝ}
  {j : OpenPartialHomeomorph (ℝ × M) R.toPiece} {K : Set M} {ε : ℝ} {H : TwistedHalf g B b}
  {i : H.toPiece → R.toPiece} (h : IsHoledTube f A c φ τ j K ε H i)
  [MeasurableSpace H.toPiece] [BorelSpace H.toPiece] {D : Fin 4 → H.toPiece → ℍ[ℝ]}
  [J.Boundaryless] (hφ : ∀ s : ℤˣ,
    IsFrameEmbedding J J (Fin 2 → ℤˣ) (fun i y => -((s : ℤ) : ℝ) • f i y) g (φ s))
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] [IsManifold J ∞ N]
  [MeasurableSpace N] [BorelSpace N] [CompactSpace N] [T2Space N]
  {hg : IsLocalFrameOn J E' ∞ g univ} (ht : IsTwist f pairTwist)
  {x : ℤˣ → Fin 3 → M → ℍ[ℝ]} {Y : Fin 3 → N → ℍ[ℝ]} (hD : IsConnection (𝓡 4) pairTwist D)
  (hF : ∀ i k x, curvature H.toPiece.isLocalFrameOn D i k x = 0)
  (hDY : IsAsymptotic pairTwist hg B H.neck D Y) (hx : ∀ s, IsConnection J pairTwist (x s))
  (hY : ∀ (s : ℤˣ) i y, Y i (φ s y) = -((s : ℤ) : ℝ) • x s i y)
  [IsManifold J ∞ M] [CompactSpace M] [T2Space M] (hf : IsLocalFrameOn J E' ∞ f univ)
  (hT : HasTrivialEnds H.toPiece.frame pairTwist H.time D) {s : ℤˣ}
  (hs : ∀ k, IsGaugeEquivalent f pairTwist (x s) fun i y =>
    (pairTwist k)⁻¹ * x s i y * pairTwist k)
include h hφ ht hD hF hDY hx hY hf hT hs

/-- **Flat connections with trivial ends** are equivalent to their conjugates if the limit is. -/
theorem isGaugeEquivalent_conj (k : Fin 2 → ℤˣ) : IsGaugeEquivalent H.toPiece.frame pairTwist D
    fun i x => (pairTwist k)⁻¹ * D i x * pairTwist k := by
  obtain ⟨C, hC⟩ := h.exists_isHoledProduct
  obtain ⟨v, hv⟩ := h.exists_carriesFrames_neck hφ ht hD hF hDY hx hY s
  obtain ⟨w, hw⟩ := h.exists_carriesFrames hφ hD hF hT s
  obtain ⟨u, hu⟩ := exists_carriesFrames_of_isGaugeEquivalent (hs k)
  have hn : Continuous fun x => (j.symm (i x)).2 := hC.isOpenEmbedding.continuous.snd
  have hng (k : Fin 2 → ℤˣ) (x) : (j.symm (i (k • x))).2 = k • (j.symm (i x)).2 := by
    rw [h.isPart.map_smul, h.isTube.symm_smul]
  exact (hw.trans (hv.comp (fun _ _ => hn.continuousAt) (mapsTo_univ _ _)
    fun k x _ => hng k x)).isGaugeEquivalent_conj H.toPiece.isTwist (fun _ _ => mul_comm _ _) hf
      (fun i => (hx s i).2.1) hn (fun y => IsFlatFrameAt.exists_of_flat hD
        (.of_forall fun x i k => hF i k x))
          (hu.comp (fun _ _ => hn.continuousAt) (mapsTo_univ _ _) fun k x _ => hng k x)

omit hs in
/-- Adding a coclosed form to a flat connection with trivial ends does not change its class if the
sum is flat, too. -/
theorem isGaugeEquivalent_add (hDb : ∃ K, ∀ i x, ‖D i x‖ ≤ K) {a : Fin 4 → H.toPiece → ℍ[ℝ]}
    (ha : IsConnection (𝓡 4) pairTwist a) (ha2 : MemLp (toForm a) 2 (frameVolume H.toPiece.frame))
    (ha4 : MemLp (toForm a) 4 (frameVolume H.toPiece.frame))
    (hdiv : ∀ x, covDivergence H.toPiece.isLocalFrameOn D a x = 0)
    (hFa : ∀ i k x, curvature H.toPiece.isLocalFrameOn (D + a) i k x = 0) :
    IsGaugeEquivalent H.toPiece.frame pairTwist D (D + a) := by
  have he := H.toPiece.isLocalFrameOn
  have hac : ContMDiff (𝓡 4) 𝓘(ℝ, FormSpace) ∞ (toForm a) :=
    (PiLp.contDiff_toLp (n := ∞)).comp_contMDiff (contMDiff_pi_space.2 fun i => (ha i).1)
  obtain ⟨K, hK⟩ := hDb
  obtain ⟨N, hN⟩ := H.exists_structureFunction_le
  have h0 : ∀ x, sliceEquation he (0 : Perturbation (I := 𝓡 4) H.toPiece.frame pairTwist) D
      (toForm a) x = 0 := fun x => by
    ext i : 1
    refine Fin.cases (hdiv x) (fun i => ?_) i
    have h1 : selfDualCurvature he (D + a) i x = 0 := by simp [selfDualCurvature, selfDual, hFa]
    exact (add_zero _).trans h1
  have hD0 : selfDualForm (selfDualCurvature he D) = 0 := funext fun x => by
    rw [show selfDualCurvature he D = 0 from funext₂ fun i x => by
      simp [selfDualCurvature, selfDual, hF], selfDualForm_zero, Pi.zero_apply]
  have hτ := H.isExhaustion.contMDiff.continuous
  have hc (r : ℝ) : IsCompact {x | H.endTime x - 1 ≤ r} := by
    simpa only [sub_le_iff_le_add] using H.isExhaustion.isCompact_le (r + 1)
  have hKx (x : H.toPiece) (_ : (0 : ℝ) ≤ H.endTime x - 1) := norm_deformationPotential_le (hN x)
    fun i => hK i x
  have hLx (x : H.toPiece) (_ : (0 : ℝ) ≤ H.endTime x - 1) :
      ‖selfDualForm (selfDualCurvature he D) x‖ ≤ 0 := by simp [hD0]
  have h1 := H.hasTranslations.tendsto_cocompact_of_sliceEquation (hτ.sub continuous_const) hc hD
    hKx hLx hac ha ha4 fun x _ => h0 x
  have h2 := H.hasTranslations.exists_norm_le_of_sliceEquation (hτ.sub continuous_const) hc hD
    hKx hLx hac ha ha4 fun x _ => h0 x
  have h3 : IsNear H.toPiece.frame (D + a) D := by
    have h3 : toForm (D + a - D) = toForm a := by rw [add_sub_cancel_left]
    exact ⟨h3 ▸ ha2, by rwa [h3]⟩
  refine h.isGaugeEquivalent hφ ht hD hF hDY hx hY hf (hD.add ha) hFa (fun δ hδ => ?_) hx hY
    (s := 1) rfl hT (hT.of_isNear H.contMDiff_time.continuous h3)
  obtain ⟨T₁, hT₁, hY₁⟩ := hDY (δ / 2) (half_pos hδ)
  obtain ⟨L, hL, hL'⟩ := mem_cocompact.1 (h1.eventually (Metric.ball_mem_nhds 0
    (show 0 < δ / 8 by positivity)))
  obtain ⟨T₂, hT₂⟩ := (hL.image hτ).bddAbove
  refine ⟨max T₁ (T₂ + 1), lt_max_of_lt_left hT₁, fun t ht' => ?_⟩
  have ht1 : 0 < t := hT₁.trans_le ((le_max_left _ _).trans ht')
  refine H.isProductEnd.isNearSlice (he := he) (H.toPiece.isTwist.ne_zero) ht1 (u := 1)
    (δ := δ / 8) (fun g x => ?_) (fun x hx => ⟨contMDiffAt_const, norm_one, fun i => ?_⟩)
    (fun x hx => ?_) (fun i x => (hD.add ha i).1.mdifferentiable (by simp) x)
      (hY₁ t ((le_max_left _ _).trans ht')) (by linarith)
  · simp [H.toPiece.isTwist.ne_zero g]
  · have h4 : x ∈ Lᶜ := fun hxL => by
      have h4 : H.endTime x ≤ T₂ := hT₂ (mem_image_of_mem _ hxL)
      rw [H.isTimeUnion.right x (hx.symm ▸ ht1), hx] at h4
      linarith [(le_max_right _ _).trans ht']
    have h5 : ‖toForm a x‖ < δ / 8 := mem_ball_zero_iff.1 (hL' h4)
    rw [gaugeTransform_one, Pi.add_apply, Pi.add_apply, add_sub_cancel_left]
    exact (PiLp.norm_apply_le (toForm a x) i).trans h5.le
  · have h4 : energyDensity he (D + a) x = 0 := by simp [energyDensity, hFa]
    rw [h4, Real.sqrt_zero]
    exact hδ.le

/-- **Harmonic forms vanish** on a tube with a hole, at flat connections with trivial ends. -/
theorem eq_zero_of_closed_of_coclosed [PreconnectedSpace M] (hDb : ∃ K, ∀ i x, ‖D i x‖ ≤ K)
    {C : ℝ≥0} (hC : HasGap (I := 𝓡 4) H.toPiece.frame pairTwist D C)
    {L : TwistedJets (twistForm pairTwist) imaginaryForms H.toPiece.isLocalFrameOn}
    {w : H.toPiece → FormSpace} (hw : IsSmoothJet L w)
    (hd : ∀ i k x, covExtDeriv H.toPiece.isLocalFrameOn D (components w) i k x = 0)
    (hdiv : ∀ x, covDivergence H.toPiece.isLocalFrameOn D (components w) x = 0) : w = 0 := by
  have := h.preconnectedSpace
  have : ConnectedSpace H.toPiece := { toNonempty := ⟨H.neck (1, Classical.arbitrary N)⟩ }
  have he := H.toPiece.isLocalFrameOn
  obtain ⟨χ, hχ⟩ := H.exists_isSlowCutoff
  obtain ⟨S, hS⟩ := H.exists_isSobolevPiece_univ
  have ha := hw.isConnection
  have ha2 : MemLp w 2 (frameVolume H.toPiece.frame) :=
    ⟨hw.contMDiff.continuous.aestronglyMeasurable, hw.eLpNorm_two_le.trans_lt enorm_lt_top⟩
  have ha4 : MemLp w 4 (frameVolume H.toPiece.frame) := ⟨ha2.1, (hw.eLpNorm_le
    (H.isExhaustion.isEmbedded he hS pairTwist)).trans_lt
      (ENNReal.mul_lt_top ENNReal.coe_lt_top enorm_lt_top)⟩
  suffices h0 : components w = 0 from funext fun x => PiLp.ext fun i => congrFun (congrFun h0 i) x
  refine eq_zero_of_isGaugeEquivalent_partAlong he H.toPiece.isTwist hχ
    (fun f hf => hC.eLpNorm_four_le hS hD hf) hD (fun _ _ => mul_comm _ _) (g := ![-1, 1])
      (h := ![1, -1]) (by simp [pairTwist, unitJ_mul_unitI])
      (h.isGaugeEquivalent_conj hφ ht hD hF hDY hx hY hf hT hs) ha ha2 ha4 hdiv fun ε n hn s => ?_
  have h0 := hn.isConnection_partAlong H.toPiece.isTwist ha
  have h1 := hn.norm_toForm_partAlong_le (components w)
  have h2 : AEStronglyMeasurable (toForm (partAlong n (components w)))
      (frameVolume H.toPiece.frame) :=
    ((PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun i => (h0 i).1.continuous)).aestronglyMeasurable
  refine h.isGaugeEquivalent_add hφ ht hD hF hDY hx hY hf hT hDb (fun i =>
    ⟨(contDiff_const_smul s).comp_contMDiff (h0 i).1, fun x => ?_, fun g x => ?_⟩)
    ((ha2.of_le h2 (ae_of_all _ h1)).const_smul s) ((ha4.of_le h2 (ae_of_all _ h1)).const_smul s)
      (fun x => by simp [hn.covDivergence_eq he fun i => (ha i).1, hdiv])
        fun i k x => by simp [hn.curvature_eq he hD ha, hF, hd]
  · simp [(h0 i).2.1 x]
  · simp [(h0 i).2.2 g x]

end FurtherProofs.PropertyP.TwistedHalf.IsHoledTube
