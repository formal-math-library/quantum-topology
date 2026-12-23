/-
Deformation operators with a small weight on the product of pants and a double torus.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.End.LayerFrame
import Canon.Lemmas.FurtherProofs.PropertyP.Index.RegularTerm
import Canon.Lemmas.FurtherProofs.PropertyP.Index.SmallSliceTerm
import Canon.Lemmas.FurtherProofs.PropertyP.Loops.ClosedLoops
import Canon.Lemmas.FurtherProofs.PropertyP.Loops.HolonomyGradient
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.Profile
import Canon.Lemmas.FurtherProofs.PropertyP.Pants.PantsEndTerm
import Canon.Lemmas.FurtherProofs.PropertyP.Pants.PantsKernel
import Canon.Lemmas.FurtherProofs.PropertyP.Pants.PantsPairing
import Canon.Lemmas.FurtherProofs.PropertyP.Pants.PantsVariation
import Canon.Lemmas.FurtherProofs.PropertyP.Pants.Regular
import Canon.Lemmas.FurtherProofs.PropertyP.Trajectory.TermGradient

/-!
# The deformation operator with a weight

On the product of the plane without two points and a double torus the linearised equation at the
connection zero with a small slice term is injective.  So the deformation operators with a small
weight are bijective.

## Main result

* `FurtherProofs.PropertyP.IsFramedDoubleTorus.exists_forall_bijective`
-/

open scoped Manifold ContDiff ENNReal NNReal Quaternion Topology
open Set Manifold MeasureTheory
open FarTopology.InstantonClosed (perturbed perturbed_apply)

noncomputable section

namespace FurtherProofs.PropertyP

/-- Sums of layers of closed loops at a regular connection have no kernel. -/
theorem SliceTerm.injective_of_isRegular_sum {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] [CompactSpace N] [T2Space N]
    [MeasurableSpace N] [BorelSpace N] [MulAction (Fin 2 → ℤˣ) N]
    {f : Fin 3 → (y : N) → TangentSpace (𝓡 3) y}
    {hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ} (ht : IsTwist f pairTwist)
    {κ : Type*} {s : Finset κ} {L : κ → LoopLayer hf pairTwist} {A : Fin 3 → N → ℍ[ℝ]}
    (hA : IsConnection (𝓡 3) pairTwist A)
    (hreg : (SliceTerm.sum s fun k => (L k).sliceTerm ht).IsRegular A) :
    Function.Injective (perturbed (twistedValue (twistForm pairTwist) imaginaryForms hf)
      (sliceOperator ht hf) (connectionTerm ht hf hA +
        (SliceTerm.sum s fun k => (L k).sliceTerm ht).operator hA)) := by
  obtain ⟨o, e, rfl⟩ := exists_orientedFrame hf
  obtain ⟨P, π, hP⟩ := (SliceTerm.IsHolonomyGradient.sum (s := s) fun k _ =>
    (L k).isHolonomyGradient_sliceTerm ht fun x hx =>
      (L k).flow_one_of_pairTwist hx).exists_gradient_eq
  exact SliceTerm.injective_of_isRegular ht hA
    (fun b hb => SliceTerm.gradientDeriv_eq hP hA hb) hreg

/-- A function of the time which is one after the time `1`. -/
theorem exists_endCut : ∃ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ ∧ Monotone ρ ∧ (∀ t < 1 / 2, ρ t = 0) ∧
    tsupport ρ ⊆ Ioi 0 ∧ ∀ t, 1 ≤ t → ρ t = 1 := by
  have h0 : ∀ t < (1 / 2 : ℝ), Real.smoothTransition (2 * t - 1) = 0 := fun t ht =>
    Real.smoothTransition.zero_of_nonpos (by linarith)
  refine ⟨fun t => Real.smoothTransition (2 * t - 1), Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const), fun s t hst =>
      Real.smoothTransition.monotone (by linarith), h0, Subset.trans (closure_minimal
        (t := Ici (1 / 2)) (fun t ht => not_lt.1 fun h1 => ht (h0 t h1)) isClosed_Ici)
          (Ici_subset_Ioi.2 one_half_pos), fun t ht =>
            Real.smoothTransition.one_of_one_le (by linarith)⟩

variable {R : Type} [TopologicalSpace R] [ChartedSpace ℂ R] [IsManifold 𝓘(ℝ, ℂ) ∞ R] [T2Space R]
  [CompactSpace R] {α : Fin 2 → C(R, Circle)} {n : Fin 3 → R → ℝ}
  {u : Fin 3 → (r : R) → TangentSpace 𝓘(ℝ, ℂ) r}

instance [PreconnectedSpace (circleRoots α).Cover] : PreconnectedSpace (pantsRoots α).Cover :=
  have h := isProductCover_factorCover α
  ⟨h.range_eq ▸ isPreconnected_range h.isLocalHomeomorph.continuous⟩

instance [Nonempty R] : Nonempty (endRoots α).Cover :=
  let ⟨x, _⟩ := RootData.surjective_proj (b := endRoots α) (0, 1, Classical.arbitrary R)
  ⟨x⟩

/-- The slice term of the ends removes the kernel on the slices. -/
theorem eq_zero_of_operator_pantsTerm_eq_zero [MeasurableSpace (endRoots α).Cover]
    [BorelSpace (endRoots α).Cover] {hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      ((endRoots α).liftFrame (endSlicesFrame n u)) univ}
    (ht' : IsTwist ((endRoots α).liftFrame (endSlicesFrame n u)) pairTwist)
    {d d' : Fin 3 → Fin 3 → Fin 2 → ℤˣ} {p q : (l : Fin 3) → ℝ × ℂ → (circleProductRoots α l).Cover}
    {κ : Fin 2 → ℝ → ℝ → ℝ} {hN : ∀ l, IsFramedNeck (𝓡 3)
      ((circleProductRoots α l).liftFrame (circleProductFrame n u)) pairTwist (d l) (d' l) (p l)
        (q l)} {hκ : IsLoopProfile κ}
    (hn : IsStableFrame 𝓘(ℝ, ℂ) n u) (hκ' : IsSmallProfile κ)
    {x : ↥(twistedJets (twistForm pairTwist) imaginaryForms hf)} (hx : sliceOperator ht' hf x = 0)
    (hx' : (pantsTerm hN hf hκ).operator (isConnection_zero (𝓡 3))
      (twistedValue (twistForm pairTwist) imaginaryForms hf x) = 0) : x = 0 := by
  have h3 := SliceTerm.injective_of_isRegular_sum ht' (isConnection_zero _)
    (isRegular_pantsTerm (hN := hN) (he := hf) (hκ := hκ) hn hκ' isCritical_pantsTerm_zero)
  rw [connectionTerm_zero, zero_add] at h3
  exact (injective_iff_map_eq_zero _).1 h3 x ((perturbed_apply _ _ _ x).trans
    ((congrArg₂ (· + ·) hx hx').trans (add_zero 0)))

variable [MeasurableSpace (pantsRoots α).Cover] [BorelSpace (pantsRoots α).Cover]
  {he : IsLocalFrameOn (𝓡 4) (EuclideanSpace ℝ (Fin 4)) ∞
    ((pantsRoots α).liftFrame (pantsProductFrame n u)) univ}
  {ht : IsTwist ((pantsRoots α).liftFrame (pantsProductFrame n u)) pairTwist}
  {hτ : IsExhaustion ((pantsRoots α).liftFrame (pantsProductFrame n u))
    fun x => pantsTime (pantsProj x).1}
  {hτG : ∀ (g : Fin 2 → ℤˣ) (x : (pantsRoots α).Cover),
    pantsTime (pantsProj (g • x)).1 = pantsTime (pantsProj x).1}
  {h0 : IsConnection (𝓡 4) pairTwist (0 : Fin 4 → (pantsRoots α).Cover → ℍ[ℝ])}
  {hm : MemLp (deformationPotential he 0) ∞
    (frameVolume ((pantsRoots α).liftFrame (pantsProductFrame n u)))}

/-- The deformation operators with a small weight are bijective if the multiples of a slice term
whose function is not negative remove the kernel on the slices. -/
theorem Perturbation.IsEndTerm.exists_forall_bijective_pants [Nonempty R]
    [PreconnectedSpace (circleRoots α).Cover] [MeasurableSpace (endRoots α).Cover]
    [BorelSpace (endRoots α).Cover] {hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      ((endRoots α).liftFrame (endSlicesFrame n u)) univ}
    (ht' : IsTwist ((endRoots α).liftFrame (endSlicesFrame n u)) pairTwist)
    (hn : IsStableFrame 𝓘(ℝ, ℂ) n u)
    {Q : (endRoots α).Cover → Matrix (Fin 4) (Fin 4) ℝ}
    {j : OpenPartialHomeomorph (ℝ × (endRoots α).Cover) (pantsRoots α).Cover}
    (hj : IsProductEnd (Fin 2 → ℤˣ) ((endRoots α).liftFrame (endSlicesFrame n u))
      ((pantsRoots α).liftFrame (pantsProductFrame n u)) (fun x => pantsTime (pantsProj x).1) Q j)
    {S : SliceTerm hf pairTwist} {C : ℝ} {c : ℝ≥0} {ρ : ℝ → ℝ}
    {P : Perturbation (I := 𝓡 4) ((pantsRoots α).liftFrame (pantsProductFrame n u)) pairTwist}
    (hP : P.IsEndTerm S (fun x => pantsTime (pantsProj x).1) Q j ρ)
    (hP0 : P.support ⊆ {x | 0 < pantsTime (pantsProj x).1}) (hρ : ContDiff ℝ ∞ ρ) (hρm : Monotone ρ)
    (hρ0 : ∀ t < 1 / 2, ρ t = 0) (hρ1 : ∀ t, 1 ≤ t → ρ t = 1) (hS : S.HasGradientBound C)
    (hC : 0 ≤ C) (hc : S.HasVariationBound he (fun x => pantsTime (pantsProj x).1) Q j c)
    (hS0 : ∀ x, sliceOperator ht' hf x = 0 → S.operator (isConnection_zero (𝓡 3))
      (twistedValue (twistForm pairTwist) imaginaryForms hf x) = 0 → x = 0) :
    ∃ μ > (0 : ℝ), ∀ δ ∈ Ioc 0 μ, Function.Bijective (deformationOperator ht h0 hm +
      weightTerm ht he hτ hτG δ ∘L twistedValue (twistForm pairTwist) imaginaryForms he) := by
  obtain ⟨B, hB⟩ := hj.hasTranslations.exists_structureFunction_le he (hτ.isCompact_le 1)
  obtain ⟨K₀, hK₀⟩ := hj.exists_isSobolevPiece_univ hτ he
  have : PreconnectedSpace (MulAction.orbitRel.Quotient (Fin 2 → ℤˣ) (pantsRoots α).Cover) :=
    Quotient.mk_surjective.denseRange.preconnectedSpace continuous_quotient_mk'
  obtain ⟨μ, hμ, key⟩ := hj.exists_forall_bijective_of_isLinearization hf he ht ht' h0 hm hτ hτG hB
    fun hF hF' => hF.integral_eq_zero_pants hF'
  obtain ⟨ε, ⟨h1, h2⟩, hε⟩ : ∃ ε : ℝ, (ε * C ≤ μ ∧
      (‖ε‖₊ * c : ℝ≥0) * (128 + 32 * (ε * C)) ≤ 1) ∧ 0 < ε := by
    have h1 : Continuous fun ε : ℝ => ε * C := by fun_prop
    have h2 : Continuous fun ε : ℝ => ((‖ε‖₊ * c : ℝ≥0) : ℝ) * (128 + 32 * (ε * C)) := by fun_prop
    exact ((((h1.tendsto' 0 0 (by simp)).eventually_le_const hμ).and ((h2.tendsto' 0 0
      (by simp)).eventually_le_const one_pos)).filter_mono nhdsWithin_le_nhds |>.and
        self_mem_nhdsWithin).exists (f := 𝓝[>] 0)
  have hD := isLinearization_sliceDeriv (P := ε • P) ht h0 hm (hτ.isEmbedded he hK₀ pairTwist)
    (denseRange_smoothJet ht ht.isIsometricAction_twistForm.isTwistedProjection hτ)
  have hi := (hP.smul ε).injective_pants hn hj hP0 (hρ.of_le (by simp)) hρm one_half_pos hρ0 hρ1
    (hS.smul hε.le) (by positivity) (hc.smul ε) h2 hD
  refine ⟨μ, hμ, (key (hS.smul hε.le) (by positivity) h1 (fun x hx hx' => hS0 x hx ?_) (hP.smul ε)
    ⟨1, fun t ht => hρ1 t ht.le⟩ hD hi).2⟩
  rw [SliceTerm.smul_operator ht'] at hx'
  exact (smul_eq_zero.1 hx').resolve_left hε.ne'

/-- **The deformation operators with a small weight are bijective** at the connection zero of the
product of a pair of pants and a double torus. -/
theorem IsFramedDoubleTorus.exists_forall_bijective [Nonempty R] {up low : ℂ → R}
    (h : IsFramedDoubleTorus up low α n u) : ∃ μ > (0 : ℝ), ∀ δ ∈ Ioc 0 μ,
      Function.Bijective (deformationOperator ht h0 hm +
        weightTerm ht he hτ hτG δ ∘L twistedValue (twistForm pairTwist) imaginaryForms he) := by
  have hn := h.isStableFrame
  obtain ⟨j, hj', hj⟩ := exists_isProductEnd_pants α hn
  choose d d' p q hN hp _ using h.exists_isFramedNeck
  obtain ⟨κ, hκ, hκ', hκ0⟩ := exists_isLoopProfile
  obtain ⟨ρ, hρ, hρm, hρ0, hρs, hρ1⟩ := exists_endCut
  have := h.isDoubleTorus.pathConnectedSpace_circleRoots h.isTorusLabel
  borelize (endRoots α).Cover
  have hf := RootData.isLocalFrameOn_liftFrame (a := endRoots α) (isLocalFrameOn_endSlicesFrame hn)
  obtain ⟨c, hc⟩ :=
    exists_hasVariationBound_pantsTerm (hN := hN) (he := hf) (hκ := hκ) h hp he hj hj'
  obtain ⟨P, hP, hP0, -⟩ := exists_isEndTerm_pantsTerm hN hf hκ hn he hj hρ hρs hρ1
  exact hP.exists_forall_bijective_pants (RootData.isTwist _ _) hn hj hP0 hρ hρm hρ0 hρ1
    (hasGradientBound_pantsTerm hN hf hκ hκ0) (by norm_num) hc fun x hx hx' =>
      eq_zero_of_operator_pantsTerm_eq_zero _ hn hκ' hx hx'

end FurtherProofs.PropertyP
