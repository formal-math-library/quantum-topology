/-
Starts of instantons on the cylinder over a slice of genus two.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Held.InstantonStart
import Canon.Lemmas.FurtherProofs.PropertyP.Held.WeightedKernel
import Canon.Lemmas.FurtherProofs.PropertyP.Number.CoverRotation
import Canon.Lemmas.FurtherProofs.PropertyP.Number.Proofs.CoverRegular
import Canon.Lemmas.FurtherProofs.PropertyP.Number.SignedStart
import Canon.Lemmas.FurtherProofs.PropertyP.Number.StripField

/-!
# Starts of instantons on the cylinder

The transforms of the first connection on the cylinder over a slice are starts of instantons: they
have charge two, there are anti-self-dual connections near them, and at these the deformation
operators with small weights are onto, with kernels of dimension two.

## Main results

* `FurtherProofs.PropertyP.connectedSpace_circleRoots`: the covering of the curve.
* `FurtherProofs.PropertyP.IsNeckFrame.exists_isInstantonStart`: starts with a given left end.
-/

open scoped ContDiff ENNReal Manifold NNReal Quaternion Real Topology
open Set Manifold Filter MeasureTheory Module
open FloerAnalysis.Diag.Hyperelliptic
open InstantonFloer.Closed (OrientedFrame)

noncomputable section

namespace FurtherProofs.PropertyP

private abbrev E₄ := EuclideanSpace ℝ (Fin 4)

variable {n : Fin 3 → Curve 2 → ℝ} {u : Fin 3 → (r : Curve 2) → TangentSpace 𝓘(ℝ, ℂ) r}
  {α : Fin 2 → C(Curve 2, Circle)} {r : Fin 2 → Curve 2 → ℂ}
  (h : ∀ i x, (α i x : ℂ) = r i x ^ 2 * curveRoots.toFun i x) (hr : ∀ i, Continuous (r i))

include h hr in
/-- The covering of the curve is connected for all maps to the circle of the same classes. -/
theorem connectedSpace_circleRoots : ConnectedSpace (circleRoots α).Cover := by
  have h1 : ∀ i x, (circleRoots α).toFun i (id x) = r i x ^ 2 * curveRoots.toFun i x := h
  have h2 : Function.Surjective (RootData.coverMap h1) := range_eq_univ.1 (by
    rw [RootData.range_coverMap, range_id, preimage_univ])
  exact h2.connectedSpace (RootData.continuous_coverMap h1 continuous_id hr)

variable {l : Fin 3} {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E₄ H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M] [MeasurableSpace M] [BorelSpace M] [MulAction (Fin 2 → ℤˣ) M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {τ θ : M → ℝ}
  {j : OpenPartialHomeomorph (ℝ × (circleProductRoots α l).Cover) M}
  (hj : IsProductPart (Fin 2 → ℤˣ) ((circleProductRoots α l).liftFrame (circleProductFrame n u)) e
    univ τ (fun _ => 1) j)
  [MeasurableSpace (circleProductRoots α l).Cover] [BorelSpace (circleProductRoots α l).Cover]
  {o : Manifold.Orientation (𝓡 3) (circleProductRoots α l).Cover} {f f₀ : OrientedFrame o}
  {d d' : Fin 3 → Fin 2 → ℤˣ} {p q : ℝ × ℂ → (circleProductRoots α l).Cover} {up : ℂ → Curve 2}
  {hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
    ((circleProductRoots α l).liftFrame (circleProductFrame n u)) univ}
  {x : Fin 3 → (circleProductRoots α l).Cover → ℍ[ℝ]} {s : Fin 3 → ℤˣ} {g g' : ℝ × ℂ → ℍ[ℝ]}

include h hr hj in
/-- **Starts of instantons with a given left end**: the sign on the lower sheet changes. -/
theorem IsNeckFrame.exists_isInstantonStart
    (hs : IsNeckFrame hf pairTwist d d' p q x s g g') (hx : IsConnection (𝓡 3) pairTwist x)
    (hs1 : s 1 = s 0) (hn : IsStableFrame 𝓘(ℝ, ℂ) n u)
    (hu : ∀ r, IsQuarterTurn (fun i => n i r) fun i => u i r) (he : IsLocalFrameOn I E₄ ∞ e univ)
    (hl : l ≠ 1) (hff : f.toFun = (circleProductRoots α l).liftFrame (circleProductFrame n u))
    (hN : IsFramedNeck (𝓡 3) f₀.toFun pairTwist d d' p q)
    (hp : ∀ x : ℝ × ℂ, x.2 ∈ widePlane →
      (circleProductRoots α l).proj (p x) = (Circle.exp (2 * π * x.1), up x.2))
    (ht : IsTwist e pairTwist) (hθ : IsExhaustion e θ) (hθT : HasTranslations e θ)
    (hθt : IsTimeUnion (fun x => τ x - 1) (fun x => -τ x - 1) θ)
    (hθG : ∀ (g : Fin 2 → ℤˣ) (x : M), θ (g • x) = θ x) :
    ∃ A₀, IsInstantonStart he ht hθ hθG hf d d' p q τ (fun _ => 1) j (s 0) A₀ ∧
      (∀ᶠ t in atBot, IsConstantAt (fun _ => 1) j A₀ x t) ∧
      ∃ y k k', IsConnection (𝓡 3) pairTwist y ∧
        IsNeckFrame hf pairTwist d d' p q y (s * ![1, 1, -1]) k k' ∧
        ∀ᶠ t in atTop, IsConstantAt (fun _ => 1) j A₀ y t := by
  obtain ⟨w, hw, hxA, y, k, k', hy, hyk, hyA⟩ := hs.exists_isSignedField_curveStart h hr hj hx hn hu
    he hl hN.toIsGenusTwoNeck hN.toIsNeckTwist hp
  obtain ⟨v, hv, hvP, hv0⟩ := (isStripCover_curve h hr hj).exists_isComplexField he
    (hn.liftFrame curveRoots) fun i a p => by rw [RootData.proj_smul]
  have hxA' : ∀ᶠ t in atBot, IsConstantAt (fun _ => 1) j
      (signedTransform e w (curveStart (isStripCover_curve h hr hj))) x t :=
    (eventually_lt_atBot (-3 / 2 : ℝ)).mono hxA
  have hyA' : ∀ᶠ t in atTop, IsConstantAt (fun _ => 1) j
      (signedTransform e w (curveStart (isStripCover_curve h hr hj))) y t :=
    (eventually_gt_atTop (3 / 2 : ℝ)).mono hyA
  have hP := isConnection_curveStart hn (isStripCover_curve h hr hj)
  have hA := hw.isConnection ht he hP
  have hc := (hw.charge_signedTransform he hP).trans (charge_curveStart hn hu he h hr hj hl)
  have := connectedSpace_circleRoots h hr
  have hgap := exists_hasGap_circleProduct hn hj he ht
  have hA1 := exists_isSolution_signedTransform_curveStart h hr hj hn hu hv hv0 hvP hgap hw
  refine ⟨_, ⟨hA, hc, hA1, ⟨x, s, g, g', hx, hs, rfl, hs1, hxA'⟩,
    ⟨y, _, k, k', hy, hyk, by simp, by simp [hs1], hyA'⟩, ?_⟩, hxA', y, k, k', hy, hyk, hyA'⟩
  have hE : Integrable (energyDensity he
      (signedTransform e w (curveStart (isStripCover_curve h hr hj)))) (frameVolume e) := by
    have := isLocallyFiniteMeasure_frameVolume he
    rw [hw.energyDensity_signedTransform he fun i => (hP i).1]
    exact (continuous_energyDensity he fun i => (hP i).1).integrable_of_hasCompactSupport
      (hasCompactSupport_energyDensity_curveStart hn hu (isStripCover_curve h hr hj) he)
  have ht₁ : IsTwist ((circleProductRoots α l).liftFrame (circleProductFrame n u)) pairTwist :=
    RootData.isTwist _ _
  obtain ⟨T, hT, -⟩ := hyk.exists_isTrivialisation hN.toIsGenusTwoNeck ht₁ hy
  obtain ⟨T', hT', -⟩ := hs.exists_isTrivialisation hN.toIsGenusTwoNeck ht₁ hx
  refine hN.exists_forall_surjective_weightedDeformation (hff ▸ hj) ht (hff ▸ ht₁) hθ hθT hθt hθG hA
    hE hc hy hx (hff ▸ hT) (hff ▸ hT') hyA' hxA' hv (congrFun hv0) hgap one_pos
    fun A hA m hm hK z hz hzc hD hz0 hz1 C hC => hK.elim fun K hK =>
      eq_zero_of_norm_sub_signedTransform_le hn hu (isStripCover_curve h hr hj) ?_ he hvP ht hw
        hA.1.isConnection (fun i x => (add_zero _).symm.trans (hA.1.selfDualCurvature_add i x)) hm
          hK hz hzc hD hz0 hz1 (by linarith [Real.pi_gt_three]) hC
  fin_cases l <;> decide

end FurtherProofs.PropertyP
