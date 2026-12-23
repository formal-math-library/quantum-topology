/-
First connections on the cylinder over a slice with given left end.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.SignedHalf
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.SignedLine
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.SignedFrame
import Canon.Lemmas.FurtherProofs.PropertyP.Number.CurveSigns
import Canon.Lemmas.FurtherProofs.PropertyP.Number.CurveSolution

/-!
# First connections with given ends

The first connection on the cylinder over a slice is zero on the left, and its right end has the
sign `-1` on the lower sheet.  Each flat connection is the transform of zero by a function to the
unit quaternions which is defined up to sign.  So there are such connections with any flat
connection on the left, and the sign on the lower sheet changes from the left to the right.

## Main results

* `FurtherProofs.PropertyP.IsNeckFrame.exists_isSignedField_curveStart`: the ends.
* `FurtherProofs.PropertyP.exists_isSolution_signedTransform_curveStart`: there are anti-self-dual
  connections near these connections.
-/

open scoped ContDiff Manifold NNReal Quaternion Real Topology
open Set Manifold MeasureTheory
open FloerAnalysis.Diag.Hyperelliptic

noncomputable section

namespace FurtherProofs.PropertyP

section Near

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] [SigmaCompactSpace M] {e : Fin 4 → (x : M) → TangentSpace I x}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {A B : Fin 4 → M → ℍ[ℝ]} {w : M → ℍ[ℝ]}

/-- Transforms of near connections are near. -/
theorem IsNear.signedTransform (h : IsNear e A B) (ht : IsTwist e q)
    (he : IsLocalFrameOn I E ∞ e univ) (hA : IsConnection I q A) (hB : IsConnection I q B)
    (hw : IsSignedField I q univ w) :
    IsNear e (PropertyP.signedTransform e w A) (PropertyP.signedTransform e w B) where
  memLp_two := by
    have hc := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
      (((hw.isConnection ht he hA).sub (hw.isConnection ht he hB)) i).1.continuous)
    exact h.memLp_two.congr_norm hc.aestronglyMeasurable
      (ae_of_all _ fun x => (hw.norm_toForm_signedTransform_sub x).symm)
  exists_norm_le := h.exists_norm_le.imp fun C hC x =>
    (hw.norm_toForm_signedTransform_sub x).trans_le (hC x)

end Near

variable {n : Fin 3 → Curve 2 → ℝ} {u : Fin 3 → (r : Curve 2) → TangentSpace 𝓘(ℝ, ℂ) r}
  {α : Fin 2 → C(Curve 2, Circle)} {r : Fin 2 → Curve 2 → ℂ}
  (h : ∀ i x, (α i x : ℂ) = r i x ^ 2 * curveRoots.toFun i x) (hr : ∀ i, Continuous (r i))
  {l : Fin 3} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  [MeasurableSpace M] [BorelSpace M]
  [MulAction (Fin 2 → ℤˣ) M] {e : Fin 4 → (x : M) → TangentSpace I x} {τ : M → ℝ}
  {j : OpenPartialHomeomorph (ℝ × (circleProductRoots α l).Cover) M}
  (hj : IsProductPart (Fin 2 → ℤˣ) ((circleProductRoots α l).liftFrame (circleProductFrame n u)) e
    univ τ (fun _ => 1) j)
  {d d' : Fin 3 → Fin 2 → ℤˣ} {p q : ℝ × ℂ → (circleProductRoots α l).Cover} {up : ℂ → Curve 2}
  {hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
    ((circleProductRoots α l).liftFrame (circleProductFrame n u)) univ}
  {x : Fin 3 → (circleProductRoots α l).Cover → ℍ[ℝ]} {s : Fin 3 → ℤˣ}
  {g g' : ℝ × ℂ → ℍ[ℝ]}

/-- **First connections with a given left end**: the sign on the lower sheet changes. -/
theorem IsNeckFrame.exists_isSignedField_curveStart
    (hs : IsNeckFrame hf pairTwist d d' p q x s g g') (hx : IsConnection (𝓡 3) pairTwist x)
    (hn : IsStableFrame 𝓘(ℝ, ℂ) n u)
    (hu : ∀ r, IsQuarterTurn (fun i => n i r) fun i => u i r) (he : IsLocalFrameOn I E ∞ e univ)
    (hl : l ≠ 1) (hN : IsGenusTwoNeck (𝓡 3) d d' p q) (hq : IsNeckTwist pairTwist d d')
    (hp : ∀ x : ℝ × ℂ, x.2 ∈ widePlane →
      (circleProductRoots α l).proj (p x) = (Circle.exp (2 * π * x.1), up x.2)) :
    ∃ w, IsSignedField I pairTwist univ w ∧
      (∀ t < -3 / 2, IsConstantAt (fun _ => 1) j
        (signedTransform e w (curveStart (isStripCover_curve h hr hj))) x t) ∧
      ∃ y k k', IsConnection (𝓡 3) pairTwist y ∧
        IsNeckFrame hf pairTwist d d' p q y (s * ![1, 1, -1]) k k' ∧
        ∀ t, 3 / 2 < t → IsConstantAt (fun _ => 1) j
          (signedTransform e w (curveStart (isStripCover_curve h hr hj))) y t := by
  have ht' : IsTwist ((circleProductRoots α l).liftFrame (circleProductFrame n u)) pairTwist :=
    RootData.isTwist _ _
  obtain ⟨w, hw, hwx, hwB⟩ := hs.exists_isSignedField hN ht' hx
  obtain ⟨y, k, k', hy, hyt, hyk⟩ := exists_isNeckFrame_curveStart h hr hj hn hu he hf hl hN hq hp
  refine ⟨_, hj.isSignedField_slice hw, fun t ht => ?_, _, _, _, hw.isConnection ht' hf hy, hwB hyk,
    fun t ht => hj.isConstantAt_signedTransform hf hw (hyt t ht)⟩
  have h1 := hj.isConstantAt_signedTransform hf hw (isConstantAt_curveStart_zero h hr hj ht)
  rwa [hwx] at h1

/-- **Existence** of an anti-self-dual connection near each of these connections. -/
theorem exists_isSolution_signedTransform_curveStart (hn : IsStableFrame 𝓘(ℝ, ℂ) n u)
    (hu : ∀ r, IsQuarterTurn (fun i => n i r) fun i => u i r) {he : IsLocalFrameOn I E ∞ e univ}
    {σ : M → ℍ[ℝ]} (hσ : IsComplexField he (Fin 2 → ℤˣ) σ) (h0 : leftCommutator he σ = 0)
    (hσP : ∀ z, σ (j (cylinderCover h l z)) = normalField n (curveRoots.proj z.2))
    (hgap : ∀ b : ℝ, ∃ C₀ : ℝ≥0, ∀ A, IsConnection I pairTwist A →
      Integrable (energyDensity he A) (frameVolume e) →
        ∫ x, energyDensity he A x ∂frameVolume e ≤ b → HasGap (I := I) e pairTwist A C₀)
    {w : M → ℍ[ℝ]} (hw : IsSignedField I pairTwist univ w) :
    ∃ A, IsSolution he (0 : Perturbation (I := I) e pairTwist) A ∧
      IsNear e A (signedTransform e w (curveStart (isStripCover_curve h hr hj))) := by
  have ht : IsTwist e pairTwist := hj.isTwist (RootData.isTwist _ _) fun _ _ => rfl
  obtain ⟨A, -, -, hA, hAn, -⟩ := exists_isSolution_curveStart hn hu he h hr hj hσ h0 hσP hgap
  exact ⟨_, hw.isSolution ht he (fun _ _ _ _ => by simp) hA,
    hAn.signedTransform ht he hA.isConnection (isConnection_curveStart hn _) hw⟩

end FurtherProofs.PropertyP
