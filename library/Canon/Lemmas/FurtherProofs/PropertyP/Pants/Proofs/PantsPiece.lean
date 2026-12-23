/-
The half over the pants with its solutions, as a piece of nets.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.OneSignPiece
import Canon.Lemmas.FurtherProofs.PropertyP.Pants.OneSign
import Canon.Lemmas.FurtherProofs.PropertyP.Pants.Proofs.QuietSystem
import Canon.Lemmas.FurtherProofs.PropertyP.Pants.Proofs.SmallTerms

/-!
# The half over the pants as a piece of nets

The product of the plane without two points and a double torus has three ends.  For small terms on
their slices it has data in general position, and the solutions which are trivial on all ends have
one sign.

## Main result

* `FurtherProofs.PropertyP.IsFramedDoubleTorus.exists_pantsPiece`
-/

open scoped Manifold ContDiff Quaternion NNReal
open Set Manifold Function
open FarTopology.InstantonClosed SpectralFlow
open InstantonFloer.Closed (OrientedFrame)

noncomputable section

namespace FurtherProofs.PropertyP

variable {R : Type} [TopologicalSpace R] [ChartedSpace ℂ R] [IsManifold 𝓘(ℝ, ℂ) ∞ R] [T2Space R]
  [CompactSpace R] [Nonempty R] {α : Fin 2 → C(R, Circle)} {n : Fin 3 → R → ℝ}
  {u : Fin 3 → (r : R) → TangentSpace 𝓘(ℝ, ℂ) r} {up low : ℂ → R}
  [∀ l, MeasurableSpace (circleProductRoots α l).Cover]
  [∀ l, BorelSpace (circleProductRoots α l).Cover]
  {o : ∀ l, Manifold.Orientation (𝓡 3) (circleProductRoots α l).Cover}
  {f : ∀ l, OrientedFrame (o l)} {ht : ∀ l, IsTwist (f l).toFun pairTwist}
  {K₀ : ∀ l, ↥(twistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume (f l).toFun)) →L[ℝ]
    ↥(twistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume (f l).toFun))}
  [MeasurableSpace (endRoots α).Cover] [BorelSpace (endRoots α).Cover]

/-- **The half over the pants as a piece of nets.** -/
theorem IsFramedDoubleTorus.exists_pantsPiece (h : IsFramedDoubleTorus up low α n u)
    (hf : ∀ l, (f l).toFun = (circleProductRoots α l).liftFrame (circleProductFrame n u))
    (hK₀ : ∀ l, K₀ l ∈ symmOps _) {δ : ℝ}
    (hδ : ∀ l, Injective (perturbed (twistedValue (twistForm pairTwist) imaginaryForms
      (f l).isFrame) (sliceOperator (ht l) (f l).isFrame) (δ • ContinuousLinearMap.id ℝ _)))
    [MeasurableSpace (pantsHalf α h.isStableFrame).toPiece]
    [BorelSpace (pantsHalf α h.isStableFrame).toPiece] :
    ∃ (V : ∀ l, Set (circleProductRoots α l).Cover)
      (T : ∀ l, ℤˣ → NeckTerm (f l).isFrame (Fin 3 → ℤˣ)), (∀ l, HasSignLevels (T l) ∧
        (∀ σ, (T l σ).IsRegular (ht l) (V l) (K₀ l) ∧
          (T l σ).term.IsFlatSystem (T l σ).point (T l σ).level) ∧
        (∃ (κ : Type) (_ : Finite κ) (Ψ : κ → TorusColumn (𝓡 3) _ (Fin 2 → ℤˣ)),
          IsColumnSystem (V l) Ψ) ∧ IsOpen (V l) ∧ (V l).Nonempty ∧
        ∀ (g : Fin 2 → ℤˣ), ∀ y ∈ V l, g • y ∈ V l) ∧
      ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ (P : Perturbation (I := 𝓡 4)
          (pantsHalf α h.isStableFrame).toPiece.frame pairTwist)
        (C : Insertions (pantsHalf α h.isStableFrame).toPiece.frame (Fin 2 → ℤˣ)
          (Fin ([] : List (Place (pantsHalf α h.isStableFrame).toPiece)).length) (Fin n) ℂ)
        (r₀ : ℝ≥0), ∀ r ≥ r₀, ∃ (Z : Type) (_ : Fintype Z) (k : Z → Fin 3 → Fin 3 → ℤˣ) (z : _)
          (ξ : _) (w : _) (hg : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
            ((endRoots α).liftFrame (endSlicesFrame _ _)) univ),
          ((pantsHalf α h.isStableFrame).mixedPiece (N := fun l => (circleProductRoots α l).Cover)
            hg (endInclusion α) P C k z ξ w).IsRegular r 1 (fun l => T l 1) V
              (∑ l, SliceTerm.signFlow (ht l) (K₀ l) δ 1 -
                (pantsHalf α h.isStableFrame).degree δ) ∧
          ((pantsHalf α h.isStableFrame).mixedPiece (N := fun l => (circleProductRoots α l).Cover)
            hg (endInclusion α) P C k z ξ w).HasOneSign 1 := by
  have hg := RootData.isLocalFrameOn_liftFrame (a := endRoots α)
    (isLocalFrameOn_endSlicesFrame h.isStableFrame)
  obtain ⟨θ, hθ, hs⟩ : ∃ θ : ℝ≥0, 0 < θ ∧ HasOneSign
      (pantsHalf α h.isStableFrame).toPiece.isLocalFrameOn hg (RootData.isTwist _ _)
      (pantsHalf α h.isStableFrame).neckTime (fun y => endRotation n ((endRoots α).proj y))
      (pantsHalf α h.isStableFrame).neck θ := by
    let : MeasurableSpace (pantsRoots α).Cover :=
      inferInstanceAs (MeasurableSpace (pantsHalf α h.isStableFrame).toPiece)
    have : BorelSpace (pantsRoots α).Cover :=
      inferInstanceAs (BorelSpace (pantsHalf α h.isStableFrame).toPiece)
    exact h.exists_hasOneSign (pantsHalf α h.isStableFrame).isProductEnd
  have hθ₀ : 0 < θ / 3 := by positivity
  obtain ⟨V, T, hT⟩ := h.exists_small_neckTerms (ht := ht) hf hK₀ hθ₀
  refine ⟨V, T, fun l => ⟨(hT l).1, (hT l).2.1, (hT l).2.2.2.2.2.2⟩, ?_⟩
  choose hT hTr hTs hTg hT0 hTk hΨ hV hV' hVG using hT
  choose κ hκ Ψ hΨ using hΨ
  have := h.isDoubleTorus.pathConnectedSpace_circleRoots h.isTorusLabel
  have : PreconnectedSpace (pantsHalf α h.isStableFrame).toPiece :=
    inferInstanceAs (PreconnectedSpace (pantsRoots α).Cover)
  obtain ⟨o₁, ⟨g, hg₁, hg₂⟩, hgg⟩ := exists_orientedFrame hg
  obtain rfl : g = (endRoots α).liftFrame (endSlicesFrame n u) := hgg
  obtain ⟨n₀, h1⟩ := TwistedHalf.exists_mixedPiece_of_hasOneSign (g := ⟨_, hg₁, hg₂⟩)
    (L := pantsHalf α h.isStableFrame) (φ := endInclusion α) (T := fun l => T l 1) (θ₀ := θ / 3)
    rfl (fun l => by rw [hf]; exact isFrameEmbedding_endInclusion α l) bijective_endInclusion
    (fun l => (hTr l 1).1) hK₀ hδ hΨ hV hVG hθ hs (by simp [mul_div_cancel₀]) hTs hTg hT0 (k₀ := 1)
    hTk
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨P, C, r₀, h2⟩ := h1 n hn
  refine ⟨P, C, r₀, fun r hr => ?_⟩
  obtain ⟨Z, _, k, z, ξ, w, h3⟩ := h2 r hr
  exact ⟨Z, _, k, z, ξ, w, hg₁, h3⟩

end FurtherProofs.PropertyP
