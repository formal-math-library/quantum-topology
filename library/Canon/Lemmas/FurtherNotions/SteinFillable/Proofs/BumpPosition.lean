/-
The triple of a longitude that winds forth and back is one of the turned around two-handle.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.TurnedTriples.Proofs.FrameTriple
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.Bump
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.Proofs.MeridianCore
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.Proofs.SubordinatePosition

/-!
# The position of the triple of a bump

On the surface of a tube frame the longitude winds `n` times forth and back along the meridian.
With a basepoint between the turns the lower circles, the wound family and the cores have all that
makes a triple one of the turned around two-handle: they are placed at one side of both manifolds,
the cores and the wound family are in subordinate position, and the knot is a dual core.

## Main results

* `FurtherNotions.SteinFillable.bumpShift_eq_zero`: the shift is zero outside the band.
* `FurtherNotions.SteinFillable.band_ne_bumpPoint`: the basepoint is off the other bands.
* `FurtherNotions.SteinFillable.isTurnedTriple_bumpTriple`: the triple is placed at one side.
* `FurtherNotions.SteinFillable.isDualCore_bumpTriple`: the knot is a dual core there.
* `FurtherNotions.SteinFillable.hasSubordinatePosition_bumpTriple`: the subordinate position.
-/

open Set Function HeegaardFloer FloerAnalysis FloerAnalysis.Surgery
open Manifold3 Manifold3.TunnelFilling FloerAnalysis.Diag
open FloerAnalysis.TurnedTwoHandleTriple (reversed)
open FurtherProofs.ContactClass
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.SteinFillable

/-- Outside the band of height `7 / 8` the longitude is not shifted. -/
theorem bumpShift_eq_zero {n : ℕ} {t : ℝ} (ht : 7 / 8 ≤ |t|) : bumpShift n t = 0 := by
  have h : bumpTurns n t = 0 := (le_abs'.1 ht).elim
    (fun h => bumpTurns_of_nonpos n (by linarith)) fun h => bumpTurns_of_seven_eighths_le n h
  rw [bumpShift, h, mul_zero, neg_zero]

section Frame

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ} (F : WindingFrame S d)
  {n j : ℕ}

/-- The point between two turns is off the other bands. -/
theorem band_ne_bumpPoint (hj : j < n) {i : Fin d} (hi : i ≠ F.μ) {p : ℝ × ℝ} (hp : |p.2| < 1) :
    F.band i p ≠ F.bumpPoint n j := fun h => by
  obtain ⟨⟨h₀, h₁⟩, -⟩ := WindingFrame.bumpPoint_height hj
  exact hi (F.band_disjoint i F.μ _ _ hp (abs_lt.2 ⟨by linarith, by linarith⟩) h)

/-- **The cores and the longitude that winds forth and back are in subordinate position** for a
point between the turns. -/
theorem hasSubordinatePosition_bumpTriple [RiemannSurface S] [Nonempty S] (hj : j < n)
    (m : Fin (F.bumpTriple n (F.bumpPoint_notMem hj)).k) :
    HasSubordinatePosition ((F.bumpTriple n (F.bumpPoint_notMem hj)).curve 2)
      ((F.bumpTriple n (F.bumpPoint_notMem hj)).curve 1)
      ((F.bumpTriple n (F.bumpPoint_notMem hj)).w m) 1 :=
  F.hasSubordinatePosition_wound (isShift_bumpShift n) fun _ hi _ hp =>
    band_ne_bumpPoint F hj hi (hp.trans_lt (by norm_num))

end Frame

variable {X X₀ : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {T T' : Knot.Tube K}
  {t : ℕ} {φ : Fin t → E3 → X.carrier} {Z : Type} [TopologicalSpace Z] [T2Space Z] [CompactSpace Z]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Z] [IsManifold (𝓡 2) ∞ Z]
  {oZ : Manifold.Orientation (𝓡 2) Z} {C : Z × ℝ → X.carrier}
  {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {Φ : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ Z} {oS : Manifold.Orientation 𝓘(ℝ, ℂ) S}
  {F : WindingFrame S (t + 1)} {a₀ δ₀ : ℝ} {σ : ℝ × ℝ → ℝ} {n j : ℕ}

/-- **The triple of a bump is placed** at the exterior of the tube with tunnels, a side of both
manifolds. -/
theorem isTurnedTriple_bumpTriple (E : DualTube X X₀ T) {v : ℂ} (hv : 1 < ‖v‖)
    (hT : ∀ s w, T' 0 (s, w) = T 0 (s, v * starRingEnd ℂ w))
    (W : IsTubeFrame T' φ (level C ∘ Φ) F a₀ δ₀ σ)
    (h : SurfaceCollar (-X.orientation) T' φ oZ C)
    (ho : T'.PreservesOrientation (-X.orientation)) (hφ : IsTunnelCharts T'.closedTube φ)
    (hH : IsSmoothHandlebody (t + 1) (tunnelExterior T' φ))
    (hoS : ∀ x, oS.toFun x =
      (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation)
    (hΦ : oS.Preserves oZ Φ) (hj : j < n)
    (hadm : (F.bumpTriple n (F.bumpPoint_notMem hj)).IsAdmissible) :
    IsTurnedTriple E (F.bumpTriple n (F.bumpPoint_notMem hj)) (E.toBase ⁻¹' (tunnelBody T' φ)ᶜ)
        (E.toBase.symm ∘ level C ∘ Φ) ∧
      MOV.IsSide (M := (reversed X₀).toClosed) (E.toBase ⁻¹' (tunnelBody T' φ)ᶜ) ∧
      MOV.IsSide (M := (reversed X).toClosed) (E.toBase '' (E.toBase ⁻¹' (tunnelBody T' φ)ᶜ)) := by
  rw [image_preimage_eq _ E.toBase.surjective]
  exact isTurnedTriple_wound E hv hT W h ho hφ hH hoS hΦ (F.isWoundProfile_bumpShift n)
    (fun _ => bumpShift_eq_zero) (F.bumpPoint_notMem hj) hadm

omit [T2Space Z] in
/-- **The knot is a dual core** of the side of the cores. -/
theorem isDualCore_bumpTriple (E : DualTube X X₀ T) (W : IsTubeFrame T' φ (level C ∘ Φ) F a₀ δ₀ σ)
    (h : SurfaceCollar (-X.orientation) T' φ oZ C) (hφ : IsTunnelCharts T'.closedTube φ)
    (hj : j < n) :
    TurnedTwoHandleTriple.IsDualCore (E.toBase '' (E.toBase ⁻¹' (tunnelBody T' φ)ᶜ))ᶜ
      (fun i => E.toBase ∘ (E.toBase.symm ∘ level C ∘ Φ) ∘
        (F.bumpTriple n (F.bumpPoint_notMem hj)).curve 2 i) (range (K 0)) := by
  have : CompactSpace S := Φ.symm.toHomeomorph.compactSpace
  have hι : Topology.IsEmbedding (level C ∘ Φ) :=
    (((contMDiff_level h.isLocalDiffeomorph).continuous.comp Φ.continuous).isClosedEmbedding
      fun x y e => Φ.injective (congrArg Prod.fst (h.injective e))).isEmbedding
  rw [image_preimage_eq _ E.toBase.surjective, compl_compl]
  have he : (fun i => E.toBase ∘ (E.toBase.symm ∘ level C ∘ Φ) ∘
      (F.bumpTriple n (F.bumpPoint_notMem hj)).curve 2 i) = fun i => (level C ∘ Φ) ∘ F.core i :=
    funext fun i => funext fun u => E.toBase.apply_symm_apply _
  exact he ▸ W.isDualCore hι hφ ((Φ.surjective.range_comp _).trans h.range_level)

end FurtherNotions.SteinFillable

end
