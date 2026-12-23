/-
Halves over a neck of genus two in the covering of the ring and their mirror images.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Proofs.StrandNeck

/-!
# Halves which are mirror images

The reflection of the ring exchanges the two sides of a tube around two strands.  So there are two
halves over the same surface of genus two, with opposite frames, and the reflection exchanges their
necks.

## Main results

* `FurtherProofs.PropertyP.exists_mirroredHalves`
-/

open scoped Manifold ContDiff Quaternion Topology NNReal
open Set Function Manifold

noncomputable section

namespace FurtherProofs.PropertyP

open InstantonFloer.Closed (OrientedFrame)

namespace TwistedHalf

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [MulAction (Fin 2 → ℤˣ) N] {f f' : Fin 3 → (y : N) → TangentSpace J y}
  {A A' : N → Matrix (Fin 4) (Fin 4) ℝ} {c c' : N → ℍ[ℝ]} {R : TwistedHalf f A c}

/-- A half in the covering of the ring remains one if its neck starts later. -/
theorem IsRingHalf.later [Nonempty N] {P₀ : Piece (Fin 2 → ℤˣ) pairTwist} {b₀ : P₀ → ℂ × ℂ}
    {τ : R.toPiece → P₀} (h : R.IsRingHalf b₀ τ) (b : ℝ≥0) : (R.later b).IsRingHalf b₀ τ :=
  ⟨h.card_eq, h.isPart, h.carriesField, h.ringHeight_le, h.isCompact_closure,
    h.exists_isUnitHomotopy⟩

variable {m : ℕ} {τ : R.toPiece → smoothRing.piece m}

theorem IsRingNeck.later [Nonempty N] (h : R.IsRingNeck τ) (b : ℝ≥0) :
    (R.later b).IsRingNeck τ where
  exists_rotation u y := (h.exists_rotation u y).imp fun y' hy t ht => by
    rw [later_neck, later_neck]
    exact hy _ (by positivity)
  exists_angle y := (h.exists_angle y).imp fun v hv t ht => by
    rw [later_neck]
    exact hv _ (by positivity)

theorem IsRingNeck.mirror (h : R.IsRingNeck τ) {L : TwistedHalf f' A' c'}
    {σ : L.toPiece → smoothRing.piece m} (hn : ∀ p, σ (L.neck p) = ringMirror m (τ (R.neck p))) :
    L.IsRingNeck σ where
  exists_rotation u y := (h.exists_rotation u y).imp fun y' hy t ht => by
    rw [hn, hn, base_ringMirror, base_ringMirror, hy t ht]
    rfl
  exists_angle y := (h.exists_angle y).imp fun v hv t ht => by
    rw [hn, base_ringMirror]
    exact hv t ht

end TwistedHalf

/-- **Two halves in the covering of the ring**, over opposite frames of the same surface of genus
two, whose necks are mirror images of each other.  Both contain a given compact set of the inner
part before their necks. -/
theorem exists_mirroredHalves (m : ℕ) {K : Set (smoothRing.piece m)} (hK : IsCompact K)
    (hK' : ∀ x ∈ K, ringHeight (smoothRing.base m x) < 4) :
    ∃ (N : Type) (_ : TopologicalSpace N) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N)
      (_ : IsManifold (𝓡 3) ∞ N) (_ : T2Space N) (_ : CompactSpace N)
      (_ : MulAction (Fin 2 → ℤˣ) N) (o : Manifold.Orientation (𝓡 3) N) (f : OrientedFrame o)
      (d d' : Fin 3 → Fin 2 → ℤˣ) (up low : ℝ × ℂ → N) (A : N → Matrix (Fin 4) (Fin 4) ℝ)
      (L : TwistedHalf f.toFun A fun _ => unitI)
      (R : TwistedHalf (fun i y => -f.toFun i y) (fun y => -A y) fun _ => unitI)
      (σ : L.toPiece → smoothRing.piece m) (τ : R.toPiece → smoothRing.piece m),
      IsFramedNeck (𝓡 3) f.toFun pairTwist d d' up low ∧
        PreconnectedSpace L.toPiece ∧ PreconnectedSpace R.toPiece ∧
        L.IsRingHalf (smoothRing.base m) σ ∧ R.IsRingHalf (smoothRing.base m) τ ∧
        (∀ p, σ (L.neck p) = ringMirror m (τ (R.neck p))) ∧ L.IsRingNeck σ ∧ R.IsRingNeck τ ∧
        K ⊆ σ '' {x | L.neckTime x ≤ 0} ∧ K ⊆ τ '' {x | R.neckTime x ≤ 0} ∧
        ∃ (F G : ℝ × ℂ → ℝ × ℂ) (h : IsStrandMap F G) (c : ℝ), 0 < c ∧ c ≤ 1 / 16 ∧
          range σ = smoothRing.base m ⁻¹' h.region c (isOpen_Ioi (a := (0 : ℝ))) ∧
          range τ = smoothRing.base m ⁻¹' h.region c (isOpen_Ioi (a := (0 : ℝ))) := by
  obtain ⟨N, _, _, _, _, _, _, o, f, d, d', up, low, A, R, τ, hN, -, hR, hτ, hs, hn', hKτ, F, G, h,
    c, hc, hc', hrτ⟩ := exists_isRingHalf_isFramedNeck m hK hK'
  have : Nonempty N := ⟨up 0⟩
  obtain ⟨L, σ, hσ, hn, ht⟩ := hτ.exists_mirror hs
  have hr : range σ = range τ := by
    have key {X : Type} {φ : X → smoothRing.piece m} (g : X → ℝ) :
        range φ = ⋃ s : ℝ, φ '' {x | g x < s} := by
      rw [← image_iUnion, ← image_univ]
      congr 1
      exact (eq_univ_of_forall fun x => mem_iUnion.2 (exists_gt (g x))).symm
    rw [key L.neckTime, key (R.later 1).neckTime]
    exact iUnion_congr ht
  have hK0 : K ⊆ τ '' {x | (R.later 1).neckTime x < 0} := hKτ.trans (image_mono fun x hx => by
    have hx : R.neckTime x ≤ 0 := hx
    show lateTime (R.neckTime x - (1 : ℝ≥0)) < 0
    rw [NNReal.coe_one, lateTime_of_nonpos (by linarith)]
    linarith)
  refine ⟨N, _, _, inferInstance, inferInstance, inferInstance, _, o, f, d, d', up, low, A, L,
    R.later 1, σ, τ, hN, ?_, hR, hσ, hτ.later 1, fun p => hn p.1 p.2,
    (hn'.later 1).mirror fun p => hn p.1 p.2, hn'.later 1,
    (hK0.trans_eq (ht 0).symm).trans (image_mono fun x hx => (show L.neckTime x < 0 from hx).le),
    hK0.trans (image_mono fun x hx => (show (R.later 1).neckTime x < 0 from hx).le), F, G, h, c, hc,
    hc', hr.trans hrτ, hrτ⟩
  have h1 : IsPreconnected (σ '' univ) := by
    rw [image_univ, hr]
    exact isPreconnected_range hτ.isPart.contMDiff.continuous
  exact ⟨(hσ.isPart.isOpenEmbedding.isInducing.isPreconnected_image).1 h1⟩

end FurtherProofs.PropertyP
