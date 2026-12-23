import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Proofs.Handles
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.NegativeDefiniteFilling.Components.Reduction
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.NegativeDefiniteFilling.Proofs.LoopSurgery
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.NegativeDefiniteFilling.Proofs.Split

/-!
# The bound from single knots

A negative definite filling is cut into connected ones, made free of rational classes of degree
one by surgery on loops, and split, less a ball, into a cobordism of one- and two-handles and one
of two- and three-handles.  The second is one of the first kind upside down.  In the first the
one-handles are cancelled by attaining knots and the two-handles are attached one at a time.  So
what is left of the bound, for any kind of correction term, is what is said of single knots.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.chernSquare_add_le`: the bound.
-/

open scoped Manifold ContDiff

open AlgebraicTopology FloerAnalysis FurtherProofs.DInvariant.FloerAnalysis

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

open FurtherProofs.DInvariant

variable {δ : CorrectionTermFamily} (ord : BordismB.ClosedOrientedManifold 3 → ℕ)
  (hrev : ∀ M, ord M.reverse = ord M)
  (hdef : ∀ (M : BordismB.ClosedOrientedManifold 3) (t : Manifold.VectorFieldClass (𝓡 3) M.carrier),
    Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier → ∃ d, δ M t d)
  (hup : ∀ (M N : BordismB.ClosedOrientedManifold 3) (W : BordismB M N),
    Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier →
    Manifold3.IsRationalHomologySphere (𝓡 3) N.carrier → Raises δ W.upsideDown → Raises δ W)
  (hrise : ∀ (M N : BordismB.ClosedOrientedManifold 3) (W : BordismB M N),
    Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier →
    Manifold3.IsRationalHomologySphere (𝓡 3) N.carrier →
    IsNegativeDefinite W.orientation → HasTwoHandles W 1 → ord M < ord N → Raises δ W)
  (hkeep : ∀ (M N : BordismB.ClosedOrientedManifold 3) (W : BordismB M N),
    Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier →
    Manifold3.IsRationalHomologySphere (𝓡 3) N.carrier →
    IsNegativeDefinite W.orientation → HasTwoHandles W 1 → ord N = ord M →
    ∃ (M' : BordismB.ClosedOrientedManifold 3) (U : BordismB M N) (U₁ : BordismB M M')
      (U₂ : BordismB M' N),
      Manifold3.IsRationalHomologySphere (𝓡 3) M'.carrier ∧
      (Raises δ U → Raises δ W) ∧ HasSpinCuts U₁ U₂ U ∧
      IsNegativeDefinite U₁.orientation ∧ HasTwoHandles U₁ 1 ∧ ord M' ≠ ord M ∧
      IsNegativeDefinite U₂.orientation ∧ HasTwoHandles U₂ 1 ∧ ord N ≠ ord M')
  (honeTwo : (∀ (k : ℕ) (M N : BordismB.ClosedOrientedManifold 3) (W : BordismB M N),
      Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier →
      Manifold3.IsRationalHomologySphere (𝓡 3) N.carrier →
      IsNegativeDefinite W.orientation → HasTwoHandles W (k + 1) → Raises δ W) →
    ∀ (M N : BordismB.ClosedOrientedManifold 3) (W : BordismB M N),
      Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier →
      Manifold3.IsRationalHomologySphere (𝓡 3) N.carrier →
      IsNegativeDefinite W.orientation → HasHandlesIn W {1, 2} → Raises δ W)

include hrev hdef hup hrise hkeep honeTwo

/-- The bound for connected fillings without rational classes of degree one. -/
theorem chernSquare_add_le_of_subsingleton
    (hsphere : ∀ (M : BordismB.ClosedOrientedManifold 3)
      (t : Manifold.VectorFieldClass (𝓡 3) M.carrier),
      Nonempty (M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) →
        δ M t 0)
    {M : BordismB.ClosedOrientedManifold 3}
    (hM : Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier)
    {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]
    {oX : Manifold.Orientation (𝓡∂ 4) X} {j : M.carrier → X}
    (hj : M.orientation.IsBoundary j oX) (hX : IsNegativeDefinite oX)
    (hH₁ : Subsingleton (singularCohomologyB ℚ X ℚ 1))
    {s : SpinCStructure oX} {t : Manifold.VectorFieldClass (𝓡 3) M.carrier}
    (hs : RestrictsTo M.orientation j s t) {d q : ℚ} (hd : δ M t d)
    (hq : IsChernSquare oX s q) :
    q + Module.finrank ℤ (singularCohomologyB ℤ X ℤ 2) ≤ 4 * d := by
  obtain ⟨S, N₀, W₁, W₂, s₁, s₂, tS, t₀, q₁, hdiff, hS, hN₀, hneg₁, hI₁, hI₂, hb, hin, hm₁, hm₂,
    hout, hq₁, hz, hle⟩ := exists_split_handles hM hj hX hH₁ hs hq
  obtain ⟨d₀, hd₀⟩ := hdef N₀ t₀ hN₀
  have h := raises_oneTwo ord hrev hdef hup hrise hkeep honeTwo S N₀ W₁ hS hN₀ hneg₁ hI₁
    s₁ tS t₀ hin hm₁ 0 d₀ q₁ (hsphere S tS hdiff) hd₀ hq₁
  have h' := raises_twoThree ord hrev hdef hup hrise hkeep honeTwo N₀ M W₂ hN₀ hM hb hI₂
    s₂ t₀ t hm₂ hout d₀ d 0 hd₀ hd hz
  rw [hb] at h'
  push_cast at h'
  linarith

/-- **The bound.**  For a negative definite filling `(X, oX)` of a rational homology sphere
`(Y, o)`, connected or not, `c₁(s)² + b₂ ≤ 4 d` for the number `d` of the restriction of `s`. -/
theorem chernSquare_add_le
    (hsphere : ∀ (M : BordismB.ClosedOrientedManifold 3)
      (t : Manifold.VectorFieldClass (𝓡 3) M.carrier),
      Nonempty (M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) →
        δ M t 0)
    {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {o : Manifold.Orientation (𝓡 3) Y} (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y)
    {t : Manifold.VectorFieldClass (𝓡 3) Y}
    {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]
    {oX : Manifold.Orientation (𝓡∂ 4) X} {j : Y → X} (hj : o.IsBoundary j oX)
    (hX : IsNegativeDefinite oX) {s : SpinCStructure oX} (hs : RestrictsTo o j s t) {d q : ℚ}
    (hd : δ ⟨Y, o⟩ t d) (hq : IsChernSquare oX s q) :
    q + Module.finrank ℤ (singularCohomologyB ℤ X ℤ 2) ≤ 4 * d := by
  have hconn : ∀ (M : BordismB.ClosedOrientedManifold 3),
      Manifold3.IsRationalHomologySphere (𝓡 3) M.carrier →
      ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
        [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]
        (oX : Manifold.Orientation (𝓡∂ 4) X) (j : M.carrier → X),
        M.orientation.IsBoundary j oX → IsNegativeDefinite oX →
          ∀ (s : SpinCStructure oX) (t : Manifold.VectorFieldClass (𝓡 3) M.carrier),
            RestrictsTo M.orientation j s t → ∀ d q, δ M t d → IsChernSquare oX s q →
              q + Module.finrank ℤ (singularCohomologyB ℤ X ℤ 2) ≤ 4 * d := by
    intro M hM X' _ _ _ _ _ _ oX' j' hj' hX' s' t' hs' d' q' hd' hq'
    obtain ⟨X₁, _, _, _, _, _, _, oX₁, j₁, s₁, hj₁, hX₁, hH₁, hs₁, hq₁, hb⟩ :=
      exists_filling_subsingleton_cohomology_one hM hj' hX' hs' hq'
    rw [← hb]
    exact chernSquare_add_le_of_subsingleton ord hrev hdef hup hrise hkeep honeTwo hsphere hM
      hj₁ hX₁ hH₁ hs₁ hd' hq₁
  refine chernSquare_add_le_of_components hY ?_ ?_ hj hX hs hq
  · intro X' _ _ _ _ _ _ oX' j' hj' hX' s' hs' q' hq'
    exact hconn ⟨Y, o⟩ hY X' oX' j' hj' hX' s' t hs' d q' hd hq'
  · intro Z _ _ _ _ _ _ _ oZ hZ s' q' hq'
    obtain ⟨V, s'', t', _, hbd, hdefn, hres, hsq, hrank⟩ := exists_filling_of_closed hZ hq'
    have h := hconn _ isRationalHomologySphere_sphere_reverse V.carrier V.orientation V.inEnd hbd
      hdefn s'' t' hres 0 q' (hsphere _ t' ⟨Diffeomorph.refl _ _ _⟩) hsq
    rw [hrank] at h
    simpa using h

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

end
