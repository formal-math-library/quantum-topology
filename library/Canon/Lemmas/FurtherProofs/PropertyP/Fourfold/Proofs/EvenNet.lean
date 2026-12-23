/-
The rest of a space without a separating neck of genus two, with the surfaces in its parts.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Fourfold.EvenPiece
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.NeckRests
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.SidePlaces

/-!
# Rests of separating necks

A separating neck of genus two is taken out of a twisted space, and the surfaces in the two parts of
the rest are given.  Then there are data in general position on the rest, such that the limits of
all solutions are even at one end.

## Main results

* `FurtherProofs.PropertyP.TwistedHalf.IsRest.exists_netPiece_even`
-/

open scoped Manifold ContDiff Quaternion NNReal
open Set Manifold Function
open FarTopology.InstantonClosed SpectralFlow
open InstantonFloer.Closed (OrientedFrame)

noncomputable section

namespace FurtherProofs.PropertyP

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [CompactSpace N] [MeasurableSpace N] [BorelSpace N] [T2Space N]
  [MulAction (Fin 2 → ℤˣ) N] [ConnectedSpace N]
  {o : Manifold.Orientation (𝓡 3) N} {f : OrientedFrame o} {ht : IsTwist f.toFun pairTwist}
  {d d' : Fin 3 → Fin 2 → ℤˣ} {up low : ℝ × ℂ → N} {V : Set N}
  {K₀ : ↥(twistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume f.toFun)) →L[ℝ]
    ↥(twistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume f.toFun))}
  {T : ℤˣ → NeckTerm f.isFrame (Fin 3 → ℤˣ)} {δ : ℝ} {A : N → Matrix (Fin 4) (Fin 4) ℝ}
  {c : N → ℍ[ℝ]} {K : SurfaceNeck} {Φ : ℝ × N → K.piece} {X : TwistedSpace}
  {k : K.piece → X.toPiece}
  {O : TwistedHalf (sheetsFrame id f.toFun) (lineEndTurn A) fun y => c (Sheets.proj y)}
  {g : O.toPiece → X.toPiece} {ε : ℤˣ}
  {M : ∀ s : ℤˣ, TwistedHalf (fun i y => ((s : ℤ) : ℝ) • f.toFun i y)
    (fun y => ((s : ℤ) : ℝ) • A y) c} {j : ∀ s, (M s).toPiece → O.toPiece}

/-- **The rest of a space without a separating neck** of genus two, with surfaces in its two parts.
If the degree of the first part is even, then the limits of all solutions are even at its end. -/
theorem TwistedHalf.IsRest.exists_netPiece_even (hO : O.IsRest f.toFun A c Sheets.mk X (k ∘ Φ) g ε)
    (hM : O.IsSum M Sheets.mk j) (hX : X.IsConnected) (hk : Piece.IsPart k)
    (hN : IsGenusTwoNeck (𝓡 3) d d' up low) (hq : IsNeckTwist pairTwist d d')
    (hT : ∀ s, (T s).IsRegular ht V K₀) (hK₀ : K₀ ∈ symmOps _)
    (hTs : ∀ s, ∃ g g', IsNeckFrame f.isFrame pairTwist d d' up low ((T 1).point s) s g g')
    (hTδ : ∀ s, ∃ n : ℤ, boundedFlow (twistedValue (twistForm pairTwist) imaginaryForms f.isFrame)
      (sliceOperator ht f.isFrame) (δ • ContinuousLinearMap.id ℝ _)
        (connectionTerm ht f.isFrame ((hT 1).isNeckSystem.isQuietSystem.isCritical s).1 +
          (T 1).term.operator ((hT 1).isNeckSystem.isQuietSystem.isCritical s).1) =
            4 * n - Finset.card {k : Fin 2 | s (![1, 0] k) = -1})
    (hE : ∀ [MeasurableSpace (M 1).toPiece] [BorelSpace (M 1).toPiece], Even ((M 1).degree δ))
    (hδ : ∀ s : ℤˣ, Injective (perturbed (twistedValue (twistForm pairTwist) imaginaryForms
      f.isFrame) (sliceOperator ht f.isFrame) ((((s : ℤ) : ℝ) * δ) • ContinuousLinearMap.id ℝ _)))
    {κ : Type*} [Finite κ] {Ψ : κ → TorusColumn (𝓡 3) N (Fin 2 → ℤˣ)} (hΨ : IsColumnSystem V Ψ)
    (hV : IsOpen V) (hVG : ∀ (g : Fin 2 → ℤˣ), ∀ y ∈ V, g • y ∈ V) {l : List (Place X.toPiece)}
    (hl : IsSeparated l)
    (hlM : ∀ p ∈ l, ∃ s, p.zeros ⊆ (fun x => g (j s x)) '' {x | (M s).neckTime x < 1 / 2}) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ b₀ : ℝ≥0, ∀ r ≥ b₀, ∃ (o : NetPiece (Fin n) N ℤˣ (Fin 3 → ℤˣ))
      (g' : o.half.toPiece → X.toPiece),
      o.IsRest f.toFun (fun _ => A) (fun _ => c) (Equiv.uniqueProd ℤˣ Unit).symm Φ (fun _ => k) g'
        ε ∧
      o.IsRegular r (fun s => s) T V (∑ s, SliceTerm.signFlow ht K₀ δ s - o.half.degree δ) ∧
      (∀ v, o.point v 1 0 = o.point v 1 1) ∧ ∃ l' l₁ : List (Place X.toPiece), l'.Perm l ∧
        List.Forall₂ (Place.IsImage g') o.places l₁ ∧
          List.Forall₂ (fun p p' => p.zeros = p'.zeros ∧ p.IsMove p') l' l₁ := by
  obtain ⟨n, l', i, l₁, l₂, h1, h2, h3, h4, h5, h6, h7⟩ := hO.exists_places_parts hM hl hlM
  obtain ⟨l₃, h8, h9⟩ := List.perm_comp_forall₂ h6 h7.flip
  have hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (sheetsFrame id f.toFun) univ :=
    isLocalFrameOn_sheetsFrame f.isFrame
  borelize (Sheets ℤˣ N)
  borelize (O.toPiece : Type)
  let _ : ∀ s, MeasurableSpace (M s).toPiece := fun s => borel _
  have _ : ∀ s, BorelSpace (M s).toPiece := fun s => ⟨rfl⟩
  obtain ⟨n₀, h⟩ := hM.exists_forall_isRegular_even (hO.exists_neck_mem hX) hN hq hT hK₀ hTs hTδ hE
    hδ hΨ hV hVG h1 h2 h3 hf
  refine ⟨n₀, fun n hn => ?_⟩
  obtain ⟨b₀, h⟩ := h n hn
  refine ⟨b₀, fun r hr => ?_⟩
  obtain ⟨P, C, Z, hZ, q, z, ξ, w, h10, h11⟩ := h r hr
  exact ⟨O.netPiece hf Sheets.mk P C q z ξ w, g, hO.netPiece hX hk hf h4, h10, h11, l₃, l₁, h9, h5,
    h8.flip⟩

end FurtherProofs.PropertyP
