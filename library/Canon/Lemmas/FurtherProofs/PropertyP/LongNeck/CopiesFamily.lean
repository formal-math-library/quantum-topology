/-
Data in general position on finitely many halves with different slices.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.CopiesPiece

/-!
# Families of pieces of nets

The slices of finitely many halves of twisted spaces are copies of one three-manifold `N`, and the
numbers of copies may be different.  All halves have data in general position with the same number
of paths and the same start of the necks.

## Main result

* `FurtherProofs.PropertyP.TwistedHalf.exists_forall_isRegular_family`
-/

open scoped Manifold ContDiff Quaternion NNReal
open Set Manifold Function
open FarTopology.InstantonClosed SpectralFlow
open InstantonFloer.Closed (OrientedFrame)

noncomputable section

namespace FurtherProofs.PropertyP

variable {N K Y : Type} {E S : Y → Type} [∀ y, Fintype (E y)] [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] [MeasurableSpace N]
  [BorelSpace N] [CompactSpace N] [T2Space N] [MulAction (Fin 2 → ℤˣ) N]
  {o : Manifold.Orientation (𝓡 3) N} {f : OrientedFrame o} {ht : IsTwist f.toFun pairTwist}
  {V : Set N}
  {K₀ : ↥(twistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume f.toFun)) →L[ℝ]
    ↥(twistedLp (twistForm pairTwist) imaginaryForms 2 (frameVolume f.toFun))}
  {δ : ℝ} {κ : Type*} [Finite κ] {Ψ : κ → TorusColumn (𝓡 3) N (Fin 2 → ℤˣ)} [Finite K]
  [∀ y, TopologicalSpace (S y)] [∀ y, ChartedSpace (EuclideanSpace ℝ (Fin 3)) (S y)]
  [∀ y, MulAction (Fin 2 → ℤˣ) (S y)] [∀ y, IsManifold (𝓡 3) ∞ (S y)] [∀ y, MeasurableSpace (S y)]
  [∀ y, BorelSpace (S y)] [∀ y, Nonempty (S y)] [∀ y, CompactSpace (S y)] [∀ y, T2Space (S y)]
  {g : ∀ y, Fin 3 → (z : S y) → TangentSpace (𝓡 3) z} {A : ∀ y, S y → Matrix (Fin 4) (Fin 4) ℝ}
  {c : ∀ y, S y → ℍ[ℝ]} {L : ∀ y, TwistedHalf (g y) (A y) (c y)}
  [∀ y, MeasurableSpace (L y).toPiece] [∀ y, BorelSpace (L y).toPiece] {φ : ∀ y, E y → N → S y}
  {σ : ∀ y, E y → ℤˣ} {T : ∀ y, E y → NeckTerm f.isFrame K} {l : ∀ y, List (Place (L y).toPiece)}

/-- **Finitely many halves with different slices**, which consist of copies of `N`, have data in
general position, with any large number of paths and any late start of the necks. -/
theorem TwistedHalf.exists_forall_isRegular_family [Finite Y]
    (hg : ∀ y, IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (g y) univ)
    (hφ : ∀ y e, IsFrameEmbedding (𝓡 3) (𝓡 3) (Fin 2 → ℤˣ)
      (fun i z => ((σ y e : ℤ) : ℝ) • f.toFun i z) (g y) (φ y e))
    (hb : ∀ y, Bijective fun p : Σ _ : E y, N => φ y p.1 p.2) (htg : ∀ y, IsTwist (g y) pairTwist)
    (hT : ∀ y e, (T y e).IsRegular ht V K₀) (hK₀ : K₀ ∈ symmOps _)
    (hδ : ∀ s : ℤˣ, Injective (perturbed (twistedValue (twistForm pairTwist) imaginaryForms
      f.isFrame) (sliceOperator ht f.isFrame) ((((s : ℤ) : ℝ) * δ) • ContinuousLinearMap.id ℝ _)))
    (hΨ : IsColumnSystem V Ψ) (hV : IsOpen V) (hVG : ∀ (g : Fin 2 → ℤˣ), ∀ y ∈ V, g • y ∈ V)
    (hL : ∀ y x, ∃ z, (L y).neck (1, z) ∈ connectedComponent x) (hl : ∀ y, IsSeparated (l y))
    (hln : ∀ y, ∀ p ∈ l y, p.region ⊆ {x | (L y).neckTime x < 1 / 2} ∧
      ∃ z, p.zeros ⊆ connectedComponent z) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ r₀ : ℝ≥0, ∀ r ≥ r₀, ∀ y,
      ∃ (P : Perturbation (I := 𝓡 4) (L y).toPiece.frame pairTwist)
        (C : Insertions (L y).toPiece.frame (Fin 2 → ℤˣ) (Fin (l y).length) (Fin n) ℂ) (Z : Type)
        (_ : Fintype Z) (k : Z → E y → K) (z : _) (ξ : _) (w : _),
        ((L y).netPiece (hg y) (φ y) P C k z ξ w).IsRegular r (σ y) (T y) V
          (∑ e, SliceTerm.signFlow ht K₀ δ (σ y e) - (L y).degree δ) := by
  have h1 : ∀ y, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ r₀ : ℝ≥0, ∀ r ≥ r₀,
      ∃ (P : Perturbation (I := 𝓡 4) (L y).toPiece.frame pairTwist)
        (C : Insertions (L y).toPiece.frame (Fin 2 → ℤˣ) (Fin (l y).length) (Fin n) ℂ) (Z : Type)
        (_ : Fintype Z) (k : Z → E y → K) (z : _) (ξ : _) (w : _),
        ((L y).netPiece (hg y) (φ y) P C k z ξ w).IsRegular r (σ y) (T y) V
          (∑ e, SliceTerm.signFlow ht K₀ δ (σ y e) - (L y).degree δ) := fun y => by
    obtain ⟨o', ⟨g', hg', hg''⟩, hF⟩ := exists_orientedFrame (hg y)
    obtain rfl : g' = g y := hF
    obtain ⟨n₀, h⟩ := TwistedHalf.exists_forall_isRegular_netPiece (g := ⟨g y, hg', hg''⟩)
      (ι := Unit) (L := fun _ => L y) (hφ y) (hb y) (htg y) (hT y) hK₀ hδ hΨ hV hVG (fun _ => hL y)
      (l := fun _ => l y) (fun _ => hl y)
      (fun _ p hp x hx h => (h.not_gt ((hln y p hp).1 hx.1)).elim) fun _ p hp => (hln y p hp).2
    refine ⟨n₀, fun n hn => ?_⟩
    obtain ⟨r₀, h⟩ := h n hn
    exact ⟨r₀, fun r hr => h r hr ()⟩
  choose n₀ h1 using h1
  obtain ⟨n₁, hn₁⟩ := (finite_range n₀).bddAbove
  refine ⟨n₁, fun n hn => ?_⟩
  choose r₀ h1 using fun y => h1 y n ((hn₁ ⟨y, rfl⟩).trans hn)
  obtain ⟨r₁, hr₁⟩ := (finite_range r₀).bddAbove
  exact ⟨r₁, fun r hr y => h1 y r ((hr₁ ⟨y, rfl⟩).trans hr)⟩

end FurtherProofs.PropertyP
