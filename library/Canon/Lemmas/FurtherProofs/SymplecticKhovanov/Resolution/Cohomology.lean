/-
The Floer cohomology of a resolved submanifold.
-/
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Gradings.Grading
import Canon.Lemmas.FurtherProofs.SeidelSmith.Pairs.Data
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.SphereFrames
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Fold.Data
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Fold.Marked
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Planes.Comparison

/-!
# The cohomology of a resolved submanifold

The Floer cohomology of two graded submanifolds of a fibre is that of every regular pair, and that
of the resolved pair if the second submanifold has a resolution.

## Main results

* `SeidelSmith.IsSpherePair.nonempty_cohomologyOver_equiv`: regular pairs.
* `SymplecticKhovanov.IsResolution.nonempty_cohomologyOver_equiv`: resolutions.
-/

open Set Function EmbeddedKahler SymplecticKhovanov HeegaardFloer SeidelSmith
open FurtherTheory.SymplecticKhovanov FloerAnalysis.Orientation
open scoped ContDiff Manifold

noncomputable section

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined instIsComplexManifoldJoined

variable {m N : ℕ} {T K : GradedSubmanifold m} {M : Type} [TopologicalSpace M]
  [ChartedSpace (Fin (2 * m) → ℂ) M] [IsManifold 𝓘(ℝ, Fin (2 * m) → ℂ) ∞ M]
  [IsManifold 𝓘(ℂ, Fin (2 * m) → ℂ) ω M] {ι : M → Slice m}
  {J : EndomorphismPath 𝓘(ℝ, Fin (2 * m) → ℂ) M} {deg : M → ℤ}

namespace SeidelSmith

omit [IsManifold 𝓘(ℂ, Fin (2 * m) → ℂ) ω M] in
/-- The degrees of a regular pair are those of the gradings. -/
theorem IsSpherePair.hasDegrees
    (h : IsSpherePair m (fibreVolume m) T.carrier T.grading K.carrier K.grading ι J deg) :
    HasDegrees (d := 2 * m) (ι ⁻¹' T.carrier) (ι ⁻¹' K.carrier) (T.grading ∘ ι) (K.grading ∘ ι)
      deg := fun x hx =>
  have : FiniteDimensional ℝ (Slice m) := FiniteDimensional.complexToReal _
  exists_isEndBasis_of_hasMaslovDegree h.isKahlerEmbedding h.isGradedLagrangian_fst.2.1
    h.isGradedLagrangian_snd.2.1 h.isGradedLagrangian_fst.1 h.isGradedLagrangian_snd.1 hx
      (h.hasMaslovDegree x hx.1 hx.2)

/-- **The Floer cohomology of two graded submanifolds** is that of every regular pair. -/
theorem IsSpherePair.nonempty_cohomologyOver_equiv (hm : 1 ≤ m)
    (hr : range ι = fibre m fun k => (symmetricPoints m k : ℂ))
    (h : IsSpherePair m (fibreVolume m) T.carrier T.grading K.carrier K.grading ι J deg)
    (D : T.Data K) (F : Type) [Field F] (o : CoherentOrientation {D.J} D.firstSet D.secondSet)
    (o' : CoherentOrientation {J} (ι ⁻¹' T.carrier) (ι ⁻¹' K.carrier)) (k : ℤ) :
    Nonempty (D.cohomologyOver F o k ≃ₗ[F] SignedCohomology F o' J deg k) := by
  have hP : T.IsRegular K (fun _ => (0 : ℝ)) _ :=
    .mk hr (areJoined_self K.isExactPath K.isGrading) h
  obtain ⟨deg', hdeg, h1⟩ := hP.isSame_floerData
    (isRegularFibre_fibre hm (injective_symmetricPoints m)) D
    contDiff_const (mapsTo_univ _ _)
  have h2 := (h1.sameSignedCohomology F).nonempty_equiv o o' k
  rw [add_zero] at h2
  exact (nonempty_cohomologyOver_equiv_of_hasDegree D F o hdeg k).map2 LinearEquiv.trans h2

end SeidelSmith

namespace SymplecticKhovanov

variable {L : (Fin N → Bool) → GradedSubmanifold m} {V : Set (PlaneSpace (Slice m) N)}
  {θ : PlaneSpace (Slice m) N → ℝ} {r R : ℝ} {C : Set M} {degL : (Fin N → Bool) → M → ℤ}
  {A : EndomorphismPath 𝓘(ℝ, Fin (2 * m + N) → ℂ) (M × (Fin N → ℂ))} {deg' : M × (Fin N → ℂ) → ℤ}

/-- **The Floer cohomology of a resolved submanifold** is that of the resolved pair. -/
theorem IsResolution.nonempty_cohomologyOver_equiv (hm : 1 ≤ m)
    (h : IsResolution (range ι) (fibreVolume m) K.carrier K.grading (fun S => (L S).carrier)
      (fun S => (L S).grading) V θ r)
    (hr : range ι = fibre m fun k => (symmetricPoints m k : ℂ))
    (hK : IsSpherePair m (fibreVolume m) T.carrier T.grading K.carrier K.grading ι J deg)
    (hL : ∀ S, IsSpherePair m (fibreVolume m) T.carrier T.grading (L S).carrier (L S).grading ι J
      (degL S)) (hC : IsCompact C) (hJ : IsTamedStructure ι C J) (hCR : ∀ x ∈ C, ‖ι x‖ ≤ R)
    (hA : IsSheared (fun _ => J) (planeShears N ι R) A)
    (hAt : IsTamedStructure (planesEmbedding (2 * r) N ι) ({x | ‖ι x‖ ≤ R} ×ˢ univ) A)
    (hAr : IsRegularFor A ((ι ⁻¹' T.carrier) ×ˢ antidiagonal N)
      (shiftPlanes 1 '' (planesEmbedding (2 * r) N ι ⁻¹' V)))
    (hdeg : ∀ S x, deg' (x, vertex S) = degL S x + N) (D : T.Data K) (F : Type) [Field F]
    (o : CoherentOrientation {D.J} D.firstSet D.secondSet) (o' : CoherentOrientation
      ({A} : Set (EndomorphismPath 𝓘(ℝ, Fin (2 * m + N) → ℂ) (M × (Fin N → ℂ))))
      ((ι ⁻¹' T.carrier) ×ˢ antidiagonal N)
      (shiftPlanes 1 '' (planesEmbedding (2 * r) N ι ⁻¹' V))) (k : ℤ) :
    signedDifferential F o' A ∘ₗ signedDifferential F o' A = 0 ∧
      Nonempty (D.cohomologyOver F o k ≃ₗ[F] SignedCohomology F o' A deg' (k + N)) := by
  have hι := hK.isKahlerEmbedding
  have : FiniteDimensional ℝ (Slice m) := FiniteDimensional.complexToReal _
  have hT := hK.isGradedLagrangian_fst
  have hTc := T.isExactPath.isCompact
  have := (simplyConnected_of_isSpherePower T.isSpherePower).1
  have := (simplyConnected_of_isSpherePower K.isSpherePower).1
  obtain ⟨o₁⟩ := (hK.sameSignedCohomology_self F).nonempty_fst
  have key := h.nonempty_signedCohomology_equiv hι hK.isVolumeFormOn hT hTc
    (isStablyFramed_of_isSpherePower T.isSpherePower) hK.isGradedLagrangian_snd
    K.isExactPath.isCompact.isClosed hC hJ hK.isStraightPair hK.isRegularFor
    (fun S => (hL S).isStraightPair) hK.hasDegrees (fun S => (hL S).hasDegrees) hCR hA hAt hAr hdeg
    o₁ o' F k
  exact ⟨key.1, (hK.nonempty_cohomologyOver_equiv hm hr D F o o₁ k).map2 LinearEquiv.trans key.2⟩

end SymplecticKhovanov
