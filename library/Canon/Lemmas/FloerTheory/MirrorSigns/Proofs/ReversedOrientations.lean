/-
Lemmas only: systems of orientations on the reversed diagram.
-/
import Canon.HeegaardFloer.InfinityImage
import Canon.Lemmas.FloerApplications.Signs.Dual.Count
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Tamed.Diagram
import Canon.Lemmas.HeegaardFloer.Reversal.Diagram

/-!
# Signed counts on the reversed diagram

The diagram `(Σ, β, α, z)` of `(Y, -o)` has the generators of `(Σ, α, β, z)`.  A turned system of
orientations makes its signed counts at the reversed path the transposed ones up to signs of the
generators that change along the counts.

## Main results

* `FloerTheory.MirrorSigns.exists_orientations_reversed`: the transposed signed counts.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer HeegaardFloer.Reversal FloerAnalysis
open FarFloer.Signs (revPath revPath_revPath swapPoint turnedOrientation
  isNearlySymmetricPathFor_revPath)

noncomputable section

namespace FloerTheory.MirrorSigns

/-- **The signed counts of the reversed diagram** at the reversed path are the transposed ones up
to signs of the sources, which change along the counts. -/
theorem exists_orientations_reversed {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} (D : AnalyticDiagram o) (or : D.Orientations) :
    ∃ (or' : (reversedDiagram D).Orientations) (s : D.Generator → ℤˣ),
      ∀ J : D.StructurePath,
        IsNearlySymmetricPathFor SymmetricProductSpace.mk D.nearDiagonal D.metric J →
        ∀ (x y : (reversedDiagram D).Generator) (G : Set D.Generator)
          (G' : Set (reversedDiagram D).Generator) (hx : x ∈ G') (hy : y ∈ G')
          (hx' : reversedGenerator D x ∈ G) (hy' : reversedGenerator D y ∈ G) (n : ℤ),
          integralCoefficients or' (Duality.reversePath 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) J) G'
              ⟨x, hx⟩ ⟨y, hy⟩ n =
            (s (reversedGenerator D x) : ℤ) *
              integralCoefficients or J G ⟨_, hy'⟩ ⟨_, hx'⟩ n ∧
          (integralCoefficients or J G ⟨_, hy'⟩ ⟨_, hx'⟩ n ≠ 0 →
            s (reversedGenerator D x) = -s (reversedGenerator D y)) := by
  classical
  obtain ⟨F, hF⟩ := Orientation.exists_framedTori_of_analyticDiagram D
  have h𝒥 : ∀ J ∈ {J : EndomorphismPath 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct |
      IsNearlySymmetricPathFor SymmetricProductSpace.mk D.nearDiagonal D.metric J},
      Orientation.IsTamedPath (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) J :=
    fun _ hJ => D.isTamedPath hJ
  have h' : MapsTo revPath {J : EndomorphismPath 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct |
      IsNearlySymmetricPathFor SymmetricProductSpace.mk D.nearDiagonal D.metric J}
      {J | IsNearlySymmetricPathFor SymmetricProductSpace.mk D.nearDiagonal D.metric J} :=
    fun _ hK => isNearlySymmetricPathFor_revPath hK
  obtain ⟨s, hs⟩ := FarFloer.Signs.exists_signs_signedCount_turnedOrientation or hF h𝒥 h'
  refine ⟨turnedOrientation or hF h𝒥 h', fun x => -s x,
    fun J hJ x y G G' hx hy hx' hy' n => ?_⟩
  have h := hs J hJ (isNearlySymmetricPathFor_revPath hJ) (reversedGenerator D y)
    (reversedGenerator D x)
    (fun φ => AnalyticDiagram.integralHomology.IsCounted SymmetricProductSpace.mk
      (range ∘ D.lower) (range ∘ D.upper) D.basepoint φ n)
    (fun φ => AnalyticDiagram.integralHomology.IsCounted SymmetricProductSpace.mk
      (range ∘ D.upper) (range ∘ D.lower) D.basepoint φ n)
    fun φ => and_congr (forall_congr' fun μ => iff_congr (hasClassMaslovIndex_reversed D φ μ)
        Iff.rfl)
      (forall_congr' fun k => iff_congr (Duality.hasClassMultiplicity_classEquiv_iff φ k) Iff.rfl)
  simp only [integralCoefficients, integralCoefficients.model,
    AnalyticDiagram.integralHomology.count]
  split_ifs with hn
  · exact ⟨(mul_zero _).symm, fun h0 => absurd rfl h0⟩
  refine ⟨?_, fun h0 => ?_⟩
  · refine h.1.trans ?_
    rcases eq_or_ne (or.signedCount J (reversedGenerator D y) (reversedGenerator D x) _) 0 with
      h0 | h0
    · rw [h0, mul_zero]
      exact (mul_eq_zero_of_right _ h0).symm
    · rw [h.2 h0]
      simp only [neg_neg]
      rfl
  · rw [h.2 h0, neg_neg]

end FloerTheory.MirrorSigns

end
