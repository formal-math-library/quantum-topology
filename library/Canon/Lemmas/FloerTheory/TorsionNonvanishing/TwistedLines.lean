/-
The statement carried along the windings: two twisted classes on each torsion part.
-/
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Generators
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Part
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Sides
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Twist
import Canon.Lemmas.FloerAnalysis.CONT.DataRefinement
import Canon.Lemmas.FloerAnalysis.TR.PathSpace.Taming

/-!
# Twisted classes of the windings

The induction over the wound circles carries this statement: with the first `s` circles wound
`N` times for a large `N`, all small translates have, at generic paths of any data, exactly two
twisted classes on the part of each torsion generator, and so at paths as near the complex
structure as wanted with any property that is generic for every data: near it the small
triangles of the induction are counted, with the data of their triples.

## Main definitions

* `FloerTheory.TorsionNonvanishing.HoldsNearComplexStructure`: a property met near the complex
  structure by paths with any property that is generic for every data.
* `FloerTheory.TorsionNonvanishing.IsFlatTranslate δ h`: periodic heights of `C¹` size at most `δ`.
* `FloerTheory.TorsionNonvanishing.WindFrame.HasTwistedLines`: the statement.
-/

open scoped Manifold ContDiff Topology Real
open Set Function HeegaardFloer Manifold3 FloerAnalysis
open FloerTheory.AbsoluteGrading (IsTorsionAt)

noncomputable section

namespace FloerTheory.TorsionNonvanishing

/-- The property holds at some path as near the complex structure as wanted with any given
property that is generic for every data. -/
def HoldsNearComplexStructure {D : PointedDiagram} (A : AnalyticData D)
    (Q : (ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x) → Prop) : Prop :=
  ∀ P : (ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x) → Prop,
    (∀ A' : AnalyticData D, A'.HoldsForGenericPath P) →
      ∀ O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace D.Surface D.d)),
        ∃ J ∈ O, A.IsPath J ∧ P J ∧ Q J

/-- Two properties that hold at generic paths hold together there. -/
theorem holdsForGenericPath_both {D : PointedDiagram} {A : AnalyticData D}
    {P Q : (ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x) → Prop}
    (hP : A.HoldsForGenericPath P) (hQ : A.HoldsForGenericPath Q) :
    A.HoldsForGenericPath fun J => P J ∧ Q J := by
  obtain ⟨G, hG, hd, h⟩ := A.toNearlySymmetricData.holdsForGenericPath_forall
    (P := fun b : Bool => cond b P Q) (Bool.forall_bool.2 ⟨hQ, hP⟩)
  exact ⟨G, hG, hd, fun J hJ => ⟨h J hJ true, h J hJ false⟩⟩

/-- What holds at generic paths holds near the complex structure. -/
theorem holdsNearComplexStructure_of_generic {D : PointedDiagram} {A : AnalyticData D}
    {Q : (ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x) → Prop}
    (hQ : A.HoldsForGenericPath Q) : HoldsNearComplexStructure A Q := fun _ hP _ hO =>
  A.toNearlySymmetricData.exists_generic_near_complexStructure
    (holdsForGenericPath_both (hP A) hQ) hO

/-- The heights are smooth, periodic, and within `δ` of zero with their derivatives. -/
def IsFlatTranslate {d : ℕ} (δ : ℝ) (h : Fin d → ℝ → ℝ) : Prop :=
  ∀ j, ContDiff ℝ ∞ (h j) ∧ Periodic (h j) (2 * π) ∧ ∀ r, |h j r| ≤ δ ∧ |deriv (h j) r| ≤ δ

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [Nonempty X]
  {d k : ℕ}

/-- **Two twisted classes on each torsion part** of the windings of the first `s` circles, for all
large numbers of turns and all small translates, near the complex structure. -/
def WindFrame.HasTwistedLines (F : WindFrame X d k) (hd : 0 < d) {s : ℕ} (hs : s ≤ k) : Prop :=
  ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∃ δ : ℝ, 0 < δ ∧ ∀ h : Fin d → ℝ → ℝ, IsFlatTranslate δ h →
    ∀ (hh : F.IsSmallTranslate (-(N : ℤ)) h)
      (hA : IsPreconnected (circleSet (F.family (firstIndices k s) (-(N : ℤ)) h))ᶜ)
      (hz : F.z ∉ circleSet F.lower ∪ circleSet (F.family (firstIndices k s) (-(N : ℤ)) h))
      (Δ : AnalyticData (hh.diagram hd (firstIndices k s) hA F.z hz)),
      HoldsNearComplexStructure Δ fun (J : ℝ → ∀ y : SymmetricProductSpace X d,
          TangentSpace 𝓘(ℝ, Fin d → ℂ) y →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) y) =>
        ∀ x, IsTorsionAt (hh.diagram hd _ hA F.z hz) x →
        let G : Set (Degeneration.Gen F.lower (F.family (firstIndices k s) (-(N : ℤ)) h)) :=
          part (hh.diagram hd (firstIndices k s) hA F.z hz) x
        ∀ [Fintype G], HasTwoClasses (twistedMatrix (S := X) F.lower
          (F.family (firstIndices k s) (-(N : ℤ)) h) (F.twistPoints hs) J (turnUnits s) G)

end FloerTheory.TorsionNonvanishing

end
