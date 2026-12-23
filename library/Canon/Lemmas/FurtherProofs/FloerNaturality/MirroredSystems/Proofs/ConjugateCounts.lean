/-
The counts of discs on the conjugate surface.
-/
import Canon.Lemmas.FloerAnalysis.Flavours.DiscCounts
import Canon.Lemmas.FloerAnalysis.MINUS.Proofs.Parity.DiagramSystems
import Canon.Lemmas.HeegaardFloer.Conjugation.Continuation
import Canon.Lemmas.HeegaardFloer.Conjugation.ContinuationModuli
import Canon.Lemmas.FurtherProofs.FloerNaturality.MirroredSystems.Proofs.ConjugateCurves

/-!
# Counts on the conjugate surface

The discs of a pointed diagram and those of the diagram on the conjugate surface, with the two
families exchanged, correspond by conjugation.  So their numbers agree, for the differentials and
for the continuation maps.

## Main results

* `FurtherProofs.FloerNaturality.count_conjStructures`: the discs of index one.
* `FurtherProofs.FloerNaturality.continuationCount_conjStructures`: the strips of index zero.
-/

open Set Function HeegaardFloer HeegaardFloer.Conjugation FloerAnalysis
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {D : PointedDiagram} {A : AnalyticData D} {J : D.target.Path D.d}

/-- **The discs of index one** of each multiplicity are as many on the conjugate surface. -/
theorem count_conjStructures (hJ : A.IsPath J) (m : Fin D.k) (x y : D.Generator) (n : ℤ) :
    DiscLevels.count (conjDiagram D).lower (conjDiagram D).upper ((conjDiagram D).w m)
        (conjStructures J :) (conjPoint D.lower D.upper x) (conjPoint D.lower D.upper y) n =
      DiscLevels.count D.lower D.upper (D.w m) J x y n :=
  levelCount_symHomeomorph (isConjugateCurves_conjDiagram D) (D.w m) hJ.1
    (isAlmostComplexPath_conjPath _ hJ.1)
    (intertwinesConjugateFamily_conjFamily isAntiBiholomorphic_toConj (fun s _ => J s) 0) x.1 y.1 n

/-- A family over the strip that is not smooth has no strips. -/
theorem continuationCount_eq_zero {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {d : ℕ} {a b : Fin d → Set S} {z : S}
    {K : StripFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    (hK : ¬IsAlmostComplexFamily 𝓘(ℝ, Fin d → ℂ) K) (x y : SymmetricProductSpace S d) (n : ℤ) :
    continuationCount a b z K x y n = 0 := by
  unfold continuationCount
  rw [eq_empty_of_forall_notMem (s := {u | _}) ?_, ncard_empty, Nat.cast_zero]
  rintro _ ⟨_, _, _, h⟩
  exact hK h.1

/-- **The strips of index zero** of each multiplicity are as many on the conjugate surface. -/
theorem continuationCount_conjStructures (K : ℝ → D.target.Path D.d) (m : Fin D.k)
    (x y : D.Generator) (n : ℤ) :
    continuationCount (range ∘ (conjDiagram D).lower) (range ∘ (conjDiagram D).upper)
        ((conjDiagram D).w m) (fun s t => (conjStructures (K t) :) s)
        (conjPoint D.lower D.upper x).1 (conjPoint D.lower D.upper y).1 n =
      continuationCount (range ∘ D.lower) (range ∘ D.upper) (D.w m) (fun s t => K t s) x.1 y.1
        n := by
  have hh := isAntiBiholomorphic_toConj (S := D.Surface)
  by_cases hK : IsAlmostComplexFamily 𝓘(ℝ, Fin D.d → ℂ) fun s t => K t s
  · exact continuationCount_symHomeomorph (isConjugateCurves_conjDiagram D) (D.w m) hK
      (isAlmostComplexFamily_conjFamily hh hK) (intertwinesConjugateFamily_conjFamily hh _) x.1 y.1
      n
  · refine (continuationCount_eq_zero (fun h => hK ?_) _ _ n).trans
      (continuationCount_eq_zero hK _ _ n).symm
    rw [← conjFamily_symm_conjFamily hh fun s t => K t s]
    exact isAlmostComplexFamily_conjFamily hh.symm h

end FurtherProofs.FloerNaturality
