/-
Lemmas only: the homology of a knot read on one of its diagrams.
-/
import Canon.Lemmas.FurtherNotions.LinkKnotFloer.Proofs.GenusZeroSum
import Canon.FurtherNotions.KnotFloer.LinkHatHomology

/-!
# The Euler characteristic of the homology of a knot

The hat knot Floer homology of a knot, counted from the top, is read on some diagram of the knot.
It is finitely generated, and its graded Euler characteristic is symmetric and is the signed count
of the generators of every reference diagram, up to a power of the variable.

## Main results

* `FurtherNotions.LinkKnotFloer.gradedEulerChar_of_isReadOn`.
-/

open Set HeegaardFloer FloerAnalysis Module FurtherNotions.KnotFloer
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.LinkKnotFloer

/-- Isomorphic bigraded modules have the same Euler characteristic. -/
theorem gradedEulerChar_congr {R : Type*} [CommRing R] {H H' : ℤ → ℤ → ModuleCat R}
    (h : ∀ e i, Nonempty (H e i ≃ₗ[R] H' e i)) :
    gradedEulerChar R (fun e i => H e i) = gradedEulerChar R fun e i => H' e i :=
  finsum_congr fun p => by rw [(h p.1 p.2).some.finrank_eq]

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [ConnectedSpace Y] {o : Manifold.Orientation (𝓡 3) Y}
  {K : Knot.Link (𝓡 3) Y 1}

/-- **The Euler characteristic of the homology of a knot.** -/
theorem gradedEulerChar_of_isReadOn {P : PointedDiagram} {p : P.Surface} (hP : IsReference o K P p)
    (hk : P.k = 1) (hp : p ∈ offCurves (range ∘ P.lower) (range ∘ P.upper))
    {χ : LaurentPolynomial ℤ} (hχ : HasEulerSum P {p} χ) {R : Type} [CommRing R] [IsDomain R]
    [IsNoetherianRing R] {H : ℤ → ℤ → ModuleCat.{0} R} (h : IsLinkHatHomology.IsReadOn R o K H) :
    (∀ e i, Module.Finite R (H e i)) ∧ {q : ℤ × ℤ | Nontrivial (H q.1 q.2)}.Finite ∧
      (∃ k, gradedEulerChar R (fun e i => H e i) = LaurentPolynomial.T k * χ) ∧
      LaurentPolynomial.invert (gradedEulerChar R fun e i => H e i) =
        gradedEulerChar R fun e i => H e i := by
  obtain ⟨D, z, or, hD, hK, hgen⟩ := h
  obtain ⟨J, ⟨hJ, hpiece⟩, -, M, A, ⟨hrel, hw, hz⟩, hH⟩ :=
    AnalyticBridge.exists_of_holdsForGenericPath (AnalyticDiagram.holdsForGenericPath_and
      (AnalyticDiagram.holdsForGenericPath_and
        (holdsForGenericPath_eulerSum_of_hasEulerSum hK hP hk hp hχ hD)
        (holdsForGenericPath_piece hD (notMem_of_isKnotDiagram hK))) hgen)
  obtain ⟨⟨k, hk⟩, hinv⟩ := hJ M A hrel hw hz
  obtain ⟨hfin, hfin', hχ⟩ := hpiece M A hrel or R
  refine ⟨fun e i => ?_, hfin'.subset fun q hq => ?_, ?_⟩
  · exact (Module.Finite.equiv_iff (hH e i).some).2 (hfin e i)
  · exact ((hH q.1 q.2).some.toEquiv.nontrivial_congr).1 hq
  · rw [gradedEulerChar_congr hH]
    exact ⟨⟨k, hχ.trans hk⟩, (congrArg _ hχ).trans (hinv.trans hχ.symm)⟩

end FurtherNotions.LinkKnotFloer

end
