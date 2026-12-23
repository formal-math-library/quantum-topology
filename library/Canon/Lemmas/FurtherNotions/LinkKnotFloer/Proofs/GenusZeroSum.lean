/-
Lemmas only: the Euler sum of a diagram of a knot without circles.
-/
import Canon.Lemmas.FurtherNotions.LinkKnotFloer.OneGenerator
import Canon.Lemmas.FurtherNotions.LinkKnotFloer.Proofs.EulerSum
import Canon.Lemmas.FurtherNotions.LinkKnotFloer.Proofs.GenusZeroDiagram
import Canon.Lemmas.FurtherNotions.LinkKnotFloer.Proofs.SignedSquare

/-!
# Diagrams without circles

A diagram of a knot without circles has one generator, so its Euler sum is one when the gradings are
counted from the top.  The knot has a diagram of genus one with one generator too, so that the Euler
sum of every reference diagram is a power of the variable up to sign.

## Main results

* `FurtherNotions.LinkKnotFloer.holdsForGenericPath_eulerSum_of_hasEulerSum`: the Euler sum of all
  diagrams.
-/

open Set Finsupp HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.LinkKnotFloer

variable {Y : Type} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} {D : AnalyticDiagram o} {z : D.Surface}
  {K : Knot.Link (𝓡 3) Y 1}
  (hK : Manifold3.IsKnotDiagram D.genus 1 D.lowerBody D.upperBody
    (fun i => D.inclusion ∘ D.lower i) (fun i => D.inclusion ∘ D.upper i)
    (fun _ => D.inclusion D.basepoint) (fun _ => D.inclusion z) K)

include hK in
/-- **The Euler sum of a diagram of a knot**, with or without circles.  On every admissible diagram,
for a generic path and gradings counted from the top, the signed count of the generators is the
Euler sum of a reference diagram, up to a power of the variable, and it is symmetric. -/
theorem holdsForGenericPath_eulerSum_of_hasEulerSum [CompactSpace Y] [ConnectedSpace Y]
    {P : PointedDiagram} {p : P.Surface} (hP : IsReference o K P p) (hk : P.k = 1)
    (hp : p ∈ offCurves (range ∘ P.lower) (range ∘ P.upper)) {χ : LaurentPolynomial ℤ}
    (hχ : HasEulerSum P {p} χ) (hD : D.IsAdmissible) :
    D.HoldsForGenericPath fun J => ∀ M A : D.Generator → ℤ,
      IsKnotFilteredComplex.IsRelativeGrading SymmetricProductSpace.mk (range ∘ D.lower)
        (range ∘ D.upper) D.basepoint z M A →
      IsGreatest (classDegrees (hatAt D J D.basepoint) M) 0 →
      IsGreatest (classDegrees (hatAt D J z) fun x => M x - 2 * A x) 0 →
      (∃ k, IsKnotFilteredComplex.eulerSum M A = LaurentPolynomial.T k * χ) ∧
      LaurentPolynomial.invert (IsKnotFilteredComplex.eulerSum M A) =
        IsKnotFilteredComplex.eulerSum M A := by
  rcases Nat.eq_zero_or_pos D.genus with hg | hg
  swap
  · exact holdsForGenericPath_eulerSum hK hP hk hp hχ (by omega) hD
  -- the Euler sum of the reference, from a diagram with one generator
  obtain ⟨k, hk⟩ : ∃ k, 1 = LaurentPolynomial.T k * χ := by
    obtain ⟨𝒟, htop⟩ := hχ
    obtain ⟨E, y, hkE, hE, hadm, hsub⟩ := exists_isKnotDiagramOf_subsingleton hK hg
    obtain ⟨𝒟'⟩ := BDC.moveInputs.nonempty_data E
    obtain ⟨Q, Q', hQ, hQ', he⟩ := (hP.areEquivalentForAllData hkE hE hadm).2 𝒟 𝒟'
    obtain ⟨J₀, ⟨M₀, A₀, h₀, hc, k₀, rfl⟩, hJ₀⟩ := BDC.moveInputs.meet P 𝒟 _ Q htop hQ
    obtain ⟨J₁, hJ₁, -⟩ := BDC.moveInputs.meet E 𝒟' Q' Q' hQ' hQ'
    obtain ⟨-, -, hall⟩ := (he J₀ J₁ hJ₀ hJ₁).2.1 hP.isFiltered.2
    obtain ⟨B, -, he⟩ := hall A₀ (isLevel_of_isBigraded h₀ hk hp)
    have := P.finite_generator
    obtain ⟨k, hk'⟩ := exists_eq_eulerSum_of_subsingleton he (exists_hasDegreeDifference h₀)
      (fun x y m => sub_eq_of_isBigraded h₀) hc
    refine ⟨k - k₀, ?_⟩
    rw [hk', Int.negOnePow_zero, Units.val_one, one_smul, ← mul_assoc, ← LaurentPolynomial.T_add,
      sub_add_cancel]
  have := subsingleton_generator hg
  refine ⟨univ, isOpen_univ, mem_univ _, univ, .univ, dense_univ, fun J _ M A _ hw hz => ?_⟩
  obtain ⟨x, hx⟩ := exists_eq_of_mem_classDegrees hw.1
  obtain ⟨y, hy⟩ := exists_eq_of_mem_classDegrees hz.1
  have : Unique D.Generator := uniqueOfSubsingleton x
  have hsum : IsKnotFilteredComplex.eulerSum M A = 1 := by
    rw [IsKnotFilteredComplex.eulerSum, finsum_unique, Subsingleton.elim default x, hx]
    rw [Subsingleton.elim y x, hx] at hy
    rw [show A x = 0 by omega]
    simp
  rw [hsum]
  exact ⟨⟨k, hk⟩, map_one _⟩

end FurtherNotions.LinkKnotFloer

end
