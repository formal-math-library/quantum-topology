import Canon.Diagram.Presents
import Canon.Lemmas.Diagram.Presents
import Canon.Lemmas.Khovanov.FrontBound.OfPlane
import Canon.Lemmas.Khovanov.FrontBound.Vanishing
import Canon.Lemmas.Legendrian.FrontDiagram

/-!
# Khovanov homology of a Legendrian link with a generic front

A Legendrian link with a generic front has an oriented code whose writhe is the signed count of
the double points of the front and whose Khovanov homology vanishes in the diagonals below this
writhe minus half the number of cusps.

## Main result

* `Knot.Link.exists_isDiagramOf_subsingleton_homology_of_front`.
-/

open scoped Manifold ContDiff
open Diagram (SameParam)
open Set

noncomputable section

namespace Knot.Link

/-- **Ng's vanishing for a generic front.**  A Legendrian link with a generic front has a code
whose writhe is the sum of the signs `ζ` of the double points of the front, and whose Khovanov
homology vanishes where `j - i` is less than the writhe minus half the number of cusps. -/
theorem exists_isDiagramOf_subsingleton_homology_of_front {n : ℕ}
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (hleg : ∀ i t, deriv (L i) t 2 = L i t 1 * deriv (L i) t 0)
    (hcusp : ∀ i t, deriv (L i) t 0 = 0 → deriv (fun u => deriv (L i) u 0) t ≠ 0)
    (hdouble : ∀ i j s t, L i s 0 = L j t 0 → L i s 2 = L j t 2 → ¬ SameParam i j s t →
      deriv (L i) s 0 ≠ 0)
    (htriple : ∀ i j k s t u, L i s 0 = L j t 0 → L i s 2 = L j t 2 → L j t 0 = L k u 0 →
      L j t 2 = L k u 2 → SameParam i j s t ∨ SameParam j k t u ∨ SameParam i k s u)
    (ζ : EuclideanSpace ℝ (Fin 2) → ℤ)
    (hζ : ∀ i j s t, L i s 0 = L j t 0 → L i s 2 = L j t 2 → ¬ SameParam i j s t →
      ζ !₂[L i s 0, L i s 2] = if 0 < deriv (L i) s 0 * deriv (L j) t 0 then 1 else -1) :
    ∃ (P : Diagram.PD) (o : P.Orientation), P.IsDiagramOf o L ∧
      P.writhe o = ∑ᶠ p ∈ {p | ∃ i j s t, !₂[L i s 0, L i s 2] = p ∧ !₂[L j t 0, L j t 2] = p ∧
        ¬ SameParam i j s t}, ζ p ∧
      ∀ (R : Type*) [CommRing R] (i j : ℤ), 2 * (j - i) < 2 * P.writhe o -
          ({q : Fin n × ℝ | q.2 ∈ Ico 0 (2 * Real.pi) ∧ deriv (L q.1) q.2 0 = 0}.ncard : ℤ) →
        Subsingleton (KhovanovB.homology R P o i j) := by
  obtain ⟨D, f, hD, -, hDd, hcross, hf, hsign⟩ :=
    exists_frontDiagram hleg hcusp hdouble htriple
  obtain ⟨P, o, F, hP, hF⟩ := D.exists_presents_frontData
    (fun i t h => by
      simp only [hDd] at h ⊢
      exact hcusp i t h)
    (fun i j s t h hne => by
      rw [hDd, hDd]
      exact hcross i j s t h hne)
  refine ⟨P, o, ⟨D, hP, hD⟩, ?_, fun R _ i j hij => ?_⟩
  · rw [hP.writhe_eq, Diagram.PlaneDiagram.writhe]
    refine (finsum_mem_eq_of_bijOn f hf fun p hp => ?_).symm
    obtain ⟨i, j, s, t, hi, hj, hne⟩ := hp
    subst hi
    have hx : L i s 0 = L j t 0 := by
      simpa using (congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) hj).symm
    have hz : L i s 2 = L j t 2 := by
      simpa using (congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) hj).symm
    rw [hζ i j s t hx hz hne, hsign i j s t hx hz hne]
  · have hw : P.writhe o =
        ((Finset.univ.filter fun c : Fin P.numCrossings => P.sign o c = 1).card : ℤ) -
          (Finset.univ.filter fun c : Fin P.numCrossings => P.sign o c = -1).card := by
      rw [Diagram.PD.writhe, Finset.sum_congr rfl fun c _ => show P.sign o c =
        (if P.sign o c = 1 then 1 else 0) - (if P.sign o c = -1 then 1 else 0) by
          unfold Diagram.PD.sign
          split_ifs <;> simp_all,
        Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole]
    simp only [hDd] at hF
    rw [hw] at hij
    unfold KhovanovB.homology
    refine F.subsingleton_bracketHomology R _ _ ?_
    rw [hF]
    push_cast
    linarith

end Knot.Link
