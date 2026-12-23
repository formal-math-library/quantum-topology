/-
Lemmas only: a generator of highest degree that is a signed cycle, for analytic data.
-/
import Canon.Lemmas.FloerTheory.Invariance.Differences.Proofs.MatchingData
import Canon.Lemmas.FloerTheory.Invariance.ModTwo.Proofs.SignedCountReduction
import Canon.Lemmas.Links2.Proofs.FloerAnalysis.RegularLevel
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.SignedTopCorner
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Proofs.CarriedSigns

/-!
# Corners of signed triangles

At a regular path of analytic data the signed counts of the discs of a pair of families reduce to
the counts modulo two.  So a generator of highest degree from which no signed discs lead represents
a top class over the integers.

## Main results

* `FurtherProofs.ContactClass.isIntegralTopGenerator_of_isPlusRegular`: the generator.
-/

open Set HeegaardFloer FloerAnalysis FloerAnalysis.Degeneration FloerAnalysis.FlavourLevels
  FloerTheory FloerTheory.Differences
open FarFloer.ContactIndependence (IsIntegralTopGenerator)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.ContactClass

variable {P : PointedDiagram} {A : AnalyticData P}
  {o : CoherentOrientation {J | A.IsPath J} (torus (range ∘ P.lower)) (torus (range ∘ P.upper))}
  {J : EndomorphismPath 𝓘(ℝ, Fin P.d → ℂ) (SymmetricProductSpace P.Surface P.d)}

/-- **The top class over the integers from one generator** of highest degree that is a cycle, at a
regular path of analytic data. -/
theorem isIntegralTopGenerator_of_isPlusRegular (hk : P.k = 1) (hJ : IsPlusRegular A J)
    (m : Fin P.k) (h : HasDomainAntichain P univ) {x : P.Generator}
    (ht : ∀ y, IsTorsionGenerator (range ∘ P.lower) (range ∘ P.upper) (P.w m) y)
    (htop : ∀ y : P.Generator, ∃ (φ : WhitneyClass (torus (range ∘ P.lower))
        (torus (range ∘ P.upper)) x.1 y.1) (μ : ℤ), IsMaslovIndex (range ∘ P.lower)
          (range ∘ P.upper) φ μ ∧ IsWFree (range ∘ P.lower) (range ∘ P.upper) P.w φ ∧ 0 ≤ μ)
    (hcyc : ∀ (y : P.Generator) n, DiscLevels.weightCount (fun _ _ t : _ => t.1.1)
      (fun a b (t : Disc P.lower P.upper J a b) => o.diskSign (x := a) (y := b) J t.1.1 t.2.1)
      (P.w m) x y n = 0)
    (hθ : ∃ θ, IsTopGenerator (range ∘ P.lower) (range ∘ P.upper) (P.w m) J θ) :
    IsIntegralTopGenerator (range ∘ P.lower) (range ∘ P.upper) (P.w m) A.marked
      (V := A.nearDiagonal) (g := A.metric) o J (Finsupp.single (x, ⟨0, mem_Iic.2 le_rfl⟩) 1) := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  have := P.finite_generator
  obtain ⟨õ, hõ⟩ := exists_tamedExtension o
  obtain ⟨l, w, hw⟩ := A.exists_range_eq_marked
  have hcount := fun (y y' : P.Generator) (n : ℤ) => count_eq_weightCount o hJ.1 m y y' n
    (A.finite_levelDisc (by norm_num) ENNReal.ofNat_ne_top hJ.1 hJ.2 hk m hw h (mem_univ y)
      (mem_univ y') n)
  have htamed : ∀ (y y' : P.Generator) (n : ℤ), DiscLevels.weightCount
      (fun _ _ t : _ => t.1.1) (fun a b (t : Disc P.lower P.upper J a b) =>
        o.diskSign (x := a) (y := b) J t.1.1 t.2.1) (P.w m) y y' n =
      tamedCount õ m J univ ⟨y, mem_univ y⟩ ⟨y', mem_univ y'⟩ n := fun y y' n =>
    finsum_congr fun t => (FarFloer.Signs.diskSign_eq_of_sign_eq (o := o) (o' := õ) hJ.1
      (FarFloer.Signs.isTamedPath_of_isPath hJ.1) (fun r b hr hb => hõ _ _ r b hJ.1 hr hb) _).symm
  obtain ⟨θ, hθ⟩ := hθ
  refine isIntegralTopGenerator_single (Published2.Links.FloerAnalysis.isRegularPath_iff.2 hJ) ht
    (fun y => ?_) (fun y n => (hcount x y n).trans (hcyc y n))
    (fun y y' n => (congrArg Int.cast ((hcount y y' n).trans (htamed y y' n))).trans
      (ModTwo.intCast_tamedCount hk hJ h õ m ⟨y, mem_univ y⟩ ⟨y', mem_univ y'⟩ n)) hθ
  obtain ⟨φ, μ, hμ, hw, h0⟩ := htop y
  exact ⟨φ, μ, hμ, (hw m 0).2 rfl, h0⟩

end FurtherProofs.ContactClass

end
