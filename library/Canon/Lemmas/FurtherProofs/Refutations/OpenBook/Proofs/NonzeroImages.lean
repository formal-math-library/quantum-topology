/-
Lemmas only: the triangle maps are not zero at the cycles that generate the plus homology.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Proofs.TurnedMap
import Canon.Lemmas.FurtherProofs.Refutations.OpenBook.Proofs.PlusCycles

/-!
# Cycles with a nonzero image

Let the last two of three families of circles be in subordinate position with one meridian, and let
the triple have a product that is not zero.  Then the triangle map with a top generator in the
corner takes every hat cycle that generates the plus homology to a cycle that is no boundary.

## Main results

* `FurtherProofs.OpenBook.IsPlusCycle.apply_notMem_range`: the statement above.
-/

open Set HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality FurtherProofs.FloerNaturality
open FurtherProofs.ContactClass HeegaardFloer.PolynomialHomology
open ContactCurves.CobordismReduction
open FurtherTheory.FloerNaturality.Associativity (discs)
open FloerTheory.TriangleEdges (cornerSum)
open FloerAnalysis.FlavourLevels (IsClassClosed restrictCoeff)
open scoped ENNReal

noncomputable section

namespace FurtherProofs.OpenBook

variable {N : ℕ} {D : MultiDiagram N} {m : Fin D.k} {i j l : Fin N}

/-- **The image of a cycle that generates the plus homology** is no boundary, when some product of
the triple is not zero. -/
theorem IsPlusCycle.apply_notMem_range [Fact (1 ≤ (3 : ℝ≥0∞))] {Δ : MultiAnalyticData D}
    (hk : D.k = 1) (hD : D.IsAdmissible) {hij : i ≠ j} {hjl : j ≠ l} {hil : i ≠ l}
    (hs : HasSubordinatePosition (D.curve j) (D.curve l) (D.w m) 1) {S : Set (D.Generator i j)}
    (hS : IsClassClosed (D.pair i j hij) S) (h : HasNonzeroProduct D i j l S) {P R : D.PathOn}
    (hP : Δ.IsRegularPath 3 i j hij P) (hR : Δ.IsRegularPath 3 i l hil R)
    {φ : (S × Flavour.hat.levels →₀ ZMod 2) →ₗ[ZMod 2]
      (↥(univ : Set (D.Generator i l)) × Flavour.hat.levels →₀ ZMod 2)}
    (hφ : IsUpperMap Δ m .hat hjl P R φ) {x : S × Flavour.hat.levels →₀ ZMod 2}
    (hx : IsPlusCycle hij m S P x) :
    φ x ∉ LinearMap.range (pathDifferential m .hat (univ : Set (D.Generator i l)) R) := by
  have := (D.pair i j hij).finite_generator
  have := (D.pair i l hil).finite_generator
  have : Finite S := Finite.of_injective (fun x : S => (x : D.Generator i j)) Subtype.val_injective
  have hhat : (-1 : ℤ) ∉ Flavour.hat.levels := fun h =>
    absurd (show (-1 : ℤ) = 0 from h) (by norm_num)
  have hplus : (-1 : ℤ) ∉ Flavour.plus.levels := fun h =>
    absurd (show (0 : ℤ) ≤ -1 from h) (by norm_num)
  have H := fun {f : Flavour} (hf : (-1 : ℤ) ∉ f.levels) =>
    isProductSetting_of_isAdmissible hk hD m hij hjl hil hS hf
  obtain ⟨e, he, hne⟩ := h.exists_apply_notMem_range hk hD m hs hS hP hR hφ
  obtain ⟨Q, θ, c, hQ, hθ, hc, rfl⟩ := id hφ
  have hφ' : IsUpperMap Δ m .plus hjl P R (levelMap _ Flavour.plus.levels) :=
    ⟨Q, θ, c, hQ, hθ, hc, rfl⟩
  have hneg := ((hc.hasProductFlavour (H hplus)).cornerSum (torsionPart m θ)).neg
  have h₀ := (hφ.areHomotopicAt (H hhat) hP hR hφ).1
  have h₁ := (hφ'.areHomotopicAt (H hplus) hP hR hφ').1
  obtain ⟨g, hg⟩ := exists_inducesOnHomology h₀.2 h₀.1
  have key := apply_ne_zero_of_isHomogeneousGenerator (fun x y n hn => if_pos hn)
    ((H hplus).fst.pathDifferential_comp hk m hP).1
    (fun x y => ((H hplus).top.inputs (m := m) hk hR).convolve_eq_zero (D.isCurveFamily_curve i)
      (D.isCurveFamily_curve l) (D.transverse i l hil) x y 1)
    (fun x y => congrFun (congrFun (congrFun (convolve_eq_of_comp_plus
        (fun x y n hn => if_pos hn) (fun x y n hn => if_pos hn) hneg h₁.2) x) y) 1) hg
    ⟨e, he, hne⟩ hx.isHomogeneousGenerator
  refine fun hr => key ?_
  obtain ⟨hfx, h⟩ := hg.2.2 x ((mem_stableCycles (commute_lowerLevel_hat _)).2 hx.cycle)
  exact h.trans ((cycleClass_eq_zero (commute_lowerLevel_hat _)
    (hv := (mem_stableCycles (commute_lowerLevel_hat _)).1 hfx)).2 hr)

end FurtherProofs.OpenBook

end

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
