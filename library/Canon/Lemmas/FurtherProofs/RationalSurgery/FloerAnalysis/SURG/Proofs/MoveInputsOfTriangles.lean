/-
Invariance along moves from the theorem on triangles.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.HS.Proofs.Invariance
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.INV.Proofs.MoveInputs

/-!
# Invariance along moves from triangles

The linearised equations at triangles are Fredholm with the indices of the classes, so the theorem
on triangles alone gives isotopy and handleslide invariance.

## Main results

* `FloerAnalysis.Surgery.moveInputs_of_triangles`: the invariance along moves.
-/

noncomputable section

open Set Function Module HeegaardFloer
open scoped Manifold ContDiff ENNReal

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Surgery

open _root_.FloerAnalysis

/-- The linearised equations at the triangles of nearly symmetric paths are Fredholm with the
indices of the classes. -/
theorem fredholm_triangle {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤) {n : ℕ}
    (M : MultiDiagram n) (Δ : MultiAnalyticData M) (i j l : Fin n) (hij : i ≠ j) (hjl : j ≠ l)
    (hil : i ≠ l) :
    HasTriangleFredholm (range ∘ M.curve i) (range ∘ M.curve j) (range ∘ M.curve l)
        Δ.marked Δ.nearDiagonal Δ.metric (complexStructurePath _) (complexStructurePath _)
        (complexStructurePath _) 1 p ∧
      HasTriangleFredholmIndex (range ∘ M.curve i) (range ∘ M.curve j) (range ∘ M.curve l)
        Δ.marked Δ.nearDiagonal Δ.metric (complexStructurePath _) (complexStructurePath _)
        (complexStructurePath _) 1 p :=
  have hJ := Δ.isNearlySymmetricPathFor_complexStructurePath
  ⟨Δ.hasTriangleFredholm hij hjl hil hJ hJ hJ hp hp' 1,
    Δ.hasTriangleFredholmIndex hij hjl hil hJ hJ hJ hp hp' 1⟩

private theorem two_lt_three : (2 : ℝ≥0∞) < 3 := by norm_num

private instance factOneLeThree : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩

/-- **Invariance along moves from triangles**: triangles give isotopies and handleslides. -/
theorem moveInputs_of_triangles
    (htri : ∀ (M : MultiDiagram 4) (Δ : MultiAnalyticData M) (z : Finset M.Surface),
      M.IsAdmissible → (∀ q ∈ z, q ∉ ⋃ i, ⋃ c, range (M.curve i c)) →
      (∀ φ, M.IsMultiPeriodicDomain φ → ∑ q ∈ z, φ q = 0) →
      Δ.HoldsForGenericPaths fun J =>
        Δ.HoldsForGenericTriangleFamilies J fun L _ => HS.TriangleFacts M z J L) :
    BP.MoveInputs :=
  INV.moveInputs_of_isotopy_of_handleslide
    (Isotopy.areEquivalent_of_triangles_and_models htri
      (Isotopy.hasBandModels_of_fredholm two_lt_three ENNReal.ofNat_ne_top fun M =>
        fredholm_triangle two_lt_three ENNReal.ofNat_ne_top M))
    fun D D' z z' hz hD hD' h =>
      HS.areEquivalent_of_triangles two_lt_three ENNReal.ofNat_ne_top
        (fun M => fredholm_triangle two_lt_three ENNReal.ofNat_ne_top M) htri D D' z z' hz hD hD' h

end FurtherProofs.RationalSurgery.FloerAnalysis.Surgery

end
