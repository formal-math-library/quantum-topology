/-
A regular joining family makes the minus complexes of its ends equivalent up to shifts.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Continuation.Joining
import Canon.Lemmas.FloerAnalysis.MINUS.DifferentialLaws
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.RelativeGradings

/-!
# Continuation for relative gradings

On a valid doubly pointed diagram any two generators are joined by a class, so two relative
gradings differ by constants.  Hence the continuation map of a regular joining family gives an
equivalence up to shifts of the minus complexes of its two ends, when their squares vanish.

## Main results

* `FloerAnalysis.MinusContinuation.IsRegularJoining.areRelativelyEquivalent`: the equivalence.
-/

open Filter Set Topology Metric
open HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis

open _root_.FloerAnalysis
open FurtherProofs.RationalSurgery

namespace DoublyPointed

variable {P : DoublyPointed}

/-- The minus complex of a path of structures is filtered for every relative grading, when its
discs of index one are finitely many and its square vanishes. -/
theorem IsRelativeGrading.isFilteredComplex {M : P.D.Generator → ℤ}
    {L : P.D.Generator → Fin 1 → ℚ} (h : P.IsRelativeGrading M L)
    (hz : P.z ∈ offCurves (range ∘ P.D.lower) (range ∘ P.D.upper)) (A : AnalyticData P.D)
    {J : P.Path} (hJ : A.IsPath J)
    (hfin : ∀ x y : P.D.Generator, Finite (MinusDifferential.IndexOneDiscs
      SymmetricProductSpace.mk (range ∘ P.D.lower) (range ∘ P.D.upper) J x.1 y.1))
    (hsq : P.differential J ∘ₗ P.differential J = 0) :
    Grid.IsFilteredComplex (fun i : Fin 1 => Pi.single i (1 : ℚ)) (maslovPiece M)
      (alexanderLevel id L) (P.differential J) := by
  have : Finite ↥(torus.model SymmetricProductSpace.mk (range ∘ P.D.lower) ∩
      torus.model SymmetricProductSpace.mk (range ∘ P.D.upper)) := P.D.finite_generator
  refine MinusDifferential.isFilteredComplex (w := fun _ : Fin 1 => P.D.w P.m)
    (z := fun _ : Fin 1 => P.z) id M L hfin h.1 h.2 ?_ hsq
  rintro x y φ ⟨-, u, hu, -⟩ -
  obtain ⟨hpa, hpb⟩ := notMem_of_mem_offCurves
    (a := range ∘ P.D.lower) (b := range ∘ P.D.upper) (p := P.z) hz
  obtain ⟨m, hm⟩ := CLS.exists_hasClassMultiplicity hpa hpb φ
  exact ⟨m, GLUA.isClassMultiplicity_nonneg A.toNearlySymmetricData hJ hu hz hm, hm⟩

end DoublyPointed

namespace MinusContinuation.IsRegularJoining

open _root_.FloerAnalysis.MinusContinuation

variable {P : DoublyPointed} {A : AnalyticData P.D} {K : ℝ → P.Path} {J₀ J₁ : P.Path} {W : Type*}
  [MetricSpace W] {e : SymmetricProductSpace P.D.Surface P.D.d → W}

/-- **Continuation up to shifts.**  The minus complexes at the two ends of a regular joining
family on a valid diagram are equivalent up to shifts when their squares vanish. -/
theorem areRelativelyEquivalent (H : IsRegularJoining A K J₀ J₁ e) (he : IsEmbedding e)
    (hP : P.IsValid) (hsq₀ : P.differential J₀ ∘ₗ P.differential J₀ = 0)
    (hsq₁ : P.differential J₁ ∘ₗ P.differential J₁ = 0) :
    P.AreRelativelyEquivalent J₀ P J₁ := by
  intro M L hML M' L' hML'
  obtain ⟨a, b, ha, hb⟩ := hML'.exists_eq_shift hP hML
  refine ⟨a, b, ?_⟩
  rw [← ha, ← hb]
  have hJ₀ : A.IsPath J₀ := H.joins.eq_bot (-1) le_rfl ▸ H.isPath (-1)
  have hJ₁ : A.IsPath J₁ := H.joins.eq_top 1 le_rfl ▸ H.isPath 1
  refine H.filteredHomotopyEquivalent he hP.isRigid.isAdmissible ?_ ?_
    (hML.isFilteredComplex hP.mem_offCurves A hJ₀ H.finite_bot hsq₀)
    (hML.isFilteredComplex hP.mem_offCurves A hJ₁ H.finite_top hsq₁) hP.mem_offCurves
  · intro x y φ μ n hμ hn
    simpa [maslovDifference] using hML.1 x y φ μ (fun _ => n) hμ fun _ => hn
  · intro x y φ n m hn hm
    rw [hML.2 x y φ 0 (fun _ => n) (fun _ => m) (fun _ _ => hn) fun _ _ => hm]
    simp only [alexanderDifference, id_eq, Finset.sum_filter, Fin.sum_univ_one, if_true]

end MinusContinuation.IsRegularJoining

end FurtherProofs.RationalSurgery.FloerAnalysis

end
