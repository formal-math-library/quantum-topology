/-
Floer data of graded submanifolds of the fibres over the symmetric points.
-/
import Canon.Lemmas.FurtherNotions.KahlerFloer.Finiteness
import Canon.Lemmas.SymplecticKhovanov.SymmetricPoints
import Canon.Lemmas.FurtherProofs.SeidelSmith.FibreManifold
import Canon.Lemmas.FurtherProofs.SeidelSmith.FloerDataExists
import Canon.Lemmas.FurtherProofs.SeidelSmith.RegularPathExists
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Fold.Calculus
import Canon.Lemmas.SymplecticKhovanov.SymmetricPoints

/-!
# Floer data of two graded submanifolds

Two graded submanifolds of the fibre over the symmetric points always have Floer data, and their
cohomology has finite dimension.

## Main definitions

* `SeidelSmith.GradedSubmanifold.Data`: the Floer data of two graded submanifolds.

## Main results

* `SeidelSmith.GradedSubmanifold.nonempty_data`
* `SeidelSmith.finite_cohomologyOver`
-/

open EmbeddedKahler Function Set FurtherTheory.SymplecticKhovanov SymplecticKhovanov
open scoped ContDiff
open HeegaardFloer (CoherentOrientation)

namespace SeidelSmith

variable {n : ℕ}

/-- Floer data of two graded submanifolds. -/
abbrev GradedSubmanifold.Data (A B : GradedSubmanifold n) : Type 1 :=
  FloerData (fibre n fun k => (symmetricPoints n k : ℂ)) (fibreVolume n) A.carrier A.grading
    B.carrier B.grading

/-- A graded submanifold is a graded Lagrangian submanifold of the fibre. -/
theorem GradedSubmanifold.isGradedLagrangian (A : GradedSubmanifold n) :
    IsGradedLagrangian (fibre n fun k => (symmetricPoints n k : ℂ)) (fibreVolume n) A.carrier
      A.grading := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  obtain ⟨k, hk, hkL⟩ := A.isExactPath.exact
  have hk0 : ContDiff ℝ ∞ (k 0) := hk.comp (contDiff_const.prodMk contDiff_id)
  have he : ∀ y ∈ A.carrier, ∀ v ∈ tangent A.carrier y, fderiv ℝ (k 0) y v = liouvilleForm y v :=
    fun y hy v hv => by simpa using (hkL 0 h0 y hy v hv).symm
  refine ⟨fun y hy => A.isExactPath.mapsTo 0 h0 hy, A.isExactPath.isSubmanifold,
    fun y hy v hv w hw => ?_, ⟨univ, k 0, isOpen_univ, subset_univ _, hk0.contDiffOn, he⟩,
    A.isGrading⟩
  simpa using symplecticForm_eq_zero_of_exact A.isExactPath.isSubmanifold contDiff_id hk0
    (fun y hy v hv => by simpa using (he y hy v hv).symm) hy hv hw

/-- **Floer data exist.** -/
theorem GradedSubmanifold.nonempty_data (hn : 1 ≤ n) (A B : GradedSubmanifold n) :
    Nonempty (A.Data B) := by
  have hμ : Injective fun k => (symmetricPoints n k : ℂ) :=
    Complex.ofReal_injective.comp (strictMono_symmetricPoints n).injective
  obtain ⟨M, i1, i2, -, i3, ι, hι, hr⟩ := exists_isKahlerEmbedding_fibre hn hμ
  have hη := isVolumeFormOn_fibre hn hμ
  have hA := A.isGradedLagrangian
  have hAc := A.isExactPath.isCompact
  refine nonempty_floerData (isRegularFibre_fibre hn hμ) (finrank_slice_eq_add n) hι hr hη hA
    B.isGradedLagrangian hAc B.isExactPath.isCompact fun L θ hL hc ht => ?_
  rw [← hr] at hA hL
  exact exists_isRegularPath hι hA hL hAc hc ht

/-- The cohomology of a finite-dimensional space has finite dimension. -/
theorem finite_gradedCohomology {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [Module.Finite F V] (d : V →ₗ[F] V) (C : ℤ → Submodule F V) (k : ℤ) :
    Module.Finite F (gradedCohomology d C k) :=
  inferInstanceAs (Module.Finite F (_ ⧸ ((C (k - 1)).map d).comap (C k ⊓ LinearMap.ker d).subtype))

/-- Floer cohomology has finite dimension. -/
theorem finite_cohomologyOver (F : Type) [Field F] {A B : GradedSubmanifold n} (D : A.Data B)
    (o : CoherentOrientation {D.J} D.firstSet D.secondSet) (k : ℤ) :
    Module.Finite F (D.cohomologyOver F o k) := by
  have := FurtherNotions.KahlerFloer.finite_generator D
  exact finite_gradedCohomology (D.differentialOver F o) _ k

end SeidelSmith
