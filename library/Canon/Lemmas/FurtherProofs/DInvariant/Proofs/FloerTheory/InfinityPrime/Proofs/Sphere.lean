import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.EulerStructure.SphereField
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.InfinityPrime.Proofs.Count
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.HeegaardFloer.Proofs.SphereValue

/-!
# The count of the three-sphere

The diagram of genus one with one generator counts nothing, so modulo every prime its folded
complex is a line with zero differential.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.InfinityPrime.primeCount_sphere`
-/

open scoped Manifold ContDiff Polynomial

open Set Metric Module HeegaardFloer FloerAnalysis FurtherProofs.DInvariant.FloerAnalysis
  FloerAnalysis.GradedTower

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.InfinityPrime

/-- **One tower modulo every prime on the three-sphere**, granted that the numbers exist there. -/
theorem primeCount_sphere
    (hn : ∃ n, HasPrimeCount (Manifold.sphereOrientation 3) n) {q : ℕ} (hq : q.Prime) :
    primeCount q { carrier := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
                   orientation := Manifold.sphereOrientation 3 } = 1 := by
  classical
  have hS := isRationalHomologySphere_of_homeomorph_sphere
    (Homeomorph.refl (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
  have : Fact q.Prime := ⟨hq⟩
  obtain ⟨D, hD1, hD⟩ := exists_diagram_threeSphere
  have hg : 0 < D.genus := by omega
  obtain ⟨or⟩ := D.nonempty_orientations
  obtain ⟨J, hJ⟩ := AnalyticBridge.exists_of_holdsForGenericPath
    (holdsForGenericPath_primeCount hn D hg or)
  obtain ⟨x₀, -⟩ := SpinClass.spinGenerators_nonempty D hS hg
    (Manifold.VectorFieldClass.mk _ Manifold3.isRelativeVectorField_quatFrame_single)
  have : Subsingleton D.Generator := inferInstance
  obtain ⟨M, hM⟩ := RationalGrading.exists_isRelativeGrading hS D hg
  have H := isGradedBy_integralCoefficients or J (hM univ)
    (RationalGrading.gradingIndeterminacy_eq_zero hS D hg univ)
  have hc : ∀ x y n, integralCoefficients or J univ x y n = 0 := fun x y n => by
    by_contra hne
    have h := H.degree_eq x y n hne
    rw [Subsingleton.elim x y] at h
    omega
  have hδ : foldedDifferential (fun (x y : (univ : Set D.Generator)) k =>
      (integralCoefficients or J univ x y k : ZMod q)) = 0 :=
    Finsupp.lhom_ext fun x r => Finsupp.ext fun y => by
      rw [foldedDifferential_single_apply, LinearMap.zero_apply, Finsupp.zero_apply]
      simp [hc]
  have h := hJ q hq
  have : Finite (univ : Set D.Generator) := Finite.of_subsingleton
  have := Fintype.ofFinite (univ : Set D.Generator)
  rw [hδ, LinearMap.range_zero, finrank_bot, LinearMap.ker_zero, finrank_top,
    Module.finrank_finsupp_self, Nat.cast_zero, zero_add,
    Fintype.card_eq_one_iff.2 ⟨⟨x₀, trivial⟩, fun _ => Subsingleton.elim _ _⟩, Nat.cast_one] at h
  exact h.symm

end FurtherProofs.DInvariant.FloerTheory.InfinityPrime

end
