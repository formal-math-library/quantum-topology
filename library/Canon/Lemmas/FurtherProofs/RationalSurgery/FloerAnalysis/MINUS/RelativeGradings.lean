/-
Relative gradings of a valid doubly pointed diagram.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.RelativeEquivalence
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.KnotGradings
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Rigid
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.ValidDiagram

/-!
# Relative gradings of valid diagrams

In a valid doubly pointed diagram any two generators are joined by a class, and `μ - 2 n_w` and
`n_z - n_w` depend only on the ends of a class.  So relative gradings exist and are unique up to
constants.

## Main results

* `FloerAnalysis.DoublyPointed.IsValid.exists_isRelativeGrading`: existence.
* `FloerAnalysis.DoublyPointed.IsRelativeGrading.exists_eq_shift`: uniqueness up to constants.
-/

open Set HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.DoublyPointed

open _root_.FloerAnalysis
open FurtherProofs.RationalSurgery

variable {P Q : DoublyPointed}

/-- The basepoint of a doubly pointed diagram is off the curves. -/
theorem w_mem_offCurves (P : DoublyPointed) :
    P.D.w P.m ∈ offCurves (range ∘ P.D.lower) (range ∘ P.D.upper) :=
  P.D.w_notMem P.m

/-- In a valid diagram the periodic domains avoiding the basepoint vanish off the circles. -/
theorem IsValid.periodic_null (hP : P.IsValid) (f : P.D.Surface → ℤ)
    (hf : Manifold3.IsPeriodicDomain univ (Manifold3.circleSet P.D.lower)
      (Manifold3.circleSet P.D.upper) (range P.D.w) f)
    (p : P.D.Surface) (hp : p ∉ Manifold3.circleSet P.D.lower ∪ Manifold3.circleSet P.D.upper) :
    f p = 0 :=
  hP.isRigid.eq_zero f hf (fun q hq => by
    rw [Finset.mem_singleton.1 hq, ← hP.isRigid.vanishes f hf, Finset.sum_singleton]) p hp

/-- A relative grading changes along a class by `μ - 2 n_w`. -/
theorem IsRelativeGrading.sub_two_mul_eq {M : P.D.Generator → ℤ}
    {A : P.D.Generator → Fin 1 → ℚ} (h : P.IsRelativeGrading M A) (x y : P.D.Generator)
    (φ : WhitneyClass (torus (range ∘ P.D.lower)) (torus (range ∘ P.D.upper)) x.1 y.1) (μ n : ℤ)
    (hμ : IsMaslovIndex (range ∘ P.D.lower) (range ∘ P.D.upper) φ μ)
    (hn : IsClassMultiplicity (range ∘ P.D.lower) (range ∘ P.D.upper) (P.D.w P.m) φ n) :
    μ - 2 * n = M x - M y := by
  simpa [maslovDifference] using (h.1 x y φ μ (fun _ => n) hμ fun _ => hn).symm

/-- **Uniqueness.** When the generators are joined by classes, two pairs of relative gradings
differ by constants. -/
theorem IsRelativeGrading.exists_eq_shift (hP : P.IsValid) {M M' : P.D.Generator → ℤ}
    {A A' : P.D.Generator → Fin 1 → ℚ} (h : P.IsRelativeGrading M A)
    (h' : P.IsRelativeGrading M' A') :
    ∃ (a : ℤ) (b : Fin 1 → ℚ), M' = (fun x => M x - a) ∧ A' = fun x => A x - b := by
  rcases isEmpty_or_nonempty P.D.Generator with he | ⟨⟨y⟩⟩
  · exact ⟨0, 0, funext fun x => he.elim x, funext fun x => he.elim x⟩
  refine ⟨M y - M' y, A y - A' y, funext fun x => ?_, funext fun x => funext fun j => ?_⟩
  all_goals
    obtain ⟨φ⟩ := PointedDiagram.nonempty_whitneyClass_of_isSpanned hP.isSpanned x y
    obtain ⟨hwa, hwb⟩ := notMem_of_mem_offCurves P.w_mem_offCurves
    obtain ⟨n, hn⟩ := CLS.exists_hasClassMultiplicity hwa hwb φ
  · obtain ⟨μ, hμ⟩ := (DiagramClasses.existsUnique_hasClassMaslovIndex P.D.isCurveFamily_lower
      P.D.isCurveFamily_upper P.D.crosses φ).exists
    have := (h.sub_two_mul_eq x y φ μ n hμ hn).symm.trans (h'.sub_two_mul_eq x y φ μ n hμ hn)
    linarith
  · obtain ⟨hza, hzb⟩ := notMem_of_mem_offCurves hP.mem_offCurves
    obtain ⟨k, hk⟩ := CLS.exists_hasClassMultiplicity hza hzb φ
    have := (h.2 x y φ j (fun _ => n) (fun _ => k) (fun _ _ => hn) fun _ _ => hk).trans
      (h'.2 x y φ j (fun _ => n) (fun _ => k) (fun _ _ => hn) fun _ _ => hk).symm
    simp only [Pi.sub_apply]
    linarith

/-- **Valid diagrams have relative gradings.** -/
theorem IsValid.exists_isRelativeGrading (hP : P.IsValid) :
    ∃ M A, P.IsRelativeGrading M A :=
  MinusLaws.exists_potentials P.D.isCurveFamily_lower P.D.isCurveFamily_upper P.D.crosses
    P.w_mem_offCurves hP.mem_offCurves
    (PointedDiagram.nonempty_whitneyClass_of_isSpanned hP.isSpanned)
    fun x y φ φ' μ μ' n n' m m' hμ hμ' hn hn' hm hm' => by
      have : Subsingleton (Fin P.D.k) := by rw [P.k_eq_one]; infer_instance
      exact P.D.rigid_of_periodic_null hP.periodic_null P.m hP.mem_offCurves hμ hμ' hn hn' hm hm'

end FurtherProofs.RationalSurgery.FloerAnalysis.DoublyPointed
