/-
The bimodule of a coevaluation does not depend on the reduced word.
-/
import Canon.Lemmas.FurtherTheory.Webster.BoxWord
import Canon.Lemmas.FloerLinks.Webster.BoxShiftDual

/-!
# The bimodule of a coevaluation and the reduced word

The box at the maximum of a cap stands for an element of the module of the two red ends, which is
written with the help of a reduced word of the longest element.  Two such words leave the same black
strands at the maximum, and the two bimodules are isomorphic.

## Main result

* `FoamCat.Webster.exists_equiv_coevaluationBimodule_word`
-/

universe u v

open KhovanovStudies.WebsterCupWord FurtherTheory.Webster KLR KLR.CupCap QuantumGroup CategoryTheory
open scoped TensorProduct

namespace FoamCat.Webster

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} [Fact (IsParameterPolynomials C Q)] {D l : ℕ}
  {lamPlus : Fin (l + 2) → I → ℕ} {j : Fin (l + 1)} {w w' : List I}

attribute [local instance] gradedAlgebraBelow

/-- **The bimodule of a coevaluation does not depend on the reduced word** of the longest element:
the same black strands leave the cap, and there is a bijection of the two bimodules that commutes
with the action of `T^λ ⊗ T^{λ⁺}` and keeps the degrees. -/
theorem exists_equiv_coevaluationBimodule_word (hw : C.IsLongestWord w) (hw' : C.IsLongestWord w')
    (ν : Multiset I) :
    ∃ (h : capContent C w lamPlus j = capContent C w' lamPlus j)
      (e : coevaluationBimodule C Q D w lamPlus j ν ≃+ coevaluationBimodule C Q D w' lamPlus j ν),
      (∀ (a : TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν)
          (b : TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j)) x,
        e ((a ⊗ₜ[k] b) • x) =
          (a ⊗ₜ[k] cast (congrArg (fun g => TensorProductAlgebra Q lamPlus (ν + g)) h) b) • e x) ∧
      ∀ n x, x ∈ (coevaluationBimodule C Q D w lamPlus j ν).deg n ↔
        e x ∈ (coevaluationBimodule C Q D w' lamPlus j ν).deg n := by
  let P : ℕ → RelationData Q lamPlus j → Prop := fun σ S =>
    ∃ (h : capContent C w lamPlus j = S.1)
      (e : coevaluationBimodule C Q D w lamPlus j ν ≃+ quotientBimodule C Q D S (-(D * σ : ℤ)) ν),
      (∀ (a : TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν)
          (b : TensorProductAlgebra Q lamPlus (ν + capContent C w lamPlus j)) x,
        e ((a ⊗ₜ[k] b) • x) =
          (a ⊗ₜ[k] cast (congrArg (fun g => TensorProductAlgebra Q lamPlus (ν + g)) h) b) • e x) ∧
      ∀ n x, x ∈ (coevaluationBimodule C Q D w lamPlus j ν).deg n ↔
        e x ∈ (quotientBimodule C Q D S (-(D * σ : ℤ)) ν).deg n
  have h : P (boxShift C w' (lamPlus j.castSucc)) (relationData C Q D lamPlus j w) := by
    rw [← FloerLinks.Webster.boxShift_eq_of_isLongestWord C hw hw']
    exact ⟨rfl, .refl _, fun _ _ _ => rfl, fun _ _ => Iff.rfl⟩
  have hP : IsIsoInvariant C D (P (boxShift C w' (lamPlus j.castSucc))) := by
    rintro g S S' hS ⟨h, e, he, hd⟩
    obtain ⟨f⟩ := hS (-(D * boxShift C w' (lamPlus j.castSucc) : ℤ)) ν
    exact ⟨h, e.trans (GradedModuleCatB.linearEquivOfIso f).toAddEquiv, fun a b x =>
      (congrArg _ (he a b x)).trans (map_smul (GradedModuleCatB.linearEquivOfIso f) _ _),
      fun n x => (hd n x).trans (GradedModuleCatB.linearEquivOfIso_mem_deg f n _)⟩
  exact (relationData_iff hw hw' hP).1 h

end FoamCat.Webster
