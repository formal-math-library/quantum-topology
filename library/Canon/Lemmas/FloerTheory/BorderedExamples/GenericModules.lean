/-
The bordered modules of a provincially admissible diagram for generic structures.
-/
import Canon.Lemmas.BorderedFloer.CountModule.EndsFromModuli
import Canon.Lemmas.BorderedFloer.Strips.Assembly.AtRegular
import Canon.Lemmas.BorderedFloer.Strips.Assembly.CollisionEnd
import Canon.Lemmas.BorderedFloer.GenericStructure
import Canon.Lemmas.BorderedFloer.Strips.Gluing.TwoStoryEnd

/-!
# Generic modules of a provincially admissible diagram

For a generic structure the moduli spaces of a provincially admissible diagram have the finiteness
and the parity that make the counts of curves a type A module.  In particular some admissible
structure has one.

## Main results

* `FloerTheory.BorderedExamples.holdsForGenericStructure_isTypeAModule`: generic existence.
* `FloerTheory.BorderedExamples.exists_isTypeAModule`: one structure with a module.
-/

open scoped Manifold ENNReal
open BorderedFloer

namespace FloerTheory.BorderedExamples

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}

/-- **Generic type A modules.**  On a provincially admissible diagram the counts of curves of a
generic structure form a type A module. -/
theorem holdsForGenericStructure_isTypeAModule (hH : H.IsProvinciallyAdmissible) :
    H.HoldsForGenericStructure fun J => ∃ M, H.IsTypeAModule J M := by
  refine BorderedFloer.holdsForGenericStructure_isTypeAModule hH fun V hVo hpV hVc => ?_
  have : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 4 := by norm_num
  have hp' : (4 : ℝ≥0∞) ≠ ⊤ := by norm_num
  obtain ⟨G, hG, hGd, hgood⟩ :=
    Strips.exists_isGδ_dense_generic (p := 4) hp hp' (hVo.mem_nhds hpV) hVc
  refine ⟨G, hG, hGd, fun K hK x y n ρs hne hm => ?_⟩
  obtain ⟨hgen, hchart, hmv⟩ := hgood K hK
  refine Strips.finite_and_even_ends_of_moves hH hVo hpV hVc K hp hp' hgen hchart hmv
    (fun e he x y n ρs _ _ _ v N hN s => hN.exists_isEnd (hVo.mem_nhds hpV) hVc K.2 hp hp'
      (fun a b m ρ hi => hchart a b m ρ 1 (.inl rfl) (by simpa using hi))
      (fun a b m ρ hi w hw => hmv a b m ρ hi w hw) he s)
    (fun x y n ρs hne hm htwo l hl w hw hend =>
      Strips.exists_isEndAt_of_collision hVo hpV hVc K hne hm htwo hp hp'
        (hchart x y n ρs 2 (.inr rfl) (by simpa using htwo))
        (fun σ hσ w hw => hmv x y n σ hσ w hw) hl hw hend) x y n ρs hne hm

/-- A provincially admissible diagram has an admissible structure with a type A module. -/
theorem exists_isTypeAModule (hH : H.IsProvinciallyAdmissible) :
    ∃ J M, H.IsTypeAModule J M := by
  obtain ⟨_, -, -, -, J, -, hA⟩ :=
    exists_of_holdsForGenericStructure H (holdsForGenericStructure_isTypeAModule hH)
  exact ⟨J, hA⟩

end FloerTheory.BorderedExamples
