/-
The first term of the standard pair of Y-graphs does not depend on the associator.
-/
import Canon.FiniteTypeFoundations.FiniteType.Degree.Proofs.Realisation.Bracket

/-!
# The first term of the standard pair does not depend on the associator

Surgery along a Y-graph changes the value of the LMO functor in internal degree one by a tripod, up
to a sign.  This sign comes from the value of the standard pair, which is that of delta steps, and
these depend on the linking alone.  So the sign is the same for all associators.

## Main results

* `FurtherTheorems.LMOFunctor.iDegreePart_pairValue_eq`: the standard pair starts with the same term for
  all associators.
-/

noncomputable section

namespace FurtherTheorems.LMOFunctor

open FiniteTypeFoundations StrandChord

variable {Φ Ψ : CompletedChordAlgebra ℚ (Fin 3)} (hΦ : IsAssociator ℚ Φ) (hΦ' : IsGroupLike Φ)
  (hΨ : IsAssociator ℚ Ψ) (hΨ' : IsGroupLike Ψ)

include hΦ hΦ' hΨ hΨ'

/-- **The tripod read through a class does not depend on the associator.** -/
theorem iDegreePart_tripodsValue_comp_eq (R : LagrangianClass 3 (0 + 3 * 1))
    {y z : TsA ℚ 3 (0 + 3 * 1)} (hy : IsLMOValue Φ tripleWord (pairsWord 1 1) R.1 y)
    (hz : IsLMOValue Ψ tripleWord (pairsWord 1 1) R.1 z) :
    JacobiSeries.iDegreePart ℚ _ 1 (TsA.comp (tripodsValue 0 1) y).1 =
      JacobiSeries.iDegreePart ℚ _ 1 (TsA.comp (tripodsValue 0 1) z).1 := by
  obtain ⟨A, C, -, hR⟩ := linkingCalculus.shape R
  have h : (y - z).1 ∈ JacobiSeries.iFilter ℚ _ 1 := by
    have := sub_mem
      (sub_expStruts_mem_iFilter_of_isLMOValue hΦ hΦ' (readsLinking hΦ hΦ') R _ y hR hy)
      (sub_expStruts_mem_iFilter_of_isLMOValue hΨ hΨ' (readsLinking hΨ hΨ') R _ z hR hz)
    rwa [sub_sub_sub_cancel_right] at this
  have h2 := TsA.iFilter_comp (tripodsValue_mem_iFilter 0 1) (y := y - z) (b := 1) h
  simp only [JacobiSeries.iFilter, Submodule.mem_iInf, LinearMap.mem_ker, Finset.mem_range] at h2
  rw [← sub_add_cancel y z, TsA.comp_add, Submodule.coe_add, map_add, h2 1 (by norm_num), zero_add]

/-- **The first term of the standard pair does not depend on the associator.** -/
theorem iDegreePart_pairValue_eq {yE yY zE zY : TsA ℚ 3 0}
    (hyE : IsLMOValue Φ tripleWord 1 pairE.1 yE) (hyY : IsLMOValue Φ tripleWord 1 pairY.1 yY)
    (hzE : IsLMOValue Ψ tripleWord 1 pairE.1 zE) (hzY : IsLMOValue Ψ tripleWord 1 pairY.1 zY) :
    JacobiSeries.iDegreePart ℚ _ 1 (yE.1 - yY.1) = JacobiSeries.iDegreePart ℚ _ 1 (zE.1 - zY.1) := by
  obtain ⟨hex, huniq, -, -⟩ := lmoValueLaws hΦ hΦ'
  obtain ⟨hex', huniq', -, -⟩ := lmoValueLaws hΨ hΨ'
  choose y hy using hex (g := 3) (f := 0) (w := tripleWord) (v := 1) rfl rfl
  choose z hz using hex' (g := 3) (f := 0) (w := tripleWord) (v := 1) rfl rfl
  have hL : LinkingCalculus := linkingCalculus
  obtain ⟨E, S, hS, hE, hE'⟩ := exists_capsClass
  obtain ⟨B, S', hS', hB, hB'⟩ := exists_windowClass
  have h : pairVec pairE pairY ∈
      (LinearMap.eqLocus (degreeOneMap y) (degreeOneMap z)).toAddSubgroup :=
    sub_mem_of_hasLinking (fun h hx hx' => by
      rcases exists_compL_eq_of_deltaStep hE' hB' h hx hx' with rfl | ⟨X, e⟩
      · rw [sub_self]
        exact zero_mem _
      · obtain ⟨yX, hyX⟩ := hex (g := 3) (f := 0 + 3 * 1) (w := tripleWord)
          rfl (length_pairsWord (v := 1) rfl 1) X
        obtain ⟨zX, hzX⟩ := hex' (g := 3) (f := 0 + 3 * 1) (w := tripleWord)
          rfl (length_pairsWord (v := 1) rfl 1) X
        rw [← e]
        refine (degreeOneMap_compL_pairPower_one hΦ hΦ' hy hL (by
          simpa using iDegreePart_one_isLMOValue_sub_borromeanArcs hΦ hΦ' (readsLinking hΦ hΦ')
            huniq hS hS' hE hB (hy E) (hy B)) X hyX).trans (Eq.trans ?_
          (degreeOneMap_compL_pairPower_one hΨ hΨ' hz hL (by
            simpa using iDegreePart_one_isLMOValue_sub_borromeanArcs hΨ hΨ' (readsLinking hΨ hΨ')
              huniq' hS hS' hE hB (hz E) (hz B)) X hzX).symm)
        rw [iDegreePart_tripodsValue_comp_eq hΦ hΦ' hΨ hΨ' X hyX hzX])
      (hL.hasLinking_zero pairE) (hL.hasLinking_zero pairY)
  obtain rfl := huniq (w := tripleWord) (v := 1) rfl rfl pairE _ _ hyE (hy pairE)
  obtain rfl := huniq (w := tripleWord) (v := 1) rfl rfl pairY _ _ hyY (hy pairY)
  obtain rfl := huniq' (w := tripleWord) (v := 1) rfl rfl pairE _ _ hzE (hz pairE)
  obtain rfl := huniq' (w := tripleWord) (v := 1) rfl rfl pairY _ _ hzY (hz pairY)
  simpa using h

end FurtherTheorems.LMOFunctor

end
