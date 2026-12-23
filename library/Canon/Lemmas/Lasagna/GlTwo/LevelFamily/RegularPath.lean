/-
Paths through regular parameters.
-/
import Canon.Lemmas.Lasagna.GlTwo.Evaluation.Families

/-!
# Paths through regular parameters

Paths of regular parameters with the same ends have isotopic cobordisms if the segments between them
consist of regular parameters.

## Main results

* `Lasagna.GlTwo.LevelFamily.isotopicB_of_isRegular`.
-/

open Set
open scoped ContDiff

noncomputable section

namespace Lasagna.GlTwo.LevelFamily

variable {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] {W : LevelFamily Q} {γ γ' : ℝ → Q}

/-- **Paths of regular parameters with the same ends have isotopic cobordisms**, if the parameters
between them are regular. -/
theorem isotopicB_of_isRegular (hγ : W.IsTransversal γ) (hγ' : W.IsTransversal γ') (h0 : γ 0 = γ' 0)
    (h1 : γ 1 = γ' 1)
    (hreg : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, W.IsRegular ((1 - u) • γ t + u • γ' t)) {L M : SpaceLink}
    {S S' : Knot.LinkCobordism L.2 M.2} (hS : W.IsPathCobordism γ S)
    (hS' : W.IsPathCobordism γ' S') : S.IsotopicB S' := by
  let H : ℝ → ℝ → Q := fun u t => (1 - u) • γ t + u • γ' t
  obtain ⟨ε, hε, hb, ht⟩ := hγ.2.1
  obtain ⟨ε', hε', hb', ht'⟩ := hγ'.2.1
  have hm := lt_min hε hε'
  have hends : ∀ u t, (t < min ε ε' → H u t = H 0 0) ∧ (1 - min ε ε' < t → H u t = H 0 1) := by
    refine fun u t => ⟨fun h => ?_, fun h => ?_⟩
    · simp only [H, hb t (h.trans_le (min_le_left _ _)), hb' t (h.trans_le (min_le_right _ _)), h0]
      rw [← add_smul, ← add_smul]
      simp
    · simp only [H, ht t (by linarith [min_le_left ε ε']), ht' t (by linarith [min_le_right ε ε']),
        h1]
      rw [← add_smul, ← add_smul]
      simp
  refine isotopicB_of_homotopy (H := H) ?_
    (fun u hu => isTransversal_of_isRegular ?_ ?_ (hreg u hu)) ⟨_, hm, hends⟩ S S'
    (by simpa [H] using hS) (by simpa [H] using hS')
  · exact ((contDiff_const.sub contDiff_fst).smul (hγ.1.comp contDiff_snd)).add
      (contDiff_fst.smul (hγ'.1.comp contDiff_snd))
  · exact (contDiff_const.smul hγ.1).add (contDiff_const.smul hγ'.1)
  · exact ⟨_, hm, fun t h => ((hends u t).1 h).trans ((hends u 0).1 hm).symm,
      fun t h => ((hends u t).2 h).trans ((hends u 1).2 (by linarith)).symm⟩

end Lasagna.GlTwo.LevelFamily

end
