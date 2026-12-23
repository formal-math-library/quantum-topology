import Canon.Lemmas.KZ.LoopHolonomyEnveloping
import Canon.Lemmas.KZ.LoopMalcev
import Canon.Published2.KZ.CompletedHolonomy

/-!
# Existence of the holonomy on the completed group algebra of loops

The holonomy of the Knizhnik–Zamolodchikov form extends in exactly one way to the completion of the
group algebra of loops of configurations.
-/

open ChordDiagram.DrinfeldKohnoLieAlgebra Group.GroupAlgebraCompletion

namespace Published2.KZ

variable {n : ℕ} {p : TopCat.configurationSpace (Fin n) ℂ}

/-- A homomorphism is the extension of the holonomy if it respects the filtrations and has the
holonomy of piecewise smooth loops as values. -/
theorem isCompletedHolonomy_iff {φ : Group.GroupAlgebraCompletion ℂ
      (FundamentalGroup (TopCat.configurationSpace (Fin n) ℂ) p)ᵐᵒᵖ →ₐ[ℂ]
    GradedCompletion (envelopingPart ℂ n)} : IsCompletedHolonomy φ ↔
      (∀ m, ∀ x ∈ filtration ℂ _ m, φ x ∈ GradedCompletion.degreeGE (envelopingPart ℂ n) m) ∧
      ∀ γ : Path p p, _root_.KZ.IsPiecewiseSmooth (fun t => (γ.extend t).1) 0 1 →
        φ (of ℂ _ (.single (.op (.fromPath (.mk γ))) 1)) =
          _root_.KZ.holonomySeries n fun t => (γ.extend t).1 := by
  refine ⟨fun h => ⟨fun m x hx => ?_, fun γ hγ => ?_⟩, fun ⟨h₁, h₂⟩ s c m x hx => ?_⟩
  · simpa using h ∅ 0 m x (by simpa using hx)
  · refine GradedCompletion.ext fun d => sub_eq_zero.1 ?_
    have := h {⟨γ, hγ⟩} 1 (d + 1) (of ℂ _ (.single (.op (.fromPath (.mk γ))) 1)) (by simp)
    rw [← map_sub]
    simpa using GradedCompletion.mem_degreeGE.1 this d d.lt_succ_self
  · have : ∑ γ ∈ s, c γ • _root_.KZ.holonomySeries n (fun t => (γ.1.extend t).1) =
        φ (∑ γ ∈ s, c γ • of ℂ _ (.single (.op (.fromPath (.mk γ.1))) 1)) := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun γ _ => by rw [map_smul, h₂ γ.1 γ.2]
    rw [this, ← map_sub]
    exact h₁ m _ hx

/-- There is exactly one extension of the holonomy to the completed group algebra of loops. -/
theorem existsUnique_isCompletedHolonomy (p : TopCat.configurationSpace (Fin n) ℂ) :
    ∃! φ : Group.GroupAlgebraCompletion ℂ
        (FundamentalGroup (TopCat.configurationSpace (Fin n) ℂ) p)ᵐᵒᵖ →ₐ[ℂ]
      GradedCompletion (envelopingPart ℂ n), IsCompletedHolonomy φ := by
  obtain ⟨e, he, hdeg, -, huniq⟩ := _root_.KZ.exists_loopCompletionEquiv p
  refine ⟨(envelopingEquiv ℂ n).symm.toAlgHom.comp e.toAlgHom, isCompletedHolonomy_iff.2
    ⟨fun m x hx => (envelopingEquiv_mem_degreeGE_iff _ _).1 ?_, fun γ hγ => ?_⟩,
    fun φ hφ => ?_⟩
  · exact ((envelopingEquiv ℂ n).apply_symm_apply (e x)).symm ▸ (hdeg x m).2 hx
  · exact (congrArg (envelopingEquiv ℂ n).symm (he _)).trans
      (_root_.KZ.holonomySeries_eq_envelopingHolonomy γ hγ).symm
  · obtain ⟨h₁, h₂⟩ := isCompletedHolonomy_iff.1 hφ
    have h := huniq ((envelopingEquiv ℂ n).toAlgHom.comp φ) (fun g => ?_) fun d z hz =>
      (envelopingEquiv_mem_degreeGE_iff _ _).2 (h₁ d z hz)
    · refine AlgHom.ext fun z => (envelopingEquiv ℂ n).injective ?_
      exact (DFunLike.congr_fun h z).trans ((envelopingEquiv ℂ n).apply_symm_apply (e z)).symm
    · obtain ⟨γ, hγ, rfl⟩ := _root_.KZ.exists_isPiecewiseSmooth_representative g
      refine (congrArg (envelopingEquiv ℂ n) ((h₂ γ hγ).trans
        (_root_.KZ.holonomySeries_eq_envelopingHolonomy γ hγ))).trans ?_
      exact (envelopingEquiv ℂ n).apply_symm_apply _

end Published2.KZ
