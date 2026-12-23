/-
Completions pass to parents, from the four facts of the step.
-/
import Canon.Lemmas.FloerLinks.Detection.Lattice.CollarRefine
import Canon.Lemmas.FloerLinks.Detection.Lattice.RefineSampled
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Combine

/-!
# Completions pass to parents

Collared completions of all twins of a piece give completions: collar the model and complete the
rest.  So the children of a sheet have completions and these combine.

## Main results

* `FloerLinks.Lattice.passesToParents`
-/

noncomputable section

open Set Canon.Sutured Grid.Cubical
open Canon (SphereThree)
open scoped Manifold ContDiff

namespace FloerLinks.Lattice

/-- Collared completions of all twins give completions. -/
theorem hasCompletion_of_collared (hcollar : CanBeCollared) {P : Piece SphereThree}
    (ht : P.IsTaut) (hE : P.HasEdgeSutures) (hf : P.filled = ∅)
    (h : ∀ P₁, IsTwin P P₁ → HasCollaredCompletion P₁) : HasCompletion P := by
  intro N κ L c₀ e hN hreg hm
  obtain ⟨M, L', c₁, hext, hreg', hbal, hc₁, ⟨P₁, κ', e', htwin, hm'⟩, hprod, hsam⟩ :=
    hcollar P N κ L c₀ e hN ht hE hf hreg hm
  obtain ⟨M₁, L₁, hext₁, hreg₁, hbal₁, hsam₁, hfin₁⟩ :=
    h P₁ htwin (N * M) κ' L' c₁ e' (Nat.mul_pos hN hext.pos) hreg' hm'
  refine ⟨M * M₁, L₁, hext.trans hext₁ hc₁, hreg₁, fun hb => hbal₁ (hbal hb), ?_, fun c hc => ?_⟩
  · intro K hK hs
    obtain ⟨S, next, hcol, hs'⟩ := hsam K hK hs
    obtain ⟨_, _, hat⟩ := hs
    have hnot : c₁ ∉ {c | coarseCube M c ∈ K} ∪
        {c | SameRegion L.sheets c₀ (coarseCube M c) ∧ ¬SameRegion L'.sheets c₁ c} := by
      rintro (h | h)
      · exact hK (hat.regions _ _ hc₁.symm h)
      · exact h.2 .refl
    have he : {c | coarseCube (M * M₁) c ∈ K} ∪
          {c | SameRegion L.sheets c₀ (coarseCube (M * M₁) c)} =
        {c | coarseCube M₁ c ∈ {c | coarseCube M c ∈ K} ∪
            {c | SameRegion L.sheets c₀ (coarseCube M c) ∧ ¬SameRegion L'.sheets c₁ c}} ∪
          {c | SameRegion L'.sheets c₁ (coarseCube M₁ c)} := by
      ext c
      simp only [mem_union, mem_ofPred_eq, ← coarseCube_coarseCube]
      constructor
      · rintro (h | h)
        · exact .inl (.inl h)
        · by_cases h' : SameRegion L'.sheets c₁ (coarseCube M₁ c)
          exacts [.inr h', .inl (.inr ⟨h, h'⟩)]
      · rintro ((h | h) | h)
        exacts [.inl h, .inr h.1, .inr (hc₁.trans (hext.sameRegion_coarse h))]
    rw [he]
    exact hsam₁ _ S next hnot hs' hcol
  · rw [← coarseCube_coarseCube] at hc
    rw [← mul_assoc]
    by_cases h' : SameRegion L'.sheets c₁ (coarseCube M₁ c)
    · exact hfin₁ c h'
    · exact finishedRegionsPersist (N * M) M₁ L' L₁ c₁ c (Nat.mul_pos hN hext.pos) hreg' hext₁
        hreg₁ h' (.inr (hprod _ hc h'))

/-- **Completions pass to parents**, by collaring, placing, splitting and combining. -/
theorem passesToParents (hcollar : CanBeCollared) (hplace : CanBePlaced) (hsplit : CanBeSplit) :
    PassesToParents where
  collar _ ht hE hf h := hasCompletion_of_collared hcollar ht hE hf h
  step P φ ε ht hE hf hs hm hr hε hC N κ L c₀ e hN hreg hmodel := by
    obtain ⟨M₀, c₁, κ', e', g, hM₀, hc₁, hg⟩ := hplace P φ ε N κ L c₀ e hN hf hs hm hε hreg hmodel
    have hN₀ : 0 < N * M₀ := Nat.mul_pos hN hM₀
    have hreg₀ : (L.refined M₀).IsRegular :=
      hreg.refine hM₀ (Layout.mem_refined hM₀) fun _ _ _ h => (Layout.refined_keep hM₀ h).1
    obtain ⟨M, L', F, hF, hext, hreg', hbal, hsam, hchild⟩ :=
      hsplit P φ ε (N * M₀) κ' (L.refined M₀) c₁ e' g hN₀ ht hE hf hs hm hr hε hreg₀ hg
    obtain ⟨M₁, L₁, hext₁, hreg₁, hbal₁, hsam₁, hfin₁⟩ :=
      completionsCombine (N * M₀) (L.refined M₀) L' M c₁ F hN₀ hreg₀ hext hreg' hbal hF hsam
        fun c hc => by
          rcases hchild c hc with ⟨hcF, P', κ'', e'', hP', he⟩ | ⟨hcF, h⟩
          · obtain ⟨ht', hE', -⟩ := hC P' hP'
            exact .inl ⟨hcF, P', κ'', e'', hasCompletion_of_collared hcollar ht' hE'
              (filled_eq_empty_of_isChildOfWidth hf hP')
              fun P₁ h₁ => (hC P₁ (h₁.isChildOfWidth hP')).2.2, he⟩
          · exact .inr ⟨hcF, .inr h⟩
    have hreg₂ : ∀ c, SameRegion (L.refined M₀).sheets c₁ (coarseCube M₁ c) ↔
        SameRegion L.sheets c₀ (coarseCube (M₀ * M₁) c) := fun c => by
      rw [Layout.sameRegion_refined_iff hM₀, coarseCube_coarseCube]
      exact ⟨hc₁.trans, hc₁.symm.trans⟩
    refine ⟨M₀ * M₁, L₁, (isExtension_refined hM₀).trans hext₁ hc₁, hreg₁,
      fun hb => hbal₁ (hb.refined hM₀), fun K S next hK hsa hcol => ?_, fun c hc => ?_⟩
    · have h := hsam₁ (coarseCube M₀ ⁻¹' K) _ _ (fun h => hK (hsa.regions _ _ hc₁.symm h))
        (hsa.refine hreg hM₀ (Layout.mem_refined hM₀) fun _ _ _ h => Layout.refined_keep hM₀ h)
        (hcol.refined hsa.curve hM₀ hc₁)
      simpa only [mem_preimage, coarseCube_coarseCube, hreg₂] using h
    · rw [← mul_assoc]
      exact hfin₁ c ((hreg₂ c).2 hc)

end FloerLinks.Lattice

end
