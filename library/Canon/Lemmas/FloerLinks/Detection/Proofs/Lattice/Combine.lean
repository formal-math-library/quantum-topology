/-
Completions of the regions of an extension combine.
-/
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.KnotEnd
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Refinement
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Shrink
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Step

/-!
# Combining completions

The regions of an extension that still model pieces are completed one after another.  Each
completion refines the lattice and changes one region only: the others keep their models with a
smaller overlap, and finished regions stay finished.

## Main results

* `FloerLinks.Lattice.finishedRegionsPersist`
* `FloerLinks.Lattice.completionsCombine`
-/

noncomputable section

open Canon.Sutured Grid.Cubical
open Canon (SphereThree)
open scoped Manifold ContDiff

namespace FloerLinks.Lattice

/-- A model outside the region of an extension gives one in the refined lattice. -/
theorem IsModel.exists_refine {N M : ℕ} {κ : ℝ} {L L' : Layout}
    {c₀ c : Vertex} {P : Piece SphereThree} {e : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree}
    (hN : 0 < N) (hreg : L.IsRegular) (hext : L.IsExtension L' M c₀)
    (hc : ¬SameRegion L.sheets c₀ (coarseCube M c)) (h : IsModel N κ L (coarseCube M c) P e) :
    ∃ κ' e', IsModel (N * M) κ' L' c P e' := by
  have hM : (1 : ℝ) ≤ M := by exact_mod_cast hext.pos
  obtain ⟨e', he'⟩ := h.exists_shrink hN (div_pos h.pos (show (0 : ℝ) < M by linarith))
    (div_le_self h.pos.le hM)
  have hκ : κ / M * M ≤ 1 := by rw [div_mul_cancel₀ _ (by linarith)]; exact h.le_one
  exact ⟨_, e', he'.refine hext hreg.acute hκ hc⟩

/-- **Finished regions stay finished when sheets are added in another region.** -/
theorem finishedRegionsPersist : FinishedRegionsPersist := by
  rintro N M L L' c₀ c hN hreg hext - hc (⟨P, κ, e, ht, he, hs, hm⟩ | ⟨κ, hκ, hκ₁, hA⟩)
  · obtain ⟨κ', e', hm'⟩ := hm.exists_refine hN hreg hext hc
    exact .inl ⟨P, κ', e', ht, he, hs, hm'⟩
  · have hM : (1 : ℝ) ≤ M := by exact_mod_cast hext.pos
    have hpos : 0 < κ / M := div_pos hκ (by linarith)
    have hmul : κ / M * M ≤ 1 := by rw [div_mul_cancel₀ _ (by linarith)]; exact hκ₁
    exact .inr ⟨_, mul_pos hpos (by linarith), hmul,
      (hA.shrink hN hpos (div_le_self hκ.le hM) hκ₁).refine hext hreg.acute hpos hmul hc⟩

/-- **Completions of the regions combine.** -/
theorem completionsCombine : CompletionsCombine := by
  intro N L L' M c₀ F hN hreg hext hreg' hbal hF hsam hall
  suffices key : ∀ n, ∀ (L' : Layout) (M : ℕ) (F : Set Vertex) (T : Finset Vertex), T.card = n →
      L.IsExtension L' M c₀ → L'.IsRegular → (L.IsBalanced → L'.IsBalanced) →
      F ⊆ {c | SameRegion L.sheets c₀ (coarseCube M c)} →
      (∀ K S next, c₀ ∉ K → L.IsSampledAt K S next → L.IsCollaredAt S next c₀ →
        L'.IsSampled ({c | coarseCube M c ∈ K} ∪ F)) →
      (∀ c, SameRegion L.sheets c₀ (coarseCube M c) →
        (c ∉ F ∧ ∃ P κ e, HasCompletion P ∧ IsModel (N * M) κ L' c P e) ∨
          c ∈ F ∧ IsFinishedRegion (N * M) L' c) →
      (∀ c, SameRegion L.sheets c₀ (coarseCube M c) → c ∉ F →
        ∃ r ∈ T, SameRegion L'.sheets r c) →
      ∃ M'' L'', L.IsExtension L'' M'' c₀ ∧ L''.IsRegular ∧ (L.IsBalanced → L''.IsBalanced) ∧
        (∀ K S next, c₀ ∉ K → L.IsSampledAt K S next → L.IsCollaredAt S next c₀ → L''.IsSampled
          ({c | coarseCube M'' c ∈ K} ∪ {c | SameRegion L.sheets c₀ (coarseCube M'' c)})) ∧
        ∀ c, SameRegion L.sheets c₀ (coarseCube M'' c) →
          IsFinishedRegion (N * M'') L'' c by
    obtain ⟨T, -, hT⟩ := hext.exists_finset_regions
    exact key _ L' M F T rfl hext hreg' hbal hF hsam hall fun c hc _ => hT c hc
  clear hext hreg' hbal hF hsam hall L' M F
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro L' M F T hn hext hreg' hbal hF hsam hall hcov
  classical
  by_cases hpend : ∀ c, SameRegion L.sheets c₀ (coarseCube M c) → c ∈ F
  · obtain rfl : F = {c | SameRegion L.sheets c₀ (coarseCube M c)} :=
      Set.Subset.antisymm hF hpend
    exact ⟨M, L', hext, hreg', hbal, hsam, fun c hc =>
      (hall c hc).elim (fun h => absurd hc h.1) And.right⟩
  push Not at hpend
  obtain ⟨r, hr, hrF⟩ := hpend
  obtain ⟨r₀, hr₀, hr₀r⟩ := hcov r hr hrF
  obtain ⟨-, P, κ, e, hP, hm⟩ := (hall r hr).resolve_right fun h => hrF h.1
  obtain ⟨K₁, L₁, hext₁, hreg₁, hbal₁, hsam₁, hfin₁⟩ :=
    hP (N * M) κ L' r e (Nat.mul_pos hN hext.pos) hreg' hm
  set lift : Vertex → Vertex := fun c => ⟨K₁ * c.x, K₁ * c.y, K₁ * c.z⟩ with hlift
  have hlift' : ∀ c, coarseCube K₁ (lift c) = c := fun c => by
    simp [hlift, coarseCube,
      Int.mul_ediv_cancel_left _ (show (K₁ : ℤ) ≠ 0 by exact_mod_cast hext₁.pos.ne')]
  set F₁ : Set Vertex :=
    {c | coarseCube K₁ c ∈ F} ∪ {c | SameRegion L'.sheets r (coarseCube K₁ c)} with hF₁
  refine ih ((T.erase r₀).image lift).card ?_ L₁ (M * K₁) F₁ _ rfl
    (hext.trans hext₁ hr) hreg₁ (fun h => hbal₁ (hbal h)) ?_ ?_ ?_ ?_
  · subst hn
    exact lt_of_le_of_lt Finset.card_image_le (Finset.card_erase_lt_of_mem hr₀)
  · rintro c (hc | hc) <;> rw [Set.mem_ofPred_eq] at hc ⊢ <;> rw [← coarseCube_coarseCube]
    · exact hF hc
    · exact hr.trans (hext.sameRegion_coarse hc)
  · intro K S next hK hs hcol
    have hrK : r ∉ {c | coarseCube M c ∈ K} ∪ F := by
      rintro (h | h)
      · exact hK (hs.regions _ _ hr.symm h)
      · exact hrF h
    have e : {c | coarseCube (M * K₁) c ∈ K} ∪ F₁ =
        {c | coarseCube K₁ c ∈ {c | coarseCube M c ∈ K} ∪ F} ∪
          {c | SameRegion L'.sheets r (coarseCube K₁ c)} := by
      ext c
      simp [hF₁, coarseCube_coarseCube, or_assoc]
    rw [e]
    exact hsam₁ _ hrK (hsam K S next hK hs hcol)
  · intro c hc
    rw [← coarseCube_coarseCube] at hc
    rw [← mul_assoc]
    by_cases hcr : SameRegion L'.sheets r (coarseCube K₁ c)
    · exact .inr ⟨.inr hcr, hfin₁ c hcr⟩
    · rcases hall _ hc with ⟨hcF, P', κ', e', hP', hm'⟩ | ⟨hcF, hfin⟩
      · obtain ⟨κ'', e'', hm''⟩ :=
          hm'.exists_refine (Nat.mul_pos hN hext.pos) hreg' hext₁ hcr
        exact .inl ⟨fun h => h.elim hcF hcr, P', κ'', e'', hP', hm''⟩
      · exact .inr ⟨.inl hcF, finishedRegionsPersist (N * M) K₁ L' L₁ r c (Nat.mul_pos hN hext.pos)
          hreg' hext₁ hreg₁ hcr hfin⟩
  · intro c hc hcF
    rw [← coarseCube_coarseCube] at hc
    have hcF' : coarseCube K₁ c ∉ F := fun h => hcF (.inl h)
    have hcr : ¬SameRegion L'.sheets r (coarseCube K₁ c) := fun h => hcF (.inr h)
    obtain ⟨r', hr', hr'c⟩ := hcov _ hc hcF'
    have hne : r' ≠ r₀ := fun h => hcr (hr₀r.symm.trans (h ▸ hr'c))
    refine ⟨lift r', Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨hne, hr'⟩), ?_⟩
    refine SameRegion.symm ((hext₁.sameRegion_iff hcr).2 ?_)
    rw [hlift']
    exact hr'c.symm

end FloerLinks.Lattice

end
