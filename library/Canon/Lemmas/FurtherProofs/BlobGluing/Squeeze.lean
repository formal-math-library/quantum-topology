/-
Cycles on finite sets that bound by squeezing.
-/
import Canon.Lemmas.FurtherProofs.BlobGluing.FrozenParts

/-!
# Squeezing

A map `s` of the elements and a map `sL` of the coefficients induce a map of the chains on finite
sets.  Suppose that each set `P` of a cycle comes with elements that can be added to the difference
of `P` and its image, the more the fewer elements `P` has.  Then the cycle is homologous to its
image.  Formally adding these elements gives a complex that is exact since each set has at least one
of them.

## Main results

* `FurtherProofs.BlobGluing.exactAt_of_retract`: retracts of sums of exact families are exact.
* `FurtherProofs.BlobGluing.exists_setDiff_sub_mapSets`: cycles homologous to their images.
-/

noncomputable section

namespace FurtherProofs.BlobGluing

variable {R : Type*} [CommRing R] {γ : Type*} [LinearOrder γ] {L : Type*} [AddCommGroup L]
  [Module R L]

/-- The differential commutes with maps of the coefficients. -/
theorem setDiff_mapRange {M : Type*} [AddCommGroup M] [Module R M] (f : L →ₗ[R] M)
    (z : Finset γ →₀ L) : setDiff R M (Finsupp.mapRange.linearMap f z) =
      Finsupp.mapRange.linearMap f (setDiff R L z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add z z' h h' => simp only [map_add, h, h']
  | single B x => simp [setDiff_single]

/-- A retract of a sum of exact families is exact. -/
theorem exactAt_of_retract {ι : Type*} {M : ι → Type*} [∀ i, AddCommGroup (M i)]
    [∀ i, Module R (M i)] {A : Set γ} {G : Finset γ → Submodule R L}
    {E : ∀ i, Finset γ → Submodule R (M i)} {e : ℕ} (hE : ∀ i, ExactAt R A (E i) e)
    (f : ∀ i, L →ₗ[R] M i) (g : ∀ i, M i →ₗ[R] L)
    (hf : ∀ i (P : Finset γ), (P : Set γ) ⊆ A → ∀ x ∈ G P, f i x ∈ E i P)
    (hg : ∀ i (P : Finset γ), (P : Set γ) ⊆ A → ∀ x ∈ E i P, g i x ∈ G P)
    (hfg : ∀ P : Finset γ, (P : Set γ) ⊆ A → ∀ x ∈ G P, ∃ S : Finset ι, ∀ S' ⊇ S,
      ∑ i ∈ S', g i (f i x) = x) : ExactAt R A G e := by
  classical
  intro y hy hdy
  have hy' : ∀ i, Finsupp.mapRange.linearMap (f i) y ∈
      chainsOn {P | (P : Set γ) ⊆ A ∧ P.card = e} (E i) := fun i P hP => by
    have h0 : y P ≠ 0 := fun h0 => hP (by simp [h0])
    exact ⟨(hy P h0).1, hf i P (hy P h0).1.1 _ (hy P h0).2⟩
  choose w hw hdw using fun i => hE i _ (hy' i) (by rw [setDiff_mapRange, hdy, map_zero])
  choose! S hS using fun P (hP : y P ≠ 0) => hfg P (hy P hP).1.1 _ (hy P hP).2
  let S' := y.support.biUnion S
  refine ⟨∑ i ∈ S', Finsupp.mapRange.linearMap (g i) (w i), Submodule.sum_mem _ fun i _ P hP => ?_,
    ?_⟩
  · have h0 : w i P ≠ 0 := fun h0 => hP (by simp [h0])
    exact ⟨(hw i P h0).1, hg i P (hw i P h0).1.1 _ (hw i P h0).2⟩
  · rw [map_sum, Finset.sum_congr rfl fun i _ => (setDiff_mapRange (g i) (w i)).trans
      (congrArg _ (hdw i))]
    ext P
    rw [Finsupp.finsetSum_apply]
    by_cases hP : y P = 0
    · simp [hP]
    · exact hS P hP S' (Finset.subset_biUnion_of_mem S (Finsupp.mem_support_iff.2 hP))

/-- A map that fixes the elements of a set fixes the set. -/
theorem mapSets_single_of_fixed {L' : Type*} [AddCommGroup L'] [Module R L'] {s : γ → γ}
    {sL : L →ₗ[R] L'} {B : Finset γ} (h : ∀ b ∈ B, s b = b) (x : L) :
    mapSets s sL (Finsupp.single B x) = Finsupp.single B (sL x) := by
  induction B using Finset.induction_on_min with
  | empty => exact mapSets_single_empty s sL x
  | insert a B ha ih =>
    rw [mapSets_single_insert _ _ ha, ih fun b hb => h b (Finset.mem_insert_of_mem hb),
      h a (Finset.mem_insert_self a B), addPoint_single_of_lt ha]

/-- Let `s` and `sL` be maps of the elements and of the coefficients, and let `G₀` give each set `P`
coefficients, and `J P` elements from a set `Λ`, more for fewer elements.  If coefficients of `P`
remain allowed for `G` when elements of `J P` are added, apart or after taking the difference with
the image, then cycles for `G₀` are homologous to their images. -/
theorem exists_setDiff_sub_mapSets {G G₀ : Finset γ → Submodule R L} {Λ : Set γ}
    {J : Finset γ → Set γ} {s : γ → γ} {sL : L →ₗ[R] L} {e : ℕ}
    (hG₀ : ∀ P, ∀ c ∈ P, G₀ P ≤ G₀ (P.erase c)) (hJ : ∀ P, ∀ c ∈ P, J P ⊆ J (P.erase c))
    (hJΛ : ∀ P, J P ⊆ Λ) (hΛ : ∀ P, G₀ P ≠ ⊥ → ∀ p ∈ P, p ∉ Λ)
    (hne : ∀ P, G₀ P ≠ ⊥ → P.card ≤ e → (J P).Nonempty)
    (hdiff : ∀ P I : Finset γ, (I : Set γ) ⊆ J P → ∀ x ∈ G₀ P,
      x ∈ G (I ∪ P) ∧ sL x ∈ G ((I ∪ P).image s) ∨
        (∀ p ∈ I ∪ P, s p = p) ∧ x - sL x ∈ G (I ∪ P))
    {y : Finset γ →₀ L} (hy : y ∈ chainsOn {P | P.card = e} G₀) (hdy : setDiff R L y = 0) :
    ∃ w ∈ chainsOn {P | P.card = e + 1} G, setDiff R L w = y - mapSets s sL y := by
  classical
  -- the complex of sets `P` with some elements of `J P`
  let τ : Finset γ → Finset γ := fun B => B.filter (· ∉ Λ)
  let V : Finset γ → Submodule R L := fun B =>
    if ∀ c ∈ B, c ∈ Λ → c ∈ J (τ B) then G₀ (τ B) else ⊥
  have hVpos : ∀ B, (∀ c ∈ B, c ∈ Λ → c ∈ J (τ B)) → V B = G₀ (τ B) := fun B h => if_pos h
  have hVneg : ∀ B, V B ≠ ⊥ → ∀ c ∈ B, c ∈ Λ → c ∈ J (τ B) := fun B h => by
    by_contra h'
    exact h (if_neg h')
  have hτout : ∀ B c, τ (B.erase c) = (τ B).erase c := fun B c => Finset.filter_erase _ _ _
  have hτin : ∀ B c, c ∈ Λ → τ (B.erase c) = τ B := fun B c hc =>
    (hτout B c).trans (Finset.erase_eq_of_notMem fun h => (Finset.mem_filter.1 h).2 hc)
  have hV : ∀ B, ∀ c ∈ B, V B ≤ V (B.erase c) := fun B c hc => by
    by_cases h : V B = ⊥
    · exact h ▸ bot_le
    have h1 := hVneg B h
    by_cases hcΛ : c ∈ Λ
    · rw [hVpos B h1, hVpos _ fun b hb hbΛ => by
        rw [hτin B c hcΛ]; exact h1 b (Finset.mem_of_mem_erase hb) hbΛ, hτin B c hcΛ]
    · have hcτ : c ∈ τ B := Finset.mem_filter.2 ⟨hc, hcΛ⟩
      rw [hVpos B h1, hVpos _ fun b hb hbΛ => by
        rw [hτout B c]; exact hJ _ c hcτ (h1 b (Finset.mem_of_mem_erase hb) hbΛ), hτout B c]
      exact hG₀ _ c hcτ
  obtain ⟨v, hv, hdv⟩ := exists_setDiff_of_rank (R := R) hV (fun B => (τ B).card + 1) τ e
    (fun B _ _ c hc => by
      rw [hτout]
      exact Nat.succ_le_succ (Finset.card_erase_le))
    (fun B _ _ c hc _ h => by
      rw [hτout] at h ⊢
      refine Finset.erase_eq_of_notMem fun hcτ => ?_
      have := Finset.card_erase_add_one hcτ
      omega)
    (fun r _ t u hu hdu => by
      by_cases hu0 : u = 0
      · exact ⟨0, zero_mem _, fun B _ _ => by simp [hu0]⟩
      obtain ⟨B₀, hB₀⟩ : ∃ B₀, u B₀ ≠ 0 := by
        by_contra h
        push Not at h
        exact hu0 (Finsupp.ext h)
      obtain ⟨⟨hcard₀, -, ht₀⟩, hVB₀⟩ := hu B₀ hB₀
      have hV₀ : V B₀ ≠ ⊥ := fun h => hB₀ ((Submodule.mem_bot R).1 (h ▸ hVB₀))
      obtain ⟨j, hj⟩ := hne t (by rwa [← ht₀, ← hVpos B₀ (hVneg B₀ hV₀)])
        (hcard₀ ▸ ht₀ ▸ Finset.card_filter_le _ _)
      have hjΛ : j ∈ Λ := hJΛ t hj
      have hτj : ∀ B, τ (insert j B) = τ B := fun B =>
        (Finset.filter_insert _ _ _).trans (if_neg fun h => h hjΛ)
      refine ⟨addPoint R L j u, addPoint_mem_chainsOn (fun B hB hjB hVB => ?_) hu,
        fun B hr hB => ?_⟩
      · obtain ⟨hcard, hr, ht⟩ := hB
        refine ⟨⟨by rw [Finset.card_insert_of_notMem hjB, hcard], by rw [hτj]; exact hr,
          (hτj B).trans ht⟩, ?_⟩
        rw [hVpos B (hVneg B hVB), hVpos _ fun c hc hcΛ => ?_, hτj]
        rw [hτj]
        rcases Finset.mem_insert.1 hc with rfl | hc
        · exact ht ▸ hj
        · exact hVneg B hVB c hc hcΛ
      · rw [setDiff_addPoint, Finsupp.sub_apply, sub_eq_self]
        by_contra h
        obtain ⟨B', -, hB', rfl⟩ := exists_insert_of_addPoint_ne_zero h
        rw [hτj] at hr hB
        exact hB' (hdu B' hr hB))
    (z := y) (fun P hP => by
      obtain ⟨hcard, hP'⟩ := hy P hP
      have h0 : G₀ P ≠ ⊥ := fun h => hP ((Submodule.mem_bot R).1 (h ▸ hP'))
      rw [hVpos P fun c hc hcΛ => absurd hcΛ (hΛ P h0 c hc),
        show τ P = P from Finset.filter_true_of_mem (hΛ P h0)]
      exact ⟨hcard, hP'⟩) fun B _ => by rw [hdy]; rfl
  have hdv' : setDiff R L v = y := Finsupp.ext fun B => hdv B (Nat.succ_ne_zero _)
  -- the image of a set, with allowed coefficients
  have himage : ∀ (B : Finset γ) (x : L), sL x ∈ G (B.image s) →
      mapSets s sL (Finsupp.single B x) ∈ chainsOn {P | P.card = B.card} G := fun B x hx => by
    obtain ⟨n, hn, h⟩ := mapSets_single s sL B x
    rcases eq_or_ne n 0 with rfl | h0
    · rw [h, zero_smul]
      exact zero_mem _
    · exact h ▸ zsmul_mem (single_mem_chainsOn (Q := {P | P.card = B.card}) (hn h0) hx) n
  refine ⟨v - mapSets s sL v, map_mem_of_mem_chainsOn (f := LinearMap.id - mapSets s sL)
    (fun B hB x hx => ?_) hv, by rw [map_sub, setDiff_mapSets, hdv']⟩
  rcases eq_or_ne x 0 with rfl | h0
  · simp
  have hVB : V B ≠ ⊥ := fun h => h0 ((Submodule.mem_bot R).1 (h ▸ hx))
  have hsplit : B.filter (· ∈ Λ) ∪ τ B = B := Finset.filter_union_filter_not_eq _ _
  have h := hdiff (τ B) (B.filter (· ∈ Λ)) (fun c hc => hVneg B hVB c
    (Finset.mem_filter.1 hc).1 (Finset.mem_filter.1 hc).2) x (hVpos B (hVneg B hVB) ▸ hx)
  rw [hsplit] at h
  rw [LinearMap.sub_apply, LinearMap.id_apply]
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact sub_mem (single_mem_chainsOn hB h1) (hB ▸ himage B x h2)
  · rw [mapSets_single_of_fixed h1, ← Finsupp.single_sub]
    exact single_mem_chainsOn hB h2

end FurtherProofs.BlobGluing

end
