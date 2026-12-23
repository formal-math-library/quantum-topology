/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.RowRelations
import Canon.Lemmas.FurtherTheorems.SLnInjective.WallSort

/-!
# Rows above other rows

A row is stacked above another one, and one of its ends is moved down to an end of the other row.
Then a vertex joins neighbouring ends.

## Main results

* `FurtherTheorems.SLnInjective.IsRow.exists_stackDown`: the ends of a row above another one.
* `FurtherTheorems.SLnInjective.IsRow.exists_vertexAt`: a vertex for neighbouring ends of a row.
-/

open Set Skein
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.SLnInjective

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] {n : ℕ} {ι J : Type*} {o : Manifold.Orientation (𝓡∂ 2) S}
  {F E : Type*} {lam : Surface.IdealTriangulation S F E} {κ : F → EuclideanSpace ℝ (Fin 2) → S}
  {R : Type*} [CommRing R] {v : Rˣ} {d : ι → Bool} {w : ι → Set S} {r : ι → ℝ}
  {G : (ι → Fin n) → StatedSLnSkein n o R v}

/-- An end moves down past ends with the highest state. -/
theorem IsRow.moveDown [Finite ι] [DecidableEq ι] (hκ : IsFaceCharts o lam κ) (hn : 2 ≤ n)
    (h : IsRow o v d w r G) (j : ι) {ρ : ℝ} (hρ : ρ ≤ r j)
    (hne : ∀ k, w k = w j → k ≠ j → r k ≠ ρ) :
    ∃ G', IsRow o v d w (Function.update r j ρ) G' ∧
      ∀ s, (∀ k, w k = w j → ρ < r k → r k < r j → (s k : ℕ) + 1 = n) →
        ∃ u : Rˣ, G s = u • G' s := by
  have := Fintype.ofFinite ι
  classical
  induction hm : (Finset.univ.filter fun k => w k = w j ∧ ρ < r k ∧ r k < r j).card
    using Nat.strong_induction_on generalizing r G with | h m ih
  rcases Finset.eq_empty_or_nonempty (Finset.univ.filter fun k => w k = w j ∧ ρ < r k ∧ r k < r j)
    with h0 | h0
  · have h0 : ∀ k, w k = w j → ρ < r k → r j ≤ r k := fun k hk h1 => not_lt.1 fun h2 =>
      Finset.notMem_empty k (h0 ▸ Finset.mem_filter.2 ⟨Finset.mem_univ k, hk, h1, h2⟩)
    refine ⟨G, h.congr fun a b hab => ?_, fun s _ => ⟨1, (one_smul _ _).symm⟩⟩
    rw [Function.update_apply, Function.update_apply]
    split_ifs with ha hb hb
    · rw [ha, hb, lt_self_iff_false, lt_self_iff_false]
    · rw [ha] at hab ⊢
      exact ⟨hρ.trans_lt, fun h1 => (h0 b hab.symm h1).lt_of_ne (h.ne (Ne.symm hb) hab)⟩
    · rw [hb] at hab ⊢
      exact ⟨fun h1 => (not_lt.1 fun h2 => (h0 a hab h2).not_gt h1).lt_of_ne (hne a hab ha),
        fun h1 => h1.trans_le hρ⟩
    · rfl
  · obtain ⟨k, hk, hmax⟩ := Finset.exists_max_image _ r h0
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk hmax
    obtain ⟨G₁, h₁, hs₁⟩ := h.exchange hκ hn hk.1 hk.2.2 fun l hl => or_iff_not_imp_right.2
      fun h1 => (le_or_gt (r l) ρ).elim (fun h2 => h2.trans hk.2.1.le) fun h2 =>
        hmax l ⟨hl.trans hk.1, h2, not_le.1 h1⟩
    have e1 : (r ∘ Equiv.swap k j) j = r k := by simp
    have e2 : (r ∘ Equiv.swap k j) k = r j := by simp
    have e3 : ∀ l, l ≠ k → l ≠ j → (r ∘ Equiv.swap k j) l = r l := fun l h1 h2 =>
      congrArg r (Equiv.swap_apply_of_ne_of_ne h1 h2)
    have h3 : ∀ l, (r ∘ Equiv.swap k j) l < (r ∘ Equiv.swap k j) j →
        (r ∘ Equiv.swap k j) l = r l ∧ l ≠ k := fun l h1 => by
      have hlj : l ≠ j := fun e => (e ▸ h1).false
      have hlk : l ≠ k := fun e => by
        rw [e, e1, e2] at h1
        exact h1.not_gt hk.2.2
      exact ⟨e3 l hlk hlj, hlk⟩
    obtain ⟨G', h', hs'⟩ := ih _ (by
      rw [← hm]
      refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun l hl => ?_).2 ⟨k, ?_, ?_⟩)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
        rw [(h3 l hl.2.2).1, e1] at hl
        exact ⟨hl.1, hl.2.1, hl.2.2.trans hk.2.2⟩
      · simpa using hk
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and]
        exact fun _ _ h1 => (h3 k h1).2 rfl) h₁ (e1 ▸ hk.2.1.le) (fun l hl hlj => by
      rcases eq_or_ne l k with rfl | hlk
      · rw [e2]
        exact (hk.2.1.trans hk.2.2).ne'
      · rw [e3 l hlk hlj]
        exact hne l hl hlj) rfl
    refine ⟨G', h'.congr fun a b hab => ?_, fun s hs => ?_⟩
    · have h4 : ∀ l, w l = w k → l ≠ k → l ≠ j →
          (r j < r l ↔ r k < r l) ∧ (r l < r j ↔ r l < r k) := fun l hl hlk hlj => by
          have h5 : r k < r l → r j < r l := fun h6 => lt_of_le_of_ne (not_lt.1 fun h7 =>
            (hmax l ⟨hl.trans hk.1, hk.2.1.trans h6, h7⟩).not_gt h6)
            (h.ne hlj.symm (hk.1.symm.trans hl.symm))
          exact ⟨⟨hk.2.2.trans, h5⟩, fun h6 => lt_of_le_of_ne (not_lt.1 fun h7 =>
            (h5 h7).not_gt h6) (h.ne hlk hl), fun h6 => h6.trans hk.2.2⟩
      have h5 := hk.2.1.trans hk.2.2
      rw [Function.update_apply, Function.update_apply, Function.update_apply,
        Function.update_apply]
      split_ifs with ha hb hb
      · rfl
      · rcases eq_or_ne b k with hbk | hbk
        · rw [hbk, e2, iff_true_intro h5, iff_true_intro hk.2.1]
        · rw [e3 b hbk hb]
      · rcases eq_or_ne a k with hak | hak
        · rw [hak, e2, iff_false_intro h5.not_gt, iff_false_intro hk.2.1.not_gt]
        · rw [e3 a hak ha]
      · rcases eq_or_ne a k with hak | hak <;> rcases eq_or_ne b k with hbk | hbk
        · rw [hak, hbk, lt_self_iff_false, lt_self_iff_false]
        · rw [hak, e2, e3 b hbk hb, (h4 b (hab.symm.trans (congrArg w hak)) hbk hb).1]
        · rw [hbk, e2, e3 a hak ha, (h4 a (hab.trans (congrArg w hbk)) hak ha).2]
        · rw [e3 a hak ha, e3 b hbk hb]
    · obtain ⟨u, hu⟩ := hs₁ s (hs k hk.1 hk.2.1 hk.2.2)
      obtain ⟨u', hu'⟩ := hs' s fun l hl h1 h2 => by
        rw [(h3 l h2).1] at h1 h2
        exact hs l hl h1 ((h2.trans_eq e1).trans hk.2.2)
      exact ⟨u * u', by rw [hu, hu', mul_smul]⟩

/-- The products of the classes in two rows form a row. -/
theorem IsRow.exists_stack (hn : 2 ≤ n) [Finite ι] [Finite J] {d' : J → Bool} {w' : J → Set S}
    {r' : J → ℝ} {P : (J → Fin n) → StatedSLnSkein n o R v} (hP : IsRow o v d' w' r' P)
    (hG : IsRow o v d w r G) : ∃ K : ℝ, (∀ k i, r i < K + r' k) ∧
      IsRow o v (Sum.elim d' d) (Sum.elim w' w) (Sum.elim (fun k => K + r' k) r)
        fun s => P (s ∘ Sum.inl) * G (s ∘ Sum.inr) := by
  obtain ⟨K, hK⟩ : ∃ K : ℝ, ∀ k i, r i < K + r' k := by
    obtain ⟨a, ha⟩ := (Set.finite_range r).bddAbove
    obtain ⟨b, hb⟩ := (Set.finite_range r').bddBelow
    exact ⟨a - b + 1, fun k i => by linarith [ha ⟨i, rfl⟩, hb ⟨k, rfl⟩]⟩
  exact ⟨K, hK, (hP.congr fun k l _ => (add_lt_add_iff_left K).symm).mul hn hG hK⟩

/-- A row stacked above another one, with the end `j` of the first row moved down to the end `x` of
the second one. -/
theorem IsRow.exists_stackDown (hκ : IsFaceCharts o lam κ) (hn : 2 ≤ n) [Finite ι] [Finite J]
    {d' : J → Bool} {w' : J → Set S} {r' : J → ℝ} {P : (J → Fin n) → StatedSLnSkein n o R v}
    (hP : IsRow o v d' w' r' P) (hG : IsRow o v d w r G) {j : J} {x : ι} (hjx : w' j = w x) :
    ∃ (r₁ : J ⊕ ι → ℝ) (G₁ : (J ⊕ ι → Fin n) → StatedSLnSkein n o R v),
      IsRow o v (Sum.elim d' d) (Sum.elim w' w) r₁ G₁ ∧ r₁ ∘ Sum.inr = r ∧
      r x < r₁ (.inl j) ∧ (∀ k ≠ j, r₁ (.inl j) < r₁ (.inl k)) ∧
      (∀ i, r x < r i → r₁ (.inl j) < r i) ∧
      ∀ s, (∀ k, w' k = w x → r' k < r' j → (s (.inl k) : ℕ) + 1 = n) →
        (∀ i, w i = w x → r x < r i → (s (.inr i) : ℕ) + 1 = n) →
        ∃ u : Rˣ, P (s ∘ Sum.inl) * G (s ∘ Sum.inr) = u • G₁ s := by
  classical
  obtain ⟨K, hK, h3⟩ := hP.exists_stack hn hG
  obtain ⟨ρ, hρ, h1, h2⟩ : ∃ ρ, r x < ρ ∧ (∀ i, r x < r i → ρ < r i) ∧ ∀ k, ρ < K + r' k := by
    have h1 : ∀ᶠ ρ in nhdsWithin (r x) (Ioi (r x)), ∀ i, r x < r i → ρ < r i :=
      Filter.eventually_all.2 fun i => by
        by_cases hi : r x < r i
        · filter_upwards [Ioo_mem_nhdsGT hi] with ρ hρ _ using hρ.2
        · exact .of_forall fun ρ h => absurd h hi
    have h2 : ∀ᶠ ρ in nhdsWithin (r x) (Ioi (r x)), ∀ k, ρ < K + r' k :=
      Filter.eventually_all.2 fun k => by
        filter_upwards [Ioo_mem_nhdsGT (hK k x)] with ρ hρ using hρ.2
    obtain ⟨ρ, h3, h4, h5⟩ := (h1.and (h2.and self_mem_nhdsWithin)).exists
    exact ⟨ρ, h5, h3, h4⟩
  obtain ⟨G₁, hG₁, hs⟩ := h3.moveDown hκ hn (.inl j) (ρ := ρ) (h2 j).le (by
    rintro (k | i) hk hkj
    · exact (h2 k).ne'
    · intro e
      have e : r i = ρ := e
      exact (h1 i (hρ.trans_eq e.symm)).ne' e)
  refine ⟨_, G₁, hG₁, ?_, ?_, ?_, ?_, fun s h4 h5 => hs s ?_⟩
  · exact Function.update_comp_eq_of_notMem_range _ _ (by simp)
  · rwa [Function.update_self]
  · intro k hk
    rw [Function.update_self, Function.update_of_ne (by simpa using hk)]
    exact h2 k
  · simpa using h1
  · rintro (k | i) hk h6 h7
    · exact h4 k (hk.trans hjx) ((add_lt_add_iff_left K).1 h7)
    · exact h5 i (hk.trans hjx) (hρ.trans h6)

/-- A vertex for `n` neighbouring ends of one direction: the list `T` has the states of these ends
in every order. -/
theorem IsRow.exists_vertexAt (hκ : IsFaceCharts o lam κ) (hn : 2 ≤ n) (h : IsRow o v d w r G)
    {f : Fin n → ι} (hf : StrictMono (r ∘ f)) {b : Bool} {C : Set S} (hb : ∀ i, d (f i) = b)
    (hC : ∀ i, w (f i) = C)
    (hc : ∀ k ∉ range f, w k = C → (∀ i, r k < r (f i)) ∨ ∀ i, r (f i) < r k)
    {T : Equiv.Perm (Fin n) → ι → Fin n} (hT : ∀ σ i, T σ (f i) = σ i)
    (hT' : ∀ σ σ', ∀ k ∉ range f, T σ k = T σ' k) :
    ∃ V : ({k // k ∉ range f} → Fin n) → StatedSLnSkein n o R v,
      IsRow o v (d ∘ Subtype.val) (w ∘ Subtype.val) (r ∘ Subtype.val) V ∧
      ∃ u : Equiv.Perm (Fin n) → Rˣ, ∀ σ₀, V (T σ₀ ∘ Subtype.val) = ∑ σ, u σ • G (T σ) := by
  classical
  have hinj : Function.Injective f := fun i j e => hf.injective (congrArg r e)
  let e : Fin n ⊕ {k // k ∉ range f} ≃ ι :=
    ((Equiv.ofInjective f hinj).sumCongr (Equiv.refl _)).trans (Equiv.sumCompl (· ∈ range f))
  have h1 := h.reindex e
  rw [show d ∘ e = Sum.elim (fun _ => b) (d ∘ Subtype.val) from
      funext (Sum.rec hb fun k => rfl), show w ∘ e = Sum.elim (fun _ => C) (w ∘ Subtype.val) from
      funext (Sum.rec hC fun k => rfl), show r ∘ e = Sum.elim (r ∘ f) (r ∘ Subtype.val) from
      funext (Sum.rec (fun i => rfl) fun k => rfl)] at h1
  obtain ⟨V, hV, u, hu⟩ := IsRow.vertex hκ hn hf h1 fun k hk => hc k k.2 hk
  refine ⟨V, hV, u, fun σ₀ => (hu _).trans (Finset.sum_congr rfl fun σ _ => ?_)⟩
  congr 2
  rw [Equiv.comp_symm_eq]
  exact funext (Sum.rec (fun i => (hT σ i).symm) fun k => hT' σ₀ σ k k.2)

end FurtherTheorems.SLnInjective
