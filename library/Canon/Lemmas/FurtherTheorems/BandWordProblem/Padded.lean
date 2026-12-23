import Canon.Lemmas.Garside.LeftCanonicalForm

/-!
# Padded factorisations in a Garside structure

An algorithm that computes the left-canonical form of an element letter by letter is simpler when
it keeps one simple factor for each letter, the Garside element `Δ` and `1` included. Such a list
of simple elements is *padded* when every entry is the head, the greatest simple prefix, of the
product of the entries from it onwards.

## Main definitions

* `FurtherTheorems.BandWordProblem.IsPadded P Δ L`: the list `L` is padded.

## Main results

* `FurtherTheorems.BandWordProblem.isHead_mul_of_isMeet`: the head of a product `C * A` of two simple
  elements is `C * t`, for the greatest common prefix `t` of `A` and of the complement `C⁻¹ * Δ`.
* `FurtherTheorems.BandWordProblem.IsPadded.push`: a simple element is pushed through a padded list.
* `FurtherTheorems.BandWordProblem.IsPadded.isLeftCanonicalForm`: without its entries `Δ` and `1`, a
  padded list is the list of the factors of a left-canonical form.
-/

namespace FurtherTheorems.BandWordProblem

open Garside

variable {G : Type*} [Group G] {P : Submonoid G} {Δ : G} {ℓ : G → ℤ}

/-- A list is padded: every entry is the head of the product of the entries from it onwards. The
entries `1` and `Δ` are allowed. -/
def IsPadded (P : Submonoid G) (Δ : G) : List G → Prop
  | [] => True
  | A :: L => IsHead P Δ (A * L.prod) A ∧ IsPadded P Δ L

/-- The entries of a padded list are simple. -/
theorem IsPadded.isSimple {L : List G} (hL : IsPadded P Δ L) : ∀ A ∈ L, IsSimple P Δ A := by
  induction L with
  | nil => simp
  | cons B L ih =>
    intro A hA
    rcases List.mem_cons.1 hA with rfl | hA
    · exact hL.1.1
    · exact ih hL.2 A hA

/-- The last entries of a padded list are a padded list. -/
theorem IsPadded.drop {L : List G} (hL : IsPadded P Δ L) (q : ℕ) : IsPadded P Δ (L.drop q) := by
  induction q generalizing L with
  | zero => exact hL
  | succ q ih =>
    cases L with
    | nil => exact hL
    | cons A L => exact ih hL.2

/-- The product of a padded list is positive. -/
theorem IsPadded.prod_mem {L : List G} (hL : IsPadded P Δ L) : L.prod ∈ P :=
  list_prod_mem_of_isSimple hL.isSimple

/-- A simple element is a padded list with one entry. -/
theorem isPadded_singleton {A : G} (hA : IsSimple P Δ A) : IsPadded P Δ [A] :=
  ⟨by simpa using IsGarside.isHead_self hA, trivial⟩

/-- The head of the product of two simple elements `C` and `A`: it is `C * t`, when `t` is the
greatest simple element that is a prefix both of `A` and of the complement `C⁻¹ * Δ` of `C`. -/
theorem isHead_mul_of_isMeet (h : IsGarside P Δ ℓ) {C A t : G} (hC : IsSimple P Δ C)
    (ht : t ∈ P) (htA : Prefix P t A) (htC : Prefix P t (C⁻¹ * Δ))
    (hmax : ∀ s, IsSimple P Δ s → Prefix P s A → Prefix P s (C⁻¹ * Δ) → Prefix P s t) :
    IsHead P Δ (C * A) (C * t) := by
  refine ⟨⟨mul_mem hC.1 ht, ?_⟩, (prefix_mul_left_iff C t A).2 htA, fun s hs hsCA => ?_⟩
  · have h₁ := (prefix_mul_left_iff C t (C⁻¹ * Δ)).2 htC
    rwa [mul_inv_cancel_left] at h₁
  · obtain ⟨t', e, ht', he, hte, hmin⟩ := h.exists_complement hC.1 hs
    have hA : A ∈ P := htA.mem ht
    have h₁ : Prefix P t' A :=
      (prefix_mul_left_iff C t' A).1 (hmin _ (prefix_mul_right C hA) hsCA)
    have h₂ : Prefix P t' (C⁻¹ * Δ) := by
      have h₃ := hmin Δ hC.2 hs.2
      have e₁ : Δ = C * (C⁻¹ * Δ) := by group
      rw [e₁] at h₃
      exact (prefix_mul_left_iff C t' _).1 h₃
    have h₄ : Prefix P s (C * t') := by
      rw [hte]
      exact prefix_mul_right s he
    exact h₄.trans ((prefix_mul_left_iff C t' t).2 (hmax t' ht' h₁ h₂))

/-- One step of the passage of a simple element `C` through a padded list `A :: L`: the head `H`
of `C * A` becomes the first entry, and the rest `C'` of `C * A` is passed on to `L`. -/
theorem IsPadded.push (h : IsGarside P Δ ℓ) {C A H C' : G} {L L' : List G} (hC : C ∈ P)
    (hL : IsPadded P Δ (A :: L)) (hH : IsHead P Δ (C * A) H) (hHC : H * C' = C * A)
    (hL' : IsPadded P Δ L') (hprod : L'.prod = C' * L.prod) :
    IsPadded P Δ (H :: L') ∧ (H :: L').prod = C * (A :: L).prod := by
  have e : H * L'.prod = C * (A * L.prod) := by
    rw [hprod, ← mul_assoc, hHC, mul_assoc]
  refine ⟨⟨?_, hL'⟩, by simpa using e⟩
  rw [e]
  exact h.isHead_mul_head hC (mul_mem hL.1.1.1 hL.2.prod_mem) hL.1 hH

open scoped Classical in
/-- A padded list without its entries `Δ` and `1` is greedy, and its product is that of the whole
list after the entries `Δ` have been taken out in front. -/
theorem IsPadded.isGreedy_filter (h : IsGarside P Δ ℓ) {L : List G} (hL : IsPadded P Δ L) :
    IsGreedy P Δ (L.filter fun A => A ≠ 1 ∧ A ≠ Δ) ∧
      L.prod = Δ ^ L.count Δ * (L.filter fun A => A ≠ 1 ∧ A ≠ Δ).prod := by
  induction L with
  | nil => exact ⟨isGreedy_nil, by simp⟩
  | cons A L ih =>
    obtain ⟨ih₁, ih₂⟩ := ih hL.2
    by_cases hAΔ : A = Δ
    · subst hAΔ
      refine ⟨?_, ?_⟩
      · rw [List.filter_cons_of_neg (by simp)]
        exact ih₁
      · rw [List.filter_cons_of_neg (by simp), List.count_cons_self, List.prod_cons, ih₂,
          pow_succ', mul_assoc]
    · have hcount : L.count Δ = 0 := by
        by_contra hne
        have hmem : Δ ∈ L := List.count_pos_iff.1 (Nat.pos_of_ne_zero hne)
        refine hAΔ (h.isHead_eq_delta hL.1 ?_)
        by_contra hpre
        have hsimple : ∀ B ∈ A :: L, IsSimple P Δ B := IsPadded.isSimple hL
        exact h.ne_delta_of_not_delta_prefix hsimple (by simpa using hpre) Δ
          (List.mem_cons_of_mem _ hmem) rfl
      rw [hcount, pow_zero, one_mul] at ih₂
      have hcount' : (A :: L).count Δ = 0 := by
        rw [List.count_cons_of_ne hAΔ, hcount]
      rw [hcount', pow_zero, one_mul]
      by_cases hA1 : A = 1
      · have hLp : L.prod = 1 := by
          by_contra hne
          refine h.isHead_ne_one hL.1 (mul_mem hL.1.1.1 hL.2.prod_mem) ?_ hA1
          rwa [hA1, one_mul]
        rw [List.filter_cons_of_neg (by simp [hA1]), List.prod_cons, hA1, one_mul]
        exact ⟨ih₁, ih₂⟩
      · rw [List.filter_cons_of_pos (by simp [hA1, hAΔ]), List.prod_cons, List.prod_cons, ← ih₂]
        refine ⟨⟨?_, ?_⟩, rfl⟩
        · intro B hB
          rcases List.mem_cons.1 hB with rfl | hB
          · exact ⟨hL.1.1, hA1⟩
          · exact ih₁.1 B hB
        · cases hM : L.filter fun A => A ≠ 1 ∧ A ≠ Δ with
          | nil => exact List.IsChain.singleton A
          | cons B M =>
            rw [hM] at ih₁ ih₂
            refine List.isChain_cons_cons.2 ⟨?_, ih₁.2⟩
            have hB : IsSimple P Δ B := (ih₁.1 B List.mem_cons_self).1
            have hM' : M.prod ∈ P := list_prod_mem_of_isSimple ih₁.tail.isSimple
            refine ⟨hL.1.1, prefix_mul_right A hB.1, fun s hs hsAB => ?_⟩
            refine hL.1.2.2 s hs ?_
            rw [ih₂, List.prod_cons, ← mul_assoc]
            exact hsAB.mul_right hM'

open scoped Classical in
/-- **From a padded list to the left-canonical form.** If `W` is `Δ ^ u` times the product of a
padded list, the left-canonical form of `W` is obtained by adding the number of entries `Δ` to the
exponent and leaving out the entries `Δ` and `1`. -/
theorem IsPadded.isLeftCanonicalForm {S : Set G} (h : Summit.Hyp S Δ ℓ) {L : List G}
    (hL : IsPadded (Submonoid.closure S) Δ L) (u : ℤ) :
    IsLeftCanonicalForm S Δ (Δ ^ u * L.prod) (u + L.count Δ)
      (L.filter fun A => A ≠ 1 ∧ A ≠ Δ) := by
  obtain ⟨h₁, h₂⟩ := hL.isGreedy_filter h.isGarside
  refine h.isLeftCanonicalForm_iff.2 ⟨h₁, fun A hA => ?_, ?_⟩
  · have := (List.mem_filter.1 hA).2
    simp only [decide_eq_true_eq] at this
    exact this.2
  · rw [zpow_add, zpow_natCast, mul_assoc, ← h₂]

end FurtherTheorems.BandWordProblem
