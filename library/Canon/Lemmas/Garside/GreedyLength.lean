import Canon.Lemmas.Braid.Summit
import Canon.Lemmas.Garside.LeftCanonicalForm

/-!
# The canonical length is the number of factors of the left greedy normal form

The left greedy normal form of a braid `W` is `W = Δ ^ i * (l₁ * ⋯ * lₛ)` with `i` the infimum of
`W` and nontrivial permutation braids `lⱼ`, each of which is as long as a permutation braid can be
that divides `lⱼ * ⋯ * lₛ` on the left. The canonical length of `W` is the number `s` of these
factors: `Braid.canonicalLength_eq_iff_leftGreedy`.

The same holds for every group with a Garside structure:
`Garside.Summit.Hyp.canonicalLength_eq_iff_leftGreedy`.

The super summit set is described in the same terms: it consists of the conjugates with the
greatest infimum and the least number of factors, `Braid.mem_superSummitSet_iff`.
-/

namespace Garside.Summit.Hyp

variable {G : Type*} [Group G] {S : Set G} {Δ : G} {ℓ : G → ℤ}

/-- A list of nontrivial simple elements is greedy exactly when each factor is a longest simple
left divisor of the product of the list from this factor on. -/
theorem isGreedy_iff_positiveLength_le (h : Hyp S Δ ℓ) {l : List G} :
    IsGreedy (Submonoid.closure S) Δ l ↔ (∀ A ∈ l, A ∈ simples S Δ ∧ A ≠ 1) ∧
      ∀ (l₁ l₂ : List G) (A : G), l = l₁ ++ A :: l₂ → ∀ Q ∈ simples S Δ,
        Q⁻¹ * (A :: l₂).prod ∈ Submonoid.closure S → positiveLength S Q ≤ positiveLength S A := by
  have hg := h.isGarside
  constructor
  · refine fun hl => ⟨hl.1, ?_⟩
    rintro l₁ l₂ A rfl Q hQ hdvd
    have hA : IsGreedy (Submonoid.closure S) Δ (A :: l₂) := by
      induction l₁ with
      | nil => exact hl
      | cons B l₁ ih => exact ih hl.tail
    have hle := hg.len_le_of_prefix ((hg.isHead_prod_of_isGreedy hA).2.2 Q hQ hdvd)
    rw [← h.natCast_positiveLength hQ.1,
      ← h.natCast_positiveLength (hA.1 A List.mem_cons_self).1.1] at hle
    exact_mod_cast hle
  · rintro ⟨hs, hmax⟩
    refine ⟨hs, ?_⟩
    induction l with
    | nil => exact List.IsChain.nil
    | cons A l ih =>
      have htail := ih (fun B hB => hs B (List.mem_cons_of_mem _ hB))
        fun l₁ l₂ B hl => hmax (A :: l₁) l₂ B (by rw [hl, List.cons_append])
      cases l with
      | nil => exact List.IsChain.singleton A
      | cons B l =>
        refine List.isChain_cons_cons.2 ⟨?_, htail⟩
        have hA := (hs A List.mem_cons_self).1
        have hB := (hs B (List.mem_cons_of_mem _ List.mem_cons_self)).1
        have hl : l.prod ∈ Submonoid.closure S := list_prod_mem fun C hC =>
          (hs C (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hC))).1.1
        have hx : (A :: B :: l).prod = A * B * l.prod := by simp [mul_assoc]
        obtain ⟨H, hH⟩ := hg.exists_isHead (x := (A :: B :: l).prod)
          (hx ▸ mul_mem (mul_mem hA.1 hB.1) hl)
        have hAH : Prefix (Submonoid.closure S) A H := hH.2.2 A hA
          (by rw [hx, mul_assoc]; exact prefix_mul_right A (mul_mem hB.1 hl))
        have hle := hmax [] (B :: l) A rfl H hH.1 hH.2.1
        have hle' : ℓ H ≤ ℓ A := by
          rw [← h.natCast_positiveLength hH.1.1, ← h.natCast_positiveLength hA.1]
          exact_mod_cast hle
        obtain rfl : A = H := hg.eq_of_prefix_of_len_le hAH hle'
        refine ⟨hA, prefix_mul_right A hB.1, fun s hs' hp => hH.2.2 s hs' ?_⟩
        rw [hx]
        exact hp.mul_right hl

/-- **The canonical length is the number of factors of the left greedy normal form.** -/
theorem canonicalLength_eq_iff_leftGreedy (h : Hyp S Δ ℓ) (W : G) (s : ℕ) :
    canonicalLength S Δ W = s ↔ ∃ l : List G, l.length = s ∧ W = Δ ^ inf S Δ W * l.prod ∧
      (∀ A ∈ l, A ∈ simples S Δ ∧ A ≠ 1) ∧
      ∀ (l₁ l₂ : List G) (A : G), l = l₁ ++ A :: l₂ → ∀ Q ∈ simples S Δ,
        Q⁻¹ * (A :: l₂).prod ∈ Submonoid.closure S →
          positiveLength S Q ≤ positiveLength S A := by
  have key : ∀ l : List G, IsGreedy (Submonoid.closure S) Δ l → W = Δ ^ inf S Δ W * l.prod →
      canonicalLength S Δ W = l.length := by
    intro l hl hW
    have hmem : l.length ∈ {s : ℕ | ∃ l' : List G, l'.length = s ∧
        (∀ A ∈ l', A ∈ simples S Δ) ∧ W = Δ ^ inf S Δ W * l'.prod} := ⟨l, rfl, hl.isSimple, hW⟩
    refine le_antisymm (Nat.sInf_le hmem) (le_csInf ⟨_, hmem⟩ ?_)
    rintro k ⟨l', rfl, hl', hW'⟩
    exact h.isGarside.isGreedy_length_le hl hl' (mul_left_cancel (hW.symm.trans hW'))
  constructor
  · rintro rfl
    obtain ⟨l, hl, hprod⟩ := h.isGarside.exists_isGreedy (h.inf_mem W)
    have hW : W = Δ ^ inf S Δ W * l.prod := by rw [hprod, mul_inv_cancel_left]
    exact ⟨l, (key l hl hW).symm, hW, h.isGreedy_iff_positiveLength_le.1 hl⟩
  · rintro ⟨l, rfl, hW, hl⟩
    exact key l (h.isGreedy_iff_positiveLength_le.2 hl) hW

end Garside.Summit.Hyp

namespace Braid

open Garside BraidGroup

/-- **The canonical length of a braid is the number of factors of its left greedy normal form.**
It is `s` exactly when `W = Δ ^ i * (l₁ * ⋯ * lₛ)` with `i` the infimum of `W` and nontrivial
permutation braids `lⱼ` each of which is a longest one that divides `lⱼ * ⋯ * lₛ` on the left. -/
theorem canonicalLength_eq_iff_leftGreedy {n : ℕ} (hn : 2 ≤ n) (W : BraidGroup n) (s : ℕ) :
    canonicalLength (Set.range σ) (garside n) W = s ↔ ∃ l : List (BraidGroup n),
      l.length = s ∧ W = garside n ^ inf (Set.range σ) (garside n) W * l.prod ∧
      (∀ A ∈ l, A ∈ simples (Set.range σ) (garside n) ∧ A ≠ 1) ∧
      ∀ (l₁ l₂ : List (BraidGroup n)) (A : BraidGroup n), l = l₁ ++ A :: l₂ →
        ∀ Q ∈ simples (Set.range σ) (garside n),
          Q⁻¹ * (A :: l₂).prod ∈ Submonoid.closure (Set.range σ) →
            positiveLength (Set.range σ) Q ≤ positiveLength (Set.range σ) A :=
  (summitHyp n hn).canonicalLength_eq_iff_leftGreedy W s

/-- **The super summit set by normal forms.** It consists of the conjugates of `W` whose left
greedy normal form has at once the greatest exponent of `Δ` and the least number of factors that
occur in the conjugacy class. -/
theorem mem_superSummitSet_iff {n : ℕ} (hn : 2 ≤ n) (W V : BraidGroup n) :
    V ∈ superSummitSet (Set.range σ) (garside n) W ↔ IsConj W V ∧
      (∀ V', IsConj W V' → inf (Set.range σ) (garside n) V' ≤ inf (Set.range σ) (garside n) V) ∧
      ∀ V', IsConj W V' → canonicalLength (Set.range σ) (garside n) V ≤
        canonicalLength (Set.range σ) (garside n) V' :=
  ((summitHyp n hn).summit W).2.2.1 V

end Braid
