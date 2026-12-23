import Canon.Lemmas.FurtherTheory.SphereLinkValue.ClosedPairs

/-!
# Values of tangles at the cuts to which they can be closed

Pairs of ends of a tangle without closed components are closed, without making closed components,
until the strings join the two ends of each pair that is left. A function of such tangles takes at
all results the same value when it does so for two pairs of one component.

## Main definitions and results

* `FurtherTheory.IsValue`: a value at one of these results.
* `FurtherTheory.IsValue.unique`: there is only one.
-/

open Lyubashenko CategoryTheory MonoidalCategory TangleB

namespace FurtherTheory

variable {Z : Type*} (N : ∀ m : ℕ, FramedHom (cutWord m) [] → Z)

/-- The value `z` of `N` is taken at a tangle obtained from `T` by closing pairs of ends, without
making closed components, until the strings join the two ends of each pair that is left. -/
inductive IsValue : ∀ {m : ℕ}, FramedHom (cutWord m) [] → Z → Prop
  | cut {m : ℕ} {f : FramedHom (cutWord m) []} (h : IsCut f) : IsValue f (N m f)
  | close {m i : ℕ} {T : FramedHom (cutWord (m + 1)) []} {z : Z} (hi : i ≤ m)
      (hc : (FramedHom.stacking.comp (closeAt i m) T).NoCircles)
      (h : IsValue (FramedHom.stacking.comp (closeAt i m) T) z) : IsValue T z

theorem exists_isValue : ∀ {m : ℕ} {T : FramedHom (cutWord m) []}, T.NoCircles →
    ∃ z, IsValue N T z
  | 0, T, h => ⟨_, .cut (isCut_iff.2 ⟨h, fun i hi => absurd hi (Nat.not_lt_zero i)⟩)⟩
  | m + 1, T, h => by
    by_cases hT : ∀ i < m + 1, IsLoop T i
    · exact ⟨_, .cut (isCut_iff.2 ⟨h, hT⟩)⟩
    · push Not at hT
      obtain ⟨i, hi, h'⟩ := hT
      have hc := (noCircles_closeAt_comp_iff h (Nat.le_of_lt_succ hi)).2 h'
      obtain ⟨z, hz⟩ := exists_isValue hc
      exact ⟨z, .close (Nat.le_of_lt_succ hi) hc hz⟩

theorem IsValue.noCircles {m : ℕ} {T : FramedHom (cutWord m) []} {z : Z} (h : IsValue N T z) :
    T.NoCircles := by
  cases h with
  | cut h => exact h.1
  | close hi hc h => exact (FramedHom.stacking.noCircles_comp hc).2

variable {N}

/-- **The value does not depend on the pairs that are closed**, when it does not for two pairs of
one component. -/
theorem IsValue.unique (hN : ∀ {m i j : ℕ} (T : FramedHom (cutWord (m + 1)) []), i ≤ m → j ≤ m →
      IsCut (FramedHom.stacking.comp (closeAt i m) T) →
      IsCut (FramedHom.stacking.comp (closeAt j m) T) →
      N m (FramedHom.stacking.comp (closeAt i m) T) =
        N m (FramedHom.stacking.comp (closeAt j m) T)) :
    ∀ {m : ℕ} {T : FramedHom (cutWord m) []} {z z' : Z}, IsValue N T z → IsValue N T z' → z = z'
  | 0, T, z, z', h, h' => by
    cases h
    cases h'
    rfl
  | m + 1, T, z, z', h, h' => by
    have hT := h.noCircles
    cases h with
    | cut h =>
      cases h' with
      | cut h' => rfl
      | close hi hc h' =>
        exact absurd ((isCut_iff.1 h).2 _ (Nat.lt_succ_of_le hi))
          ((noCircles_closeAt_comp_iff hT hi).1 hc)
    | @close _ i _ _ hi hc h =>
      cases h' with
      | cut h' =>
        exact absurd ((isCut_iff.1 h').2 _ (Nat.lt_succ_of_le hi))
          ((noCircles_closeAt_comp_iff hT hi).1 hc)
      | @close _ j _ _ hj hc' h' =>
        have ih : ∀ {T : FramedHom (cutWord m) []} {z z' : Z}, IsValue N T z → IsValue N T z' →
          z = z' := fun h h' => IsValue.unique hN h h'
        by_cases hij : i = j
        · subst hij
          exact ih h h'
        rcases m with _ | m
        · omega
        -- closing two pairs, of which neither is joined when the other is closed
        have join : ∀ {a b : ℕ} (ha : a ≤ m + 1) (hb : b ≤ m + 1), a ≠ b →
            (FramedHom.stacking.comp (closeAt a (m + 1)) T).NoCircles →
            ¬ Follows T a b → ∃ w, IsValue N (FramedHom.stacking.comp (closeAt a (m + 1)) T) w ∧
              IsValue N (FramedHom.stacking.comp (closeAt b (m + 1)) T) w := by
          intro a b ha hb hab hca hf
          obtain ⟨R, ⟨b', hb', e, hR⟩, a', ha', e', hR'⟩ := exists_close_close ha hb hab T
          have hcR : R.NoCircles := by
            rw [← hR, noCircles_closeAt_comp_iff hca hb', isLoop_closeAt_comp_iff ha, e]
            exact hf
          obtain ⟨w, hw⟩ := exists_isValue N hcR
          exact ⟨w, .close hb' (by rwa [hR]) (by rwa [hR]),
            .close ha' (by rwa [hR']) (by rwa [hR'])⟩
        by_cases hf : Follows T i j
        · have hf' : Follows T j i := by
            by_contra h'
            obtain ⟨R, ⟨j', hj', e, hR⟩, i', hi', e', hR'⟩ := exists_close_close hi hj hij T
            have hcR : R.NoCircles := by
              rw [← hR', noCircles_closeAt_comp_iff hc' hi', isLoop_closeAt_comp_iff hj, e']
              exact h'
            rw [← hR, noCircles_closeAt_comp_iff hc hj', isLoop_closeAt_comp_iff hi, e] at hcR
            exact hcR hf
          by_cases hk : ∃ k ≤ m + 1, k ≠ i ∧ ¬ Follows T i k
          · obtain ⟨k, hk, hki, hik⟩ := hk
            obtain ⟨w, hw, hw'⟩ := join hi hk hki.symm hc hik
            obtain ⟨v, hv, hv'⟩ := join hj hk (fun e => hik (e ▸ hf)) hc'
              fun h => hik fun c hc h' => h c hc (hf c hc h')
            rw [ih h hw, ih h' hv, ih hw' hv']
          · push Not at hk
            have cut : ∀ {a : ℕ} (ha : a ≤ m + 1),
                (FramedHom.stacking.comp (closeAt a (m + 1)) T).NoCircles →
                (∀ k ≤ m + 1, k ≠ a → Follows T a k) →
                IsCut (FramedHom.stacking.comp (closeAt a (m + 1)) T) := by
              intro a ha hca h
              refine isCut_iff.2 ⟨hca, fun k hk => (isLoop_closeAt_comp_iff ha).2 (h _ ?_ ?_)⟩
              · split_ifs <;> omega
              · split_ifs <;> omega
            have c₁ := cut hi hc hk
            have c₂ := cut hj hc' fun k hk' hkj => by
              by_cases hki : k = i
              · exact hki ▸ hf'
              · exact fun c hc h => hk k hk' hki c hc (hf' c hc h)
            rw [ih h (.cut c₁), ih h' (.cut c₂), hN T hi hj c₁ c₂]
        · obtain ⟨w, hw, hw'⟩ := join hi hj hij hc hf
          exact (ih h hw).trans (ih h' hw').symm

end FurtherTheory
