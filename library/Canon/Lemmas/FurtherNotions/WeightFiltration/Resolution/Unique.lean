/-
The centre of a weighted set of functions at a point is unique.
-/
import Canon.Lemmas.FurtherNotions.WeightFiltration.Resolution.Admissible
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic

/-!
# Chains have the least weights

At a point, given by a local ring, a chain of a weighted set `E` is compared with any list of
functions that vanish at the point, for which the members of `E` have at least their weights.

## Main results

* `FurtherNotions.WeightFiltration.IsChain.lt_or_eq`: the chain has the smaller list of weights in the
  lexicographic order, unless the two lists of weights agree, and then the functions of weight at
  least `c` are the same for both.
-/

open IsLocalRing

namespace FurtherNotions.WeightFiltration

variable {A : Type*} [CommRing A] [IsLocalRing A]

/-- If the members of a list vanish at the point, then so do all functions of positive weight, also
modulo functions that vanish at the point. -/
theorem weightIdeal_sup_le_maximalIdeal {l : List (A × ℚ)} (hl : ∀ q ∈ l, q.1 ∈ maximalIdeal A)
    {P : List A} (hP : ∀ y ∈ P, y ∈ maximalIdeal A) {c : ℚ} (hc : 0 < c) :
    weightIdeal l c ⊔ Ideal.span {z | z ∈ P} ≤ maximalIdeal A :=
  sup_le (weightIdeal_le_of_pos hl hc) (Ideal.span_le.2 hP)

variable [Algebra ℚ A]

/-- **Exchange.** If `g` has weight `w`, the largest weight of a member of the list, and is a
coordinate over `P`, then `g` can take the place of a member of the list of weight `w`. -/
theorem exists_exchange {P : List A} (hP : ∀ y ∈ P, y ∈ maximalIdeal A) {D : Derivation ℚ A A}
    (hD : ∀ y ∈ P, D y = 0) {w : ℚ} (hw : 0 < w) {l : List (A × ℚ)}
    (hsort : l.Pairwise fun p q ↦ q.2 ≤ p.2) (hl : ∀ q ∈ l, q.1 ∈ maximalIdeal A ∧ 0 < q.2)
    (hlw : ∀ q ∈ l, q.2 ≤ w) {g : A} (hg : g ∈ weightIdeal l w ⊔ Ideal.span {z | z ∈ P})
    (hDg : D g ∉ maximalIdeal A) :
    ∃ l₁ z l₂, l = l₁ ++ (z, w) :: l₂ ∧ (∀ q ∈ l₁, q.2 = w) ∧
      z ∈ weightIdeal ((g, w) :: (l₁ ++ l₂)) w ⊔ Ideal.span {z | z ∈ P} := by
  induction l generalizing g with
  | nil =>
    refine absurd ?_ hDg
    have := apply_mem_weightIdeal_sup (l := []) (half_pos hw).le (by simp) hD hg
    exact weightIdeal_sup_le_maximalIdeal (by simp) hP (by linarith) this
  | cons q l ih =>
    obtain ⟨z, v⟩ := q
    obtain rfl : v = w := by
      refine (hlw _ List.mem_cons_self).antisymm (not_lt.1 fun hvw ↦ hDg ?_)
      refine weightIdeal_sup_le_maximalIdeal (fun q hq ↦ (hl q hq).1) hP (sub_pos.2 hvw)
        (apply_mem_weightIdeal_sup (hl _ List.mem_cons_self).2.le (fun q hq ↦ .inl ?_) hD hg)
      rcases List.mem_cons.1 hq with rfl | hq
      exacts [le_rfl, List.rel_of_pairwise_cons hsort hq]
    have hz : z ∈ maximalIdeal A := (hl _ List.mem_cons_self).1
    have hg' : g ∈ weightIdeal l v ⊔ Ideal.span {z} ⊔ Ideal.span {z | z ∈ P} :=
      sup_le_sup_right (weightIdeal_cons_le (z, v) l v) _ hg
    rw [sup_right_comm] at hg'
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hg'
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.1 hb
    by_cases hb' : b ∈ maximalIdeal A
    · have hDa : D a ∉ maximalIdeal A := by
        intro h
        refine hDg ?_
        rw [map_add, D.leibniz]
        exact add_mem h (add_mem (Ideal.mul_mem_right _ _ hz) (Ideal.mul_mem_right _ _ hb'))
      obtain ⟨l₁, z', l₂, rfl, h₁, h₂⟩ := ih hsort.of_cons (fun q hq ↦ hl q (by simp [hq]))
        (fun q hq ↦ hlw q (by simp [hq])) ha hDa
      refine ⟨(z, v) :: l₁, z', l₂, by simp, ?_, ?_⟩
      · intro q hq
        rcases List.mem_cons.1 hq with rfl | hq
        exacts [rfl, h₁ q hq]
      · refine (sup_le (weightIdeal_le_sup (fun q hq ↦ ?_) v) le_sup_right :
          weightIdeal ((a, v) :: (l₁ ++ l₂)) v ⊔ Ideal.span {z | z ∈ P} ≤ _) h₂
        refine Ideal.mem_sup_left ?_
        rcases List.mem_cons.1 hq with rfl | hq
        · have h₃ := mem_weightIdeal_of_mem (l := (a + z * b, v) :: ((z, v) :: l₁ ++ l₂))
            (p := (a + z * b, v)) (by simp)
          have h₄ := mem_weightIdeal_of_mem (l := (a + z * b, v) :: ((z, v) :: l₁ ++ l₂))
            (p := (z, v)) (by simp)
          simpa using sub_mem h₃ (Ideal.mul_mem_right b _ h₄)
        · exact mem_weightIdeal_of_mem (by simp_all)
    · refine ⟨[], z, l, rfl, by simp, ?_⟩
      obtain ⟨c, hc⟩ := (notMem_maximalIdeal.1 hb').exists_right_inv
      have h₁ := Ideal.mul_mem_left _ c (sub_mem (Ideal.mem_sup_left
        (fst_mem_weightIdeal_cons (a + z * b, v) l))
        (sup_le_sup_right (weightIdeal_le_cons (a + z * b, v) l v) _ ha))
      rwa [show c * ((a + z * b) - a) = z by linear_combination z * hc] at h₁

/-- **A chain has the least weights.** Let `E` be a weighted set of functions, and let `l₂` be a
list, ordered by decreasing weight, of functions that vanish at the point, for which the members of
`E` have at least their weights. Then each chain `l` of `E` has the smaller weights in the
lexicographic order, or `l` and `l₂` have the same weights; in the second case the members of `l`
vanish at the point, and `l` and `l₂` give the same functions of weight at least `c`, for all
`c`. -/
theorem IsChain.lt_or_eq {P : List A} {E : Set (ℚ × A)} {l : List (A × ℚ)} (h : IsChain P E l)
    (hP : ∀ y ∈ P, y ∈ maximalIdeal A) {l₂ : List (A × ℚ)}
    (hsort : l₂.Pairwise fun p q ↦ q.2 ≤ p.2) (hl₂ : ∀ q ∈ l₂, q.1 ∈ maximalIdeal A ∧ 0 < q.2)
    (hE : ∀ p ∈ E, p.2 ∈ weightIdeal l₂ p.1 ⊔ Ideal.span {z | z ∈ P}) :
    l.map Prod.snd < l₂.map Prod.snd ∨ l.map Prod.snd = l₂.map Prod.snd ∧
      (∀ p ∈ l, p.1 ∈ maximalIdeal A) ∧ ∀ c, weightIdeal l c ⊔ Ideal.span {z | z ∈ P} =
        weightIdeal l₂ c ⊔ Ideal.span {z | z ∈ P} := by
  induction h generalizing l₂ with
  | nil =>
    rcases l₂ with _ | ⟨q, l₂⟩
    · simp
    · simp
  | @cons P E y w l hw hy hD hl h ih =>
    obtain ⟨D, hDP, hDy⟩ := hD
    have h1 : (1 : A) ∉ maximalIdeal A :=
      (Ideal.ne_top_iff_one _).1 (maximalIdeal.isMaximal A).ne_top
    rcases l₂ with _ | ⟨⟨z, v⟩, l₂⟩
    · refine absurd ?_ h1
      have := apply_mem_weightIdeal_sup (half_pos hw).le (by simp) hDP
        (derived.mem_weightIdeal hw.le (l := []) (by simp) hE hy)
      rw [← hDy]
      exact weightIdeal_sup_le_maximalIdeal (by simp) hP (by linarith) this
    have hv : ∀ q ∈ (z, v) :: l₂, q.2 ≤ v := by
      intro q hq
      rcases List.mem_cons.1 hq with rfl | hq
      exacts [le_rfl, List.rel_of_pairwise_cons hsort hq]
    rcases lt_trichotomy w v with hwv | rfl | hwv
    · exact .inl (List.cons_lt_cons_iff.2 (.inl hwv))
    · have hy' := derived.mem_weightIdeal hw.le hv hE hy
      have hym : y ∈ maximalIdeal A :=
        weightIdeal_sup_le_maximalIdeal (fun q hq ↦ (hl₂ q hq).1) hP hw hy'
      obtain ⟨l₁, z', l₃, h₁₃, h₁, hz'⟩ :=
        exists_exchange hP hDP hw hsort hl₂ hv hy' (by rwa [hDy])
      have hmap : ((z, w) :: l₂).map Prod.snd = w :: (l₁ ++ l₃).map Prod.snd := by
        have : l₁.map Prod.snd = List.replicate l₁.length w :=
          List.eq_replicate_iff.2 ⟨by simp, List.forall_mem_map.2 h₁⟩
        rw [h₁₃, List.map_append, List.map_cons, List.map_append, this, ← List.cons_append,
          ← List.replicate_succ, List.replicate_succ', List.append_assoc, List.singleton_append]
      have hsub : (l₁ ++ l₃).Sublist ((z, w) :: l₂) := by
        rw [h₁₃]
        exact (List.Sublist.refl l₁).append (List.sublist_cons_self _ _)
      have hle (c : ℚ) : weightIdeal ((z, w) :: l₂) c ⊔ Ideal.span {z | z ∈ P} ≤
          weightIdeal ((y, w) :: (l₁ ++ l₃)) c ⊔ Ideal.span {z | z ∈ P} := by
        refine sup_le (weightIdeal_le_sup (fun q hq ↦ ?_) c) le_sup_right
        rw [h₁₃] at hq
        rcases List.mem_append.1 hq with hq | hq
        · exact Ideal.mem_sup_left (mem_weightIdeal_of_mem (by simp [hq]))
        · rcases List.mem_cons.1 hq with rfl | hq
          · exact hz'
          · exact Ideal.mem_sup_left (mem_weightIdeal_of_mem (by simp [hq]))
      specialize ih (l₂ := l₁ ++ l₃) ?_ (hsort.sublist hsub) (fun q hq ↦ hl₂ q (hsub.subset hq)) ?_
      · intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        exacts [hym, hP x hx]
      · exact fun p hp ↦ weightIdeal_cons_sup_le y w _ P p.1
          (hle _ (derived.mem_weightIdeal hw.le hv hE hp))
      rw [hmap, List.map_cons]
      rcases ih with ih | ⟨ih, ih₁, ih₂⟩
      · exact .inl (List.cons_lt_cons_iff.2 (.inr ⟨rfl, ih⟩))
      · refine .inr ⟨by rw [ih], ?_, fun c ↦ le_antisymm ?_ ?_⟩
        · intro p hp
          rcases List.mem_cons.1 hp with rfl | hp
          exacts [hym, ih₁ p hp]
        · refine sup_le (weightIdeal_le_sup (fun q hq ↦ ?_) c) le_sup_right
          rcases List.mem_cons.1 hq with rfl | hq
          · exact hy'
          · have := (ih₂ q.2).le (Ideal.mem_sup_left (mem_weightIdeal_of_mem hq))
            rw [span_mem_cons] at this
            refine (sup_le ?_ (sup_le ?_ le_sup_right) :
              _ ≤ weightIdeal ((z, w) :: l₂) q.2 ⊔ _) this
            · exact le_sup_of_le_left (weightIdeal_mono hsub.subset _)
            · rw [Ideal.span_singleton_le_iff_mem]
              exact sup_le_sup_right (weightIdeal_antitone ((z, w) :: l₂) (hl q hq)) _ hy'
        · refine (hle c).trans (sup_le (weightIdeal_le_sup (fun q hq ↦ ?_) c) le_sup_right)
          rcases List.mem_cons.1 hq with rfl | hq
          · exact Ideal.mem_sup_left (fst_mem_weightIdeal_cons (y, w) l)
          · have := (ih₂ q.2).ge (Ideal.mem_sup_left (mem_weightIdeal_of_mem hq))
            rw [span_mem_cons] at this
            refine (sup_le ?_ (sup_le ?_ le_sup_right) : _ ≤ weightIdeal ((y, w) :: l) q.2 ⊔ _) this
            · exact le_sup_of_le_left (weightIdeal_le_cons _ _ _)
            · rw [Ideal.span_singleton_le_iff_mem]
              exact Ideal.mem_sup_left (weightIdeal_antitone _ (hv q (hsub.subset hq))
                (fst_mem_weightIdeal_cons (y, w) l))
    · refine absurd ?_ h1
      have := apply_mem_weightIdeal_sup (hl₂ _ List.mem_cons_self).2.le
        (fun q hq ↦ .inl (hv q hq)) hDP
        (derived.mem_weightIdeal hw.le (fun q hq ↦ (hv q hq).trans hwv.le) hE hy)
      rw [← hDy]
      exact weightIdeal_sup_le_maximalIdeal (fun q hq ↦ (hl₂ q hq).1) hP (sub_pos.2 hwv) this

end FurtherNotions.WeightFiltration
