/-
The labels of the facets of a closed foam modulo three.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.KhovanovCurves
import Canon.Lemmas.LinkPoly.FoamEvaluation.RegionLabels

/-!
# Labels modulo three

The regions of space around a closed foam are numbered modulo three so that the number goes up by
one across every triangle, in the direction from which its corners turn by the right hand.  The
number below a triangle is its label.

## Main results

* `KhovanovFoam.IsComplex.exists_isLabelling`: the facets of a closed foam have labels.
-/

namespace KhovanovFoam

open GlFoam GlFoam.Triangulation LinkPoly.FoamEvaluation

variable {T : ℕ} {vertex : Fin T → Fin 3 → (ℝ × ℝ) × ℝ}

theorem rightHandOrder_rotate {d u v w : (ℝ × ℝ) × ℝ} (h : RightHandOrder d u v w) :
    RightHandOrder d v w u := by
  rw [RightHandOrder] at h ⊢
  tauto

theorem not_rightHandOrder_self (d u w : (ℝ × ℝ) × ℝ) : ¬ RightHandOrder d u u w := by
  have h0 : det3 d u u = 0 := by
    rw [det3]
    ring
  rintro (h | h | h)
  · exact h.1.ne' h0
  · have := h.2
    rw [det3_swap] at this
    linarith [h.1]
  · exact h.2.ne' h0

/-- Three sides in the order of the right-hand rule differ. -/
theorem ne_of_rightHandOrder {d u v w : (ℝ × ℝ) × ℝ} (h : RightHandOrder d u v w) :
    u ≠ v ∧ v ≠ w ∧ w ≠ u :=
  ⟨fun e => not_rightHandOrder_self d u w (by rwa [← e] at h),
    fun e => not_rightHandOrder_self d v u (by
      have := rightHandOrder_rotate h
      rwa [← e] at this),
    fun e => not_rightHandOrder_self d w v (by
      have := rightHandOrder_rotate (rightHandOrder_rotate h)
      rwa [← e] at this)⟩

namespace IsComplex

variable (h : IsComplex vertex) (hc : ∀ s, ¬ IsBoundary vertex s)
include h hc

/-- Modulo three as many triangles run along an edge in the one direction as in the other. -/
theorem card_sides_eq (v w : (ℝ × ℝ) × ℝ) :
    (∑ s : Fin T × Fin 3 with tail vertex s = v ∧ head vertex s = w, (1 : Fin 3)) =
      ∑ s : Fin T × Fin 3 with tail vertex s = w ∧ head vertex s = v, (1 : Fin 3) := by
  wlog hex : ∃ s, tail vertex s = v ∧ head vertex s = w generalizing v w
  · by_cases hex' : ∃ s, tail vertex s = w ∧ head vertex s = v
    · exact (this w v hex').symm
    · rw [Finset.filter_false_of_mem fun s _ hs => hex ⟨s, hs⟩,
        Finset.filter_false_of_mem fun s _ hs => hex' ⟨s, hs⟩]
  obtain ⟨s, rfl, rfl⟩ := hex
  rcases h.isRegular_or_isBinding hc s with hs | hs
  · have h1 : (Finset.univ.filter fun r : Fin T × Fin 3 => tail vertex r = tail vertex s ∧
        head vertex r = head vertex s) = {s} := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      refine ⟨fun hr => ?_, fun hr => by rw [hr]; exact ⟨rfl, rfl⟩⟩
      refine ((opposite_spec hs).2.2 r (by rw [edge, edge, hr.1, hr.2])).resolve_right fun e => ?_
      exact h.tail_ne_head s (by rw [← hr.1, e, h.tail_opposite hs])
    have h2 : (Finset.univ.filter fun r : Fin T × Fin 3 => tail vertex r = head vertex s ∧
        head vertex r = tail vertex s) = {opposite vertex s} := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      refine ⟨fun hr => ?_, fun hr => by rw [hr]; exact ⟨h.tail_opposite hs, h.head_opposite hs⟩⟩
      refine ((opposite_spec hs).2.2 r (by rw [edge, edge, hr.1, hr.2, Sym2.eq_swap])).resolve_left
        fun e => ?_
      exact h.tail_ne_head s (by rw [← hr.1, e])
    rw [h1, h2, Finset.sum_singleton, Finset.sum_singleton]
  · have h1 : (Finset.univ.filter fun r : Fin T × Fin 3 => tail vertex r = tail vertex s ∧
        head vertex r = head vertex s) = sidesAlong vertex s := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_sidesAlong]
      exact ⟨fun hr => by rw [edge, edge, hr.1, hr.2],
        fun hr => ⟨h.singular_parallel s r hr hs, h.head_eq_of_isBinding hr hs⟩⟩
    have h2 : (Finset.univ.filter fun r : Fin T × Fin 3 => tail vertex r = head vertex s ∧
        head vertex r = tail vertex s) = ∅ := by
      refine Finset.filter_false_of_mem fun r _ hr => h.tail_ne_head s ?_
      rw [← hr.1]
      exact (h.singular_parallel s r (by rw [edge, edge, hr.1, hr.2, Sym2.eq_swap]) hs).symm
    rw [h1, h2, Finset.sum_const, Finset.sum_empty, hs]
    rfl

/-- The facets of a closed foam have labels modulo three. -/
theorem exists_isLabelling : ∃ l, IsLabelling vertex l := by
  obtain ⟨below, above, hab, hface⟩ := exists_regionLabels h.affineIndependent
    h.triangle_injective h.meet (fun _ => (1 : Fin 3)) (h.card_sides_eq hc)
  have hin : ∀ s r : Fin T × Fin 3, tail vertex r = tail vertex s →
      vertex r.1 (r.2 + 2) - tail vertex s = inward vertex r := fun s r hr => by rw [inward, hr]
  -- two sides along a singular edge with no third one between them, by the right-hand rule
  have hbind : ∀ s r : Fin T × Fin 3, IsBinding vertex s → edge vertex r = edge vertex s → r ≠ s →
      (∀ q, edge vertex q = edge vertex s → ¬ RightHandOrder (head vertex s - tail vertex s)
        (inward vertex s) (inward vertex q) (inward vertex r)) → below r.1 = below s.1 + 1 := by
    intro s r hs he hne hq
    have ht : ∀ q, edge vertex q = edge vertex s → tail vertex q = tail vertex s :=
      fun q hq => h.singular_parallel s q hq hs
    have := hface (tail vertex s) (head vertex s) s r hne.symm rfl he fun q hq' => by
      rw [hin s s rfl, hin s q (ht q hq'), hin s r (ht r he)]
      exact hq q hq'
    rw [if_pos rfl, if_pos (ht r he), hab] at this
    exact this.symm
  -- the three sides along a singular edge
  have hthree : ∀ s a b : Fin T × Fin 3, IsBinding vertex s → edge vertex a = edge vertex s →
      edge vertex b = edge vertex s → s ≠ a → a ≠ b → b ≠ s →
      ∀ q, edge vertex q = edge vertex s → q = s ∨ q = a ∨ q = b := by
    intro s a b hs ha hb h1 h2 h3 q hq
    have hsub : ({s, a, b} : Finset (Fin T × Fin 3)) ⊆ sidesAlong vertex s := fun x hx => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact mem_sidesAlong.2 rfl
      · exact mem_sidesAlong.2 ha
      · exact mem_sidesAlong.2 hb
    have hcard : ({s, a, b} : Finset (Fin T × Fin 3)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simpa using h2
      · simpa [not_or] using ⟨h1, h3.symm⟩
    have := Finset.eq_of_subset_of_card_le hsub (by rw [hcard]; exact hs.le)
    have hq' := mem_sidesAlong.2 hq
    rw [← this] at hq'
    simpa using hq'
  have hnext : ∀ s a b : Fin T × Fin 3, IsBinding vertex s → edge vertex a = edge vertex s →
      edge vertex b = edge vertex s → s ≠ a → a ≠ b → b ≠ s →
      ¬ RightHandOrder (head vertex s - tail vertex s) (inward vertex s) (inward vertex b)
        (inward vertex a) → below a.1 = below s.1 + 1 := by
    intro s a b hs ha hb h1 h2 h3 hn
    refine hbind s a hs ha h1.symm fun q hq hr => ?_
    rcases hthree s a b hs ha hb h1 h2 h3 q hq with rfl | rfl | rfl
    · exact (ne_of_rightHandOrder hr).1 rfl
    · exact (ne_of_rightHandOrder hr).2.1 rfl
    · exact hn hr
  have hdir : ∀ s a : Fin T × Fin 3, IsBinding vertex s → edge vertex a = edge vertex s →
      head vertex a - tail vertex a = head vertex s - tail vertex s := fun s a hs ha => by
    rw [h.head_eq_of_isBinding ha hs, h.singular_parallel s a ha hs]
  have hturn : ∀ s s' s'', IsBinding vertex s → IsTurn vertex s s' s'' →
      (s ≠ s' ∧ s' ≠ s'' ∧ s'' ≠ s) ∧ below s'.1 = below s.1 + 2 ∧ below s''.1 = below s.1 + 1 := by
    intro s s' s'' hs ⟨he, he', hr⟩
    have hne := ne_of_rightHandOrder hr
    have h1 : s ≠ s' := fun e => hne.2.2 (by rw [e])
    have h2 : s' ≠ s'' := fun e => hne.2.1 (by rw [e])
    have h3 : s'' ≠ s := fun e => hne.1 (by rw [e])
    have hn := not_rightHandOrder_swap hr
    have e1 := hnext s s'' s' hs he' he h3.symm h2.symm h1.symm hn
    have e2 := hnext s'' s' s ((isBinding_congr he').2 hs) (he.trans he'.symm) he'.symm h2.symm
      h1.symm h3.symm (by
        rw [hdir s s'' hs he']
        exact fun hr' => hn (rightHandOrder_rotate hr'))
    exact ⟨⟨h1, h2, h3⟩, by rw [e2, e1, add_assoc]; rfl, e1⟩
  have hexists : ∀ s, IsBinding vertex s → ∃ s' s'', IsTurn vertex s s' s'' := by
    intro s hs
    obtain ⟨a, ha, hna⟩ := Finset.exists_mem_ne (s := sidesAlong vertex s)
      (by rw [IsBinding] at hs; omega) s
    obtain ⟨b, hb, hnb⟩ := Finset.exists_mem_ne (s := (sidesAlong vertex s).erase s)
      (by rw [Finset.card_erase_of_mem (mem_sidesAlong.2 rfl)]; rw [IsBinding] at hs; omega) a
    have ha' := mem_sidesAlong.1 ha
    have hb' := mem_sidesAlong.1 (Finset.mem_of_mem_erase hb)
    have hbs := Finset.ne_of_mem_erase hb
    by_contra hcon
    push Not at hcon
    have h1 : ¬ RightHandOrder (head vertex s - tail vertex s) (inward vertex s) (inward vertex b)
        (inward vertex a) := fun hr => hcon a b ⟨ha', hb', hr⟩
    have h2 : ¬ RightHandOrder (head vertex s - tail vertex s) (inward vertex s) (inward vertex a)
        (inward vertex b) := fun hr => hcon b a ⟨hb', ha', hr⟩
    have e1 := hnext s a b hs ha' hb' hna.symm hnb.symm hbs h1
    have e2 := hnext s b a hs hb' ha' hbs.symm hnb hna h2
    have e3 := hnext a b s ((isBinding_congr ha').2 hs) (hb'.trans ha'.symm) ha'.symm hnb.symm
      hbs hna.symm (by
        rw [hdir s a hs ha']
        exact fun hr => h1 (rightHandOrder_rotate hr))
    rw [e1, e2] at e3
    revert e3
    generalize below s.1 = x
    revert x
    decide
  refine ⟨below, fun s s' hne he => ⟨fun hs => ?_, fun hs => ?_⟩,
    fun s s' s'' hs ht => (hturn s s' s'' hs ht).2, hexists⟩
  · have hopp := h.regular_opposite s s' hne he hs
    have := hface (tail vertex s) (head vertex s) s s' hne rfl he fun q hq hr => by
      have hne' := ne_of_rightHandOrder hr
      rcases (opposite_spec hs).2.2 q hq with e | e
      · exact hne'.1 (by rw [e])
      · refine hne'.2.1 ?_
        rw [e, ((opposite_spec hs).2.2 s' he).resolve_left hne.symm]
    rw [if_pos rfl, if_neg (by rw [hopp]; exact (h.tail_ne_head s).symm), hab, hab] at this
    exact (add_right_cancel this).symm
  · obtain ⟨a, b, ht⟩ := hexists s hs
    obtain ⟨⟨h1, h2, h3⟩, e1, e2⟩ := hturn s a b hs ht
    have key : ∀ x : Fin 3, x + 2 ≠ x ∧ x + 1 ≠ x := by decide
    rcases hthree s a b hs ht.1 ht.2.1 h1 h2 h3 s' he with rfl | rfl | rfl
    · exact absurd rfl hne
    · rw [e1]; exact (key _).1
    · rw [e2]; exact (key _).2

end IsComplex

end KhovanovFoam
