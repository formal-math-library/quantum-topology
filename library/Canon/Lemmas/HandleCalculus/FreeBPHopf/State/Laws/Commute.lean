/-
Distant operations on layered states commute.
-/
import Canon.Lemmas.HandleCalculus.FreeBPHopf.State.Laws.Disjoint
import Canon.Lemmas.HandleCalculus.FreeBPHopf.State.Laws.Joins

/-!
# Distant operations commute

* `HandleCalculus.FreeBP.OpsData.act_act`: operations at separate positions commute.
-/

universe v u

namespace HandleCalculus.FreeBP

open CategoryTheory MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {X : C}

namespace OpsData

variable (d : OpsData X) {A : C}

/-- A maximum which shares a chord with positions away from it joins two chords. -/
theorem shared_repr {i k : ℕ} {s : d.St A} (hi : i + 1 < (d.layeredOps A).size s)
    (hik : i + 2 ≤ k ∨ k + 2 ≤ i) {x y : ℕ} (hx : x = i ∨ x = i + 1) (hy : y = k ∨ y = k + 1)
    (hm : (d.layeredOps A).mate s x = y) :
    ∃ a b l z, (d.swapData A).Valid (a :: b :: l, z) ∧ Ranged (a :: b :: l) ∧ Has a i ∧
      Has b (i + 1) ∧ (d.swapData A).cls (a :: b :: l, z) = s.1 ∧
      ∃ p, (p = k ∨ p = k + 1) ∧ (Has a p ∨ Has b p) := by
  change (d.swapData A).mate s.1 x = y at hm
  rcases d.cap_repr s hi with ⟨l, z, hv, -, e, -⟩ | ⟨a, b, l, z, hv, hr, ha, hb, -, e, -⟩
  · exfalso
    rw [← e, SwapData.mate_cls] at hm
    obtain ⟨h₁, h₂⟩ := mateIn_left hv.good (u := (i, i + 1)) List.mem_cons_self
    simp only at h₁ h₂
    rcases hx with rfl | rfl
    · rw [h₁] at hm
      omega
    · rw [h₂] at hm
      omega
  · refine ⟨a, b, l, z, hv, hr, ha, hb, e, y, hy, ?_⟩
    rw [← e, SwapData.mate_cls] at hm
    have hlt := hv.good.lt a (by simp)
    have hlt' := hv.good.lt b (by simp)
    rcases hx with rfl | rfl
    · rw [mateIn_of_mem hv.good (by simp) ha] at hm
      refine Or.inl ?_
      unfold Has farEnd at *
      split_ifs at hm <;> omega
    · rw [mateIn_of_mem hv.good (u := b) (by simp) hb] at hm
      refine Or.inr ?_
      unfold Has farEnd at *
      split_ifs at hm <;> omega

/-- Operations at separate positions commute. -/
theorem act_act (hd : OpsLaws d) (g g' : Gen) (i j : ℕ) (s : d.St A) (h : i + g.arity ≤ j)
    (h' : j + g'.arity ≤ (d.layeredOps A).size s) :
    (d.layeredOps A).act g' (j + g.coarity - g.arity) ((d.layeredOps A).act g i s) =
      (d.layeredOps A).act g i ((d.layeredOps A).act g' j s) := by
  by_cases hsep : ∀ x y, i ≤ x → x < i + g.arity → j ≤ y → y < j + g'.arity →
      (d.layeredOps A).mate s x ≠ y
  · exact d.act_act_of_apart g g' i j s h h' hsep
  push Not at hsep
  obtain ⟨x, y, hx₁, hx₂, hy₁, hy₂, hm⟩ := hsep
  have hn : (d.layeredOps A).size (d.act g i s) = (d.layeredOps A).size s + g.coarity - g.arity :=
    d.size_act g i s (by omega)
  have hn' : (d.layeredOps A).size (d.act g' j s) =
      (d.layeredOps A).size s + g'.coarity - g'.arity := d.size_act g' j s h'
  change (d.swapData A).ends (d.act g i s).1 = _ at hn
  change (d.swapData A).ends (d.act g' j s).1 = _ at hn'
  refine Subtype.ext ?_
  show (d.act g' (j + g.coarity - g.arity) (d.act g i s)).1 = (d.act g i (d.act g' j s)).1
  rw [d.act_val (s := d.act g i s) (show _ + g'.arity ≤ _ by rw [hn]; omega),
    d.act_val (s := d.act g' j s) (show i + g.arity ≤ _ by rw [hn']; omega),
    d.act_val (show i + g.arity ≤ (d.swapData A).ends s.1 from
      Nat.le_trans h (Nat.le_trans (Nat.le_add_right _ _) h')), d.act_val h']
  cases g with
  | cup =>
    simp only [Gen.arity] at hx₂
    omega
  | lam =>
    simp only [Gen.arity] at hx₂
    omega
  | cross o =>
    simp only [Gen.arity, Gen.coarity] at h hx₂ ⊢
    cases g' with
    | cup =>
      simp only [Gen.arity] at hy₂
      omega
    | lam =>
      simp only [Gen.arity] at hy₂
      omega
    | cross o' =>
      rw [Nat.add_sub_cancel]
      exact SwapData.cross_comm _ (Or.inl h) s.2.isValid
    | cap =>
      rw [Nat.add_sub_cancel]
      simp only [Gen.arity] at hy₂ h'
      have hm' : (d.layeredOps A).mate s y = x := by
        rw [← hm]
        exact (d.mate_spec s (x := x) (by omega)).2.1
      obtain ⟨a, b, l, z, hv, hr, ha, hb, e, hs⟩ := d.shared_repr (i := j) (k := i) (by omega)
        (Or.inr h) (show y = j ∨ y = j + 1 by omega) (show x = i ∨ x = i + 1 by omega) hm'
      have key := d.cap_cross_shared hd (o := o) hv hr ha hb (Or.inr h) (by
        rw [← SwapData.ends_cls (d.swapData A) _ z, e]
        show i + 1 < (d.layeredOps A).size s
        omega) hs
      rw [show genShift .cap j i = i from if_pos (by omega), e] at key
      exact key.symm
  | cap =>
    simp only [Gen.arity, Gen.coarity] at h hx₂ ⊢
    obtain ⟨a, b, l, z, hv, hr, ha, hb, e, hs⟩ := d.shared_repr (i := i) (k := j) (s := s)
      (Nat.lt_of_lt_of_le (show i + 1 < j by omega) (Nat.le_trans (Nat.le_add_right _ _) h'))
      (Or.inl h) (show x = i ∨ x = i + 1 by omega)
      (show y = j ∨ y = j + 1 by cases g' <;> simp only [Gen.arity] at hy₂ <;> omega) hm
    have hsh : genShift .cap i j = j + 0 - 2 := if_neg (by omega)
    cases g' with
    | cup =>
      simp only [Gen.arity] at hy₂
      omega
    | lam =>
      simp only [Gen.arity] at hy₂
      omega
    | cross o' =>
      have key := d.cap_cross_shared hd (o := o') hv hr ha hb (Or.inl h) (by
        rw [← SwapData.ends_cls (d.swapData A) _ z, e]
        exact h') hs
      rw [hsh, e] at key
      exact key
    | cap =>
      have key := d.cap_cap_shared hd h hv hr ha hb (by
        rw [← SwapData.ends_cls (d.swapData A) _ z, e]
        exact h') hs
      rw [hsh, e] at key
      exact key

end OpsData

end HandleCalculus.FreeBP
