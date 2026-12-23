/-
A flip shrinks an edge and blows up the vertex of valence four in the other direction.
-/
import Canon.Lemmas.Links2.TrivalentRibbonGraph.FlipHole

/-!
# A flip shrinks an edge and blows it up in the other direction

Shrinking an edge that is not a loop makes one vertex of valence four out of the two vertices of the
edge.  Up to the names of the two ends of the edge, exactly two trivalent ribbon graphs give the
same graph in this way: the given one and its flip.

## Main statements

* `Published2.TrivalentRibbonGraph.eq_flip_iff_shrink`: the flip is the other one.
-/

namespace Published2.TrivalentRibbonGraph

open FockGoncharov Equiv

variable {E : Type*} [DecidableEq E] (Γ Γ' : TrivalentRibbonGraph E) {k : E}

/-- The next end counterclockwise once the edge `k` is shrunk to a point: the order that arrives at
one end of `k` goes on behind the other end of `k`. -/
def shrink (k : E) (d : E × Bool) : E × Bool :=
  if (Γ.rot d).1 = k then Γ.rot (otherEnd (Γ.rot d)) else Γ.rot d

theorem shrink_rot (h : ¬Γ.IsLoop k) (b : Bool) :
    shrink Γ k (Γ.rot (k, b)) = Γ.rot (Γ.rot (k, b)) :=
  if_neg (rot_rot_ne_edge Γ h b)

theorem shrink_rot_rot (b : Bool) : shrink Γ k (Γ.rot (Γ.rot (k, b))) = Γ.rot (k, !b) := by
  unfold shrink
  rw [Γ.rot_rot_rot, if_pos rfl]
  rfl

/-- The ends at the vertex of valence four are those whose third successor is another end. -/
theorem shrink_shrink_shrink {d : E × Bool} (hd : d.1 ≠ k)
    (h : ∀ b, d ≠ Γ.rot (k, b) ∧ d ≠ Γ.rot (Γ.rot (k, b))) :
    shrink Γ k (shrink Γ k (shrink Γ k d)) = d := by
  have h₁ : (Γ.rot d).1 ≠ k := fun hk => (h (Γ.rot d).2).2 (by
    rw [← hk]
    exact (Γ.rot_rot_rot d).symm)
  have h₂ : (Γ.rot (Γ.rot d)).1 ≠ k := fun hk => (h (Γ.rot (Γ.rot d)).2).1 (by
    rw [← hk]
    exact (Γ.rot_rot_rot d).symm)
  rw [show shrink Γ k d = Γ.rot d from if_neg h₁,
    show shrink Γ k (Γ.rot d) = Γ.rot (Γ.rot d) from if_neg h₂]
  exact (if_neg (by rwa [Γ.rot_rot_rot])).trans (Γ.rot_rot_rot d)

variable {Γ Γ'}

/-- The graph is known from the shrunk one and one end next to the edge. -/
theorem eq_of_shrink_eq (h : ¬Γ.IsLoop k) (h' : ¬Γ'.IsLoop k)
    (hs : ∀ d, d.1 ≠ k → shrink Γ' k d = shrink Γ k d) (hk : Γ'.rot (k, false) = Γ.rot (k, false)) :
    Γ' = Γ := by
  have hq (b : Bool) (hb : Γ'.rot (k, b) = Γ.rot (k, b)) :
      Γ'.rot (Γ'.rot (k, b)) = Γ.rot (Γ.rot (k, b)) := by
    rw [← shrink_rot Γ' h', hb, hs _ (rot_ne_edge Γ h b), shrink_rot Γ h]
  have hr : Γ'.rot (k, true) = Γ.rot (k, true) := by
    have := shrink_rot_rot Γ' (k := k) false
    rw [hq false hk, hs _ (rot_rot_ne_edge Γ h false), shrink_rot_rot Γ] at this
    exact this.symm
  have hb (b : Bool) : Γ'.rot (k, b) = Γ.rot (k, b) := by cases b <;> assumption
  have key : Γ'.rot = Γ.rot := by
    ext1 d
    by_cases hd : d.1 = k
    · rw [show d = (k, d.2) from Prod.ext hd rfl, hb]
    by_cases hd₂ : ∃ b, d = Γ.rot (Γ.rot (k, b))
    · obtain ⟨b, rfl⟩ := hd₂
      rw [Γ.rot_rot_rot, ← hq b (hb b), Γ'.rot_rot_rot]
    have h₁ : (Γ.rot d).1 ≠ k := fun hk => hd₂ ⟨(Γ.rot d).2, by
      rw [← hk]
      exact (Γ.rot_rot_rot d).symm⟩
    have h₂ : (Γ'.rot d).1 ≠ k := fun hk => hd₂ ⟨(Γ'.rot d).2, by
      rw [← hq _ (hb _), ← hk]
      exact (Γ'.rot_rot_rot d).symm⟩
    have := hs d hd
    rwa [show shrink Γ' k d = _ from if_neg h₂, show shrink Γ k d = _ from if_neg h₁] at this
  cases Γ
  cases Γ'
  congr

/-- The vertices after exchanging the names of the two ends of the edge. -/
theorem conj_swap (h : ¬Γ.IsLoop k) (b : Bool) :
    (Γ.conj (swap (k, false) (k, true))).rot (k, b) = Γ.rot (k, !b) := by
  have h₁ : swap (k, false) (k, true) (k, b) = (k, !b) := by cases b <;> simp
  rw [TrivalentRibbonGraph.conj, Perm.mul_apply, Perm.mul_apply, swap_inv, h₁]
  have := rot_ne_edge Γ h (!b)
  exact swap_apply_of_ne_of_ne (fun h => this (congrArg Prod.fst h))
    fun h => this (congrArg Prod.fst h)

theorem conj_swap_of_ne {d : E × Bool} (h₀ : d.1 ≠ k) : (Γ.conj (swap (k, false) (k, true))).rot d =
    swap (k, false) (k, true) (Γ.rot d) := by
  have h : swap (k, false) (k, true) d = d := swap_apply_of_ne_of_ne
    (fun h => h₀ (congrArg Prod.fst h)) fun h => h₀ (congrArg Prod.fst h)
  rw [TrivalentRibbonGraph.conj, Perm.mul_apply, Perm.mul_apply, swap_inv, h]

/-- Exchanging the names of the two ends of the edge does not change the shrunk graph. -/
theorem shrink_conj_swap (h : ¬Γ.IsLoop k) {d : E × Bool} (hd : d.1 ≠ k) :
    shrink (Γ.conj (swap (k, false) (k, true))) k d = shrink Γ k d := by
  unfold shrink
  rw [conj_swap_of_ne hd]
  by_cases hk : (Γ.rot d).1 = k
  · have h₁ (b : Bool) : swap (k, false) (k, true) (k, b) = (k, !b) := by cases b <;> simp
    rw [show Γ.rot d = (k, (Γ.rot d).2) from Prod.ext hk rfl, h₁, if_pos rfl, if_pos rfl]
    exact (conj_swap h _).trans (by cases (Γ.rot d).2 <;> rfl)
  · rw [swap_apply_of_ne_of_ne (fun h => hk (congrArg Prod.fst h))
      (fun h => hk (congrArg Prod.fst h)), if_neg hk, if_neg hk]

theorem not_isLoop_conj_swap (h : ¬Γ.IsLoop k) :
    ¬(Γ.conj (swap (k, false) (k, true))).IsLoop k := by
  have := rot_ne_edge Γ h
  rintro (h' | h') <;> rw [conj_swap h] at h' <;> exact this _ (congrArg Prod.fst h')

/-- The flip does not change the shrunk graph. -/
theorem shrink_flip (h : ¬Γ.IsLoop k) {d : E × Bool} (hd : d.1 ≠ k) :
    shrink (Γ.flip k) k d = shrink Γ k d := by
  have hf := not_isLoop_flip Γ h
  by_cases h₁ : ∃ b, d = Γ.rot (k, b)
  · obtain ⟨b, rfl⟩ := h₁
    rw [shrink_rot Γ h, shrink, (rot_flip Γ h b).2.2, if_pos rfl]
    exact (congrArg _ (congrArg (Prod.mk k) (Bool.not_not b))).trans (rot_flip Γ h b).1
  by_cases h₂ : ∃ b, d = Γ.rot (Γ.rot (k, b))
  · obtain ⟨b, rfl⟩ := h₂
    rw [shrink_rot_rot, shrink, (rot_flip Γ h b).2.1, if_neg (rot_ne_edge Γ h _)]
  have h₃ : (Γ.rot d).1 ≠ k := fun hk => h₂ ⟨(Γ.rot d).2, by
    rw [← hk]
    exact (Γ.rot_rot_rot d).symm⟩
  have h₄ : (Γ.rot (Γ.rot d)).1 ≠ k := fun hk => h₁ ⟨(Γ.rot (Γ.rot d)).2, by
    rw [← hk]
    exact (Γ.rot_rot_rot d).symm⟩
  rw [shrink, rot_flip_of_ne Γ h hd h₃ h₄, if_neg h₃]
  exact (if_neg h₃).symm

/-- **A flip shrinks an edge and blows up the vertex of valence four in the other direction.**  Let
the edge `k` of `Γ` be no loop.  The trivalent ribbon graphs in which `k` is no loop either, and
which become the same graph as `Γ` when `k` is shrunk, are `Γ` and its flip, each with the two ends
of `k` named in either way. -/
theorem eq_flip_iff_shrink (h : ¬Γ.IsLoop k) :
    (Γ' = Γ.flip k ∨ Γ' = (Γ.flip k).conj (swap (k, false) (k, true))) ↔
      ¬Γ'.IsLoop k ∧ (∀ d, d.1 ≠ k → shrink Γ' k d = shrink Γ k d) ∧
        Γ' ≠ Γ ∧ Γ' ≠ Γ.conj (swap (k, false) (k, true)) := by
  have hf := not_isLoop_flip Γ h
  obtain ⟨hn, -⟩ := nodup_ends Γ h
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn
  constructor
  · rintro (rfl | rfl)
    · refine ⟨hf, fun d => shrink_flip h, fun e => ?_, fun e => ?_⟩ <;>
        have := congrArg (fun G : TrivalentRibbonGraph E => G.rot (k, false)) e
      · exact hn.1.1 ((rot_flip Γ h false).1.symm.trans this).symm
      · exact hn.2.1.1 ((rot_flip Γ h false).1.symm.trans (this.trans (conj_swap h false)))
    · refine ⟨not_isLoop_conj_swap hf,
        fun d hd => (shrink_conj_swap hf hd).trans (shrink_flip h hd), fun e => ?_, fun e => ?_⟩ <;>
        have := (conj_swap hf false).symm.trans
          (congrArg (fun G : TrivalentRibbonGraph E => G.rot (k, false)) e)
      · exact hn.1.2.2 ((rot_flip Γ h true).1.symm.trans this).symm
      · exact hn.2.2.1 ((rot_flip Γ h true).1.symm.trans (this.trans (conj_swap h false))).symm
  · rintro ⟨h', hs, h₁, h₂⟩
    have hp : ∃ b, Γ'.rot (k, false) = Γ.rot (k, b) ∨ Γ'.rot (k, false) = Γ.rot (Γ.rot (k, b)) := by
      by_contra hc
      push Not at hc
      have e := shrink_shrink_shrink Γ (rot_ne_edge Γ' h' false) hc
      rw [← hs _ (rot_ne_edge Γ' h' false), shrink_rot Γ' h', ← hs _ (rot_rot_ne_edge Γ' h' false),
        shrink_rot_rot, ← hs _ (rot_ne_edge Γ' h' _), shrink_rot Γ' h'] at e
      obtain ⟨hn', -⟩ := nodup_ends Γ' h'
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hn'
      exact hn'.1.2.2 e.symm
    obtain ⟨b, hb⟩ := hp
    cases b <;> rcases hb with hb | hb
    · exact absurd (eq_of_shrink_eq h h' hs hb) h₁
    · exact Or.inl (eq_of_shrink_eq hf h' (fun d hd => (hs d hd).trans (shrink_flip h hd).symm)
        (hb.trans (rot_flip Γ h false).1.symm))
    · exact absurd (eq_of_shrink_eq (not_isLoop_conj_swap h) h'
        (fun d hd => (hs d hd).trans (shrink_conj_swap h hd).symm)
        (hb.trans (conj_swap h false).symm)) h₂
    · exact Or.inr (eq_of_shrink_eq (not_isLoop_conj_swap hf) h'
        (fun d hd => (hs d hd).trans ((shrink_conj_swap hf hd).trans (shrink_flip h hd)).symm)
        (hb.trans ((conj_swap hf false).trans (rot_flip Γ h true).1).symm))

end Published2.TrivalentRibbonGraph
