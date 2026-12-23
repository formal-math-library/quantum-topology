/-
Face paths across a flip of a trivalent ribbon graph.
-/
import Canon.FockGoncharov.Flip
import Mathlib.GroupTheory.Perm.List

/-!
# Face paths across a flip

A flip of a trivalent ribbon graph at an edge leaves the order in which the other oriented edges
follow one another on the face paths as it is.

## Main statements

* `Published2.TrivalentRibbonGraph.rot_flip`: the cyclic order at the vertices of the new edge.
* `Published2.TrivalentRibbonGraph.hole_flip_skip`, `hole_skip_flip`: oriented edges on the same
  face path before the flip lead to the same face path after it, and conversely.
-/

namespace Published2.TrivalentRibbonGraph

open FockGoncharov Equiv

variable {E : Type*} (Γ : TrivalentRibbonGraph E) {k : E}

theorem left_eq {d y : E × Bool} (h : Γ.rot y = otherEnd d) : Γ.left d = y :=
  Perm.inv_eq_iff_eq.2 h.symm

theorem hole_left (d : E × Bool) : Γ.hole (Γ.left d) = Γ.hole d :=
  Quotient.sound (Perm.sameCycle_apply_left.2 (Perm.SameCycle.refl _ _))

/-- The other ends at the two vertices of an edge that is not a loop are different. -/
theorem nodup_ends (h : ¬Γ.IsLoop k) :
    [Γ.rot (k, false), Γ.rot (Γ.rot (k, false)), Γ.rot (k, true), Γ.rot (Γ.rot (k, true))].Nodup ∧
      ∀ b, (k, b) ∉
        [Γ.rot (k, false), Γ.rot (Γ.rot (k, false)), Γ.rot (k, true), Γ.rot (Γ.rot (k, true))] := by
  obtain ⟨h₁, h₂⟩ := not_or.1 h
  have h₃ : ∀ d, Γ.rot (Γ.rot d) ≠ d := fun d h =>
    Γ.rot_ne d (by have := Γ.rot_rot_rot d; rwa [h] at this)
  have h₄ := Γ.rot_ne
  have h₅ := Γ.rot_rot_rot
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
    Γ.rot.injective.eq_iff, and_true, List.nodup_nil, Bool.forall_bool]
  grind

theorem rot_ne_edge (h : ¬Γ.IsLoop k) (b : Bool) : (Γ.rot (k, b)).1 ≠ k := fun hk =>
  (nodup_ends Γ h).2 (Γ.rot (k, b)).2 (by
    rw [show (k, (Γ.rot (k, b)).2) = Γ.rot (k, b) from Prod.ext hk.symm rfl]
    cases b <;> simp)

theorem rot_rot_ne_edge (h : ¬Γ.IsLoop k) (b : Bool) : (Γ.rot (Γ.rot (k, b))).1 ≠ k := fun hk =>
  (nodup_ends Γ h).2 (Γ.rot (Γ.rot (k, b))).2 (by
    rw [show (k, (Γ.rot (Γ.rot (k, b))).2) = Γ.rot (Γ.rot (k, b)) from Prod.ext hk.symm rfl]
    cases b <;> simp)

theorem left_ne_edge (h : ¬Γ.IsLoop k) (b : Bool) : (Γ.left (k, b)).1 ≠ k := by
  rw [left_eq Γ (y := Γ.rot (Γ.rot (k, !b))) (Γ.rot_rot_rot _)]
  exact rot_rot_ne_edge Γ h _

variable [DecidableEq E]

private theorem exists_flip_eq_conj (h : ¬Γ.IsLoop k) : ∃ g : Perm (E × Bool),
    Γ.flip k = Γ.conj g ∧ (∀ b, g (k, b) = (k, b)) ∧
      (∀ b, g (Γ.rot (k, b)) = Γ.rot (Γ.rot (k, b))) ∧
      (∀ b, g (Γ.rot (Γ.rot (k, b))) = Γ.rot (k, !b)) ∧
      ∀ d, (∀ b, d ≠ Γ.rot (k, b)) → (∀ b, d ≠ Γ.rot (Γ.rot (k, b))) → g d = d := by
  obtain ⟨hn, hk⟩ := nodup_ends Γ h
  refine ⟨[Γ.rot (k, false), Γ.rot (Γ.rot (k, false)), Γ.rot (k, true),
      Γ.rot (Γ.rot (k, true))].formPerm, ?_, fun b => List.formPerm_apply_of_notMem (hk b), ?_, ?_,
      fun d h₁ h₂ => List.formPerm_apply_of_notMem (by simp [h₁, h₂])⟩
  · simp only [List.formPerm_cons_cons, List.formPerm_singleton, mul_one, ← mul_assoc]
    exact if_neg h
  · rintro ⟨⟩
    exacts [List.formPerm_apply_getElem _ hn 0 (by simp),
      List.formPerm_apply_getElem _ hn 2 (by simp)]
  · rintro ⟨⟩
    exacts [List.formPerm_apply_getElem _ hn 1 (by simp), List.formPerm_apply_getLast _ [_, _, _]]

/-- The cyclic order of the edge ends at the two vertices of the new edge. -/
theorem rot_flip (h : ¬Γ.IsLoop k) (b : Bool) :
    (Γ.flip k).rot (k, b) = Γ.rot (Γ.rot (k, b)) ∧
      (Γ.flip k).rot (Γ.rot (Γ.rot (k, b))) = Γ.rot (k, !b) ∧
      (Γ.flip k).rot (Γ.rot (k, b)) = (k, !b) := by
  obtain ⟨g, hf, h₁, h₂, h₃, -⟩ := exists_flip_eq_conj Γ h
  have hc : ∀ d, (Γ.flip k).rot (g d) = g (Γ.rot d) := fun d => by
    simp [hf, TrivalentRibbonGraph.conj]
  refine ⟨?_, ?_, ?_⟩
  · rw [← h₂, ← hc, h₁]
  · rw [← h₃, ← hc, h₂]
  · have := hc (Γ.rot (Γ.rot (k, !b)))
    rwa [h₃, Γ.rot_rot_rot, h₁, Bool.not_not] at this

/-- The cyclic order at the other vertices does not change. -/
theorem rot_flip_of_ne (h : ¬Γ.IsLoop k) {d : E × Bool} (h₀ : d.1 ≠ k) (h₁ : (Γ.rot d).1 ≠ k)
    (h₂ : (Γ.rot (Γ.rot d)).1 ≠ k) : (Γ.flip k).rot d = Γ.rot d := by
  obtain ⟨g, hf, -, -, -, hg⟩ := exists_flip_eq_conj Γ h
  have hd : g d = d := hg d (fun b hb => h₂ (by rw [hb, Γ.rot_rot_rot]))
    fun b hb => h₁ (by rw [hb, Γ.rot_rot_rot])
  have hd' : g (Γ.rot d) = Γ.rot d := hg _ (fun b hb => h₀ (by rw [Γ.rot.injective hb]))
    fun b hb => h₂ (by rw [hb, Γ.rot_rot_rot])
  have hc : (Γ.flip k).rot (g d) = g (Γ.rot d) := by simp [hf, TrivalentRibbonGraph.conj]
  rwa [hd, hd'] at hc

theorem not_isLoop_flip (h : ¬Γ.IsLoop k) : ¬(Γ.flip k).IsLoop k := by
  have := fun b => rot_rot_ne_edge Γ h b
  rintro (h' | h') <;> rw [(rot_flip Γ h _).1] at h' <;> exact this _ (congrArg Prod.fst h')

/-- The first oriented edge that does not run along `k`, on the face path of `Γ` from `d` on, when
the edge `k` is not a loop. -/
def skip (k : E) (d : E × Bool) : E × Bool :=
  if d.1 = k then Γ.left d else d

theorem skip_of_ne {d : E × Bool} (h : d.1 ≠ k) : skip Γ k d = d := if_neg h

theorem skip_self (b : Bool) : skip Γ k (k, b) = Γ.left (k, b) := if_pos rfl

theorem hole_skip (d : E × Bool) : Γ.hole (skip Γ k d) = Γ.hole d := by
  unfold skip
  split_ifs
  · exact hole_left Γ d
  · rfl

/-- The oriented edges off `k` follow one another on the face paths in the same way before and after
the flip at `k`. -/
theorem skip_left (h : ¬Γ.IsLoop k) {d : E × Bool} (hd : d.1 ≠ k) :
    skip Γ k (Γ.left d) = skip (Γ.flip k) k ((Γ.flip k).left d) := by
  by_cases h₁ : ∃ b, otherEnd d = Γ.rot (k, b)
  · obtain ⟨b, hb⟩ := h₁
    rw [left_eq Γ hb.symm, skip_self, left_eq Γ (y := Γ.rot (Γ.rot (k, !b))) (Γ.rot_rot_rot _),
      left_eq (Γ.flip k) (y := Γ.rot (Γ.rot (k, !b))), skip_of_ne _ (rot_rot_ne_edge Γ h _)]
    rw [(rot_flip Γ h _).2.1, Bool.not_not, hb]
  by_cases h₂ : ∃ b, otherEnd d = Γ.rot (Γ.rot (k, b))
  · obtain ⟨b, hb⟩ := h₂
    rw [left_eq Γ hb.symm, skip_of_ne _ (rot_ne_edge Γ h b),
      left_eq (Γ.flip k) ((rot_flip Γ h b).1.trans hb.symm), skip_self,
      left_eq (Γ.flip k) (rot_flip Γ h b).2.2]
  have hy : Γ.rot (Γ.left d) = otherEnd d := Γ.rot.apply_symm_apply _
  have hk : (Γ.left d).1 ≠ k := fun hk => h₁ ⟨(Γ.left d).2, by rw [← hy, ← hk]⟩
  have hr : (Γ.flip k).rot (Γ.left d) = otherEnd d := by
    rw [rot_flip_of_ne Γ h hk (by rwa [hy]) fun hk => h₂ ⟨(Γ.rot (otherEnd d)).2, ?_⟩, hy]
    rw [hy] at hk
    rw [← hk, Prod.mk.eta, Γ.rot_rot_rot]
  rw [left_eq _ hr, skip_of_ne _ hk, skip_of_ne _ hk]

/-- Oriented edges on one face path lead to one face path of another graph, when the oriented edges
off `k` follow one another in the same way. -/
private theorem hole_skip_congr {Γ Δ : TrivalentRibbonGraph E} (h : ¬Γ.IsLoop k)
    (hs : ∀ {d : E × Bool}, d.1 ≠ k → skip Γ k (Γ.left d) = skip Δ k (Δ.left d))
    {d d' : E × Bool} (hd : Γ.hole d = Γ.hole d') :
    Δ.hole (skip Γ k d) = Δ.hole (skip Γ k d') := by
  have h1 : ∀ d, Δ.hole (skip Γ k (Γ.left d)) = Δ.hole (skip Γ k d) := fun d => by
    by_cases hk : d.1 = k
    · obtain ⟨e, b⟩ := d
      obtain rfl : e = k := hk
      rw [skip_self, skip_of_ne _ (left_ne_edge Γ h b)]
    · rw [hs hk, hole_skip, hole_left, skip_of_ne _ hk]
  obtain ⟨i, rfl⟩ : Γ.left.SameCycle d d' := Quotient.exact hd
  have h2 : ∀ j : ℤ, Δ.hole (skip Γ k ((Γ.left ^ (j + 1)) d)) =
      Δ.hole (skip Γ k ((Γ.left ^ j) d)) := fun j => by
    rw [add_comm, zpow_one_add, Perm.mul_apply, h1]
  clear hd
  induction i with
  | zero => rfl
  | succ n ih => rw [ih, h2]
  | pred n ih => rw [ih, ← h2 (-n - 1), sub_add_cancel]

/-- Oriented edges on the same face path lead to the same face path of the flipped graph. -/
theorem hole_flip_skip {d d' : E × Bool} (hd : Γ.hole d = Γ.hole d') :
    (Γ.flip k).hole (skip Γ k d) = (Γ.flip k).hole (skip Γ k d') := by
  by_cases h : Γ.IsLoop k
  · rw [show Γ.flip k = Γ from if_pos h, hole_skip, hole_skip, hd]
  · exact hole_skip_congr h (skip_left Γ h) hd

/-- Oriented edges on the same face path of the flipped graph lead to the same face path. -/
theorem hole_skip_flip {d d' : E × Bool} (hd : (Γ.flip k).hole d = (Γ.flip k).hole d') :
    Γ.hole (skip (Γ.flip k) k d) = Γ.hole (skip (Γ.flip k) k d') := by
  by_cases h : Γ.IsLoop k
  · rw [show Γ.flip k = Γ from if_pos h] at hd ⊢
    rw [hole_skip, hole_skip, hd]
  · exact hole_skip_congr (not_isLoop_flip Γ h) (fun h' => (skip_left Γ h h').symm) hd

private theorem skip_ne_edge {Γ : TrivalentRibbonGraph E} (h : ¬Γ.IsLoop k) (d : E × Bool) :
    (skip Γ k d).1 ≠ k := by
  by_cases hk : d.1 = k
  · obtain ⟨e, b⟩ := d
    obtain rfl : e = k := hk
    rw [skip_self]
    exact left_ne_edge Γ h b
  · rwa [skip_of_ne Γ hk]

theorem hole_skip_flip_skip (d : E × Bool) :
    Γ.hole (skip (Γ.flip k) k (skip Γ k d)) = Γ.hole d := by
  by_cases h : Γ.IsLoop k
  · rw [show Γ.flip k = Γ from if_pos h, hole_skip, hole_skip]
  · rw [skip_of_ne _ (skip_ne_edge h d), hole_skip]

theorem hole_flip_skip_skip (d : E × Bool) :
    (Γ.flip k).hole (skip Γ k (skip (Γ.flip k) k d)) = (Γ.flip k).hole d := by
  by_cases h : Γ.IsLoop k
  · rw [show Γ.flip k = Γ from if_pos h, hole_skip, hole_skip]
  · rw [skip_of_ne _ (skip_ne_edge (not_isLoop_flip Γ h) d), hole_skip]

end Published2.TrivalentRibbonGraph
