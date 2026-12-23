import Canon.CombinatorialMap.Branching
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Data.Fintype.EquivFin

/-!
# Every trivalent map has a branching

At each vertex pair two of the three darts and take two copies of the map, pairing the remaining
dart with its copy. The darts now carry two involutions without fixed points, the edges and the
pairs, so they lie on alternating cycles of even length, and the darts of each cycle can be
marked alternately as tails and heads. On one copy this is an orientation in which the two paired
darts of each vertex differ.

## Main results

* `LatticeConjectures.exists_alternating_marking`: two involutions without fixed points have a
  common alternating marking.
* `LatticeConjectures.exists_isBranching`: every trivalent map has a branching.
-/

namespace LatticeConjectures

open Equiv Equiv.Perm

/-- Two involutions without fixed points have a marking that both of them reverse. -/
theorem exists_alternating_marking {X : Type*} [Finite X] (f t : Perm X)
    (hf : ∀ x, f (f x) = x) (ht : ∀ x, t (t x) = x) (hf' : ∀ x, f x ≠ x) (ht' : ∀ x, t x ≠ x) :
    ∃ s : X → Bool, (∀ x, s (f x) = !s x) ∧ ∀ x, s (t x) = !s x := by
  classical
  let g : Perm X := f * t
  have hsemi : SemiconjBy f g g⁻¹ := by
    refine eq_inv_mul_of_mul_eq (Perm.ext fun x => ?_)
    simp [g, hf, ht]
  have hconj : ∀ (n : ℤ) x, f ((g ^ n) x) = (g ^ (-n)) (f x) := fun n x => by
    have h := Perm.ext_iff.1 (hsemi.zpow_right n).eq x
    simpa using h
  have hne : ∀ x, ¬ g.SameCycle x (f x) := fun x ⟨n, hn⟩ => by
    obtain ⟨m, rfl | rfl⟩ := Int.even_or_odd' n
    · refine hf' ((g ^ m) x) ?_
      rw [hconj, ← hn, ← Perm.mul_apply, ← zpow_add]
      congr 2
      omega
    · refine ht' ((g ^ m) x) ?_
      apply f.injective
      have h1 : f (t ((g ^ m) x)) = (g ^ (m + 1)) x := by
        rw [add_comm, zpow_add, zpow_one]
        rfl
      rw [h1, hconj, ← hn, ← Perm.mul_apply, ← zpow_add]
      congr 2
      omega
  have hft : ∀ x, g.SameCycle (t x) (f x) := fun x => ⟨1, by simp [g, ht]⟩
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin (Quotient (SameCycle.setoid g))
  let q : X → Fin k := fun x => e ⟦x⟧
  have hq : ∀ {x y}, g.SameCycle x y → q x = q y := fun h => congrArg e (Quotient.sound h)
  have hqne : ∀ x, q x ≠ q (f x) := fun x h => hne x (Quotient.exact (e.injective h))
  refine ⟨fun x => decide (q x < q (f x)), fun x => ?_, fun x => ?_⟩
  · rcases lt_or_gt_of_ne (hqne x) with h | h <;> simp [hf, h, h.le]
  · have h1 : q (t x) = q (f x) := hq (hft x)
    have h2 : q (f (t x)) = q x := hq (SameCycle.symm ⟨1, by simp [g]⟩)
    rcases lt_or_gt_of_ne (hqne x) with h | h <;> simp [h1, h2, h, h.le]

variable {D V E F : Type*} [Finite D]

/-- Every trivalent map has a branching. -/
theorem exists_isBranching (M : CombinatorialMapB D V E F) (hM : M.IsTrivalent) :
    ∃ dir : E → D, M.IsBranching dir := by
  classical
  have h3 : ∀ d, M.rot (M.rot (M.rot d)) = d := fun d => (hM d).1
  have hrr : ∀ d, M.rot (M.rot d) ≠ d := fun d h => (hM d).2 (by
    have := h3 d
    rwa [h] at this)
  let r : V → D := fun v => (M.vert_surjective v).choose
  have hr : ∀ v, M.vert (r v) = v := fun v => (M.vert_surjective v).choose_spec
  have hvert : ∀ d, M.vert (M.rot d) = M.vert d := fun d =>
    (M.vert_eq_iff _ _).2 (Equiv.Perm.SameCycle.symm ⟨1, by simp⟩)
  let p : D → D := fun d => if d = r (M.vert d) then M.rot d else
    if d = M.rot (r (M.vert d)) then r (M.vert d) else d
  have hp_r : ∀ v, p (r v) = M.rot (r v) := fun v => if_pos (congrArg r (hr v)).symm
  have hp_rot : ∀ v, p (M.rot (r v)) = r v := fun v => by
    simp [p, hvert, hr, (hM (r v)).2]
  have hp_else : ∀ d, d ≠ r (M.vert d) → d ≠ M.rot (r (M.vert d)) → p d = d := fun d h h' => by
    simp [p, h, h']
  let t : D × Bool → D × Bool := fun x => (p x.1, if p x.1 = x.1 then !x.2 else x.2)
  have ht : ∀ x, t (t x) = x := by
    rintro ⟨d, i⟩
    by_cases h : d = r (M.vert d)
    · obtain ⟨v, rfl⟩ : ∃ v, d = r v := ⟨_, h⟩
      simp [t, hp_r, hp_rot, (hM (r v)).2, (hM (r v)).2.symm]
    · by_cases h' : d = M.rot (r (M.vert d))
      · obtain ⟨v, rfl⟩ : ∃ v, d = M.rot (r v) := ⟨_, h'⟩
        simp [t, hp_r, hp_rot, (hM (r v)).2, (hM (r v)).2.symm]
      · simp [t, hp_else d h h']
  have ht' : ∀ x, t x ≠ x := fun ⟨d, i⟩ h => by
    simp only [t, Prod.mk.injEq] at h
    simp [h.1] at h
  let f : D × Bool → D × Bool := fun x => (M.flip x.1, x.2)
  have hf : ∀ x, f (f x) = x := fun x => by simp [f, M.flip_flip]
  have hf' : ∀ x, f x ≠ x := fun x h => M.flip_ne x.1 (congrArg Prod.fst h)
  obtain ⟨s, hsf, hst⟩ := exists_alternating_marking ⟨f, f, hf, hf⟩ ⟨t, t, ht, ht⟩ hf ht hf' ht'
  let o : E → D := fun e => (M.edge_surjective e).choose
  have ho : ∀ e, M.edge (o e) = e := fun e => (M.edge_surjective e).choose_spec
  let dir : E → D := fun e => if s (o e, false) then o e else M.flip (o e)
  have hdir : ∀ d, dir (M.edge d) = d ↔ s (d, false) = true := by
    intro d
    have hs : ∀ d', s (M.flip d', false) = !s (d', false) := fun d' => hsf (d', false)
    rcases (M.edge_eq_iff _ _).1 (ho (M.edge d)) with h | h
    · simp only [dir, ← h]
      cases hb : s (d, false) <;> simp [M.flip_ne]
    · have hd : o (M.edge d) = M.flip d :=
        (M.flip_flip _).symm.trans (congrArg M.flip h.symm)
      simp only [dir, hd, hs, M.flip_flip]
      cases hb : s (d, false) <;> simp [M.flip_ne]
  refine ⟨dir, fun e => ?_, fun v => ?_⟩
  · by_cases hb : s (o e, false)
    · simp [dir, hb, ho]
    · simp only [dir, hb, if_neg, Bool.false_eq_true, not_false_eq_true]
      exact ((M.edge_eq_iff _ _).2 (Or.inr (M.flip_flip _).symm)).trans (ho e)
  · have hs : s (M.rot (r v), false) = !s (r v, false) := by
      have := hst (r v, false)
      simpa [t, hp_r, (hM (r v)).2] using this
    cases hb : s (r v, false)
    · exact ⟨⟨M.rot (r v), (hvert _).trans (hr v), (hdir _).2 (by simp [hs, hb])⟩,
        r v, hr v, fun h => by simp [(hdir _).1 h] at hb⟩
    · exact ⟨⟨r v, hr v, (hdir _).2 hb⟩,
        M.rot (r v), (hvert _).trans (hr v), fun h => by simp [(hdir _).1 h, hb] at hs⟩

end LatticeConjectures
