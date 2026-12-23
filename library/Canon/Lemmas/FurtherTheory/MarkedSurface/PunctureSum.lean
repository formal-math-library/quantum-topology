/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.MarkedSurface.MatchingSums
import Mathlib.Algebra.MvPolynomial.CommRing

/-!
# The band graph of a loop round a puncture

A closed path of triangles that turns the same way in each triangle runs round a puncture. Its band
graph has two good matchings, each with the weight of the crossed arcs: the minimal one, and one that
encloses all tiles with it.

## Main results

* `FurtherTheory.sum_goodWeight_of_turns`: the sum over the good matchings.
-/

open Cluster.Farey MarkedSurface MarkedSurface.CrossingPath
open scoped Classical

noncomputable section

namespace FurtherTheory

section Turns

variable {D R : Type*} [CommSemiring R] {rot glue : D → D} {x y : D → R} {E : ℕ → D}

/-- The sum of a band that always turns the same way. -/
theorem bandSum_replicate {b : Bool} {n : ℕ} (hE : ∀ i < n, stripNext rot glue (E i) b = E (i + 1)) :
    bandSum rot glue x y (E 0) (List.replicate n b) =
      bif b then (∏ i ∈ Finset.range n, x (rot (rot (E i)))) +
        ∏ i ∈ Finset.range n, y (E (i + 1)) * x (E i)
      else (∏ i ∈ Finset.range n, x (E i)) +
        ∏ i ∈ Finset.range n, y (E (i + 1)) * x (rot (E i)) := by
  cases b
  · have h1 : ∀ s : R × R, (stripState rot glue x y (E 0) (List.replicate n false) s).1 =
        s.1 * ∏ i ∈ Finset.range n, x (E i) := by
      induction n generalizing E with
      | zero => simp [stripState]
      | succ n ih =>
        intro s
        rw [List.replicate_succ, stripState, hE 0 n.succ_pos, zero_add,
          ih (E := fun i => E (i + 1)) fun i hi => hE (i + 1) (by omega), Finset.prod_range_succ']
        simp only [stripStep, cond_false]
        ring
    have h2 : ∀ t : R, (stripState rot glue x y (E 0) (List.replicate n false) (0, t)).2 =
        t * ∏ i ∈ Finset.range n, y (E (i + 1)) * x (rot (E i)) := by
      clear h1
      induction n generalizing E with
      | zero => simp [stripState]
      | succ n ih =>
        intro t
        rw [List.replicate_succ, stripState, hE 0 n.succ_pos, zero_add, stripStep, cond_false,
          mul_zero, mul_zero, zero_add, hE 0 n.succ_pos,
          ih (E := fun i => E (i + 1)) fun i hi => hE (i + 1) (by omega), Finset.prod_range_succ']
        ring
    rw [bandSum, h1, h2, one_mul, one_mul, cond_false]
  · have h1 : ∀ s : R × R, (stripState rot glue x y (E 0) (List.replicate n true) s).2 =
        s.2 * ∏ i ∈ Finset.range n, y (E (i + 1)) * x (E i) := by
      induction n generalizing E with
      | zero => simp [stripState]
      | succ n ih =>
        intro s
        rw [List.replicate_succ, stripState, hE 0 n.succ_pos, zero_add,
          ih (E := fun i => E (i + 1)) fun i hi => hE (i + 1) (by omega), Finset.prod_range_succ']
        simp only [stripStep, cond_true, hE 0 n.succ_pos]
        ring
    have h2 : ∀ t : R, (stripState rot glue x y (E 0) (List.replicate n true) (t, 0)).1 =
        t * ∏ i ∈ Finset.range n, x (rot (rot (E i))) := by
      clear h1
      induction n generalizing E with
      | zero => simp [stripState]
      | succ n ih =>
        intro t
        rw [List.replicate_succ, stripState, hE 0 n.succ_pos, zero_add, stripStep, cond_true,
          mul_zero, mul_zero, mul_zero, add_zero,
          ih (E := fun i => E (i + 1)) fun i hi => hE (i + 1) (by omega), Finset.prod_range_succ']
        ring
    rw [bandSum, h1, h2, one_mul, one_mul, cond_true]

end Turns

variable {F ι E : Type*} {side : F → Fin 3 → ι ⊕ E} {d : ℕ} (c : CrossingPath side d)

/-- The sides of the triangles at the crossings are glued in pairs. -/
theorem exists_glue : ∃ glue : F × Fin 3 → F × Fin 3, ∀ j, glue (c.exitDart j) = c.entryDart j := by
  refine ⟨fun a => if h : ∃ j, c.exitDart j = a then c.entryDart h.choose else a, fun j => ?_⟩
  have h : ∃ j', c.exitDart j' = c.exitDart j := ⟨j, rfl⟩
  refine (dif_pos h).trans ?_
  have hj := h.choose_spec
  generalize h.choose = i at hj
  have hl : c.label i = c.label j := by
    have := c.side_exit i
    rw [show c.face i.castSucc = c.face j.castSucc from congrArg Prod.fst hj,
      show c.exit i = c.exit j from congrArg Prod.snd hj, c.side_exit j] at this
    exact (Sum.inl_injective this).symm
  rcases c.sides_label j _ _ (hl ▸ c.side_entry i) with h | h
  · exact absurd (hj.trans h.symm) (c.exit_ne_entry i)
  · exact h

/-- The sum over the good matchings of a closed path that always turns the same way, times the
weight of the cut edge. -/
private theorem sum_matchingWeight_of_turns {A : Type*} [CommSemiring A] (w v : ι → A)
    (hc : c.IsClosed) {e : Fin 3}
    (he : ∀ j j' : Fin d, (j : ℕ) + 1 = j' ∨ ((j : ℕ) + 1 = d ∧ (j' : ℕ) = 0) →
      c.exit j' = c.entry j + e) {Pmin : Finset c.SnakeEdge} (hmin : c.IsMinimalMatching Pmin)
    (J : Finset c.SnakeEdge → Finset (Fin d))
    (hJ : ∀ Q ∈ c.goodMatchings, c.IsHeightSet Pmin Q (J Q)) :
    ∑ Q ∈ c.goodMatchings, (∏ j ∈ J Q, v (c.label j)) * c.matchingWeight w Q =
      Sum.elim w (fun _ => 1) (c.cutLabel hc.1) *
        ((1 + ∏ j, v (c.label j)) * ∏ j, w (c.label j)) := by
  obtain ⟨glue, hglue⟩ := exists_glue c
  have hd := hc.1
  rw [c.sum_goodMatchings_eq_bandSum w v hc hd hglue hmin J hJ]
  congr 1
  have he0 : e ≠ 0 := by
    rintro rfl
    refine hc.2.2 ⟨d - 1, by omega⟩ ⟨0, hd⟩ (show d - 1 + 1 = d by omega) rfl ?_
    rw [he ⟨d - 1, by omega⟩ ⟨0, hd⟩ (Or.inr ⟨show d - 1 + 1 = d by omega, rfl⟩), add_zero]
  let E : ℕ → Fin d := fun i => if h : i < d then ⟨i, h⟩ else ⟨0, hd⟩
  have hE : ∀ i < d, ((E i : ℕ) + 1 = E (i + 1) ∨ ((E i : ℕ) + 1 = d ∧ (E (i + 1) : ℕ) = 0)) := by
    intro i hi
    by_cases h : i + 1 < d
    · simp [E, hi, h]
    · simp [E, hi, h]
      omega
  have hword : c.turnBits ++ [c.closingTurn hd] = List.replicate d (decide (e ≠ 1)) := by
    have hb : ∀ j j' : Fin d, (j : ℕ) + 1 = j' ∨ ((j : ℕ) + 1 = d ∧ (j' : ℕ) = 0) →
        decide (c.exit j' ≠ c.entry j + 1) = decide (e ≠ 1) := fun j j' h => by
      rw [he j j' h]; simp
    rw [turnBits, closingTurn, hb _ _ (Or.inr ⟨show d - 1 + 1 = d by omega, rfl⟩)]
    simp only [hb ⟨_, _⟩ ⟨_, _⟩ (Or.inl rfl)]
    rw [List.ofFn_const, ← List.replicate_succ', Nat.sub_add_cancel hd]
  -- the side by which the next triangle is left
  have hexit : ∀ i < d, (bif decide (e ≠ 1) then nextSide (nextSide (c.entryDart (E i)))
      else nextSide (c.entryDart (E i))) = c.exitDart (E (i + 1)) := by
    intro i hi
    have hf : c.face (E i).succ = c.face (E (i + 1)).castSucc := by
      rcases hE i hi with h | ⟨h, h'⟩
      · exact congrArg c.face (Fin.ext h)
      · rw [show (E i).succ = Fin.last d from Fin.ext h,
          show (E (i + 1)).castSucc = 0 from Fin.ext h', hc.2.1]
    rw [exitDart, entryDart, hf, he _ _ (hE i hi)]
    rcases (show ∀ e : Fin 3, e ≠ 0 → e = 1 ∨ e = 2 by decide) e he0 with rfl | rfl
    · rfl
    · exact Prod.ext rfl (add_assoc _ 1 1)
  have hnext : ∀ i < d, stripNext nextSide glue (c.entryDart (E i)) (decide (e ≠ 1)) =
      c.entryDart (E (i + 1)) := fun i hi => by
    rw [stripNext, hexit i hi, hglue]
  have hX : ∀ (u : ι → A) j, sideWeight side u (c.exitDart j) = u (c.label j) := fun u j => by
    simp [sideWeight, exitDart, c.side_exit j]
  have hprod : ∀ f : Fin d → A, ∏ i ∈ Finset.range d, f (E i) = ∏ j, f j := fun f => by
    rw [Finset.prod_range]
    exact Finset.prod_congr rfl fun i _ => congrArg f (dif_pos i.2)
  have hprod' : ∀ f : Fin d → A, ∏ i ∈ Finset.range d, f (E (i + 1)) = ∏ j, f j := fun f => by
    rw [← hprod]
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
    rw [Finset.prod_range_succ, Finset.prod_range_succ' _ n]
    simp [E]
  have key := bandSum_replicate (x := sideWeight side w) (y := sideWeight side v)
    (E := fun i => c.entryDart (E i)) hnext
  have h0 : glue (c.exitDart ⟨0, hd⟩) = c.entryDart (E 0) := by simp [E, hd, hglue]
  change bandSum nextSide glue (sideWeight side w) (sideWeight side v) _ _ = _
  have hr : ∏ i ∈ Finset.range d, sideWeight side w (bif decide (e ≠ 1) then
      nextSide (nextSide (c.entryDart (E i))) else nextSide (c.entryDart (E i))) =
      ∏ j, w (c.label j) := by
    rw [← hprod' fun j => w (c.label j)]
    exact Finset.prod_congr rfl fun i hi => by rw [hexit i (Finset.mem_range.1 hi), hX]
  rw [hword, h0, key, add_mul, one_mul, ← hprod' fun j => v (c.label j)]
  cases hb : decide (e ≠ 1) <;>
    simp only [hb, cond_true, cond_false, sideWeight_entryDart, Finset.prod_mul_distrib] at hr ⊢ <;>
    rw [hr, hprod fun j => w (c.label j)]

/-- **The element of a loop round a puncture.**  The band graph of a closed path that always turns
the same way has the sum `1 + ∏ y` over its good matchings, divided by the crossed arcs. -/
theorem sum_goodWeight_of_turns {A : Type*} [CommRing A] (w v : ι → A) (hc : c.IsClosed) {e : Fin 3}
    (he : ∀ j j' : Fin d, (j : ℕ) + 1 = j' ∨ ((j : ℕ) + 1 = d ∧ (j' : ℕ) = 0) →
      c.exit j' = c.entry j + e) {Pmin : Finset c.SnakeEdge} (hmin : c.IsMinimalMatching Pmin)
    (J : Finset c.SnakeEdge → Finset (Fin d))
    (hJ : ∀ Q ∈ c.goodMatchings, c.IsHeightSet Pmin Q (J Q)) :
    ∑ Q ∈ c.goodMatchings, (∏ j ∈ J Q, v (c.label j)) * c.goodWeight hc w Q =
      (1 + ∏ j, v (c.label j)) * ∏ j, w (c.label j) := by
  let X : ι → MvPolynomial (ι ⊕ ι) ℤ := fun i => MvPolynomial.X (Sum.inl i)
  let Y : ι → MvPolynomial (ι ⊕ ι) ℤ := fun i => MvPolynomial.X (Sum.inr i)
  have hcut : Sum.elim X (fun _ => 1) (c.cutLabel hc.1) ≠ 0 := by
    cases c.cutLabel hc.1
    exacts [MvPolynomial.X_ne_zero _, one_ne_zero]
  have key : ∑ Q ∈ c.goodMatchings, (∏ j ∈ J Q, Y (c.label j)) * c.goodWeight hc X Q =
      (1 + ∏ j, Y (c.label j)) * ∏ j, X (c.label j) := by
    refine mul_left_cancel₀ hcut ?_
    rw [← sum_matchingWeight_of_turns c X Y hc he hmin J hJ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun Q hQ => ?_
    rw [← c.goodWeight_mul_cut hc X (c.mem_goodMatchings.1 hQ).2]
    ring
  let f : MvPolynomial (ι ⊕ ι) ℤ →+* A := MvPolynomial.eval₂Hom (Int.castRingHom A) (Sum.elim w v)
  have hX : ∀ i, f (X i) = w i := fun i => by simp [f, X]
  have hY : ∀ i, f (Y i) = v i := fun i => by simp [f, Y]
  have hf : ∀ Q, f (c.goodWeight hc X Q) = c.goodWeight hc w Q := fun Q =>
    (map_goodWeight c hc (f : _ →* A) X Q).trans
      (congrArg (c.goodWeight hc · Q) (funext hX))
  simpa only [map_sum, map_mul, map_add, map_prod, map_one, hf, hX, hY] using congrArg f key

end FurtherTheory

end
