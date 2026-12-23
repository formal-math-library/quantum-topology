/-
Moving the caps of a plat closure.
-/
import Canon.Lemmas.Links3.Braid.PlatTop

/-!
# Moving the caps of a plat closure

A twist of the two strands below a cap can be undone by a first Reidemeister move, and a crossing of
two neighbouring caps, in which each leg of one of them passes over both legs of the other or under
both, by two second moves.

## Main results

* `Braid.PlatModel.reidemeisterEquivalent_twist`: a letter below a cap.
* `Braid.PlatModel.reidemeisterEquivalent_exchange`: the four letters at which two neighbouring caps
  cross.
-/

namespace Braid.PlatModel

open Diagram

variable {n : ℕ} {v : List (Fin (2 * n - 1) × Bool)}

/-- The permutation of a letter below a cap keeps partners. -/
theorem platPerm_twist (i p : ℕ) :
    platPerm [2 * i] (platMate p) = platMate (platPerm [2 * i] p) := by
  simp only [platPerm, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    Equiv.swap_apply_def, platMate]
  split_ifs <;> omega

/-- The permutation of the exchange of two neighbouring caps keeps partners. -/
theorem platPerm_exchange (i p : ℕ) :
    platPerm [2 * i + 1, 2 * i, 2 * i + 2, 2 * i + 1] (platMate p) =
      platMate (platPerm [2 * i + 1, 2 * i, 2 * i + 2, 2 * i + 1] p) := by
  have h : ∀ q, platPerm [2 * i + 1, 2 * i, 2 * i + 2, 2 * i + 1] q =
      if q = 2 * i ∨ q = 2 * i + 1 then q + 2
      else if q = 2 * i + 2 ∨ q = 2 * i + 3 then q - 2 else q := fun q => by
    simp only [platPerm, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
      Equiv.Perm.mul_apply, Equiv.swap_apply_def]
    split_ifs <;> omega
  rw [h, h]
  unfold platMate
  split_ifs <;> omega

/-- **A twist below a cap** is undone by a first Reidemeister move. -/
theorem reidemeisterEquivalent_twist {x : Fin (2 * n - 1)} {i : ℕ} (hx : x.val = 2 * i) (b : Bool)
    (hv : ∀ p < 2 * n, ∃ l, platTouches v l p = true) :
    (platClosure n ([(x, b)] ++ v)).ReidemeisterEquivalent (platClosure n v) := by
  let c : Fin ([(x, b)] ++ v).length := ⟨0, by simp⟩
  have he := erasesVia_tail (t := [(x, b)]) (v := v) (cs := [c]) (List.nodup_singleton _)
    (fun d => by rw [List.mem_singleton, Fin.ext_iff]; change d.val = 0 ↔ d.val < 1; omega)
    (fun p => by simpa [hx] using platPerm_twist i p) hv
  have hr : Reach ([(x, b)] ++ v) (platFlip (platDart ([(x, b)] ++ v) (c, 1)))
      (platDart ([(x, b)] ++ v) (c, 2)) := by
    refine Reach.step rfl ?_
    have : platStep ([(x, b)] ++ v) (platFlip (platDart ([(x, b)] ++ v) (c, 1))) =
        platDart ([(x, b)] ++ v) (c, 2) := by
      change ((0 : ℕ), platMate (x.val + 1), true) = (0, x.val, true)
      rw [hx, platMate, if_neg (by omega), Nat.add_sub_cancel]
    rw [this]
    exact Reach.refl (platDart_spec _ _).2.1
  exact .single (Or.inr (Or.inl (Or.inr
    ⟨_, (c, 1), edge_eq_of_reach hr, (Bool.not_not _).symm, _, _, he⟩)))

/-- **The exchange of two neighbouring caps**: the legs of the right cap cross those of the left
cap, each of them over both or under both, and this is undone by two second Reidemeister moves. -/
theorem reidemeisterEquivalent_exchange {x y z : Fin (2 * n - 1)} {i : ℕ} (hx : x.val = 2 * i + 1)
    (hy : y.val = 2 * i) (hz : z.val = 2 * i + 2) (b c : Bool)
    (hv : ∀ p < 2 * n, ∃ l, platTouches v l p = true) :
    (platClosure n ([(x, b), (y, b), (z, c), (x, c)] ++ v)).ReidemeisterEquivalent
      (platClosure n v) := by
  obtain ⟨t, ht⟩ : ∃ t, t = [(x, b), (y, b), (z, c), (x, c)] := ⟨_, rfl⟩
  have hlen : 4 ≤ (t ++ v).length := by simp [ht]
  let k : Fin 4 → Fin (t ++ v).length := fun j => ⟨j.val, by omega⟩
  have hk : Function.Injective k := fun i j h =>
    Fin.ext (congrArg (fun q : Fin (t ++ v).length => q.val) h)
  have he := erasesVia_tail (t := t) (v := v) (cs := [k 2, k 3, k 0, k 1])
    ((by decide : [(2 : Fin 4), 3, 0, 1].Nodup).map hk) (fun d => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Fin.ext_iff, k, ht]
      change d.val = 2 ∨ d.val = 3 ∨ d.val = 0 ∨ d.val = 1 ↔ d.val < 4
      omega)
    (fun p => by simpa [hx, hy, hz, ht] using platPerm_exchange i p) hv
  -- the letters and their ends
  have g0 : (t ++ v).get (k 0) = (x, b) := by simp [k, ht]
  have g1 : (t ++ v).get (k 1) = (y, b) := by simp [k, ht]
  have g2 : (t ++ v).get (k 2) = (z, c) := by simp [k, ht]
  have g3 : (t ++ v).get (k 3) = (x, c) := by simp [k, ht]
  have t0 : ∀ p, platTouches (t ++ v) 0 p = (p == 2 * i + 1 || p == 2 * i + 2) := fun p => by
    simp [platTouches, ht, hx]
  have t1 : ∀ p, platTouches (t ++ v) 1 p = (p == 2 * i || p == 2 * i + 1) := fun p => by
    simp [platTouches, ht, hy]
  have t2 : ∀ p, platTouches (t ++ v) 2 p = (p == 2 * i + 2 || p == 2 * i + 3) := fun p => by
    simp [platTouches, ht, hz]
  have d00 : platDart (t ++ v) (k 0, 0) = (1, 2 * i + 2, false) := by
    rw [platDart_zero, g0, hx]; rfl
  have d02 : platDart (t ++ v) (k 0, 2) = (0, 2 * i + 1, true) := by rw [platDart_two, g0, hx]; rfl
  have d03 : platDart (t ++ v) (k 0, 3) = (1, 2 * i + 1, false) := by
    rw [platDart_three, g0, hx]; rfl
  have d10 : platDart (t ++ v) (k 1, 0) = (2, 2 * i + 1, false) := by
    rw [platDart_zero, g1, hy]; rfl
  have d11 : platDart (t ++ v) (k 1, 1) = (1, 2 * i + 1, true) := by rw [platDart_one, g1, hy]; rfl
  have d12 : platDart (t ++ v) (k 1, 2) = (1, 2 * i, true) := by rw [platDart_two, g1, hy]; rfl
  have d22 : platDart (t ++ v) (k 2, 2) = (2, 2 * i + 2, true) := by rw [platDart_two, g2, hz]; rfl
  have d23 : platDart (t ++ v) (k 2, 3) = (3, 2 * i + 2, false) := by
    rw [platDart_three, g2, hz]; rfl
  have d31 : platDart (t ++ v) (k 3, 1) = (3, 2 * i + 2, true) := by rw [platDart_one, g3, hx]; rfl
  have d32 : platDart (t ++ v) (k 3, 2) = (3, 2 * i + 1, true) := by rw [platDart_two, g3, hx]; rfl
  -- the arcs between them
  have hr : ∀ d z, platDart (t ++ v) d = z → Reach (t ++ v) z z := by
    rintro d _ rfl
    exact .refl (platDart_spec _ d).2.1
  have he' : ∀ (d d' : Fin (t ++ v).length × ZMod 4) {z z' : ℕ × ℕ × Bool},
      platDart (t ++ v) d = platFlip z → platDart (t ++ v) d' = z' → Reach (t ++ v) z z' →
      (platClosure n (t ++ v)).edge d = d' := by
    rintro d d' z _ h rfl h'
    exact edge_eq_of_reach (by rwa [h, show platFlip (platFlip z) = z by simp [platFlip]])
  have e03 := he' (k 0, 3) (k 1, 1) (z := (1, 2 * i + 1, true)) d03 d11 (hr _ _ d11)
  have e12 := he' (k 1, 2) (k 0, 2) (z := (1, 2 * i, false)) d12 d02
    (.step (by rw [platIsDart_succ_false, t0]; simp) (.step rfl (by
      have : platStep (t ++ v) (platStep (t ++ v) (1, 2 * i, false)) = (0, 2 * i + 1, true) := by
        change ((0 : ℕ), platMate (2 * i), true) = _
        rw [platMate, if_pos (by omega)]
      rw [this]
      exact hr _ _ d02)))
  have e23 := he' (k 2, 3) (k 3, 1) (z := (3, 2 * i + 2, true)) d23 d31 (hr _ _ d31)
  have e32 := he' (k 3, 2) (k 1, 0) (z := (3, 2 * i + 1, false)) d32 d10
    (.step (by rw [platIsDart_succ_false, t2]; simp) (hr _ _ d10))
  have e00 := he' (k 0, 0) (k 2, 2) (z := (1, 2 * i + 2, true)) d00 d22
    (.step (by rw [platIsDart_true, t1]; simp)
      (by rw [platStep_of_lt _ (by omega)]; exact hr _ _ d22))
  -- the two faces with two sides
  have hnd : [k 0, k 1].Nodup := (by decide : [(0 : Fin 4), 1].Nodup).map hk
  have hmem : ∀ j : Fin 4, j ∉ [(0 : Fin 4), 1] → k j ∉ [k 0, k 1] := fun j hj h =>
    hj ((List.mem_map_of_injective hk (l := [0, 1])).1 h)
  have hov : ∀ (j : Fin 4) (s : ZMod 4), (platClosure n (t ++ v)).isOver (k j, s) =
      (decide (s = 1 ∨ s = 3) == ((t ++ v).get (k j)).2) := fun _ _ => rfl
  have hb : ∀ b : Bool, (decide ((2 : ZMod 4) = 1 ∨ (2 : ZMod 4) = 3) == b) ≠
      (decide ((1 : ZMod 4) = 1 ∨ (1 : ZMod 4) = 3) == b) := by decide
  rw [← ht]
  refine PD.reidemeisterEquivalent_of_erases_two_bigons (a := (k 0, 2)) (b := (k 1, 1))
    (c := (k 2, 2)) (d := (k 3, 1)) (hk.ne (by decide)) e03 e12 ?_ (hmem 2 (by decide))
    (hmem 3 (by decide)) (hk.ne (by decide)) ?_ ?_ ?_ ⟨_, _, he⟩
  · rw [hov, hov, g0, g1]
    exact hb b
  · exact PD.straightened_eq_of_exits hnd (hmem 2 (by decide))
      (.of_edge_eq e23 (hmem 3 (by decide)))
  · exact PD.straightened_eq_of_exits hnd (hmem 3 (by decide))
      (.of_edge_eq_step e32 (List.mem_cons_of_mem _ List.mem_cons_self)
        (.of_edge_eq_step e12 List.mem_cons_self (.of_edge_eq e00 (hmem 2 (by decide)))))
  · rw [hov, hov, g2, g3]
    exact hb c

end Braid.PlatModel
