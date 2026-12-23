import Canon.Lemmas.LMO.CombGraft
import Canon.Lemmas.LMO.Trees
import Canon.Lemmas.Combinatorics.EulerianWords
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Data.List.OfFn

/-!
# Combs indexed by words

The comb of a word `w` that lists the legs is the tree of Le, Murakami and Ohtsuki whose spine
runs from the first letter of `w` to the last one, with the other letters hanging from the spine
in their order. This file develops the calculus of these combs in the space of diagrams: renaming
of legs, grafting a fork at the end leg and at the start leg, the antisymmetry at the two ends,
the fork relation (an instance of the IHX relation), the reversal of a comb, and the re-rooting
formula which expresses a comb as a combination of combs with another start leg.

## Main definitions

* `LMO.Lists w`: the word `w` lists every leg exactly once.
* `LMO.stdComb R n`: the comb of the identity on the legs `0, …, n - 1`.
* `LMO.combWord R w`: the comb of the word `w`, zero unless `w` lists the legs.

## Main results

* `LMO.relabelLegs_combWord`: renaming the legs of a comb renames the letters of its word.
* `LMO.graft_combWord_last`, `LMO.graft_combWord_first`: grafting at the end leg, at the start leg.
* `LMO.combWord_swap_last`, `LMO.combWord_swap_first`: antisymmetry at the two ends.
* `LMO.combWord_fork`: a fork grafted at a hanging leg is the difference of two combs.
* `LMO.combWord_reverse`: reversing the word gives a sign for every trivalent vertex.
* `LMO.combWord_reroot`: the re-rooting formula.
-/

noncomputable section

namespace LMO

open Jacobi

open tree forest


section Lists

variable {L M : Type}

/-- A word lists the legs: every leg occurs in it exactly once. -/
def Lists (w : List L) : Prop := w.Nodup ∧ ∀ l, l ∈ w

theorem lists_ofFn {n : ℕ} (e : Fin n ≃ L) : Lists (List.ofFn e) :=
  ⟨List.nodup_ofFn.2 e.injective, fun l => (List.mem_ofFn' _ _).2 ⟨e.symm l, by simp⟩⟩

theorem Lists.exists_equiv [DecidableEq L] {w : List L} (h : Lists w) :
    ∃ (n : ℕ) (e : Fin n ≃ L), w = List.ofFn e :=
  ⟨w.length, List.Nodup.getEquivOfForallMemList w h.1 h.2, (List.ofFn_get w).symm⟩

theorem Lists.map {w : List L} (h : Lists w) (e : L ≃ M) : Lists (w.map e) :=
  ⟨h.1.map e.injective, fun m => List.mem_map.2 ⟨e.symm m, h.2 _, by simp⟩⟩

theorem lists_map_iff {w : List L} (e : L ≃ M) : Lists (w.map e) ↔ Lists w := by
  refine ⟨fun h => ?_, fun h => h.map e⟩
  have := h.map e.symm
  rwa [List.map_map, Equiv.symm_comp_self, List.map_id] at this

theorem Lists.perm {w w' : List L} (h : Lists w) (hp : w.Perm w') : Lists w' :=
  ⟨hp.nodup_iff.1 h.1, fun l => hp.mem_iff.1 (h.2 l)⟩

/-- A word with one letter of a new kind inserted lists the legs exactly when the word without
it lists the old legs. -/
theorem lists_insert_iff (ε : L ⊕ Unit ≃ M) (l₁ l₂ : List L) :
    Lists (l₁.map (fun l => ε (Sum.inl l)) ++ ε (Sum.inr ()) :: l₂.map (fun l => ε (Sum.inl l))) ↔
      Lists (l₁ ++ l₂) := by
  have hinj : Function.Injective (fun l : L => ε (Sum.inl l)) :=
    fun a b h => Sum.inl_injective (ε.injective h)
  have hne : ∀ l : L, ε (Sum.inl l) ≠ ε (Sum.inr ()) := fun l h => by
    simpa using ε.injective h
  constructor
  · rintro ⟨hnd, hmem⟩
    refine ⟨?_, fun l => ?_⟩
    · rw [List.nodup_middle] at hnd
      have := (List.nodup_cons.1 hnd).2
      rw [← List.map_append] at this
      exact List.Nodup.of_map _ this
    · have := hmem (ε (Sum.inl l))
      rw [List.mem_append, List.mem_cons, List.mem_map, List.mem_map] at this
      rcases this with ⟨a, ha, hal⟩ | h | ⟨a, ha, hal⟩
      · exact List.mem_append_left _ (hinj hal ▸ ha)
      · exact absurd h (hne l)
      · exact List.mem_append_right _ (hinj hal ▸ ha)
  · rintro ⟨hnd, hmem⟩
    refine ⟨?_, fun m => ?_⟩
    · rw [List.nodup_middle, List.nodup_cons, ← List.map_append]
      refine ⟨fun h => ?_, hnd.map hinj⟩
      obtain ⟨a, -, ha⟩ := List.mem_map.1 h
      exact hne a ha
    · obtain ⟨s, rfl⟩ := ε.surjective m
      rcases s with l | u
      · have := hmem l
        rw [List.mem_append] at this ⊢
        rcases this with h | h
        · exact Or.inl (List.mem_map.2 ⟨l, h, rfl⟩)
        · exact Or.inr (List.mem_cons_of_mem _ (List.mem_map.2 ⟨l, h, rfl⟩))
      · exact List.mem_append_right _ List.mem_cons_self

/-- Removing one leg: the other legs, with a new point for the removed one. -/
def peel [DecidableEq L] (x : L) : {l : L // l ≠ x} ⊕ Unit ≃ L where
  toFun := Sum.elim Subtype.val (fun _ => x)
  invFun l := if h : l = x then Sum.inr () else Sum.inl ⟨l, h⟩
  left_inv s := by
    rcases s with ⟨l, hl⟩ | u
    · simp [hl]
    · simp
  right_inv l := by
    by_cases h : l = x <;> simp [h]

/-- Every leg `x` can be split off: the legs are those of a smaller set and `x`; every other
leg, and every word without `x`, comes from the smaller set. -/
theorem exists_peel [DecidableEq L] (x : L) :
    ∃ (L' : Type) (_ : DecidableEq L') (ε : L' ⊕ Unit ≃ L), ε (Sum.inr ()) = x ∧
      (∀ l : L, l ≠ x → ∃ l' : L', l = ε (Sum.inl l')) ∧
      ∀ u : List L, x ∉ u → ∃ u' : List L', u = u'.map (fun l => ε (Sum.inl l)) := by
  refine ⟨{l : L // l ≠ x}, inferInstance, peel x, rfl, fun l hl => ⟨⟨l, hl⟩, rfl⟩,
    fun u hu => ?_⟩
  refine ⟨u.pmap (fun l (h : l ≠ x) => ⟨l, h⟩) (fun l hl h => hu (h ▸ hl)), ?_⟩
  rw [List.map_pmap]
  simp [peel]

theorem map_swap_of_notMem [DecidableEq L] {u : List L} {a b : L} (ha : a ∉ u) (hb : b ∉ u) :
    u.map (Equiv.swap a b) = u := by
  have : ∀ l ∈ u, Equiv.swap a b l = l := fun l hl =>
    Equiv.swap_apply_of_ne_of_ne (fun h => ha (h ▸ hl)) (fun h => hb (h ▸ hl))
  rw [List.map_congr_left this, List.map_id']

end Lists

variable (R : Type*) [CommRing R] {L M : Type} [DecidableEq L] [DecidableEq M]

/-- The standard comb on the legs `0, …, n - 1`: the tree of the identity, with start leg `0`,
end leg `n - 1` and the other legs hanging in their order; zero for `n < 2`. -/
def stdComb : (n : ℕ) → Space R (Fin n)
  | 0 => 0
  | 1 => 0
  | k + 2 => (comb (1 : Equiv.Perm (Fin k))).cls R

open scoped Classical in
/-- The comb of a word that lists the legs: its first letter is the start leg, its last letter
the end leg, and the other letters hang from the spine in their order. Zero for other words. -/
def combWord (w : List L) : Space R L :=
  if h : Lists w then
    Space.relabelLegs R (List.Nodup.getEquivOfForallMemList w h.1 h.2) (stdComb R w.length)
  else 0

variable {R}

theorem combWord_of_not_lists {w : List L} (h : ¬ Lists w) : combWord R w = 0 := by
  classical
  rw [combWord, dif_neg h]

/-- The comb of the word of a numbering of the legs. -/
theorem combWord_ofFn {n : ℕ} (e : Fin n ≃ L) :
    combWord R (List.ofFn e) = Space.relabelLegs R e (stdComb R n) := by
  classical
  rw [combWord, dif_pos (lists_ofFn e)]
  have key : ∀ (w : List L) (hw : Lists w) (m : ℕ) (hm : w.length = m) (e' : Fin m ≃ L),
      (∀ i : Fin w.length, w.get i = e' (Fin.cast hm i)) →
      Space.relabelLegs R (List.Nodup.getEquivOfForallMemList w hw.1 hw.2) (stdComb R w.length) =
        Space.relabelLegs R e' (stdComb R m) := by
    intro w hw m hm e' he
    subst hm
    have : List.Nodup.getEquivOfForallMemList w hw.1 hw.2 = e' := Equiv.ext he
    rw [this]
  exact key _ (lists_ofFn e) n (List.length_ofFn) e fun i => by
    rw [List.get_ofFn]

/-- Renaming the legs of a comb renames the letters of its word. -/
theorem relabelLegs_combWord (e : L ≃ M) (w : List L) :
    Space.relabelLegs R e (combWord R w) = combWord R (w.map e) := by
  by_cases h : Lists w
  · obtain ⟨n, ε, rfl⟩ := h.exists_equiv
    rw [combWord_ofFn, List.map_ofFn, relabelLegs_relabelLegs]
    exact (combWord_ofFn (ε.trans e)).symm
  · rw [combWord_of_not_lists h, combWord_of_not_lists (fun h' => h ((lists_map_iff e).1 h')),
      map_zero]

/-- The standard comb with one more leg, by grafting at the last leg. -/
theorem graft_last_stdComb (k : ℕ) :
    Space.graft R (Fin.last (k + 1)) (stdComb R (k + 2)) =
      Space.relabelLegs R (graftEquiv (Fin.last (k + 1)).castSucc).symm (stdComb R (k + 3)) := by
  change _ = Space.relabelLegs R _ ((comb (1 : Equiv.Perm (Fin (k + 1)))).cls R)
  rw [comb_succ_cls, relabelLegs_relabelLegs, Equiv.self_trans_symm, relabelLegs_refl]
  rfl

/-- The standard comb with one more leg, by grafting at the first leg. -/
theorem graft_first_stdComb (k : ℕ) :
    Space.graft R 0 (stdComb R (k + 2)) =
      Space.relabelLegs R (graftEquiv 0).symm (stdComb R (k + 3)) := by
  change _ = Space.relabelLegs R _ ((comb (1 : Equiv.Perm (Fin (k + 1)))).cls R)
  rw [comb_succ_cls', relabelLegs_relabelLegs, Equiv.self_trans_symm, relabelLegs_refl]
  rfl

/-- Grafting at the end leg of a comb: the new leg hangs last. -/
theorem graft_combWord_last (ε : L ⊕ Unit ≃ M) (w : List L) (hw : w ≠ []) (e : L) :
    Space.relabelLegs R ε (Space.graft R e (combWord R (w ++ [e]))) =
      combWord R (w.map (fun l => ε (Sum.inl l)) ++ [ε (Sum.inr ()), ε (Sum.inl e)]) := by
  by_cases h : Lists (w ++ [e])
  · obtain ⟨n, ε', hε'⟩ := h.exists_equiv
    rcases n with _ | m
    · simp at hε'
    have hε'' := hε'
    rw [List.ofFn_succ_last] at hε''
    obtain ⟨hw', he⟩ := List.append_inj' hε'' rfl
    rcases m with _ | k
    · simp at hw'; exact absurd hw' hw
    have he' : e = ε' (Fin.last (k + 1)) := by simpa using he
    rw [hε', combWord_ofFn, he', Space.graft_relabelLegs, graft_last_stdComb,
      relabelLegs_relabelLegs, relabelLegs_relabelLegs, ← combWord_ofFn]
    congr 1
    rw [List.ofFn_succ_last, List.ofFn_succ_last, hw', List.map_ofFn, List.append_assoc]
    congr 1
    · refine congrArg List.ofFn (funext fun i => ?_)
      have : (graftEquiv (Fin.last (k + 1)).castSucc).symm i.castSucc.castSucc =
          Sum.inl i.castSucc := by
        rw [Equiv.symm_apply_eq, graftEquiv_inl, Fin.succAbove_of_castSucc_lt]
        exact Fin.castSucc_lt_castSucc_iff.2 (Fin.castSucc_lt_last i)
      simp [this]
    · have h1 : (graftEquiv (Fin.last (k + 1)).castSucc).symm (Fin.last (k + 1)).castSucc =
          Sum.inr () := by
        rw [Equiv.symm_apply_eq, graftEquiv_inr]
      have h2 : (graftEquiv (Fin.last (k + 1)).castSucc).symm (Fin.last (k + 2)) =
          Sum.inl (Fin.last (k + 1)) := by
        rw [Equiv.symm_apply_eq, graftEquiv_inl, Fin.succAbove_of_le_castSucc _ _ le_rfl,
          Fin.succ_last]
      simp [h1, h2]
  · rw [combWord_of_not_lists h, map_zero, map_zero, combWord_of_not_lists]
    intro h'
    apply h
    have := (lists_insert_iff ε w [e]).1 (by simpa using h')
    exact this

/-- Grafting at the start leg of a comb: the new leg becomes the start leg and the old start leg
hangs first. -/
theorem graft_combWord_first (ε : L ⊕ Unit ≃ M) (a : L) (w : List L) (hw : w ≠ []) :
    Space.relabelLegs R ε (Space.graft R a (combWord R (a :: w))) =
      combWord R (ε (Sum.inr ()) :: ε (Sum.inl a) :: w.map (fun l => ε (Sum.inl l))) := by
  by_cases h : Lists (a :: w)
  · obtain ⟨n, ε', hε'⟩ := h.exists_equiv
    rcases n with _ | m
    · simp at hε'
    have hε'' := hε'
    rw [List.ofFn_succ] at hε''
    obtain ⟨ha, hw'⟩ := List.cons_eq_cons.1 hε''
    rcases m with _ | k
    · simp at hw'; exact absurd hw' hw
    rw [hε', combWord_ofFn, ha, Space.graft_relabelLegs, graft_first_stdComb,
      relabelLegs_relabelLegs, relabelLegs_relabelLegs, ← combWord_ofFn]
    congr 1
    rw [List.ofFn_succ, hw', List.map_ofFn]
    have h0 : (graftEquiv (0 : Fin (k + 3))).symm 0 = Sum.inr () := by
      rw [Equiv.symm_apply_eq, graftEquiv_inr]
    have hs : ∀ i : Fin (k + 2), (graftEquiv (0 : Fin (k + 3))).symm i.succ = Sum.inl i := by
      intro i
      rw [Equiv.symm_apply_eq, graftEquiv_inl, Fin.succAbove_zero]
    have h1 : (graftEquiv (0 : Fin (k + 3))).symm 1 = Sum.inl 0 := by
      have := hs 0
      rwa [Fin.succ_zero_eq_one] at this
    rw [List.ofFn_succ]
    simp [h0, hs, h1]
  · rw [combWord_of_not_lists h, map_zero, map_zero, combWord_of_not_lists]
    intro h'
    apply h
    have := (lists_insert_iff ε [] (a :: w)).1 (by simpa using h')
    simpa using this

/-- Exchanging two letters of the word of a comb renames the legs. -/
theorem combWord_map_swap (w : List L) (a b : L) :
    combWord R (w.map (Equiv.swap a b)) = Space.relabelLegs R (Equiv.swap a b) (combWord R w) :=
  (relabelLegs_combWord _ w).symm

/-- AS at the last vertex of a comb: exchanging the last hanging leg and the end leg changes the
sign. -/
theorem combWord_swap_last (w : List L) (hw : w ≠ []) (x b : L) :
    combWord R (w ++ [b, x]) = - combWord R (w ++ [x, b]) := by
  by_cases h : Lists (w ++ [x, b])
  · have hnd := h.1
    rw [List.nodup_append] at hnd
    have hxw : x ∉ w := fun hx => hnd.2.2 x hx x (by simp) rfl
    have hbw : b ∉ w := fun hb => hnd.2.2 b hb b (by simp) rfl
    have hxb : x ≠ b := by
      have := hnd.2.1
      simpa using this
    obtain ⟨L', _, ε, rfl, hpull1, hpull⟩ := exists_peel x
    obtain ⟨w', rfl⟩ := hpull w hxw
    obtain ⟨b', rfl⟩ := hpull1 b (Ne.symm hxb)
    have hw' : w' ≠ [] := fun h0 => hw (by rw [h0]; rfl)
    have e1 : List.map (fun l => ε (Sum.inl l)) w' ++ [ε (Sum.inl b'), ε (Sum.inr ())] =
        (List.map (fun l => ε (Sum.inl l)) w' ++ [ε (Sum.inr ()), ε (Sum.inl b')]).map
          (Equiv.swap (ε (Sum.inr ())) (ε (Sum.inl b'))) := by
      rw [List.map_append, map_swap_of_notMem hxw hbw]
      simp
    rw [e1, combWord_map_swap, ← graft_combWord_last ε w' hw' b', relabelLegs_relabelLegs,
      ← Equiv.symm_trans_swap_trans, ← Equiv.trans_assoc, ← Equiv.trans_assoc,
      Equiv.self_trans_symm, Equiv.refl_trans, ← relabelLegs_relabelLegs, Equiv.swap_comm,
      Space.relabelLegs_swap_graft, map_neg]
  · rw [combWord_of_not_lists h, neg_zero, combWord_of_not_lists]
    intro h'
    exact h (h'.perm (List.Perm.append_left _ (List.Perm.swap _ _ _)))

/-- AS at the first vertex of a comb: exchanging the start leg and the first hanging leg changes
the sign. -/
theorem combWord_swap_first (a x : L) (w : List L) (hw : w ≠ []) :
    combWord R (a :: x :: w) = - combWord R (x :: a :: w) := by
  by_cases h : Lists (x :: a :: w)
  · have hnd := h.1
    rw [List.nodup_cons, List.nodup_cons] at hnd
    have hxw : x ∉ w := fun hx => hnd.1 (List.mem_cons_of_mem _ hx)
    have haw : a ∉ w := hnd.2.1
    have hxa : x ≠ a := fun hxa => hnd.1 (hxa ▸ List.mem_cons_self)
    obtain ⟨L', _, ε, rfl, hpull1, hpull⟩ := exists_peel x
    obtain ⟨w', rfl⟩ := hpull w hxw
    obtain ⟨a', rfl⟩ := hpull1 a (Ne.symm hxa)
    have hw' : w' ≠ [] := fun h0 => hw (by rw [h0]; rfl)
    have e1 : ε (Sum.inl a') :: ε (Sum.inr ()) :: List.map (fun l => ε (Sum.inl l)) w' =
        (ε (Sum.inr ()) :: ε (Sum.inl a') :: List.map (fun l => ε (Sum.inl l)) w').map
          (Equiv.swap (ε (Sum.inr ())) (ε (Sum.inl a'))) := by
      rw [List.map_cons, List.map_cons, map_swap_of_notMem hxw haw]
      simp
    rw [e1, combWord_map_swap, ← graft_combWord_first ε a' w' hw', relabelLegs_relabelLegs,
      ← Equiv.symm_trans_swap_trans, ← Equiv.trans_assoc, ← Equiv.trans_assoc,
      Equiv.self_trans_symm, Equiv.refl_trans, ← relabelLegs_relabelLegs, Equiv.swap_comm,
      Space.relabelLegs_swap_graft, map_neg]
  · rw [combWord_of_not_lists h, neg_zero, combWord_of_not_lists]
    intro h'
    exact h (h'.perm (List.Perm.swap _ _ _))

omit [DecidableEq L] in
/-- A comb whose word has a letter of a new kind is zero when the word without it does not list
the old legs. -/
theorem combWord_insert_of_not_lists (ε : L ⊕ Unit ≃ M) (l₁ l₂ : List L) (h : ¬ Lists (l₁ ++ l₂)) :
    combWord R
      (l₁.map (fun l => ε (Sum.inl l)) ++ ε (Sum.inr ()) :: l₂.map (fun l => ε (Sum.inl l))) = 0 :=
  combWord_of_not_lists fun h' => h ((lists_insert_iff ε l₁ l₂).1 h')

/-- Grafting at the end leg of a comb, with the new leg named `Sum.inr ()`. -/
theorem graft_combWord_last' (w : List L) (hw : w ≠ []) (e : L) :
    Space.graft R e (combWord R (w ++ [e])) =
      combWord R (w.map Sum.inl ++ [Sum.inr (), Sum.inl e]) := by
  have := graft_combWord_last (R := R) (Equiv.refl (L ⊕ Unit)) w hw e
  rwa [relabelLegs_refl] at this

/-- The fork relation at the last vertex of a comb: grafting a fork at the last hanging leg `r`
gives the comb with the new leg before `r` minus the comb with the new leg after `r`. -/
theorem combWord_fork_last (ε : L ⊕ Unit ≃ M) (u : List L) (hu : u ≠ []) (r z : L) :
    Space.relabelLegs R ε (Space.graft R r (combWord R (u ++ [r, z]))) =
      combWord R (u.map (fun l => ε (Sum.inl l)) ++
          [ε (Sum.inr ()), ε (Sum.inl r), ε (Sum.inl z)]) -
        combWord R (u.map (fun l => ε (Sum.inl l)) ++
          [ε (Sum.inl r), ε (Sum.inr ()), ε (Sum.inl z)]) := by
  by_cases h : Lists (u ++ [r, z])
  · have hnd := h.1
    rw [List.nodup_append] at hnd
    have hru : r ∉ u := fun hr => hnd.2.2 r hr r (by simp) rfl
    have hzr : z ≠ r := by
      have := hnd.2.1
      simp at this
      exact fun h => this h.symm
    obtain ⟨L₀, _, ε₁, rfl, hpull1, hpull⟩ := exists_peel r
    obtain ⟨u₀, rfl⟩ := hpull u hru
    obtain ⟨z₀, rfl⟩ := hpull1 z hzr
    have hu₀ : u₀ ≠ [] := fun h0 => hu (by rw [h0]; rfl)
    rw [← graft_combWord_last ε₁ u₀ hu₀ z₀, Space.graft_relabelLegs, relabelLegs_relabelLegs]
    have hG2 := Space.graft_graft_sub R z₀ (combWord R (u₀ ++ [z₀]))
    have hG : Space.graft R (Sum.inr ()) (Space.graft R z₀ (combWord R (u₀ ++ [z₀]))) =
        Space.relabelLegs R (Equiv.swap (Sum.inl (Sum.inr ())) (Sum.inr ()))
          (Space.graft R (Sum.inl z₀) (Space.graft R z₀ (combWord R (u₀ ++ [z₀])))) -
        Space.graft R (Sum.inl z₀) (Space.graft R z₀ (combWord R (u₀ ++ [z₀]))) := by
      rw [← neg_sub, hG2, neg_neg]
    rw [hG, map_sub, relabelLegs_relabelLegs, graft_combWord_last' u₀ hu₀ z₀]
    have e : List.map Sum.inl u₀ ++ [Sum.inr (), Sum.inl z₀] =
        (List.map Sum.inl u₀ ++ [(Sum.inr () : L₀ ⊕ Unit)]) ++ [Sum.inl z₀] := by simp
    rw [e, graft_combWord_last _ _ (by simp), graft_combWord_last _ _ (by simp)]
    congr 2 <;> simp [Function.comp_def, Equiv.swap_apply_def]
  · rw [combWord_of_not_lists h, map_zero, map_zero]
    have h1 := combWord_insert_of_not_lists (R := R) ε u [r, z] h
    have h2 := combWord_insert_of_not_lists (R := R) ε (u ++ [r]) [z] (by simpa using h)
    simp only [List.map_cons, List.map_nil, List.map_append, List.append_assoc,
      List.cons_append, List.nil_append] at h1 h2
    rw [h1, h2, sub_zero]

/-- The fork relation, by induction on the number of legs hanging after `x`. -/
theorem combWord_fork_aux (n : ℕ) : ∀ (L M : Type) [DecidableEq L] [DecidableEq M]
    (ε : L ⊕ Unit ≃ M) (u : List L) (x : L) (v : List L) (z : L), u ≠ [] → v.length = n →
    Space.relabelLegs R ε (Space.graft R x (combWord R (u ++ x :: (v ++ [z])))) =
      combWord R (u.map (fun l => ε (Sum.inl l)) ++ ε (Sum.inr ()) :: ε (Sum.inl x) ::
          (v.map (fun l => ε (Sum.inl l)) ++ [ε (Sum.inl z)])) -
        combWord R (u.map (fun l => ε (Sum.inl l)) ++ ε (Sum.inl x) :: ε (Sum.inr ()) ::
          (v.map (fun l => ε (Sum.inl l)) ++ [ε (Sum.inl z)])) := by
  induction n with
  | zero =>
    intro L M _ _ ε u x v z hu hv
    obtain rfl := List.length_eq_zero_iff.1 hv
    simpa using combWord_fork_last (R := R) ε u hu x z
  | succ n ih =>
    intro L M _ _ ε u x v z hu hv
    obtain ⟨v', y, rfl⟩ : ∃ v' y, v = v' ++ [y] := by
      rcases List.eq_nil_or_concat v with rfl | ⟨v', y, rfl⟩
      · simp at hv
      · exact ⟨v', y, by simp⟩
    have hv' : v'.length = n := by simpa using hv
    by_cases h : Lists (u ++ x :: (v' ++ [y] ++ [z]))
    · have hnd := h.1
      have hyu : y ∉ u := by
        intro hy
        rw [List.nodup_append] at hnd
        exact hnd.2.2 y hy y (by simp) rfl
      have hnd2 : (x :: (v' ++ [y] ++ [z])).Nodup := (List.nodup_append.1 hnd).2.1
      have hxy : x ≠ y := by
        intro hxy
        rw [List.nodup_cons] at hnd2
        exact hnd2.1 (by simp [hxy])
      have hxz : x ≠ z := by
        intro hxz
        rw [List.nodup_cons] at hnd2
        exact hnd2.1 (by simp [hxz])
      have hnd3 : (v' ++ [y] ++ [z]).Nodup := (List.nodup_cons.1 hnd2).2
      have hyv : y ∉ v' := by
        intro hy
        rw [List.append_assoc, List.nodup_append] at hnd3
        exact hnd3.2.2 y hy y (by simp) rfl
      have hzy : z ≠ y := by
        intro hzy
        rw [List.append_assoc, List.nodup_append] at hnd3
        have := hnd3.2.1
        simp [hzy] at this
      obtain ⟨L₀, _, ε₁, rfl, hpull1, hpull⟩ := exists_peel y
      obtain ⟨u₀, rfl⟩ := hpull u hyu
      obtain ⟨x₀, rfl⟩ := hpull1 x hxy
      obtain ⟨v₀, rfl⟩ := hpull v' hyv
      obtain ⟨z₀, rfl⟩ := hpull1 z hzy
      have hu₀ : u₀ ≠ [] := fun h0 => hu (by rw [h0]; rfl)
      have hv₀ : v₀.length = n := by simpa using hv'
      have hzx₀ : z₀ ≠ x₀ := fun h0 => hxz (by rw [h0])
      have e1 : List.map (fun l => ε₁ (Sum.inl l)) u₀ ++ ε₁ (Sum.inl x₀) ::
          (List.map (fun l => ε₁ (Sum.inl l)) v₀ ++ [ε₁ (Sum.inr ())] ++ [ε₁ (Sum.inl z₀)]) =
          (u₀ ++ x₀ :: v₀).map (fun l => ε₁ (Sum.inl l)) ++
            [ε₁ (Sum.inr ()), ε₁ (Sum.inl z₀)] := by simp
      rw [e1, ← graft_combWord_last ε₁ (u₀ ++ x₀ :: v₀) (by simp) z₀, Space.graft_relabelLegs,
        relabelLegs_relabelLegs, Space.graft_graft_comm R hzx₀, relabelLegs_relabelLegs]
      have ih' := ih L₀ (L₀ ⊕ Unit) (Equiv.refl _) u₀ x₀ v₀ z₀ hu₀ hv₀
      rw [relabelLegs_refl] at ih'
      have eT : (u₀ ++ x₀ :: v₀) ++ [z₀] = u₀ ++ x₀ :: (v₀ ++ [z₀]) := by simp
      rw [eT, ih', map_sub, map_sub]
      simp only [Equiv.refl_apply]
      rw [← List.cons_append, ← List.cons_append, ← List.append_assoc, ← List.cons_append,
        ← List.cons_append, ← List.append_assoc (List.map _ u₀),
        graft_combWord_last _ _ (by simp), graft_combWord_last _ _ (by simp)]
      congr 2 <;> simp [Function.comp_def, Equiv.swap_apply_def]
    · rw [combWord_of_not_lists h, map_zero, map_zero]
      have h1 := combWord_insert_of_not_lists (R := R) ε u (x :: (v' ++ [y] ++ [z])) h
      have h2 := combWord_insert_of_not_lists (R := R) ε (u ++ [x]) (v' ++ [y] ++ [z])
        (by simpa using h)
      simp only [List.map_cons, List.map_nil, List.map_append, List.append_assoc,
        List.cons_append, List.nil_append] at h1 h2 ⊢
      rw [h1, h2, sub_zero]

/-- The fork relation: grafting a fork at a hanging leg `x` of a comb gives the comb with the new
leg before `x` minus the comb with the new leg after `x`. -/
theorem combWord_fork (ε : L ⊕ Unit ≃ M) (u : List L) (hu : u ≠ []) (x : L) (v : List L) (z : L) :
    Space.relabelLegs R ε (Space.graft R x (combWord R (u ++ x :: (v ++ [z])))) =
      combWord R (u.map (fun l => ε (Sum.inl l)) ++ ε (Sum.inr ()) :: ε (Sum.inl x) ::
          (v.map (fun l => ε (Sum.inl l)) ++ [ε (Sum.inl z)])) -
        combWord R (u.map (fun l => ε (Sum.inl l)) ++ ε (Sum.inl x) :: ε (Sum.inr ()) ::
          (v.map (fun l => ε (Sum.inl l)) ++ [ε (Sum.inl z)])) :=
  combWord_fork_aux v.length L M ε u x v z hu rfl

/-- The strut is symmetric. -/
theorem comb_zero_relabelLegs_swap :
    (comb (1 : Equiv.Perm (Fin 0))).relabelLegs (Equiv.swap 0 1) = comb 1 := by
  have h0 := Diagram.relabelLegs_pair_inr (V := Fin 0) (Equiv.swap (0 : Fin 2) 1) (comb 1) 1
  have h1 := Diagram.relabelLegs_pair_inr (V := Fin 0) (Equiv.swap (0 : Fin 2) 1) (comb 1) 0
  rw [Equiv.swap_apply_right] at h0
  rw [Equiv.swap_apply_left] at h1
  refine Diagram.ext fun x => ?_
  rcases x with ⟨j, i⟩ | l
  · exact j.elim0
  · obtain rfl | rfl : l = 0 ∨ l = 1 := by
      rcases l with ⟨_ | _ | n, hn⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · omega
    · rw [h0]; rfl
    · rw [h1]; rfl

/-- The comb of a word of two letters, the strut, does not depend on their order. -/
theorem combWord_pair_comm (a b : L) : combWord R [a, b] = combWord R [b, a] := by
  by_cases h : Lists [a, b]
  · obtain ⟨n, e, he⟩ := h.exists_equiv
    obtain rfl : n = 2 := by simpa using (congrArg List.length he).symm
    have h2 : [b, a] = List.ofFn ((Equiv.swap (0 : Fin 2) 1).trans e) := by
      simp only [List.ofFn_succ, List.ofFn_zero] at he ⊢
      obtain ⟨ha, hb⟩ : a = e 0 ∧ b = e 1 := by simpa using he
      simp [ha, hb]
    rw [he, h2, combWord_ofFn, combWord_ofFn, ← relabelLegs_relabelLegs]
    congr 1
    symm
    change Space.relabelLegs R _ ((comb 1).cls R) = (comb 1).cls R
    rw [Space.relabelLegs_cls, comb_zero_relabelLegs_swap]
  · rw [combWord_of_not_lists h, combWord_of_not_lists fun h' => h (h'.perm (List.Perm.swap _ _ _))]

/-- Reversing the word of a comb with `n` trivalent vertices. -/
theorem combWord_reverse_aux (n : ℕ) : ∀ (L : Type) [DecidableEq L] (s : L) (m : List L) (e : L),
    m.length = n →
    combWord R (e :: (m.reverse ++ [s])) = (-1 : R) ^ n • combWord R (s :: (m ++ [e])) := by
  induction n with
  | zero =>
    intro L _ s m e hm
    obtain rfl := List.length_eq_zero_iff.1 hm
    simpa using combWord_pair_comm (R := R) e s
  | succ n ih =>
    intro L _ s m e hm
    rcases m with _ | ⟨h, m⟩
    · simp at hm
    have hm' : m.length = n := by simpa using hm
    rw [List.cons_append]
    by_cases hl : Lists (s :: h :: (m ++ [e]))
    · have hnd := hl.1
      rw [List.nodup_cons, List.nodup_cons] at hnd
      have hsh : s ≠ h := fun hsh => hnd.1 (by simp [hsh])
      have hhm : h ∉ m := fun hh => hnd.2.1 (by simp [hh])
      have heh : e ≠ h := fun heh => hnd.2.1 (by simp [heh])
      obtain ⟨L₀, _, ε, rfl, hpull1, hpull⟩ := exists_peel h
      obtain ⟨s₀, rfl⟩ := hpull1 s hsh
      obtain ⟨m₀, rfl⟩ := hpull m hhm
      obtain ⟨e₀, rfl⟩ := hpull1 e heh
      have hm₀ : m₀.length = n := by simpa using hm'
      have e1 : ε (Sum.inl s₀) :: ε (Sum.inr ()) ::
          (List.map (fun l => ε (Sum.inl l)) m₀ ++ [ε (Sum.inl e₀)]) =
          ε (Sum.inl s₀) :: ε (Sum.inr ()) ::
            (m₀ ++ [e₀]).map (fun l => ε (Sum.inl l)) := by simp
      have e2 : ε (Sum.inl e₀) :: ((ε (Sum.inr ()) ::
          List.map (fun l => ε (Sum.inl l)) m₀).reverse ++ [ε (Sum.inl s₀)]) =
          (e₀ :: m₀.reverse).map (fun l => ε (Sum.inl l)) ++
            [ε (Sum.inr ()), ε (Sum.inl s₀)] := by simp
      rw [e1, combWord_swap_first _ _ _ (by simp),
        ← graft_combWord_first ε s₀ (m₀ ++ [e₀]) (by simp), e2,
        ← graft_combWord_last ε (e₀ :: m₀.reverse) (by simp) s₀]
      have ih' := ih L₀ e₀ m₀.reverse s₀ (by simpa using hm₀)
      rw [List.reverse_reverse] at ih'
      rw [ih', List.cons_append, map_smul, map_smul, smul_neg, ← neg_smul, smul_smul]
      have hsign : (-((-1 : R) ^ n * -1) * (-1) ^ n) = 1 := by
        rw [mul_neg_one, neg_neg, ← pow_add, ← two_mul, pow_mul]
        simp
      rw [pow_succ, hsign, one_smul]
    · rw [combWord_of_not_lists hl, smul_zero, combWord_of_not_lists]
      intro h'
      refine hl (h'.perm ?_)
      have : (e :: ((h :: m).reverse ++ [s])).Perm (s :: h :: (m ++ [e])) := by
        have h1 : (e :: ((h :: m).reverse ++ [s])) = ((s :: h :: m) ++ [e]).reverse := by simp
        rw [h1]
        exact (List.reverse_perm _).trans (by simp)
      exact this

/-- A comb has at least two legs. -/
theorem combWord_of_length_lt_two {w : List L} (h : w.length < 2) : combWord R w = 0 := by
  classical
  unfold combWord
  split_ifs with hl
  · rcases w with _ | ⟨a, _ | ⟨b, w⟩⟩
    · exact map_zero _
    · exact map_zero _
    · simp at h
  · rfl

/-- Reversing the word of a comb: a sign for every trivalent vertex. -/
theorem combWord_reverse (w : List L) :
    combWord R w.reverse = (-1 : R) ^ w.length • combWord R w := by
  rcases w with _ | ⟨s, w⟩
  · rw [combWord_of_length_lt_two (by simp), combWord_of_length_lt_two (by simp), smul_zero]
  rcases List.eq_nil_or_concat w with rfl | ⟨m, e, rfl⟩
  · rw [combWord_of_length_lt_two (by simp), combWord_of_length_lt_two (by simp), smul_zero]
  · have h := combWord_reverse_aux (R := R) m.length L s m e rfl
    have e1 : (s :: m.concat e).reverse = e :: (m.reverse ++ [s]) := by simp
    have e2 : (s :: m.concat e).length = m.length + 2 := by simp
    have e3 : s :: m.concat e = s :: (m ++ [e]) := by simp
    rw [e1, e2, e3, h, pow_add]
    simp

section reroot

open EulerianWords

omit [DecidableEq L] [DecidableEq M] in
private theorem splits_map' (f : L → M) (l : List L) :
    splits (l.map f) = (splits l).map (Prod.map (List.map f) (List.map f)) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.map_cons, splits, ih, List.map_append, List.map_map]
    congr 1

omit [DecidableEq L] in
/-- The two subwords of a division of a word have together the letters of the word. -/
theorem perm_of_mem_splits {l : List L} {p : List L × List L} (hp : p ∈ splits l) :
    (p.1 ++ p.2).Perm l := by
  induction l generalizing p with
  | nil =>
    simp only [splits, List.mem_singleton] at hp
    subst hp
    exact List.Perm.refl _
  | cons x l ih =>
    simp only [splits, List.mem_append, List.mem_map] at hp
    rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · exact (ih hq).cons x
    · exact List.perm_middle.trans ((ih hq).cons x)

/-- A comb with one vertex: rotating its three legs. -/
theorem combWord_rotate_three (a b c : L) : combWord R [a, b, c] = combWord R [b, c, a] := by
  have h := combWord_swap_last (R := R) [b] (by simp) c a
  simp only [List.cons_append, List.nil_append] at h
  rw [combWord_swap_first a b [c] (by simp), h, neg_neg]

/-- The re-rooting formula for a comb in which the new start leg `z` is the end leg and the new
end leg `r` hangs last. -/
theorem combWord_reroot_aux (n : ℕ) : ∀ (L : Type) [DecidableEq L] (y : L) (γ : List L) (r z : L),
    γ.length = n →
    combWord R (y :: (γ.reverse ++ [r, z])) =
      ((splits γ).map fun p =>
        (-1 : R) ^ p.1.length • combWord R (z :: (p.1 ++ y :: (p.2.reverse ++ [r])))).sum := by
  induction n with
  | zero =>
    intro L _ y γ r z hγ
    obtain rfl := List.length_eq_zero_iff.1 hγ
    simp only [splits, List.reverse_nil, List.nil_append, List.map_cons, List.map_nil,
      List.length_nil, pow_zero, one_smul, List.sum_cons, List.sum_nil, add_zero]
    rw [combWord_rotate_three, combWord_rotate_three]
  | succ n ih =>
    intro L _ y γ r z hγ
    rcases γ with _ | ⟨x, γ⟩
    · simp at hγ
    have hγ' : γ.length = n := by simpa using hγ
    by_cases hl : Lists (y :: ((x :: γ).reverse ++ [r, z]))
    · have hnd := hl.1
      have hyx : y ≠ x := by
        intro h
        rw [List.nodup_cons] at hnd
        exact hnd.1 (by simp [h])
      have hnd2 : ((x :: γ).reverse ++ [r, z]).Nodup := (List.nodup_cons.1 hnd).2
      rw [List.nodup_append] at hnd2
      have hxγ : x ∉ γ := by
        have := hnd2.1
        rw [List.nodup_reverse, List.nodup_cons] at this
        exact this.1
      have hrx : r ≠ x := fun h => hnd2.2.2 x (by simp) r (by simp) h.symm
      have hzx : z ≠ x := fun h => hnd2.2.2 x (by simp) z (by simp) h.symm
      obtain ⟨L₀, _, ε, rfl, hpull1, hpull⟩ := exists_peel x
      obtain ⟨y₀, rfl⟩ := hpull1 y hyx
      obtain ⟨γ₀, rfl⟩ := hpull γ hxγ
      obtain ⟨r₀, rfl⟩ := hpull1 r hrx
      obtain ⟨z₀, rfl⟩ := hpull1 z hzx
      have hγ₀ : γ₀.length = n := by simpa using hγ'
      have ih' := ih L₀ y₀ γ₀ r₀ z₀ hγ₀
      have hfork := combWord_fork_last (R := R) ε (y₀ :: γ₀.reverse) (by simp) r₀ z₀
      have hlast := graft_combWord_last (R := R) ε (y₀ :: (γ₀.reverse ++ [r₀])) (by simp) z₀
      have eL : ε (Sum.inl y₀) :: ((ε (Sum.inr ()) :: List.map (fun l => ε (Sum.inl l)) γ₀).reverse
          ++ [ε (Sum.inl r₀), ε (Sum.inl z₀)]) =
          (y₀ :: γ₀.reverse).map (fun l => ε (Sum.inl l)) ++
            [ε (Sum.inr ()), ε (Sum.inl r₀), ε (Sum.inl z₀)] := by simp
      have eL2 : (y₀ :: γ₀.reverse).map (fun l => ε (Sum.inl l)) ++
            [ε (Sum.inl r₀), ε (Sum.inr ()), ε (Sum.inl z₀)] =
          (y₀ :: (γ₀.reverse ++ [r₀])).map (fun l => ε (Sum.inl l)) ++
            [ε (Sum.inr ()), ε (Sum.inl z₀)] := by simp
      have e3 : (y₀ :: γ₀.reverse) ++ [r₀, z₀] = y₀ :: (γ₀.reverse ++ [r₀, z₀]) := by simp
      have e4 : (y₀ :: (γ₀.reverse ++ [r₀])) ++ [z₀] = y₀ :: (γ₀.reverse ++ [r₀, z₀]) := by simp
      rw [eL, sub_eq_iff_eq_add.1 hfork.symm, eL2, ← hlast, e3, e4, ih']
      simp only [splits, splits_map', List.map_append, List.map_map, List.sum_append,
        map_list_sum]
      refine (add_comm _ _).trans ?_
      congr 1
      · refine congrArg List.sum (List.map_congr_left fun p _ => ?_)
        simp only [Function.comp_apply, map_smul, Prod.map_fst, Prod.map_snd, List.length_map,
          List.length_cons]
        rw [graft_combWord_first ε z₀ _ (by simp), combWord_swap_first _ _ _ (by simp), pow_succ,
          mul_neg_one, neg_smul, smul_neg]
        congr 3
        simp
      · refine congrArg List.sum (List.map_congr_left fun p _ => ?_)
        simp only [Function.comp_apply, map_smul, Prod.map_fst, Prod.map_snd, List.length_map]
        have e5 : z₀ :: (p.1 ++ y₀ :: (p.2.reverse ++ [r₀])) =
            (z₀ :: (p.1 ++ y₀ :: p.2.reverse)) ++ [r₀] := by simp
        rw [e5, graft_combWord_last ε _ (by simp) r₀]
        congr 2
        simp
    · rw [combWord_of_not_lists hl]
      symm
      refine List.sum_eq_zero fun t ht => ?_
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ht
      rw [combWord_of_not_lists, smul_zero]
      intro h'
      refine hl (h'.perm ?_)
      have hperm := perm_of_mem_splits hp
      have h1 : (z :: (p.1 ++ y :: (p.2.reverse ++ [r]))).Perm
          (z :: y :: ((p.1 ++ p.2) ++ [r])) := by
        refine List.Perm.cons z (List.perm_middle.trans (List.Perm.cons y ?_))
        rw [List.append_assoc]
        exact List.Perm.append_left _ (List.Perm.append_right _ (List.reverse_perm _))
      have h2 : (z :: y :: ((p.1 ++ p.2) ++ [r])).Perm (z :: y :: ((x :: γ) ++ [r])) :=
        ((hperm.append_right _).cons y).cons z
      have h3 : (z :: y :: ((x :: γ) ++ [r])).Perm (y :: ((x :: γ).reverse ++ [r, z])) := by
        refine (List.Perm.swap y z _).trans (List.Perm.cons y ?_)
        have e : (x :: γ).reverse ++ [r, z] = ((x :: γ).reverse ++ [r]) ++ [z] := by simp
        rw [e]
        exact (List.Perm.cons z ((List.reverse_perm _).symm.append_right _)).trans
          (List.perm_append_singleton z _).symm
      exact (h1.trans h2).trans h3

omit [DecidableEq L] in
/-- The words on the two sides of the re-rooting formula have the same letters. -/
theorem perm_reroot {g : List L} {p : List L × List L} (hp : p ∈ splits g.reverse) (y z : L)
    (t : List L) : (z :: (p.1 ++ y :: (p.2.reverse ++ t))).Perm (y :: (g ++ z :: t)) := by
  have hperm : (p.1 ++ p.2).Perm g := (perm_of_mem_splits hp).trans (List.reverse_perm g)
  have h1 : (z :: (p.1 ++ y :: (p.2.reverse ++ t))).Perm (z :: y :: ((p.1 ++ p.2) ++ t)) := by
    refine List.Perm.cons z (List.perm_middle.trans (List.Perm.cons y ?_))
    rw [List.append_assoc]
    exact List.Perm.append_left _ (List.Perm.append_right _ (List.reverse_perm _))
  have h2 : (z :: y :: ((p.1 ++ p.2) ++ t)).Perm (z :: y :: (g ++ t)) :=
    ((hperm.append_right _).cons y).cons z
  have h3 : (z :: y :: (g ++ t)).Perm (y :: (g ++ z :: t)) :=
    (List.Perm.swap y z _).trans (List.Perm.cons y List.perm_middle.symm)
  exact (h1.trans h2).trans h3

/-- The re-rooting formula, by induction on the number of legs hanging after `z`. -/
theorem combWord_reroot_aux' (n : ℕ) : ∀ (L : Type) [DecidableEq L] (y : L) (g : List L) (z : L)
    (h : List L) (r : L), h.length = n →
    combWord R (y :: (g ++ z :: (h ++ [r]))) =
      ((splits g.reverse).map fun p =>
        (-1 : R) ^ (p.1.length + 1) •
          combWord R (z :: (p.1 ++ y :: (p.2.reverse ++ (h ++ [r]))))).sum := by
  induction n with
  | zero =>
    intro L _ y g z h r hh
    obtain rfl := List.length_eq_zero_iff.1 hh
    have h1 := combWord_swap_last (R := R) (y :: g) (by simp) r z
    have h2 := combWord_reroot_aux (R := R) g.length L y g.reverse r z (by simp)
    rw [List.reverse_reverse] at h2
    simp only [List.cons_append, List.nil_append] at h1 ⊢
    rw [h1, h2, List.sum_neg, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun p _ => ?_)
    simp only [Function.comp_apply]
    rw [pow_succ, mul_neg_one, neg_smul]
  | succ n ih =>
    intro L _ y g z h r hh
    obtain ⟨h', q, rfl⟩ : ∃ h' q, h = h' ++ [q] := by
      rcases List.eq_nil_or_concat h with rfl | ⟨h', q, rfl⟩
      · simp at hh
      · exact ⟨h', q, by simp⟩
    have hh' : h'.length = n := by simpa using hh
    by_cases hl : Lists (y :: (g ++ z :: (h' ++ [q] ++ [r])))
    · have hnd := hl.1
      have hyq : y ≠ q := by
        intro h0
        rw [List.nodup_cons] at hnd
        exact hnd.1 (by simp [h0])
      have hnd2 : (g ++ z :: (h' ++ [q] ++ [r])).Nodup := (List.nodup_cons.1 hnd).2
      rw [List.nodup_append] at hnd2
      have hqg : q ∉ g := fun hq => hnd2.2.2 q hq q (by simp) rfl
      have hnd3 : (z :: (h' ++ [q] ++ [r])).Nodup := hnd2.2.1
      have hzq : z ≠ q := by
        intro h0
        rw [List.nodup_cons] at hnd3
        exact hnd3.1 (by simp [h0])
      have hnd4 : (h' ++ [q] ++ [r]).Nodup := (List.nodup_cons.1 hnd3).2
      rw [List.append_assoc, List.nodup_append] at hnd4
      have hqh : q ∉ h' := fun hq => hnd4.2.2 q hq q (by simp) rfl
      have hrq : r ≠ q := by
        intro h0
        have := hnd4.2.1
        simp [h0] at this
      obtain ⟨L₀, _, ε, rfl, hpull1, hpull⟩ := exists_peel q
      obtain ⟨y₀, rfl⟩ := hpull1 y hyq
      obtain ⟨g₀, rfl⟩ := hpull g hqg
      obtain ⟨z₀, rfl⟩ := hpull1 z hzq
      obtain ⟨h₀, rfl⟩ := hpull h' hqh
      obtain ⟨r₀, rfl⟩ := hpull1 r hrq
      have hh₀ : h₀.length = n := by simpa using hh'
      have ih' := ih L₀ y₀ g₀ z₀ h₀ r₀ hh₀
      have e1 : ε (Sum.inl y₀) :: (List.map (fun l => ε (Sum.inl l)) g₀ ++ ε (Sum.inl z₀) ::
          (List.map (fun l => ε (Sum.inl l)) h₀ ++ [ε (Sum.inr ())] ++ [ε (Sum.inl r₀)])) =
          (y₀ :: (g₀ ++ z₀ :: h₀)).map (fun l => ε (Sum.inl l)) ++
            [ε (Sum.inr ()), ε (Sum.inl r₀)] := by simp
      have e2 : (y₀ :: (g₀ ++ z₀ :: h₀)) ++ [r₀] = y₀ :: (g₀ ++ z₀ :: (h₀ ++ [r₀])) := by simp
      rw [e1, ← graft_combWord_last ε _ (by simp) r₀, e2, ih', ← List.map_reverse, splits_map',
        map_list_sum, map_list_sum, List.map_map, List.map_map, List.map_map]
      refine congrArg List.sum (List.map_congr_left fun p _ => ?_)
      simp only [Function.comp_apply, map_smul, Prod.map_fst, Prod.map_snd, List.length_map]
      have e5 : z₀ :: (p.1 ++ y₀ :: (p.2.reverse ++ (h₀ ++ [r₀]))) =
          (z₀ :: (p.1 ++ y₀ :: (p.2.reverse ++ h₀))) ++ [r₀] := by simp
      rw [e5, graft_combWord_last ε _ (by simp) r₀]
      congr 2
      simp
    · rw [combWord_of_not_lists hl]
      symm
      refine List.sum_eq_zero fun t ht => ?_
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ht
      rw [combWord_of_not_lists, smul_zero]
      exact fun h' => hl (h'.perm (perm_reroot hp y z _))

/-- The re-rooting formula: a comb with start leg `y` in which `z` hangs after the legs `g`, as
a combination of combs with start leg `z`: the legs of `g` are divided, in all ways, into those
hanging before `y`, in reversed order, and those hanging after `y`, with a sign for each of the
former and one more. -/
theorem combWord_reroot (y : L) (g : List L) (z : L) (h : List L) (r : L) :
    combWord R (y :: (g ++ z :: (h ++ [r]))) =
      ((splits g.reverse).map fun p =>
        (-1 : R) ^ (p.1.length + 1) •
          combWord R (z :: (p.1 ++ y :: (p.2.reverse ++ (h ++ [r]))))).sum :=
  combWord_reroot_aux' h.length L y g z h r rfl

end reroot

end LMO
