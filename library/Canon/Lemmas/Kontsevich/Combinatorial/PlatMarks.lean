/-
Marks with which the diagram of a plat reads as its slabs with curls at the extrema.
-/
import Canon.Lemmas.Kontsevich.Combinatorial.PlatMorseWord
import Canon.Lemmas.Kontsevich.Combinatorial.WordMarks

/-!
# Marks of the diagram of a plat

The diagram of the link of a plat word reads, with suitable marks, as the slabs of the plat with
curls at the extrema.  The curls prescribed below the cap of a pair lie on the component of the
pair of bottom places from which the edge to this cap starts.

## Main definitions

* `Kontsevich.Plat.capPair`: the bottom pair of the left leg of a cap, the caps numbered from the
  top.

## Main statements

* `Kontsevich.Plat.picture_exists_marks`.
-/

open Set Filter Topology Braid StrandChord.Plat Kontsevich.LinkInvariance Autonomous.WordCat
open TangleB

noncomputable section

namespace Kontsevich

namespace Plat

variable {n k : ℕ} {x : Fin (2 * n) → ℝ} {δ : Fin (2 * n - 1) → ℝ}
  {W : List (Fin (2 * n - 1) × Bool)} {f : Fin k → Fin n} {g : Fin n → Fin k} {L : Link3 k}
  {T : TangleB 0 k} {A B C : ℝ}

/-- The bottom pair of the left leg of the cap number `j` from the top, for the permutation `τ`
from bottom to top places. -/
def capPair (τ : Equiv.Perm (Fin (2 * n))) (j : Fin n) : Fin n :=
  slot (τ.symm (StrandChord.Plat.even j.rev))

/-- Slabs of cups and letters contain no maximum. -/
theorem numCaps_cupSlabs_append_letterSlabs (W : List (Fin (2 * n - 1) × Bool)) :
    numCaps (cupSlabs n ++ letterSlabs W) = 0 := by
  have hcup : ∀ m, numCaps (cupSlabs m) = 0 := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [cupSlabs, List.range_succ, List.map_append, numCaps_append]
      simpa [cupSlabs, cupSlab, numCaps] using ih
  have hlet : numCaps (letterSlabs W) = 0 := by
    induction W with
    | nil => rfl
    | cons a W ih => simp [letterSlabs, numCaps_append, ih, letterSlab, numCaps]
  rw [numCaps_append, hcup, hlet]

/-- The plat of `n` pairs has `n` maxima. -/
theorem numCaps_platSlabs (W : List (Fin (2 * n - 1) × Bool)) : numCaps (platSlabs W) = n := by
  have hcap : ∀ m, numCaps (capSlabs m) = m := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [capSlabs, List.range_succ, List.reverse_append, List.map_append, numCaps_append]
      rw [show numCaps (List.map capSlab [m].reverse) = 1 by simp [capSlab, numCaps],
        ← capSlabs, ih, Nat.add_comm]
  rw [platSlabs, ← List.append_assoc, numCaps_append, numCaps_cupSlabs_append_letterSlabs, hcap,
    zero_add]

variable (h : IsAdmissible x δ) (hW : IsPlatWord W)
  (hB : ((wordDatum x δ W).picture f g).IsBoxOf L T A B C)

include h hB

/-- Just below a cap the left leg of the cap is the first point of the level. -/
theorem picture_isPointAt_cap (s : Fin n) :
    IsPointAt T (((s : ℕ) : ℝ) + 3 / 2 + B)
      (g (slot ((wordDatum x δ W).τ.symm (StrandChord.Plat.even s)))) 0 := by
  set t : ℝ := ((s : ℕ) : ℝ) + 3 / 2 with ht
  set τ := (wordDatum x δ W).τ with hτdef
  let e₀ : Fin (2 * n) := τ.symm (StrandChord.Plat.even s)
  have h1 : 1 ≤ t := by
    rw [ht]
    linarith [Nat.cast_nonneg (α := ℝ) (s : ℕ)]
  have halive : ∀ e, ((wordDatum x δ W).picture f g).Alive e t ↔ s ≤ slot (τ e) := by
    intro e
    change Fin (2 * n) at e
    rw [picture_alive, ht, Fin.le_def]
    have := Nat.cast_nonneg (α := ℝ) ((slot e : Fin n) : ℕ)
    have := Nat.cast_nonneg (α := ℝ) (s : ℕ)
    constructor
    · intro hh
      have : ((s : ℕ) : ℝ) < (((slot (τ e) : Fin n) : ℕ) : ℝ) + 1 := by linarith [hh.2]
      exact_mod_cast Nat.lt_succ_iff.1 (by exact_mod_cast this)
    · intro hh
      have hh' : ((s : ℕ) : ℝ) ≤ ((slot (τ e) : Fin n) : ℕ) := by exact_mod_cast hh
      constructor <;> linarith
  have he₀ : ((wordDatum x δ W).picture f g).Alive e₀ t :=
    (halive e₀).2 (by simp [e₀])
  have hleft : ∀ e, ((wordDatum x δ W).picture f g).Alive e t →
      ((wordDatum x δ W).pos e₀ t).re ≤ ((wordDatum x δ W).pos e t).re := by
    intro e he
    change Fin (2 * n) at e
    have hle := (halive e).1 he
    rw [wordDatum_pos_of_one_le x δ W e₀ h1, wordDatum_pos_of_one_le x δ W e h1]
    simp only [e₀, ← hτdef, Equiv.apply_symm_apply, slot_even]
    rcases eq_or_ne (τ e) (StrandChord.Plat.even s) with heq | hne
    · simp [heq]
    · refine (legPos_re_lt h.strictMono (Fin.lt_def.2 ?_) fun hs => ⟨?_, ?_⟩).le
      · rw [Fin.le_def, val_slot] at hle
        have := Fin.val_ne_of_ne hne
        simp only [val_even] at this ⊢
        omega
      · rw [slot_even] at hs
        rw [← hs]
      · linarith
  obtain ⟨y, hyt, hyp⟩ := hB.presents.exists_param he₀
  have hcirc : T.circle (g (slot e₀)) (y / (2 * Real.pi)) =
      LinkPicture.boxPoint A B C ((wordDatum x δ W).pos e₀ t) t := by
    rw [hB.circle_eq, show 2 * Real.pi * (y / (2 * Real.pi)) = y by field_simp]
    exact (congrArg₂ (LinkPicture.boxPoint A B C) hyp hyt :)
  refine ⟨_, ⟨y / (2 * Real.pi), rfl⟩, ?_, ?_⟩
  · rw [hcirc]
    rfl
  · rw [hcirc]
    convert ncard_empty (ℝ × ℝ × ℝ) using 2
    ext q
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_lt]
    intro hq hqz
    rw [carrier_eq_image_jets] at hq
    obtain ⟨j, hj, rfl⟩ := hq
    have hp : TangleB.proj j.1 = (j.1.1 - A + A, t + B) :=
      Prod.ext (by simp [TangleB.proj]) (by simpa [TangleB.proj] using hqz)
    rcases hB.eq_boxPoint_of_proj hj hp with ⟨e, he, -, hpt⟩ | ⟨e, he, -⟩
    · rw [hpt]
      exact add_le_add_left (hleft e he) A
    · change Fin (2 * n) at e
      rw [picture_tipLevel] at he
      exfalso
      split_ifs at he
      · have : (2 * (((slot (τ e) : Fin n) : ℕ) : ℤ) + 1 : ℝ) = (2 * ((s : ℕ) : ℤ) : ℝ) := by
          push_cast
          rw [ht] at he
          linarith
        have : 2 * (((slot (τ e) : Fin n) : ℕ) : ℤ) + 1 = 2 * ((s : ℕ) : ℤ) := by
          exact_mod_cast this
        omega
      · linarith [Nat.cast_nonneg (α := ℝ) ((slot e : Fin n) : ℕ)]

include hW in
/-- **The marks of the diagram of a plat.** The diagram of the link of a plat word reads with
marks as the slabs of the plat with `N j` curls below the cap number `j` and the corrections at
the extrema; on each component the sum of the multiplicities is, up to one for each slab, the
sum of the numbers of the caps whose left legs start on this component. -/
theorem picture_exists_marks (comp : ℕ → Fin k)
    (hcomp : ∀ j : Fin n, comp j = g (capPair (wordDatum x δ W).τ j)) (N : ℕ → ℤ) :
    ∃ M : List (Mark 0 k), M.Nodup ∧
      T.IsWordIn 0 T.width 0 T.height M (twistedSlabs N (platSlabs W)) ∧
      ∀ κ, |markSum M (Sum.inr κ) - ∑ j ∈ Finset.range n, if comp j = κ then N j else 0| ≤
        ((platSlabs W).length : ℤ) := by
  let z : ℕ → ℝ := fun j => if j ≤ n then (n : ℝ) - j + 3 / 2 + B else -((n : ℝ) + 2) + B
  let w : ℕ → List (Slab RibbonCat.sig) := fun j =>
    if j < n then [capSlab j] else cupSlabs n ++ letterSlabs W
  have hz : ∀ j < n + 1, z (j + 1) < z j := by
    intro j hj
    simp only [z, if_pos (show j ≤ n by omega)]
    split_ifs
    · push_cast; linarith
    · linarith [(Nat.cast_le (α := ℝ)).2 (show j ≤ n by omega), Nat.cast_nonneg (α := ℝ) n]
  have hz₀ : z 0 = (n : ℝ) + 3 / 2 + B := by simp [z]
  have hzlast : z (n + 1) = -((n : ℝ) + 2) + B := by simp [z]
  -- the levels of the picture
  have hreg : ∀ t : ℝ, (∀ e, ((wordDatum x δ W).picture f g).tipLevel e ≠ t) →
      (∀ i < W.length, t ≠ 1 - (2 * i + 1) / W.length) → ∃ l, T.IsLevelWord 0 T.width (t + B) l :=
    fun t h1 h2 => picture_exists_isLevelWord h hW hB h1 h2
  have hcapwin : ∀ j < n, T.IsWordIn 0 T.width (z (j + 1)) (z j) [] [capSlab j] := by
    intro j hj
    have hzj : z j = (n : ℝ) - j + 3 / 2 + B := by simp [z, hj.le]
    have hzj' : z (j + 1) = (n : ℝ) - (j + 1) + 3 / 2 + B := by
      simp [z, Nat.succ_le_of_lt hj]
    have hlay := picture_isLayerAt_cap h hW hB ⟨n - 1 - j, by omega⟩
    rw [show n - 1 - (n - 1 - j) = j by omega] at hlay
    have hs : ((n - 1 - j : ℕ) : ℝ) = (n : ℝ) - 1 - j := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      simp
    refine ⟨[2 + ((n - 1 - j : ℕ) : ℝ) + B], [[capSlab j]], List.pairwise_singleton _ _,
      fun y hy => ?_, .cons (isItemAt_nil_iff.2 ⟨_, hlay, rfl⟩) .nil, rfl,
      fun y hy hne => ⟨?_, fun _ hm => absurd hm List.not_mem_nil⟩⟩
    · rw [List.mem_singleton.1 hy, hzj, hzj', hs]
      constructor <;> linarith
    rw [hzj, hzj'] at hy
    rw [List.mem_singleton] at hne
    have := hreg (y - B) (fun e he => hne ?_) fun i hi he => ?_
    · rwa [sub_add_cancel] at this
    · change Fin (2 * n) at e
      rw [picture_tipLevel] at he
      have hj' : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
      split_ifs at he
      · have h2 : (((slot ((wordDatum x δ W).τ e) : Fin n) : ℕ) : ℝ) < ((n - j : ℕ) : ℝ) := by
          rw [Nat.cast_sub hj.le]; linarith [hy.2]
        have h3 : ((n - 1 - j : ℕ) : ℝ) <
            ((((slot ((wordDatum x δ W).τ e) : Fin n) : ℕ) + 1 : ℕ) : ℝ) := by
          rw [hs, Nat.cast_succ]; linarith [hy.1]
        rw [Nat.cast_lt] at h2 h3
        rw [show n - 1 - j = ((slot ((wordDatum x δ W).τ e) : Fin n) : ℕ) by omega]
        linarith
      · linarith [hy.1, Nat.cast_nonneg (α := ℝ) ((slot e : Fin n) : ℕ)]
    · have hj' : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
      have : (0 : ℝ) ≤ (2 * i + 1) / W.length := by positivity
      linarith [hy.1]
  have htop : ∀ j ≤ n,
      T.IsWordIn 0 T.width (z j) (z 0) [] ((List.range j).reverse.map capSlab) := by
    intro j hj
    induction j with
    | zero =>
      refine ⟨[], [], .nil, fun _ h => absurd h List.not_mem_nil, .nil, rfl, fun y hy _ =>
        ⟨?_, fun _ hm => absurd hm List.not_mem_nil⟩⟩
      obtain rfl : y = z 0 := le_antisymm hy.2 hy.1
      rw [hz₀]
      refine hreg _ (fun e he => ?_) fun i _ he => ?_
      · change Fin (2 * n) at e
        rw [picture_tipLevel] at he
        have h1 : (((slot ((wordDatum x δ W).τ e) : Fin n) : ℕ) : ℝ) + 1 ≤ n := by
          exact_mod_cast (slot ((wordDatum x δ W).τ e) : Fin n).isLt
        split_ifs at he
        · linarith
        · linarith [Nat.cast_nonneg (α := ℝ) ((slot e : Fin n) : ℕ)]
      · have : (0 : ℝ) ≤ (2 * i + 1) / W.length := by positivity
        linarith [Nat.cast_nonneg (α := ℝ) n]
    | succ j ih =>
      rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
        List.map_cons]
      have hle : z j ≤ z 0 := by
        simp [z, show j ≤ n by omega]
      exact (hcapwin j (by omega)).append (hz j (by omega)).le hle (ih (by omega))
  have hout : ∀ p ∈ T.carrier, z (n + 1) < p.2.2 ∧ p.2.2 < z 0 := by
    intro p hp
    rw [carrier_eq_image_jets] at hp
    obtain ⟨j, hj, rfl⟩ := hp
    rw [hz₀, hzlast]
    rcases hB.jet_cases hj with ⟨e, t, c, he, hpt, -⟩ | ⟨e, hpt, -⟩
    · change Fin (2 * n) at e
      rw [picture_alive] at he
      rw [hpt]
      have h1 : ((((wordDatum x δ W).τ e |> slot : Fin n) : ℕ) : ℝ) + 1 ≤ n := by
        exact_mod_cast (slot ((wordDatum x δ W).τ e) : Fin n).isLt
      have h2 : (((slot e : Fin n) : ℕ) : ℝ) + 1 ≤ n := by
        exact_mod_cast (slot e : Fin n).isLt
      simp only [LinkPicture.boxPoint]
      constructor <;> linarith [he.1, he.2]
    · change Fin (2 * n) at e
      rw [hpt, picture_tipLevel]
      have h1 : (((slot ((wordDatum x δ W).τ e) : Fin n) : ℕ) : ℝ) + 1 ≤ n := by
        exact_mod_cast (slot ((wordDatum x δ W).τ e) : Fin n).isLt
      have h2 : (((slot e : Fin n) : ℕ) : ℝ) + 1 ≤ n := by
        exact_mod_cast (slot e : Fin n).isLt
      have h3 := Nat.cast_nonneg (α := ℝ) ((slot e : Fin n) : ℕ)
      have h4 := Nat.cast_nonneg (α := ℝ) ((slot ((wordDatum x δ W).τ e) : Fin n) : ℕ)
      simp only [LinkPicture.boxPoint]
      split_ifs <;> constructor <;> linarith
  have hbot : T.IsWordIn 0 T.width (z (n + 1)) (z n) [] (cupSlabs n ++ letterSlabs W) := by
    have hall : T.IsWordIn 0 T.width (z (n + 1)) (z 0) [] (platSlabs W) :=
      (picture_isMorseWord h hW hB).rewindow
        (fun p hp _ _ => hout p hp) (fun p hp _ _ => by
          rw [carrier_eq_image_jets] at hp
          obtain ⟨j, (⟨i, -⟩ | ⟨i, t, rfl⟩), rfl⟩ := hp
          · exact i.elim0
          · exact ⟨(T.circle_mem_openBox i t).2.2.2.2.1.le,
              (T.circle_mem_openBox i t).2.2.2.2.2.le⟩)
        fun _ hm => absurd hm List.not_mem_nil
    have hn : z n ≤ z 0 := by simp [z]
    obtain ⟨l, hl⟩ := (htop n le_rfl).exists_isLevelWord_left hn
    obtain ⟨w₁, w₂, he, h1, h2⟩ := hall.exists_split (hz n (Nat.lt_succ_self n)).le hn hl
      fun _ hm => absurd hm List.not_mem_nil
    rw [h2.unique (htop n le_rfl), platSlabs, ← List.append_assoc] at he
    rwa [List.append_cancel_right he]
  have hwin : ∀ j < n + 1, T.IsWordIn 0 T.width (z (j + 1)) (z j) [] (w j) := by
    intro j hj
    by_cases hjn : j < n
    · simpa [w, hjn] using hcapwin j hjn
    · obtain rfl : j = n := by omega
      simpa [w] using hbot
  have habove : ∀ j ≤ n, ((List.range j).map fun i => numCaps (w i)).sum = j := by
    intro j hj
    rw [List.map_congr_left (g := fun _ => 1) fun i hi => by
      simp [w, (List.mem_range.1 hi).trans_le hj, capSlab, numCaps]]
    simp
  have hcap : ∀ j < n + 1, numCaps (w j) = 0 ∨ ∃ L s R, w j = [⟨L, .cap s, R⟩] ∧
      IsPointAt T (z (j + 1)) (comp ((List.range j).map fun i => numCaps (w i)).sum) L.length := by
    intro j hj
    by_cases hjn : j < n
    · refine Or.inr ⟨[], true, pairWord j, by simp [w, hjn, capSlab], ?_⟩
      rw [habove j hjn.le, hcomp ⟨j, hjn⟩]
      have := picture_isPointAt_cap h hB (⟨j, hjn⟩ : Fin n).rev
      rwa [show (((⟨j, hjn⟩ : Fin n).rev : ℕ) : ℝ) + 3 / 2 + B = z (j + 1) by
        simp [z, Nat.succ_le_of_lt hjn, Fin.val_rev, Nat.cast_sub (show j + 1 ≤ n by omega)]] at this
    · exact Or.inl (by simp [w, hjn, numCaps_cupSlabs_append_letterSlabs])
  have hmap : (List.range n).map w = (List.range n).map fun j => [capSlab j] :=
    List.map_congr_left fun i hi => by simp [w, List.mem_range.1 hi]
  have hword : ((List.range (n + 1)).map w).reverse.flatten = platSlabs W := by
    rw [List.range_succ, List.map_append, hmap, List.reverse_append, List.flatten_append,
      ← List.map_reverse (f := fun j => [capSlab j]),
      ← List.flatMap_def (f := fun j => [capSlab j]), ← List.map_eq_flatMap]
    simp [w, platSlabs, capSlabs, List.append_assoc]
  obtain ⟨M, hnd, hread, hsum⟩ := exists_marks_twistedSlabs z w comp N hz hout hwin hcap
  refine ⟨M, hnd, hword ▸ hread, fun κ => ?_⟩
  simpa [hword, numCaps_platSlabs] using hsum κ

end Plat

end Kontsevich
