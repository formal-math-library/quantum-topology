/-
Explicit signs on the edges of an odd cube of resolutions, with prescribed products around squares.
-/
import Canon.Lemmas.Khovanov.Odd.CheckerGraph
import Canon.Lemmas.Khovanov.Odd.ClassSign
import Canon.Lemmas.Khovanov.Odd.ParallelPair

/-!
# Signs on the edges of the odd cube

Let `D` be a diagram code and let `k c` be an under dart at each crossing `c`: the arrow of the
crossing starts at `(c, k c)` and ends at `(c, k c + 2)`.  A square of the cube of resolutions
falls into one of four kinds: two independent splits, a ladybug configuration, a merge followed by
a split of the merged circles along a parallel arc, and the rest.  `KhovanovOdd.squareSign`
prescribes the product of the signs of its four edges: `1` for two independent splits, `-1` for
the rest, and a value read from the tails of the arrows in the other two kinds, with a switch
`ty` for the two possible conventions on ladybug configurations.

The published proof that such signs exist shows that the prescription is a cocycle by inspecting
the three dimensional cubes, and concludes by contractibility.  Here the signs are written down
instead.  A checkerboard colouring gives the graph of regions of every state
(`Diagram.PD.regionSetoid`); an edge that joins two classes of regions, or separates one, gets
the sign of that join (`KhovanovOdd.joinSign`), and every edge gets a correction by parities.
The products around squares then follow from the fact that two joins anticommute.

* `KhovanovOdd.squareSign`: the prescribed products.
* `KhovanovOdd.parallel_cases`: the tails of parallel arcs.
* `KhovanovOdd.exists_edgeSigns`: signs with the prescribed products exist, for both conventions.
-/

namespace KhovanovOdd

open Diagram Function

variable {D : PD} {χ : D.Dart → Bool} {k : D.Crossing → ZMod 4}

/-- The product prescribed around the square at the state `s` in the directions `a`, `b`, the
arrow at every crossing `c` running from the dart `(c, k c)` to `(c, k c + 2)`.  It is `1` when
`a` and `b` split independently; on a ladybug configuration it compares the tails of the two
arrows after the surgery at `b`, the convention `ty = true` negating it; when `a` merges the two
circles that `b` then splits it is `-1` exactly if the two tails end on one circle; otherwise it
is `-1`. -/
def squareSign (D : PD) (k : D.Crossing → ZMod 4) (ty : Bool) (s : D.State) (a b : D.Crossing) :
    ℤ :=
  if D.dartCircle s (a, k a) = D.dartCircle s (a, k a + 2) ∧
      D.dartCircle s (b, k b) = D.dartCircle s (b, k b + 2) then
    if D.dartCircle (update s a true) (b, k b) = D.dartCircle (update s a true) (b, k b + 2) then 1
    else
      (if ty then -1 else 1) *
        if D.dartCircle (update s b true) (a, k a) = D.dartCircle (update s b true) (b, k b) then 1
        else -1
  else
    if D.dartCircle s (a, k a) ≠ D.dartCircle s (a, k a + 2) ∧
        D.dartCircle s (b, k b) ≠ D.dartCircle s (b, k b + 2) ∧
        D.dartCircle (update s a true) (b, k b) = D.dartCircle (update s a true) (b, k b + 2) then
      if D.dartCircle (update (update s a true) b true) (a, k a) =
          D.dartCircle (update (update s a true) b true) (b, k b) then -1
      else 1
    else -1

/-- The number of crossings smoothed by `1`. -/
def weight (s : D.State) : ℕ := (Finset.univ.filter fun c => s c = true).card

/-- Changing a `0`-smoothing raises the number of `1`-smoothings by one. -/
theorem weight_update {s : D.State} {c : D.Crossing} (hc : s c = false) :
    weight (update s c true) = weight s + 1 := by
  unfold weight
  rw [D.filter_update_true, Finset.card_insert_of_notMem (by simp [hc])]

/-- The number of crossings before `c` on one side of the colouring that `s` smooths by `1`. -/
def sideBefore (D : PD) (χ : D.Dart → Bool) (s : D.State) (c : D.Crossing) : ℕ :=
  (Finset.univ.filter fun x => x < c ∧ D.checkerState χ x = true ∧ s x = true).card

/-- The effect of a change at `a` on the count before `b`. -/
theorem sideBefore_update {s : D.State} {a : D.Crossing} (ha : s a = false) (b : D.Crossing) :
    sideBefore D χ (update s a true) b =
      sideBefore D χ s b + if a < b ∧ D.checkerState χ a = true then 1 else 0 := by
  unfold sideBefore
  split_ifs with h
  · have e : (Finset.univ.filter fun x =>
        x < b ∧ D.checkerState χ x = true ∧ update s a true x = true) =
        insert a (Finset.univ.filter fun x => x < b ∧ D.checkerState χ x = true ∧ s x = true) := by
      ext x
      by_cases hx : x = a
      · subst hx
        simp [h]
      · simp [hx]
    rw [e, Finset.card_insert_of_notMem (by simp [ha])]
  · rw [add_zero]
    congr 1
    ext x
    by_cases hx : x = a
    · subst hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, update_self, and_true, ha,
        Bool.false_eq_true, and_false, iff_false]
      exact h
    · simp [hx]

/-- The sign of joining the regions at the arrow of `c` in the state `t`. -/
noncomputable def arrowJoin (D : PD) (χ : D.Dart → Bool) (k : D.Crossing → ZMod 4) (t : D.State)
    (c : D.Crossing) : ℤ :=
  joinSign D.dartRank (D.regionSetoid χ t) (c, k c) (c, k c + 2)

/-- The sign of the edge at the state `s` in the direction `c`. -/
noncomputable def edgeWeight (D : PD) (χ : D.Dart → Bool) (k : D.Crossing → ZMod 4) (ty : Bool)
    (s : D.State) (c : D.Crossing) : ℤ :=
  if D.checkerState χ c = false then
    if D.dartCircle s (c, k c) = D.dartCircle s (c, k c + 2) then (-1) ^ weight s
    else arrowJoin D χ k s c
  else
    (-1) ^ (D.numRegions χ s + sideBefore D χ s c) *
      if D.dartCircle s (c, k c) = D.dartCircle s (c, k c + 2) then
        arrowJoin D χ k (update s c true) c * ((if ty then -1 else 1) * (-1) ^ weight s)
      else 1

/-- The sign of a join squares to one. -/
theorem arrowJoin_mul_self (t : D.State) (c : D.Crossing) :
    arrowJoin D χ k t c * arrowJoin D χ k t c = 1 :=
  joinSign_mul_self _ _ _

/-- The weight of an edge squares to one. -/
theorem edgeWeight_mul_self (ty : Bool) (s : D.State) (c : D.Crossing) :
    edgeWeight D χ k ty s c * edgeWeight D χ k ty s c = 1 := by
  have hp : ∀ n : ℕ, ((-1 : ℤ) ^ n) * (-1) ^ n = 1 := fun n => by simp [← pow_add]
  have hty : ((if ty then -1 else 1 : ℤ)) * (if ty then -1 else 1) = 1 := by cases ty <;> rfl
  unfold edgeWeight
  split_ifs
  all_goals first
    | exact hp _
    | exact arrowJoin_mul_self _ _
    | (rw [mul_one]; exact hp _)
    | (rcases Int.eq_one_or_neg_one_of_mul_eq_one (arrowJoin_mul_self (χ := χ) (k := k)
          (update s c true) c) with e | e <;> rw [e] <;>
        rcases neg_one_pow_eq_or ℤ (weight s) with e' | e' <;>
        rcases neg_one_pow_eq_or ℤ (D.numRegions χ s + sideBefore D χ s c) with e'' | e'' <;>
        rw [e', e''] <;> ring)

section Circles

variable (hk : ∀ c, D.isOver (c, k c) = false)

/-- The two ends of an arrow lie on one circle before a change of smoothing exactly when they do
not afterwards. -/
theorem pair_update_iff {s : D.State} {c : D.Crossing} (hc : s c = false) :
    D.dartCircle (update s c true) (c, k c) = D.dartCircle (update s c true) (c, k c + 2) ↔
      D.dartCircle s (c, k c) ≠ D.dartCircle s (c, k c + 2) := by
  rcases D.isPlanar.mergeOrSplit_dart s c hc (k c) with h | h
  · exact ⟨fun _ => h.1, fun _ => h.2.1⟩
  · exact ⟨fun e => absurd e h.1, fun e => absurd h.2.1 e⟩

/-- Circles after a merge at `c`. -/
theorem merge_iff {s : D.State} {c : D.Crossing} (hc : s c = false)
    (hm : D.dartCircle s (c, k c) ≠ D.dartCircle s (c, k c + 2)) (u v : D.Dart) :
    D.dartCircle (update s c true) u = D.dartCircle (update s c true) v ↔
      D.dartCircle s u = D.dartCircle s v ∨
        ((D.dartCircle s u = D.dartCircle s (c, k c) ∨
            D.dartCircle s u = D.dartCircle s (c, k c + 2)) ∧
          (D.dartCircle s v = D.dartCircle s (c, k c) ∨
            D.dartCircle s v = D.dartCircle s (c, k c + 2))) :=
  ((D.isPlanar.mergeOrSplit_dart s c hc (k c)).merge hm).2.2 (D.edgeOf u) (D.edgeOf v)

/-- Circles before a split at `c`. -/
theorem split_iff {s : D.State} {c : D.Crossing} (hc : s c = false)
    (hs : D.dartCircle s (c, k c) = D.dartCircle s (c, k c + 2)) (u v : D.Dart) :
    D.dartCircle s u = D.dartCircle s v ↔
      D.dartCircle (update s c true) u = D.dartCircle (update s c true) v ∨
        ((D.dartCircle (update s c true) u = D.dartCircle (update s c true) (c, k c) ∨
            D.dartCircle (update s c true) u = D.dartCircle (update s c true) (c, k c + 2)) ∧
          (D.dartCircle (update s c true) v = D.dartCircle (update s c true) (c, k c) ∨
            D.dartCircle (update s c true) v = D.dartCircle (update s c true) (c, k c + 2))) :=
  ((D.isPlanar.mergeOrSplit_dart s c hc (k c)).split hs).2.2 (D.edgeOf u) (D.edgeOf v)

/-- **Parallel arcs.**  If `a` and `b` both merge and `b` splits after the surgery at `a`, then the
two arrows run between the same two circles of `s`, and the tail of `a` is, after both surgeries,
on one of the two circles at the arrow of `b`. -/
theorem parallel_cases {s : D.State} {a b : D.Crossing} (hab : a ≠ b) (ha : s a = false)
    (hb : s b = false) (hA : D.dartCircle s (a, k a) ≠ D.dartCircle s (a, k a + 2))
    (hB : D.dartCircle s (b, k b) ≠ D.dartCircle s (b, k b + 2))
    (hB1 : D.dartCircle (update s a true) (b, k b) =
      D.dartCircle (update s a true) (b, k b + 2)) :
    ((D.dartCircle s (b, k b) = D.dartCircle s (a, k a) ∧
          D.dartCircle s (b, k b + 2) = D.dartCircle s (a, k a + 2)) ∨
        (D.dartCircle s (b, k b) = D.dartCircle s (a, k a + 2) ∧
          D.dartCircle s (b, k b + 2) = D.dartCircle s (a, k a))) ∧
      (D.dartCircle (update (update s a true) b true) (b, k b) ≠
        D.dartCircle (update (update s a true) b true) (b, k b + 2)) ∧
      ((D.dartCircle (update (update s a true) b true) (a, k a) =
          D.dartCircle (update (update s a true) b true) (b, k b)) ∨
        (D.dartCircle (update (update s a true) b true) (a, k a) =
          D.dartCircle (update (update s a true) b true) (b, k b + 2))) := by
  have hb' : update s a true b = false := by rw [update_of_ne hab.symm, hb]
  obtain ⟨h1, h2⟩ := ((merge_iff ha hA _ _).1 hB1).resolve_left hB
  refine ⟨?_, ?_, ?_⟩
  · rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact absurd (h1.trans h2.symm) hB
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
    · exact absurd (h1.trans h2.symm) hB
  · exact fun e => (pair_update_iff hb').1 e hB1
  · have hta : D.dartCircle (update s a true) (a, k a) = D.dartCircle (update s a true) (b, k b) :=
      (merge_iff ha hA _ _).2 (Or.inr ⟨Or.inl rfl, h1⟩)
    rcases (split_iff hb' hB1 _ _).1 hta with h | ⟨h, -⟩
    · exact Or.inl h
    · exact h

end Circles

section Squares

variable (h1 : ∀ d, χ (D.rot (D.edge d)) = χ d) (h2 : ∀ d, χ (D.edge d) = !χ d)
  {s : D.State} {c : D.Crossing}

include h1 h2 in
/-- At a crossing on the side `false` the regions decide between merge and split. -/
theorem split_iff_region (hσ : D.checkerState χ c = false) (hc : s c = false) :
    D.dartCircle s (c, k c) = D.dartCircle s (c, k c + 2) ↔
      D.regionSetoid χ s (c, k c) (c, k c + 2) :=
  (D.regionSetoid_iff_dartCircle h1 h2 (hc.trans hσ.symm) (k c)).symm

include h1 h2 in
/-- At a crossing on the side `true` the regions after the change decide between merge and
split. -/
theorem split_iff_not_region (hσ : D.checkerState χ c = true) (hc : s c = false) :
    D.dartCircle s (c, k c) = D.dartCircle s (c, k c + 2) ↔
      ¬ D.regionSetoid χ (update s c true) (c, k c) (c, k c + 2) := by
  rw [D.regionSetoid_iff_dartCircle h1 h2 (by rw [update_self, hσ]) (k c), pair_update_iff hc,
    not_ne_iff]

/-- The regions after a change on the side `false`. -/
theorem region_update_add (hσ : D.checkerState χ c = false) (hc : s c = false) :
    D.regionSetoid χ (update s c true) =
      D.regionSetoid χ s ⊔ Setoid.ofPair ((c, k c) : D.Dart) (c, k c + 2) := by
  have h := D.regionSetoid_update (χ := χ) (t := s) (hc.trans hσ.symm) (k c)
  rwa [hσ] at h

/-- The regions before a change on the side `true`. -/
theorem region_update_remove (hσ : D.checkerState χ c = true) (hc : s c = false) :
    D.regionSetoid χ s =
      D.regionSetoid χ (update s c true) ⊔ Setoid.ofPair ((c, k c) : D.Dart) (c, k c + 2) := by
  have h := D.regionSetoid_update (χ := χ) (t := update s c true)
    (by rw [update_self, hσ]) (k c)
  rwa [hσ, update_idem, show update s c (!true) = s from update_eq_self_iff.2 hc.symm] at h

include h1 h2 in
/-- The parity of the number of classes of regions along an edge. -/
theorem neg_one_pow_numRegions_update (hc : s c = false) :
    (-1 : ℤ) ^ D.numRegions χ (update s c true) =
      (-1) ^ D.numRegions χ s *
        (if (D.checkerState χ c == decide (D.dartCircle s (c, k c) = D.dartCircle s (c, k c + 2)))
          then -1 else 1) := by
  cases hσ : D.checkerState χ c
  · by_cases hs : D.dartCircle s (c, k c) = D.dartCircle s (c, k c + 2)
    · rw [decide_eq_true hs, show ((false == true) = false) from rfl]
      simp only [Bool.false_eq_true, if_false, mul_one]
      unfold PD.numRegions
      rw [region_update_add (k := k) hσ hc,
        Setoid.sup_ofPair_eq_self _ ((split_iff_region h1 h2 hσ hc).1 hs)]
    · rw [decide_eq_false hs]
      have e : D.numRegions χ (update s c true) + 1 = D.numRegions χ s := by
        unfold PD.numRegions
        rw [region_update_add (k := k) hσ hc]
        exact Setoid.card_quotient_sup_ofPair_of_not_rel _
          fun h => hs ((split_iff_region h1 h2 hσ hc).2 h)
      rw [← e, pow_succ]
      simp
  · by_cases hs : D.dartCircle s (c, k c) = D.dartCircle s (c, k c + 2)
    · rw [decide_eq_true hs]
      have e : D.numRegions χ s + 1 = D.numRegions χ (update s c true) := by
        unfold PD.numRegions
        rw [region_update_remove (k := k) hσ hc]
        exact Setoid.card_quotient_sup_ofPair_of_not_rel _
          ((split_iff_not_region h1 h2 hσ hc).1 hs)
      rw [← e, pow_succ]
      simp
    · rw [decide_eq_false hs]
      simp only [show ((true == false) = false) from rfl, Bool.false_eq_true, if_false, mul_one]
      unfold PD.numRegions
      rw [region_update_remove (k := k) hσ hc, Setoid.sup_ofPair_eq_self _
        (not_not.1 fun h => hs ((split_iff_not_region h1 h2 hσ hc).2 h))]

end Squares

/-- Two arrows between the same two classes: their join signs agree exactly if the tails do. -/
theorem arrowJoin_mul_eq (t : D.State) (a b : D.Crossing)
    (hb : ¬ D.regionSetoid χ t (b, k b) (b, k b + 2))
    (hcases : (D.regionSetoid χ t (a, k a) (b, k b) ∧
          D.regionSetoid χ t (a, k a + 2) (b, k b + 2)) ∨
        (D.regionSetoid χ t (a, k a) (b, k b + 2) ∧
          D.regionSetoid χ t (a, k a + 2) (b, k b))) [Decidable (D.regionSetoid χ t (a, k a) (b, k b))] :
    arrowJoin D χ k t a * arrowJoin D χ k t b =
      if D.regionSetoid χ t (a, k a) (b, k b) then 1 else -1 := by
  unfold arrowJoin
  rcases hcases with ⟨e, e'⟩ | ⟨e, e'⟩
  · rw [joinSign_congr (rank := D.dartRank) e e', if_pos e]
    exact joinSign_mul_self _ _ _
  · rw [joinSign_congr (rank := D.dartRank) e e', joinSign_swap D.dartRank_injective hb,
      if_neg fun h => hb (Setoid.trans' _ (Setoid.symm' _ h) e), neg_mul, joinSign_mul_self]

/-- The product of the four edge signs of the square at `s` in the directions `a`, `b`. -/
noncomputable def squareWeight (D : PD) (χ : D.Dart → Bool) (k : D.Crossing → ZMod 4) (ty : Bool)
    (s : D.State) (a b : D.Crossing) : ℤ :=
  edgeWeight D χ k ty s a * edgeWeight D χ k ty (update s a true) b *
    (edgeWeight D χ k ty s b * edgeWeight D χ k ty (update s b true) a)

/-- The weight of a square is symmetric in its two crossings. -/
theorem squareWeight_comm (ty : Bool) (s : D.State) (a b : D.Crossing) :
    squareWeight D χ k ty s a b = squareWeight D χ k ty s b a :=
  mul_comm _ _

section Kinds

variable (h1 : ∀ d, χ (D.rot (D.edge d)) = χ d) (h2 : ∀ d, χ (D.edge d) = !χ d)
  (hk : ∀ c, D.isOver (c, k c) = false) (ty : Bool) {s : D.State} {a b : D.Crossing}
  (hab : a ≠ b) (ha : s a = false) (hb : s b = false)

include h1 h2 hk hab ha hb in
/-- The squares of two crossings on the side `false`. -/
theorem squareWeight_false_false (hσa : D.checkerState χ a = false)
    (hσb : D.checkerState χ b = false) :
    squareWeight D χ k ty s a b = squareSign D k ty s a b := by
  classical
  have hb' : update s a true b = false := by rw [update_of_ne hab.symm, hb]
  have ha' : update s b true a = false := by rw [update_of_ne hab, ha]
  have iA0 := split_iff_region h1 h2 (k := k) hσa ha
  have iB0 := split_iff_region h1 h2 (k := k) hσb hb
  have iA1 := split_iff_region h1 h2 (k := k) hσa ha'
  have iB1 := split_iff_region h1 h2 (k := k) hσb hb'
  rw [region_update_add (k := k) hσb hb] at iA1
  rw [region_update_add (k := k) hσa ha] at iB1
  have eH := fun (c : D.Crossing) (hc : s c = false) =>
    show (-1 : ℤ) ^ weight (update s c true) = -(-1) ^ weight s by
      rw [weight_update hc, pow_succ]; ring
  set R := D.regionSetoid χ s with hR
  have eJa : arrowJoin D χ k (update s b true) a =
      joinSign D.dartRank (R ⊔ Setoid.ofPair ((b, k b) : D.Dart) (b, k b + 2))
        (a, k a) (a, k a + 2) := by
    rw [arrowJoin, region_update_add (k := k) hσb hb]
  have eJb : arrowJoin D χ k (update s a true) b =
      joinSign D.dartRank (R ⊔ Setoid.ofPair ((a, k a) : D.Dart) (a, k a + 2))
        (b, k b) (b, k b + 2) := by
    rw [arrowJoin, region_update_add (k := k) hσa ha]
  have hH : ((-1 : ℤ) ^ weight s) * (-1) ^ weight s = 1 := by simp [← pow_add]
  have hJa := arrowJoin_mul_self (D := D) (χ := χ) (k := k) s a
  have hJb := arrowJoin_mul_self (D := D) (χ := χ) (k := k) s b
  unfold squareWeight edgeWeight squareSign
  simp only [hσa, hσb, if_true, eH a ha, eH b hb]
  by_cases A0 : R ((a, k a) : D.Dart) (a, k a + 2)
  · have A0' := iA0.2 A0
    have A1' := iA1.2 ((le_sup_left : R ≤ _) A0)
    have eRa : R ⊔ Setoid.ofPair ((a, k a) : D.Dart) (a, k a + 2) = R :=
      Setoid.sup_ofPair_eq_self _ A0
    by_cases B0 : R ((b, k b) : D.Dart) (b, k b + 2)
    · have B0' := iB0.2 B0
      have B1' := iB1.2 ((le_sup_left : R ≤ _) B0)
      rw [if_pos A0', if_pos B0', if_pos A1', if_pos B1', if_pos ⟨A0', B0'⟩, if_pos B1']
      linear_combination ((-1 : ℤ) ^ weight s * (-1) ^ weight s + 1) * hH
    · have B0' : ¬ D.dartCircle s (b, k b) = D.dartCircle s (b, k b + 2) := fun h => B0 (iB0.1 h)
      have B1' : ¬ D.dartCircle (update s a true) (b, k b) =
          D.dartCircle (update s a true) (b, k b + 2) := fun h => B0 (eRa ▸ iB1.1 h)
      rw [if_pos A0', if_neg B0', if_pos A1', if_neg B1', if_neg fun h => B0' h.2,
        if_neg fun h => h.1 A0', eJb, eRa]
      change _ * arrowJoin D χ k s b * _ = -1
      linear_combination -((-1 : ℤ) ^ weight s * (-1) ^ weight s) * hJb - hH
  · have A0' : ¬ D.dartCircle s (a, k a) = D.dartCircle s (a, k a + 2) := fun h => A0 (iA0.1 h)
    by_cases B0 : R ((b, k b) : D.Dart) (b, k b + 2)
    · have B0' := iB0.2 B0
      have B1' := iB1.2 ((le_sup_left : R ≤ _) B0)
      have eRb : R ⊔ Setoid.ofPair ((b, k b) : D.Dart) (b, k b + 2) = R :=
        Setoid.sup_ofPair_eq_self _ B0
      have A1' : ¬ D.dartCircle (update s b true) (a, k a) =
          D.dartCircle (update s b true) (a, k a + 2) := fun h => A0 (eRb ▸ iA1.1 h)
      rw [if_neg A0', if_pos B0', if_neg A1', if_pos B1', if_neg fun h => A0' h.1,
        if_neg fun h => h.2.1 B0', eJa, eRb]
      change _ * _ * (_ * arrowJoin D χ k s a) = -1
      linear_combination -((-1 : ℤ) ^ weight s * (-1) ^ weight s) * hJa - hH
    · have B0' : ¬ D.dartCircle s (b, k b) = D.dartCircle s (b, k b + 2) := fun h => B0 (iB0.1 h)
      by_cases B1 : (R ⊔ Setoid.ofPair ((a, k a) : D.Dart) (a, k a + 2))
          ((b, k b) : D.Dart) (b, k b + 2)
      · have B1' := iB1.2 B1
        have A1 : (R ⊔ Setoid.ofPair ((b, k b) : D.Dart) (b, k b + 2))
            ((a, k a) : D.Dart) (a, k a + 2) := by
          rw [Setoid.sup_ofPair_rel] at B1 ⊢
          rcases B1 with h | ⟨h, h'⟩ | ⟨h, h'⟩
          · exact absurd h B0
          · exact Or.inr (Or.inl ⟨Setoid.symm' _ h, Setoid.symm' _ h'⟩)
          · exact Or.inr (Or.inr ⟨h', h⟩)
        have A1' := iA1.2 A1
        rw [if_neg A0', if_neg B0', if_pos A1', if_pos B1', if_neg fun h => A0' h.1,
          if_pos ⟨A0', B0', B1'⟩]
        obtain ⟨hbottom, htop, -⟩ := parallel_cases hab ha hb A0' B0' B1'
        have hσ : (D.isOver (a, 0) != χ (a, 0)) = (D.isOver (b, 0) != χ (b, 0)) :=
          hσa.trans hσb.symm
        rcases hbottom with ⟨e, e'⟩ | ⟨e, e'⟩
        · have et := D.dartCircle_parallel h1 h2 hab ha hb hσ (hk a) (hk b) A0' e.symm e'.symm
          have eJ : arrowJoin D χ k s a * arrowJoin D χ k s b = 1 := by
            rw [arrowJoin_mul_eq s a b B0 (Or.inl ⟨D.regionSetoid_of_dartCircle e.symm,
              D.regionSetoid_of_dartCircle e'.symm⟩), if_pos]
            exact D.regionSetoid_of_dartCircle e.symm
          rw [if_neg fun h => htop (h.symm.trans et)]
          linear_combination ((-1 : ℤ) ^ weight s * (-1) ^ weight s) * eJ + hH
        · have hl : D.isOver (b, k b + 2) = false := by
            rw [KhovanovB.LadybugFace.isOver_add_two, hk b]
          have e4 : k b + 2 + 2 = k b := by
            have key : ∀ i : ZMod 4, i + 2 + 2 = i := by decide
            exact key _
          have et := D.dartCircle_parallel h1 h2 hab ha hb hσ (hk a) hl A0' e'.symm
            (by rw [e4]; exact e.symm)
          rw [e4] at et
          have eJ : arrowJoin D χ k s a * arrowJoin D χ k s b = -1 := by
            rw [arrowJoin_mul_eq s a b B0 (Or.inr ⟨D.regionSetoid_of_dartCircle e'.symm,
              D.regionSetoid_of_dartCircle e.symm⟩), if_neg]
            exact fun h => B0 (Setoid.trans' _ (Setoid.symm' _ h)
              (D.regionSetoid_of_dartCircle e'.symm))
          rw [if_pos et]
          linear_combination ((-1 : ℤ) ^ weight s * (-1) ^ weight s) * eJ - hH
      · have B1' : ¬ D.dartCircle (update s a true) (b, k b) =
            D.dartCircle (update s a true) (b, k b + 2) := fun h => B1 (iB1.1 h)
        have A1 : ¬ (R ⊔ Setoid.ofPair ((b, k b) : D.Dart) (b, k b + 2))
            ((a, k a) : D.Dart) (a, k a + 2) := by
          intro A1
          apply B1
          rw [Setoid.sup_ofPair_rel] at A1 ⊢
          rcases A1 with h | ⟨h, h'⟩ | ⟨h, h'⟩
          · exact absurd h A0
          · exact Or.inr (Or.inl ⟨Setoid.symm' _ h, Setoid.symm' _ h'⟩)
          · exact Or.inr (Or.inr ⟨h', h⟩)
        have A1' : ¬ D.dartCircle (update s b true) (a, k a) =
            D.dartCircle (update s b true) (a, k a + 2) := fun h => A1 (iA1.1 h)
        rw [if_neg A0', if_neg B0', if_neg A1', if_neg B1', if_neg fun h => A0' h.1,
          if_neg fun h => B1' h.2.2, eJa, eJb]
        have key := joinSign_anticomm D.dartRank_injective A0 B0 B1
        rw [arrowJoin, arrowJoin] at *
        linear_combination (joinSign D.dartRank R ((b, k b) : D.Dart) (b, k b + 2) *
            joinSign D.dartRank (R ⊔ Setoid.ofPair ((b, k b) : D.Dart) (b, k b + 2))
              (a, k a) (a, k a + 2)) * key -
          (joinSign D.dartRank (R ⊔ Setoid.ofPair ((b, k b) : D.Dart) (b, k b + 2))
              (a, k a) (a, k a + 2) *
            joinSign D.dartRank (R ⊔ Setoid.ofPair ((b, k b) : D.Dart) (b, k b + 2))
              (a, k a) (a, k a + 2)) * hJb -
          joinSign_mul_self (rank := D.dartRank)
            (R ⊔ Setoid.ofPair ((b, k b) : D.Dart) (b, k b + 2)) (a, k a) (a, k a + 2)

include h1 h2 hk hab ha hb in
omit hk in
/-- The squares of two crossings on the side `true`. -/
theorem squareWeight_true_true (hσa : D.checkerState χ a = true)
    (hσb : D.checkerState χ b = true) :
    squareWeight D χ k ty s a b = squareSign D k ty s a b := by
  classical
  have hb' : update s a true b = false := by rw [update_of_ne hab.symm, hb]
  have ha' : update s b true a = false := by rw [update_of_ne hab, ha]
  have hcomm : update (update s b true) a true = update (update s a true) b true :=
    update_comm hab.symm true true s
  have iA0 := split_iff_not_region h1 h2 (k := k) hσa ha
  have iB0 := split_iff_not_region h1 h2 (k := k) hσb hb
  have iA1 := split_iff_not_region h1 h2 (k := k) hσa ha'
  have iB1 := split_iff_not_region h1 h2 (k := k) hσb hb'
  rw [hcomm] at iA1
  set T := D.regionSetoid χ (update (update s a true) b true) with hT
  have eSa : D.regionSetoid χ (update s a true) =
      T ⊔ Setoid.ofPair ((b, k b) : D.Dart) (b, k b + 2) :=
    region_update_remove (k := k) hσb hb'
  have eSb : D.regionSetoid χ (update s b true) =
      T ⊔ Setoid.ofPair ((a, k a) : D.Dart) (a, k a + 2) := by
    rw [region_update_remove (k := k) hσa ha', hcomm]
  rw [eSa] at iA0
  rw [eSb] at iB0
  have eH := fun (c : D.Crossing) (hc : s c = false) =>
    show (-1 : ℤ) ^ weight (update s c true) = -(-1) ^ weight s by
      rw [weight_update hc, pow_succ]; ring
  have eN := fun (c : D.Crossing) (hc : s c = false) =>
    neg_one_pow_numRegions_update h1 h2 (k := k) hc
  have hC : ((-1 : ℤ) ^ sideBefore D χ (update s a true) b) *
      (-1) ^ sideBefore D χ (update s b true) a =
      -((-1) ^ sideBefore D χ s a * (-1) ^ sideBefore D χ s b) := by
    rw [sideBefore_update ha, sideBefore_update hb, hσa, hσb]
    rcases lt_or_gt_of_ne hab with h | h
    · rw [if_pos ⟨h, rfl⟩, if_neg fun h' => absurd h'.1 (not_lt.2 h.le), pow_add, pow_add]
      ring
    · rw [if_neg fun h' => absurd h'.1 (not_lt.2 h.le), if_pos ⟨h, rfl⟩, pow_add, pow_add]
      ring
  have hsq : ∀ n : ℕ, ((-1 : ℤ) ^ n) * (-1) ^ n = 1 := fun n => by simp [← pow_add]
  have hJTa : joinSign D.dartRank T ((a, k a) : D.Dart) (a, k a + 2) *
      joinSign D.dartRank T ((a, k a) : D.Dart) (a, k a + 2) = 1 := joinSign_mul_self _ _ _
  have hJTb : joinSign D.dartRank T ((b, k b) : D.Dart) (b, k b + 2) *
      joinSign D.dartRank T ((b, k b) : D.Dart) (b, k b + 2) = 1 := joinSign_mul_self _ _ _
  have hty : ((if ty then -1 else 1 : ℤ)) * (if ty then -1 else 1) = 1 := by cases ty <;> rfl
  have hN := hsq (D.numRegions χ s)
  have hH := hsq (weight s)
  have hCC := congrArg (fun z => (-1 : ℤ) ^ sideBefore D χ s a * (-1) ^ sideBefore D χ s b * z) hC
  beta_reduce at hCC
  have hCab : ((-1 : ℤ) ^ sideBefore D χ s a * (-1) ^ sideBefore D χ s b *
      (-((-1) ^ sideBefore D χ s a * (-1) ^ sideBefore D χ s b))) = -1 := by
    linear_combination (-((-1 : ℤ) ^ sideBefore D χ s b * (-1) ^ sideBefore D χ s b)) *
      hsq (sideBefore D χ s a) - hsq (sideBefore D χ s b)
  rw [hCab] at hCC
  unfold squareWeight edgeWeight squareSign
  simp only [hσa, hσb, Bool.true_eq_false, if_false, pow_add, eH a ha, eH b hb, eN a ha, eN b hb,
    arrowJoin, eSa, eSb, hcomm]
  rw [← hT]
  generalize hK : (-1 : ℤ) ^ D.numRegions χ s = N at hN ⊢
  generalize hKH : (-1 : ℤ) ^ weight s = H at hH ⊢
  generalize hKa : (-1 : ℤ) ^ sideBefore D χ s a = Ca at hCC ⊢
  generalize hKb : (-1 : ℤ) ^ sideBefore D χ s b = Cb at hCC ⊢
  generalize hKab : (-1 : ℤ) ^ sideBefore D χ (update s a true) b = Cab at hCC ⊢
  generalize hKba : (-1 : ℤ) ^ sideBefore D χ (update s b true) a = Cba at hCC ⊢
  by_cases Ta : T ((a, k a) : D.Dart) (a, k a + 2)
  · have A1' : ¬ D.dartCircle (update s b true) (a, k a) =
        D.dartCircle (update s b true) (a, k a + 2) := fun h => iA1.1 h Ta
    have A0' : ¬ D.dartCircle s (a, k a) = D.dartCircle s (a, k a + 2) := fun h =>
      iA0.1 h ((le_sup_left : T ≤ _) Ta)
    have eTa : T ⊔ Setoid.ofPair ((a, k a) : D.Dart) (a, k a + 2) = T :=
      Setoid.sup_ofPair_eq_self _ Ta
    rw [eTa] at iB0 ⊢
    by_cases Tb : T ((b, k b) : D.Dart) (b, k b + 2)
    · have B1' : ¬ D.dartCircle (update s a true) (b, k b) =
          D.dartCircle (update s a true) (b, k b + 2) := fun h => iB1.1 h Tb
      have B0' : ¬ D.dartCircle s (b, k b) = D.dartCircle s (b, k b + 2) := fun h => iB0.1 h Tb
      simp only [A0', A1', B0', B1', and_false, ne_eq, not_false_eq_true, if_false,
        decide_false, show ((true == false) = false) from rfl, Bool.false_eq_true]
      linear_combination (N * N * N * N) * hCC - (N * N + 1) * hN
    · have B1' := iB1.2 Tb
      have B0' := iB0.2 Tb
      simp only [A0', A1', B0', B1', and_false, false_and, ne_eq, not_false_eq_true,
        not_true_eq_false, if_false, if_true, decide_false, decide_true,
        show ((true == false) = false) from rfl, beq_self_eq_true, Bool.false_eq_true]
      generalize joinSign D.dartRank T ((b, k b) : D.Dart) (b, k b + 2) = Jb at hJTb ⊢
      generalize (if ty = true then (-1 : ℤ) else 1) = t at hty ⊢
      linear_combination (N * N * N * N * Jb * Jb * t * t * H * H) * hCC -
        (N * N * N * N * t * t * H * H) * hJTb - (N * N * N * N * H * H) * hty -
        (N * N * N * N) * hH - (N * N + 1) * hN
  · have A1' := iA1.2 Ta
    by_cases Tb : T ((b, k b) : D.Dart) (b, k b + 2)
    · have B1' : ¬ D.dartCircle (update s a true) (b, k b) =
          D.dartCircle (update s a true) (b, k b + 2) := fun h => iB1.1 h Tb
      have B0' : ¬ D.dartCircle s (b, k b) = D.dartCircle s (b, k b + 2) := fun h =>
        iB0.1 h ((le_sup_left : T ≤ _) Tb)
      have eTb : T ⊔ Setoid.ofPair ((b, k b) : D.Dart) (b, k b + 2) = T :=
        Setoid.sup_ofPair_eq_self _ Tb
      rw [eTb] at iA0 ⊢
      have A0' := iA0.2 Ta
      simp only [A0', A1', B0', B1', and_false, ne_eq, not_false_eq_true,
        not_true_eq_false, if_false, if_true, decide_false, decide_true,
        show ((true == false) = false) from rfl, beq_self_eq_true, Bool.false_eq_true]
      generalize joinSign D.dartRank T ((a, k a) : D.Dart) (a, k a + 2) = Ja at hJTa ⊢
      generalize (if ty = true then (-1 : ℤ) else 1) = t at hty ⊢
      linear_combination (N * N * N * N * Ja * Ja * t * t * H * H) * hCC -
        (N * N * N * N * t * t * H * H) * hJTa - (N * N * N * N * H * H) * hty -
        (N * N * N * N) * hH - (N * N + 1) * hN
    · have B1' := iB1.2 Tb
      by_cases P : (T ⊔ Setoid.ofPair ((b, k b) : D.Dart) (b, k b + 2))
          ((a, k a) : D.Dart) (a, k a + 2)
      · have P' : (T ⊔ Setoid.ofPair ((a, k a) : D.Dart) (a, k a + 2))
            ((b, k b) : D.Dart) (b, k b + 2) := by
          rw [Setoid.sup_ofPair_rel] at P ⊢
          rcases P with h | ⟨h, h'⟩ | ⟨h, h'⟩
          · exact absurd h Ta
          · exact Or.inr (Or.inl ⟨Setoid.symm' _ h, Setoid.symm' _ h'⟩)
          · exact Or.inr (Or.inr ⟨h', h⟩)
        have A0' : ¬ D.dartCircle s (a, k a) = D.dartCircle s (a, k a + 2) := fun h => iA0.1 h P
        have B0' : ¬ D.dartCircle s (b, k b) = D.dartCircle s (b, k b + 2) := fun h => iB0.1 h P'
        obtain ⟨-, -, htop⟩ := parallel_cases hab ha hb A0' B0' B1'
        have hcases : (T ((a, k a) : D.Dart) (b, k b) ∧ T (a, k a + 2) (b, k b + 2)) ∨
            (T ((a, k a) : D.Dart) (b, k b + 2) ∧ T (a, k a + 2) (b, k b)) := by
          rcases (Setoid.sup_ofPair_rel _ _ _ _ _).1 P with h | ⟨h, h'⟩ | ⟨h, h'⟩
          · exact absurd h Ta
          · exact Or.inl ⟨h, Setoid.symm' _ h'⟩
          · exact Or.inr ⟨h, Setoid.symm' _ h'⟩
        have eJ := arrowJoin_mul_eq (χ := χ) (k := k) (update (update s a true) b true) a b Tb
          hcases
        rw [arrowJoin, arrowJoin, ← hT] at eJ
        simp only [A0', A1', B0', B1', ne_eq, not_false_eq_true, and_self,
          if_false, if_true, decide_false,
          show ((true == false) = false) from rfl, Bool.false_eq_true]
        by_cases htt : D.dartCircle (update (update s a true) b true) (a, k a) =
            D.dartCircle (update (update s a true) b true) (b, k b)
        · rw [if_pos (D.regionSetoid_of_dartCircle htt)] at eJ
          rw [if_pos htt]
          generalize joinSign D.dartRank T ((a, k a) : D.Dart) (a, k a + 2) = Ja at eJ ⊢
          generalize joinSign D.dartRank T ((b, k b) : D.Dart) (b, k b + 2) = Jb at eJ ⊢
          generalize (if ty = true then (-1 : ℤ) else 1) = t at hty ⊢
          linear_combination (N * N * N * N * Ja * Jb * t * t * H * H) * hCC -
            (N * N * N * N * t * t * H * H) * eJ - (N * N * N * N * H * H) * hty -
            (N * N * N * N) * hH - (N * N + 1) * hN
        · have hne : ¬ T ((a, k a) : D.Dart) (b, k b) := fun h =>
            Tb (Setoid.trans' _ (Setoid.symm' _ h)
              (D.regionSetoid_of_dartCircle (htop.resolve_left htt)))
          rw [if_neg hne] at eJ
          rw [if_neg htt]
          generalize joinSign D.dartRank T ((a, k a) : D.Dart) (a, k a + 2) = Ja at eJ ⊢
          generalize joinSign D.dartRank T ((b, k b) : D.Dart) (b, k b + 2) = Jb at eJ ⊢
          generalize (if ty = true then (-1 : ℤ) else 1) = t at hty ⊢
          linear_combination (N * N * N * N * Ja * Jb * t * t * H * H) * hCC -
            (N * N * N * N * t * t * H * H) * eJ + (N * N * N * N * H * H) * hty +
            (N * N * N * N) * hH + (N * N + 1) * hN
      · have A0' := iA0.2 P
        have P' : ¬ (T ⊔ Setoid.ofPair ((a, k a) : D.Dart) (a, k a + 2))
            ((b, k b) : D.Dart) (b, k b + 2) := by
          intro h
          apply P
          rw [Setoid.sup_ofPair_rel] at h ⊢
          rcases h with h | ⟨h, h'⟩ | ⟨h, h'⟩
          · exact absurd h Tb
          · exact Or.inr (Or.inl ⟨Setoid.symm' _ h, Setoid.symm' _ h'⟩)
          · exact Or.inr (Or.inr ⟨h', h⟩)
        have B0' := iB0.2 P'
        have key := joinSign_anticomm D.dartRank_injective Ta Tb P'
        have hu := joinSign_mul_self (rank := D.dartRank)
          (T ⊔ Setoid.ofPair ((b, k b) : D.Dart) (b, k b + 2)) (a, k a) (a, k a + 2)
        simp only [A0', A1', B0', B1', and_self, if_true, decide_true, beq_self_eq_true]
        generalize joinSign D.dartRank T ((a, k a) : D.Dart) (a, k a + 2) = Ja at key hJTa ⊢
        generalize joinSign D.dartRank T ((b, k b) : D.Dart) (b, k b + 2) = Jb at key hJTb ⊢
        generalize joinSign D.dartRank (T ⊔ Setoid.ofPair ((a, k a) : D.Dart) (a, k a + 2))
          ((b, k b) : D.Dart) (b, k b + 2) = Jba at key ⊢
        generalize joinSign D.dartRank (T ⊔ Setoid.ofPair ((b, k b) : D.Dart) (b, k b + 2))
          ((a, k a) : D.Dart) (a, k a + 2) = Jab at key hu ⊢
        generalize (if ty = true then (-1 : ℤ) else 1) = t at hty ⊢
        linear_combination (N * N * N * N * t * t * t * t * H * H * H * H * Ja * Jb * Jab * Jba) * hCC -
          (N * N * N * N * t * t * t * t * H * H * H * H * Jb * Jab) * key +
          (N * N * N * N * t * t * t * t * H * H * H * H * Jb * Jb) * hu +
          (N * N * N * N * t * t * t * t * H * H * H * H) * hJTb +
          (N * N * N * N * H * H * H * H * (t * t + 1)) * hty +
          (N * N * N * N * (H * H + 1)) * hH + (N * N + 1) * hN

include h1 h2 hk hab ha hb in
/-- The squares of a crossing on the side `false` and one on the side `true`, in either order. -/
theorem squareWeight_false_true (hσa : D.checkerState χ a = false)
    (hσb : D.checkerState χ b = true) :
    squareWeight D χ k ty s a b = squareSign D k ty s a b ∧
      squareWeight D χ k ty s a b = squareSign D k ty s b a := by
  classical
  have hb' : update s a true b = false := by rw [update_of_ne hab.symm, hb]
  have ha' : update s b true a = false := by rw [update_of_ne hab, ha]
  have hcomm : update (update s b true) a true = update (update s a true) b true :=
    update_comm hab.symm true true s
  have iA0 := split_iff_region h1 h2 (k := k) hσa ha
  have iB0 := split_iff_not_region h1 h2 (k := k) hσb hb
  have iA1 := split_iff_region h1 h2 (k := k) hσa ha'
  have iB1 := split_iff_not_region h1 h2 (k := k) hσb hb'
  set P := D.regionSetoid χ (update s b true) with hP
  have eS : D.regionSetoid χ s = P ⊔ Setoid.ofPair ((b, k b) : D.Dart) (b, k b + 2) :=
    region_update_remove (k := k) hσb hb
  have eT : D.regionSetoid χ (update (update s a true) b true) =
      P ⊔ Setoid.ofPair ((a, k a) : D.Dart) (a, k a + 2) := by
    rw [← hcomm, region_update_add (k := k) hσa ha']
  rw [eS] at iA0
  rw [eT] at iB1
  have eH := fun (c : D.Crossing) (hc : s c = false) =>
    show (-1 : ℤ) ^ weight (update s c true) = -(-1) ^ weight s by
      rw [weight_update hc, pow_succ]; ring
  have eN := neg_one_pow_numRegions_update h1 h2 (k := k) ha
  have hC : sideBefore D χ (update s a true) b = sideBefore D χ s b := by
    rw [sideBefore_update ha, hσa, if_neg fun h => Bool.false_ne_true h.2, add_zero]
  have hsq : ∀ n : ℕ, ((-1 : ℤ) ^ n) * (-1) ^ n = 1 := fun n => by simp [← pow_add]
  have hN := hsq (D.numRegions χ s)
  have hH := hsq (weight s)
  have hCb := hsq (sideBefore D χ s b)
  have hty : ((if ty then -1 else 1 : ℤ)) * (if ty then -1 else 1) = 1 := by cases ty <;> rfl
  have hJb : joinSign D.dartRank P ((b, k b) : D.Dart) (b, k b + 2) *
      joinSign D.dartRank P ((b, k b) : D.Dart) (b, k b + 2) = 1 := joinSign_mul_self _ _ _
  have hJa : joinSign D.dartRank P ((a, k a) : D.Dart) (a, k a + 2) *
      joinSign D.dartRank P ((a, k a) : D.Dart) (a, k a + 2) = 1 := joinSign_mul_self _ _ _
  unfold squareWeight edgeWeight squareSign
  simp only [hσa, hσb, Bool.true_eq_false, if_false, if_true, pow_add, eH a ha, eH b hb, eN, hC,
    arrowJoin, eS, eT, hcomm, ← hP]
  generalize (-1 : ℤ) ^ D.numRegions χ s = N at hN ⊢
  generalize (-1 : ℤ) ^ weight s = H at hH ⊢
  generalize (-1 : ℤ) ^ sideBefore D χ s b = C at hCb ⊢
  by_cases Pa : P ((a, k a) : D.Dart) (a, k a + 2)
  · have A1' := iA1.2 Pa
    have A0' := iA0.2 ((le_sup_left : P ≤ _) Pa)
    have eA : P ⊔ Setoid.ofPair ((a, k a) : D.Dart) (a, k a + 2) = P :=
      Setoid.sup_ofPair_eq_self _ Pa
    rw [eA] at iB1 ⊢
    by_cases Pb : P ((b, k b) : D.Dart) (b, k b + 2)
    · have B1' : ¬ D.dartCircle (update s a true) (b, k b) =
          D.dartCircle (update s a true) (b, k b + 2) := fun h => iB1.1 h Pb
      have B0' : ¬ D.dartCircle s (b, k b) = D.dartCircle s (b, k b + 2) := fun h => iB0.1 h Pb
      simp only [A0', A1', B0', B1', and_false, ne_eq, not_false_eq_true,
        not_true_eq_false, if_false, if_true, decide_true, and_true,
        show ((false == true) = false) from rfl, Bool.false_eq_true]
      constructor <;>
        linear_combination -(N * N * H * H) * hCb - (H * H) * hN - hH
    · have B1' := iB1.2 Pb
      have B0' := iB0.2 Pb
      simp only [A0', A1', B0', B1', and_self, ne_eq, if_true, decide_true,
        show ((false == true) = false) from rfl, Bool.false_eq_true, if_false]
      generalize joinSign D.dartRank P ((b, k b) : D.Dart) (b, k b + 2) = Jb at hJb ⊢
      generalize (if ty = true then (-1 : ℤ) else 1) = t at hty ⊢
      linear_combination (N * N * H * H * H * H * Jb * Jb * t * t) * hCb +
          (H * H * H * H * Jb * Jb * t * t) * hN + (H * H * H * H * t * t) * hJb +
          (H * H * H * H) * hty + (H * H + 1) * hH
  · have A1' : ¬ D.dartCircle (update s b true) (a, k a) =
        D.dartCircle (update s b true) (a, k a + 2) := fun h => Pa (iA1.1 h)
    by_cases Q : (P ⊔ Setoid.ofPair ((b, k b) : D.Dart) (b, k b + 2))
        ((a, k a) : D.Dart) (a, k a + 2)
    · -- a ladybug configuration
      have Pb : ¬ P ((b, k b) : D.Dart) (b, k b + 2) := fun h =>
        Pa (Setoid.sup_ofPair_eq_self _ h ▸ Q)
      have A0' := iA0.2 Q
      have B0' := iB0.2 Pb
      have Q' : (P ⊔ Setoid.ofPair ((a, k a) : D.Dart) (a, k a + 2))
          ((b, k b) : D.Dart) (b, k b + 2) := by
        rw [Setoid.sup_ofPair_rel] at Q ⊢
        rcases Q with h | ⟨h, h'⟩ | ⟨h, h'⟩
        · exact absurd h Pa
        · exact Or.inr (Or.inl ⟨Setoid.symm' _ h, Setoid.symm' _ h'⟩)
        · exact Or.inr (Or.inr ⟨h', h⟩)
      have B1' : ¬ D.dartCircle (update s a true) (b, k b) =
          D.dartCircle (update s a true) (b, k b + 2) := fun h => iB1.1 h Q'
      obtain ⟨e1, e2⟩ := ((split_iff hb B0' _ _).1 A0').resolve_left A1'
      have hab' : D.dartCircle s (a, k a) = D.dartCircle s (b, k b) := by
        rcases e1 with h | h
        · exact (split_iff hb B0' _ _).2 (Or.inl h)
        · exact ((split_iff hb B0' _ _).2 (Or.inl h)).trans B0'.symm
      have hall : ∀ i j : ZMod 4, D.dartCircle s (a, i) = D.dartCircle s (b, j) := fun i j => by
        rw [D.dartCircle_eq_of_opp A0' i (k a), D.dartCircle_eq_of_opp B0' j (k b), hab']
      have hswap := KhovanovB.LadybugFace.dartCircle_under_iff D.isPlanar hab ha hb hall
        (fun h => B1' ((D.dartCircle_opp_iff_zero _ b (k b)).2 h)) (hk a) (hk b)
      have hcases : (P ((a, k a) : D.Dart) (b, k b) ∧ P (a, k a + 2) (b, k b + 2)) ∨
          (P ((a, k a) : D.Dart) (b, k b + 2) ∧ P (a, k a + 2) (b, k b)) := by
        rcases (Setoid.sup_ofPair_rel _ _ _ _ _).1 Q with h | ⟨h, h'⟩ | ⟨h, h'⟩
        · exact absurd h Pa
        · exact Or.inl ⟨h, Setoid.symm' _ h'⟩
        · exact Or.inr ⟨h, Setoid.symm' _ h'⟩
      have eJ := arrowJoin_mul_eq (χ := χ) (k := k) (update s b true) a b Pb hcases
      rw [arrowJoin, arrowJoin, ← hP] at eJ
      have hsa : ¬ D.dartCircle s (a, k a) ≠ D.dartCircle s (a, k a + 2) := fun h => h A0'
      simp only [A0', A1', B0', B1', and_self, if_true, if_false, decide_true,
        show ((false == true) = false) from rfl, Bool.false_eq_true, eq_comm (b := D.dartCircle
          (update s a true) (a, k a))]
      by_cases htt : D.dartCircle (update s b true) (a, k a) =
          D.dartCircle (update s b true) (b, k b)
      · rw [if_pos (D.regionSetoid_of_dartCircle htt)] at eJ
        rw [if_pos htt, if_pos (hswap.2 htt)]
        generalize joinSign D.dartRank P ((a, k a) : D.Dart) (a, k a + 2) = Ja at eJ ⊢
        generalize joinSign D.dartRank P ((b, k b) : D.Dart) (b, k b + 2) = Jb at eJ ⊢
        generalize (if ty = true then (-1 : ℤ) else 1) = t at hty ⊢
        constructor <;>
          linear_combination (N * N * H * H * Ja * Jb * t) * hCb + (H * H * Ja * Jb * t) * hN +
            (H * H * t) * eJ + t * hH
      · have hne : ¬ P ((a, k a) : D.Dart) (b, k b) := fun h =>
          Pb (Setoid.trans' _ (Setoid.symm' _ h)
            (D.regionSetoid_of_dartCircle (e1.resolve_left htt)))
        rw [if_neg hne] at eJ
        rw [if_neg htt, if_neg fun h => htt (hswap.1 h)]
        generalize joinSign D.dartRank P ((a, k a) : D.Dart) (a, k a + 2) = Ja at eJ ⊢
        generalize joinSign D.dartRank P ((b, k b) : D.Dart) (b, k b + 2) = Jb at eJ ⊢
        generalize (if ty = true then (-1 : ℤ) else 1) = t at hty ⊢
        constructor <;>
          linear_combination (N * N * H * H * Ja * Jb * t) * hCb + (H * H * Ja * Jb * t) * hN +
            (H * H * t) * eJ - t * hH
    · have A0' : ¬ D.dartCircle s (a, k a) = D.dartCircle s (a, k a + 2) := fun h => Q (iA0.1 h)
      by_cases Pb : P ((b, k b) : D.Dart) (b, k b + 2)
      · have B0' : ¬ D.dartCircle s (b, k b) = D.dartCircle s (b, k b + 2) := fun h => iB0.1 h Pb
        have B1' : ¬ D.dartCircle (update s a true) (b, k b) =
            D.dartCircle (update s a true) (b, k b + 2) := fun h =>
          iB1.1 h ((le_sup_left : P ≤ _) Pb)
        have eB : P ⊔ Setoid.ofPair ((b, k b) : D.Dart) (b, k b + 2) = P :=
          Setoid.sup_ofPair_eq_self _ Pb
        rw [eB]
        simp only [A0', A1', B0', B1', and_false, ne_eq, not_false_eq_true,
          if_false, decide_false, beq_self_eq_true, if_true]
        generalize joinSign D.dartRank P ((a, k a) : D.Dart) (a, k a + 2) = Ja at hJa ⊢
        constructor <;>
          linear_combination -(N * N * Ja * Ja) * hCb - (Ja * Ja) * hN - hJa
      · have B0' := iB0.2 Pb
        have Q' : ¬ (P ⊔ Setoid.ofPair ((a, k a) : D.Dart) (a, k a + 2))
            ((b, k b) : D.Dart) (b, k b + 2) := by
          intro h
          apply Q
          rw [Setoid.sup_ofPair_rel] at h ⊢
          rcases h with h | ⟨h, h'⟩ | ⟨h, h'⟩
          · exact absurd h Pb
          · exact Or.inr (Or.inl ⟨Setoid.symm' _ h, Setoid.symm' _ h'⟩)
          · exact Or.inr (Or.inr ⟨h', h⟩)
        have B1' := iB1.2 Q'
        have key := joinSign_anticomm D.dartRank_injective Pa Pb Q'
        have hu := joinSign_mul_self (rank := D.dartRank)
          (P ⊔ Setoid.ofPair ((b, k b) : D.Dart) (b, k b + 2)) (a, k a) (a, k a + 2)
        simp only [A0', A1', B0', B1', and_false, ne_eq, not_false_eq_true,
          not_true_eq_false, if_false, if_true, decide_false, and_true, beq_self_eq_true]
        generalize joinSign D.dartRank P ((a, k a) : D.Dart) (a, k a + 2) = Ja at key hJa ⊢
        generalize joinSign D.dartRank P ((b, k b) : D.Dart) (b, k b + 2) = Jb at key hJb ⊢
        generalize joinSign D.dartRank (P ⊔ Setoid.ofPair ((a, k a) : D.Dart) (a, k a + 2))
          ((b, k b) : D.Dart) (b, k b + 2) = Jba at key ⊢
        generalize joinSign D.dartRank (P ⊔ Setoid.ofPair ((b, k b) : D.Dart) (b, k b + 2))
          ((a, k a) : D.Dart) (a, k a + 2) = Jab at key hu ⊢
        generalize (if ty = true then (-1 : ℤ) else 1) = t at hty ⊢
        constructor <;>
          linear_combination (N * N * H * H * t * t * Ja * Jb * Jab * Jba) * hCb +
            (H * H * t * t * Ja * Jb * Jab * Jba) * hN + (H * H * t * t * Jb * Jab) * key -
            (H * H * t * t * Jb * Jb) * hu - (H * H * t * t) * hJb - (H * H) * hty - hH

end Kinds

/-- **Edge signs of both types exist.**  For every diagram code, every choice of under darts at
the tails of the arrows, and either convention on ladybug configurations, there are signs on the
edges of the cube whose products around all squares are the prescribed ones. -/
theorem exists_edgeSigns (D : PD) (k : D.Crossing → ZMod 4)
    (hk : ∀ c, D.isOver (c, k c) = false) (ty : Bool) :
    ∃ ε : D.State → D.Crossing → ℤ, (∀ s c, ε s c * ε s c = 1) ∧
      ∀ s a b, a ≠ b → s a = false → s b = false →
        ε s a * ε (update s a true) b * (ε s b * ε (update s b true) a) =
          squareSign D k ty s a b := by
  obtain ⟨χ, h1, h2⟩ := D.isPlanar.exists_checkerboard
  refine ⟨edgeWeight D χ k ty, edgeWeight_mul_self ty, fun s a b hab ha hb => ?_⟩
  show squareWeight D χ k ty s a b = _
  cases hσa : D.checkerState χ a <;> cases hσb : D.checkerState χ b
  · exact squareWeight_false_false h1 h2 hk ty hab ha hb hσa hσb
  · exact (squareWeight_false_true h1 h2 hk ty hab ha hb hσa hσb).1
  · rw [squareWeight_comm]
    exact (squareWeight_false_true h1 h2 hk ty hab.symm hb ha hσb hσa).2
  · exact squareWeight_true_true h1 h2 ty hab ha hb hσa hσb

end KhovanovOdd
