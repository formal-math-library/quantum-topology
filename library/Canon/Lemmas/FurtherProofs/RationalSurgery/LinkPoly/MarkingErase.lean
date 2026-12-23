/-
Markings of a diagram and of the diagram with some crossings erased.
-/
import Canon.Lemmas.Diagram.StraightenedPath
import Canon.Lemmas.FurtherProofs.RationalSurgery.LinkPoly.MarkingOrder

/-!
# A marking restricts to the diagram with crossings erased

When the strands of a diagram `Y` are pulled straight through the crossings of a list, the
passages of the smaller diagram `X` are the passages of `Y` at the crossings that are kept, and
the next passage in `X` is the first later passage in `Y` at such a crossing.  So a marking of `Y`
restricts to a marking of `X`, and the same crossings are bad for both.

## Main results

* `LinkPoly.Descent.exists_relabelDart_nextPass`: the next passage in the smaller diagram is the
  first return of the passages of the larger diagram to the crossings that are kept.
* `LinkPoly.Descent.sameCycle_relabelDart`, `LinkPoly.Descent.sameCycle_of_relabelDart`: the
  components of the smaller diagram are the components of the larger one that keep a crossing.
* `LinkPoly.Descent.IsMarking.of_erasesVia`: a marking restricts to a marking.
* `LinkPoly.Descent.isBad_of_erasesVia`: the bad crossings are the same.
-/

namespace FurtherProofs.RationalSurgery.LinkPoly

open FurtherProofs.RationalSurgery

namespace Descent

open _root_.Diagram PD

section Path

variable {D : PD} {cs : List D.Crossing}

/-- A strand that passes through `n` crossings of the list and then arrives at a crossing outside
the list leaves the crossings of the list there. -/
theorem exits_pow_nextPass (n : ℕ) (x : D.Dart) (h : ∀ j < n, ((nextPass D ^ j) x).1 ∈ cs)
    (hn : ((nextPass D ^ n) x).1 ∉ cs) : D.Exits cs x ((nextPass D ^ n) x) := by
  induction n generalizing x with
  | zero => exact Exits.done hn
  | succ n ih =>
    have e : ∀ j, (nextPass D ^ (j + 1)) x = (nextPass D ^ j) (nextPass D x) := fun j => by
      rw [pow_succ, Equiv.Perm.mul_apply]
    refine Exits.step (h 0 (Nat.succ_pos n)) ?_
    rw [e]
    refine ih (nextPass D x) (fun j hj => ?_) ?_
    · rw [← e]
      exact h (j + 1) (Nat.succ_lt_succ hj)
    · rw [← e]
      exact hn

/-- From a passage at a crossing outside the list, a strand comes back to a crossing outside the
list: there is a first later passage at such a crossing. -/
theorem exists_first_return (u : D.Dart) (hu : u.1 ∉ cs) :
    ∃ k, 0 < k ∧ ((nextPass D ^ k) u).1 ∉ cs ∧
      ∀ j, 0 < j → j < k → ((nextPass D ^ j) u).1 ∈ cs := by
  classical
  have hex : ∃ k, 0 < k ∧ ((nextPass D ^ k) u).1 ∉ cs :=
    ⟨orderOf (nextPass D), orderOf_pos _, by rw [pow_orderOf_eq_one]; exact hu⟩
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, fun j hj hjk => ?_⟩
  by_contra hcon
  exact Nat.find_min hex hjk ⟨hj, hcon⟩

end Path

section Erase

variable {X Y : Σ D : PD, D.Orientation} {cs : List Y.1.Crossing}
  {f : X.1.Crossing → Y.1.Crossing} {r : X.1.Crossing → ZMod 4}

/-- The darts of the smaller diagram lie at crossings that are kept. -/
theorem relabelDart_fst_not_mem (h : Y.1.ErasesVia cs X.1 f r) (d : X.1.Dart) :
    (relabelDart f r d).1 ∉ cs := fun hd => (h.2.2.1 _).1 hd d.1 rfl

/-- The next passage in the diagram with crossings erased is the first later passage, in the
larger diagram, at a crossing that is kept. -/
theorem exists_relabelDart_nextPass (hcs : cs.Nodup) (h : Y.1.ErasesVia cs X.1 f r)
    (d : X.1.Dart) :
    ∃ k, 0 < k ∧ relabelDart f r (nextPass X.1 d) = (nextPass Y.1 ^ k) (relabelDart f r d) ∧
      ∀ j, 0 < j → j < k → ((nextPass Y.1 ^ j) (relabelDart f r d)).1 ∈ cs := by
  obtain ⟨k, hk, hkn, hkm⟩ := exists_first_return (relabelDart f r d) (relabelDart_fst_not_mem h d)
  refine ⟨k, hk, ?_, hkm⟩
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have e : ∀ j, (nextPass Y.1 ^ (j + 1)) (relabelDart f r d) =
      (nextPass Y.1 ^ j) (nextPass Y.1 (relabelDart f r d)) := fun j => by
    rw [pow_succ, Equiv.Perm.mul_apply]
  have hex : Y.1.Exits cs (nextPass Y.1 (relabelDart f r d))
      ((nextPass Y.1 ^ (k + 1)) (relabelDart f r d)) := by
    rw [e]
    refine exits_pow_nextPass k _ (fun j hj => ?_) ?_
    · rw [← e]
      exact hkm (j + 1) (Nat.succ_pos j) (Nat.succ_lt_succ hj)
    · rw [← e]
      exact hkn
  have h1 := straightened_eq_of_exits hcs (d := Y.1.opp (relabelDart f r d))
    (relabelDart_fst_not_mem h d) hex
  rw [← h1, opp_relabelDart]
  exact (h.2.2.2.1 (X.1.opp d).1 (X.1.opp d).2).symm

/-- Passages of one component of the diagram with crossings erased are passages of one component
of the larger diagram. -/
theorem sameCycle_relabelDart (hcs : cs.Nodup) (h : Y.1.ErasesVia cs X.1 f r) {d d' : X.1.Dart}
    (hc : (nextPass X.1).SameCycle d d') :
    (nextPass Y.1).SameCycle (relabelDart f r d) (relabelDart f r d') := by
  obtain ⟨n, -, rfl⟩ := hc.exists_pow_eq'
  clear hc
  induction n generalizing d with
  | zero => exact Equiv.Perm.SameCycle.refl _ _
  | succ n ih =>
    rw [pow_succ, Equiv.Perm.mul_apply]
    obtain ⟨k, -, hk, -⟩ := exists_relabelDart_nextPass hcs h d
    refine Equiv.Perm.SameCycle.trans ?_ (ih (d := nextPass X.1 d))
    rw [hk]
    exact Equiv.Perm.sameCycle_pow_right.2 (Equiv.Perm.SameCycle.refl _ _)

/-- Passages of the diagram with crossings erased that lie on one component of the larger diagram
lie on one component. -/
theorem sameCycle_of_relabelDart (hcs : cs.Nodup) (h : Y.1.ErasesVia cs X.1 f r) {d d' : X.1.Dart}
    (hc : (nextPass Y.1).SameCycle (relabelDart f r d) (relabelDart f r d')) :
    (nextPass X.1).SameCycle d d' := by
  obtain ⟨n, -, hn⟩ := hc.exists_pow_eq'
  clear hc
  induction n using Nat.strong_induction_on generalizing d with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · rw [pow_zero, Equiv.Perm.one_apply] at hn
      rw [relabelDart_injective h.2.1 r hn]
    · obtain ⟨k, hk, hkd, hkm⟩ := exists_relabelDart_nextPass hcs h d
      have hkn : k ≤ n := by
        by_contra hcon
        have := hkm n hpos (not_le.mp hcon)
        rw [hn] at this
        exact relabelDart_fst_not_mem h d' this
      have h2 : (nextPass Y.1 ^ (n - k)) (relabelDart f r (nextPass X.1 d)) =
          relabelDart f r d' := by
        rw [hkd, ← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hkn, hn]
      have h3 := ih (n - k) (by omega) (d := nextPass X.1 d) h2
      exact (Equiv.Perm.sameCycle_apply_left.1 h3)

/-- Along a run of passages without a fall of the time, the time rises. -/
theorem lt_pow_nextPass_of_forall_lt {D : PD} {t : D.Dart → ℕ} (u : D.Dart) (k : ℕ) (hk : 0 < k)
    (h : ∀ l < k, t ((nextPass D ^ l) u) < t ((nextPass D ^ (l + 1)) u)) :
    t u < t ((nextPass D ^ k) u) := by
  induction k with
  | zero => exact absurd hk (lt_irrefl 0)
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · exact h 0 Nat.one_pos
    · exact (ih hpos fun l hl => h l (Nat.lt_succ_of_lt hl)).trans (h k (Nat.lt_succ_self k))

/-- **A marking restricts to the diagram with crossings erased.**  If `X` is the diagram `Y` with
the crossings of a list erased, the directions being carried along, then a marking of `Y`, read
at the darts of `X`, is a marking of `X`. -/
theorem IsMarking.of_erasesVia {X Y : Σ D : PD, D.Orientation} {cs : List Y.1.Crossing}
    {f : X.1.Crossing → Y.1.Crossing} {r : X.1.Crossing → ZMod 4} (hcs : cs.Nodup)
    (h : Y.1.ErasesVia cs X.1 f r) (hout : ∀ d, Y.2.out (relabelDart f r d) = X.2.out d)
    {t : Y.1.Dart → ℕ} (ht : IsMarking Y t) : IsMarking X (t ∘ relabelDart f r) := by
  refine ⟨fun i j hi hj hij => ?_, fun i hi => ?_, fun i j hi hj hij hlt i' j' hi' hj' => ?_⟩
  · exact relabelDart_injective h.2.1 r
      (ht.injective _ _ ((hout i).trans hi) ((hout j).trans hj) hij)
  · -- the step
    classical
    obtain ⟨k, hk, hkd, hkm⟩ := exists_relabelDart_nextPass hcs h i
    set u := relabelDart f r i with hu
    have hu0 : Y.2.out u = false := (hout i).trans hi
    have hwc : ∀ l, (nextPass Y.1).SameCycle ((nextPass Y.1 ^ l) u) u := fun l =>
      Equiv.Perm.sameCycle_pow_left.2 (Equiv.Perm.SameCycle.refl _ _)
    have hw : ∀ l, Y.2.out ((nextPass Y.1 ^ l) u) = false := fun l =>
      (out_of_sameCycle Y.2 (hwc l).symm).trans hu0
    have hnext : ∀ l, nextPass Y.1 ((nextPass Y.1 ^ l) u) = (nextPass Y.1 ^ (l + 1)) u :=
      fun l => by rw [pow_succ', Equiv.Perm.mul_apply]
    show t u < t (relabelDart f r (nextPass X.1 i)) ∨ _
    rw [hkd]
    by_cases hall : ∀ l < k, t ((nextPass Y.1 ^ l) u) < t ((nextPass Y.1 ^ (l + 1)) u)
    · exact Or.inl (lt_pow_nextPass_of_forall_lt u k hk hall)
    · right
      intro j hj
      show t (relabelDart f r (nextPass X.1 i)) ≤ t (relabelDart f r j) ∧
        t (relabelDart f r j) ≤ t u
      rw [hkd]
      set y := relabelDart f r j with hy
      have hyc : (nextPass Y.1).SameCycle u y := sameCycle_relabelDart hcs h hj
      have hy0 : Y.2.out y = false := (out_of_sameCycle Y.2 hyc).trans hu0
      have hycs : y.1 ∉ cs := relabelDart_fst_not_mem h j
      -- a passage through an erased crossing is not `y`
      have hne : ∀ l, 0 < l → l < k → t y ≠ t ((nextPass Y.1 ^ l) u) := fun l hl hlk he =>
        hycs (by rw [ht.injective _ _ hy0 (hw l) he]; exact hkm l hl hlk)
      -- the fall property at a passage where the time does not rise
      have hfall : ∀ m, ¬ t ((nextPass Y.1 ^ m) u) < t ((nextPass Y.1 ^ (m + 1)) u) →
          t ((nextPass Y.1 ^ (m + 1)) u) ≤ t y ∧ t y ≤ t ((nextPass Y.1 ^ m) u) := fun m hm => by
        rcases ht.step _ (hw m) with h1 | h1
        · rw [hnext] at h1
          exact absurd h1 hm
        · have := h1 y ((hwc m).trans hyc)
          rwa [hnext] at this
      -- between two passages with rising time there is no passage
      have hbetween : ∀ l, t ((nextPass Y.1 ^ l) u) < t ((nextPass Y.1 ^ (l + 1)) u) →
          t y ≤ t ((nextPass Y.1 ^ l) u) ∨ t ((nextPass Y.1 ^ (l + 1)) u) ≤ t y := fun l hl => by
        have := ht.not_between (hw l) (by rw [hnext]; exact hl) ((hwc l).trans hyc)
        rwa [hnext] at this
      have hex : ∃ m, m < k ∧ ¬ t ((nextPass Y.1 ^ m) u) < t ((nextPass Y.1 ^ (m + 1)) u) := by
        by_contra hcon
        exact hall fun l hl => by
          by_contra hl'
          exact hcon ⟨l, hl, hl'⟩
      constructor
      · -- the lower bound: after the last fall the time rises up to the passage `k`
        set P : ℕ → Prop := fun m =>
          ¬ t ((nextPass Y.1 ^ m) u) < t ((nextPass Y.1 ^ (m + 1)) u) with hP
        obtain ⟨m, hmk, hm⟩ := hex
        have hm1 : m ≤ k - 1 := by omega
        have hg := Nat.findGreatest_spec (P := P) hm1 hm
        have hgle := Nat.findGreatest_le (P := P) (k - 1)
        have hgreat : ∀ l, Nat.findGreatest P (k - 1) < l → l < k →
            t ((nextPass Y.1 ^ l) u) < t ((nextPass Y.1 ^ (l + 1)) u) := fun l hl hlk => by
          have := Nat.findGreatest_is_greatest (P := P) hl (by omega)
          exact not_not.mp this
        have key : ∀ d l, l + d = k → Nat.findGreatest P (k - 1) < l →
            t ((nextPass Y.1 ^ l) u) ≤ t y → t ((nextPass Y.1 ^ k) u) ≤ t y := by
          intro d
          induction d with
          | zero =>
            intro l hl _ hle
            obtain rfl : l = k := by omega
            exact hle
          | succ d ih =>
            intro l hl hgl hle
            have hlk : l < k := by omega
            rcases hbetween l (hgreat l hgl hlk) with h1 | h1
            · exact absurd (le_antisymm h1 hle) (hne l (by omega) hlk)
            · exact ih (l + 1) (by omega) (by omega) h1
        exact key (k - (Nat.findGreatest P (k - 1) + 1)) (Nat.findGreatest P (k - 1) + 1)
          (by omega) (Nat.lt_succ_self _) (hfall _ hg).1
      · -- the upper bound: before the first fall the time rises from the passage `0`
        have hfind := Nat.find_spec hex
        have hmin : ∀ l < Nat.find hex,
            t ((nextPass Y.1 ^ l) u) < t ((nextPass Y.1 ^ (l + 1)) u) := fun l hl => by
          by_contra hl'
          exact Nat.find_min hex hl ⟨hl.trans hfind.1, hl'⟩
        have key : ∀ m, m ≤ Nat.find hex → t y ≤ t ((nextPass Y.1 ^ m) u) → t y ≤ t u := by
          intro m
          induction m with
          | zero => exact fun _ hle => hle
          | succ m ih =>
            intro hm hle
            rcases hbetween m (hmin m hm) with h1 | h1
            · exact ih (Nat.le_of_succ_le hm) h1
            · exact absurd (le_antisymm hle h1) (hne (m + 1) (Nat.succ_pos m)
                (lt_of_le_of_lt hm hfind.1))
        exact key _ le_rfl (hfall _ hfind.2).2
  · exact ht.separated _ _ ((hout i).trans hi) ((hout j).trans hj)
      (fun hc => hij (sameCycle_of_relabelDart hcs h hc)) hlt _ _
      (sameCycle_relabelDart hcs h hi') (sameCycle_relabelDart hcs h hj')

/-- **The bad crossings of the diagram with crossings erased.**  If `X` is the diagram `Y` with
the crossings of a list erased, the directions being carried along, then a crossing of `X` is bad
for the times of `Y` read at the darts of `X` exactly if the corresponding crossing of `Y` is
bad. -/
theorem isBad_of_erasesVia {X Y : Σ D : PD, D.Orientation} {cs : List Y.1.Crossing}
    {f : X.1.Crossing → Y.1.Crossing} {r : X.1.Crossing → ZMod 4}
    (h : Y.1.ErasesVia cs X.1 f r) (hout : ∀ d, Y.2.out (relabelDart f r d) = X.2.out d)
    (t : Y.1.Dart → ℕ) (x : X.1.Crossing) :
    IsBad X (t ∘ relabelDart f r) x ↔ IsBad Y t (f x) := by
  have hov : ∀ i, Y.1.isOver (f x, i + r x) = X.1.isOver (x, i) := h.2.2.2.2 x
  have ho : ∀ i, Y.2.out (f x, i + r x) = X.2.out (x, i) := fun i => hout (x, i)
  constructor
  · rintro ⟨i, j, hi, hj, hio, hju, hlt⟩
    exact ⟨i + r x, j + r x, (ho i).trans hi, (ho j).trans hj, (hov i).trans hio,
      (hov j).trans hju, hlt⟩
  · rintro ⟨i, j, hi, hj, hio, hju, hlt⟩
    have ei : i - r x + r x = i := sub_add_cancel i (r x)
    have ej : j - r x + r x = j := sub_add_cancel j (r x)
    refine ⟨i - r x, j - r x, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← ho, ei]; exact hi
    · rw [← ho, ej]; exact hj
    · rw [← hov, ei]; exact hio
    · rw [← hov, ej]; exact hju
    · show t (f x, j - r x + r x) < t (f x, i - r x + r x)
      rw [ei, ej]; exact hlt

end Erase

end Descent

end FurtherProofs.RationalSurgery.LinkPoly
