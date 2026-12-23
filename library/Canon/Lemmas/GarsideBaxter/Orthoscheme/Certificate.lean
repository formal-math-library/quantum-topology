import Canon.Lemmas.GarsideBaxter.Orthoscheme.Certificate.Code
import Canon.Lemmas.GarsideBaxter.Orthoscheme.Certificate.MaskSet
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Preorder.Chain

/-!
# The finite certificate for at most seven strands

Two neighbours `i`, `j` on the cycle form a leaf pair of a noncrossing partition when `i` is alone
in its block or in the block of `j`. Let `n ≤ 7`, let `G` be a chain of noncrossing partitions with
a gap at a non-modular interval of rank three, and `C` any chain. Then one pair of neighbours is a
leaf pair of every member of both. In the argument of Haettel, Kielak and Schwer this is what
gives every turning point and every other point two common opposite universal directions; their
case analysis for six points is replaced by a search, which also covers seven.

The search walks through the noncrossing partitions by height and keeps, at each of them, the set
of intersections of the leaf masks of the chains ending there, as the digits of one number.

## Main results

* `GarsideBaxter.exists_leafPair`: the certificate.
-/

namespace GarsideBaxter

open NCCode MaskSet DualBraid

namespace LeafSearch

/-- The data of one partition: its code, its height, and the sets of the leaf masks of the chains
and of the chains with a gap that end at it. -/
structure Entry where
  /-- The code of the partition. -/
  code : ℕ
  /-- The height of the partition. -/
  height : ℕ
  /-- The masks of the chains that end here. -/
  chains : ℕ
  /-- The masks of the chains with a gap that end here. -/
  gapped : ℕ

/-- The union of the sets `f e` over the list. -/
def union (l : List Entry) (f : Entry → ℕ) : ℕ := l.foldr (fun e u => f e ||| u) 0

/-- A gap below a partition of height `h` starts at `a`: three steps with at least five covers. -/
def isGap (preds : List Entry) (h : ℕ) (a : Entry) : Bool :=
  a.height + 3 == h && Nat.ble 5 (preds.countP fun c =>
    c.height == a.height + 1 && a.code &&& c.code == a.code)

/-- The entry of a partition, from those of smaller height. -/
def entry (n : ℕ) (done : List Entry) (l : List ℕ) : Entry :=
  let preds := done.filter fun e => e.code &&& NCCode.code n l == e.code
  let h := NCCode.height n l
  { code := NCCode.code n l
    height := h
    chains := restrictAnd (2 * n) (leafMask n l)
      (1 <<< (2 ^ (2 * n) - 1) ||| union preds Entry.chains) (2 * n)
    gapped := restrictAnd (2 * n) (leafMask n l)
      (union preds Entry.gapped ||| union (preds.filter (isGap preds h)) Entry.chains) (2 * n) }

/-- The entries of the partitions of height below `r`. -/
def entriesBelow (n : ℕ) : ℕ → List Entry
  | 0 => []
  | r + 1 => entriesBelow n r ++
      ((labels n).filter fun l => NCCode.height n l == r).map (entry n (entriesBelow n r))

/-- No mask of a chain with a gap is disjoint from the mask of a chain. -/
def check (n : ℕ) : Bool :=
  disjointMasks (2 * n) (1 <<< (2 ^ (2 * n) - 1) ||| union (entriesBelow n n) Entry.chains) (2 * n)
    &&& union (entriesBelow n n) Entry.gapped == 0

/-- For `n ≤ 7` no chain with a gap has a mask of leaf pairs disjoint from that of a chain. -/
theorem check_eq_true : ∀ n ≤ 7, check n = true := by decide +kernel

/-- A member of `f e` is a member of the union over a list that contains `e`. -/
theorem testBit_union {l : List Entry} {f : Entry → ℕ} {e : Entry} {u : ℕ} (he : e ∈ l)
    (h : (f e).testBit u = true) : (union l f).testBit u = true := by
  induction l with
  | nil => simp at he
  | cons a l ih =>
    simp only [union, List.foldr_cons, Nat.testBit_or, Bool.or_eq_true]
    rcases List.mem_cons.1 he with rfl | he
    · exact .inl h
    · exact .inr (ih he)

variable {n : ℕ}

/-- The set `U` has a mask all of whose pairs are leaf pairs of every member of `C`. -/
def Hits (U : ℕ) (C : Finset (NoncrossingPartition n)) : Prop :=
  ∃ u < 2 ^ (2 * n), U.testBit u = true ∧
    ∀ c ∈ C, ∀ q, u.testBit q = true → (leafMask n (labelList c)).testBit q = true

/-- The full mask works for the empty chain. -/
theorem hits_full : Hits (1 <<< (2 ^ (2 * n) - 1)) (∅ : Finset (NoncrossingPartition n)) :=
  ⟨_, Nat.sub_lt (Nat.two_pow_pos _) one_pos, by
    rw [Nat.one_shiftLeft, Nat.testBit_two_pow_self], by simp⟩

/-- Meeting with the leaf mask of `p` extends a hit set from a chain to that chain with `p`. -/
theorem Hits.restrict [DecidableEq (NoncrossingPartition n)] {U : ℕ} {p : NoncrossingPartition n}
    {C C' : Finset (NoncrossingPartition n)} (h : Hits U C) (hC : C' ⊆ insert p C) :
    Hits (restrictAnd (2 * n) (leafMask n (labelList p)) U (2 * n)) C' := by
  obtain ⟨u, hu, hU, hc⟩ := h
  refine ⟨u &&& leafMask n (labelList p), Nat.and_le_left.trans_lt hu,
    testBit_restrictAnd hU hu, fun c hc' q hq => ?_⟩
  rw [Nat.testBit_and, Bool.and_eq_true] at hq
  rcases Finset.mem_insert.1 (hC hc') with rfl | h'
  · exact hq.2
  · exact hc c h' q hq.1

/-- A larger set of masks hits every chain that a smaller one hits. -/
theorem Hits.mono {U V : ℕ} {C : Finset (NoncrossingPartition n)} (h : Hits U C)
    (hUV : ∀ u, U.testBit u = true → V.testBit u = true) : Hits V C :=
  let ⟨u, hu, hU, hc⟩ := h
  ⟨u, hu, hUV u hU, hc⟩

/-- A nonempty finite chain has a greatest element. -/
theorem exists_max_of_isChain {α : Type*} [PartialOrder α] {s : Finset α} (hs : s.Nonempty)
    (h : IsChain (· ≤ ·) (s : Set α)) : ∃ a ∈ s, ∀ c ∈ s, c ≤ a := by
  obtain ⟨a, ha, hmax⟩ := s.exists_maximal hs
  exact ⟨a, ha, fun c hc => (h.total hc ha).elim id fun hac => hmax hc hac⟩

/-- The interval from `x` to `y` is a gap: three steps with at least five covers of `x`. -/
def IsGap (x y : NoncrossingPartition n) : Prop :=
  x ≤ y ∧ numClasses y.1 + 3 = numClasses x.1 ∧
    ∃ Z : Finset (NoncrossingPartition n), 5 ≤ Z.card ∧
      ∀ z ∈ Z, x ≤ z ∧ z ≤ y ∧ numClasses z.1 + 1 = numClasses x.1

open scoped Classical in
/-- The search has an entry for every partition of height below `r`, whose two sets hit the
chains, and the chains with a gap, that end there. -/
theorem exists_entry (r : ℕ) : ∀ p : NoncrossingPartition n, height n (labelList p) < r →
    ∃ e ∈ entriesBelow n r, e.code = code n (labelList p) ∧ e.height = height n (labelList p) ∧
      (∀ C : Finset (NoncrossingPartition n), IsChain (· ≤ ·) (C : Set (NoncrossingPartition n)) →
        (∀ c ∈ C, c ≤ p) → Hits e.chains C) ∧
      ∀ (C : Finset (NoncrossingPartition n)) (x y : NoncrossingPartition n),
        IsChain (· ≤ ·) (C : Set (NoncrossingPartition n)) → (∀ c ∈ C, c ≤ p) →
        IsGap x y → y ≤ p → (∀ c ∈ C, c ≤ x ∨ y ≤ c) → Hits e.gapped C := by
  induction r with
  | zero => intro p hp; simp at hp
  | succ r ih =>
    intro p hp
    rcases Nat.lt_succ_iff_lt_or_eq.1 hp with hlt | heq
    · obtain ⟨e, he, h⟩ := ih p hlt
      exact ⟨e, List.mem_append_left _ he, h⟩
    refine ⟨entry n (entriesBelow n r) (labelList p), List.mem_append_right _
      (List.mem_map.2 ⟨_, List.mem_filter.2 ⟨labelList_mem_labels p, by simpa using heq⟩, rfl⟩),
      rfl, rfl, ?_, ?_⟩
    -- the entry of a smaller partition is among the predecessors
    all_goals
      have hpred : ∀ a, a < p → ∃ e ∈ (entriesBelow n r).filter
          (fun e => e.code &&& code n (labelList p) == e.code),
          e.code = code n (labelList a) ∧ e.height = height n (labelList a) ∧ _ ∧ _ :=
        fun a ha => by
          obtain ⟨e, he, hcode, h⟩ := ih a (heq ▸ height_strictMono ha)
          exact ⟨e, List.mem_filter.2
            ⟨he, by rw [hcode]; simpa using le_iff_code.1 ha.le⟩, hcode, h⟩
    · intro C hC hCp
      have hC' : IsChain (· ≤ ·) ((C.erase p : Finset _) : Set (NoncrossingPartition n)) :=
        hC.mono (Finset.coe_subset.2 (C.erase_subset p))
      refine Hits.restrict (C := C.erase p) ?_ (Finset.subset_insert_iff.2 subset_rfl)
      rcases (C.erase p).eq_empty_or_nonempty with h0 | hne
      · exact h0 ▸ hits_full.mono fun u hu => by simp [hu]
      · obtain ⟨a, ha, hmax⟩ := exists_max_of_isChain hne hC'
        obtain ⟨e, he, -, -, hch, -⟩ := hpred a
          ((hCp a (Finset.mem_of_mem_erase ha)).lt_of_ne (Finset.ne_of_mem_erase ha))
        exact (hch _ hC' hmax).mono fun u hu => by simp [testBit_union (f := Entry.chains) he hu]
    · intro C x y hC hCp hgap hyp hside
      have hC' : IsChain (· ≤ ·) ((C.erase p : Finset _) : Set (NoncrossingPartition n)) :=
        hC.mono (Finset.coe_subset.2 (C.erase_subset p))
      refine Hits.restrict (C := C.erase p) ?_ (Finset.subset_insert_iff.2 subset_rfl)
      rcases hyp.eq_or_lt with rfl | hlt
      · -- the gap ends here
        obtain ⟨hxy, hrank, Z, hZ, hZmem⟩ := hgap
        have hx := numClasses_add_height x
        have hy := numClasses_add_height y
        have hlt : x < y := hxy.lt_of_ne fun h => by rw [h] at hrank; omega
        obtain ⟨e, he, hcode, hheight, hch, -⟩ := hpred x hlt
        have hbelow : ∀ c ∈ C.erase y, c ≤ x := fun c hc =>
          (hside c (Finset.mem_of_mem_erase hc)).resolve_right fun h =>
            Finset.ne_of_mem_erase hc ((hCp c (Finset.mem_of_mem_erase hc)).antisymm h)
        refine (hch _ hC' hbelow).mono fun u hu => ?_
        simp only [Nat.testBit_or, Bool.or_eq_true]
        refine .inr (testBit_union (List.mem_filter.2 ⟨he, ?_⟩) hu)
        simp only [isGap, Bool.and_eq_true, beq_iff_eq, Nat.ble_eq]
        refine ⟨by omega, ?_⟩
        rw [List.countP_eq_length_filter]
        refine hZ.trans (le_trans ?_
          ((List.toFinset_card_le (List.map Entry.code _)).trans_eq (List.length_map ..)))
        refine Finset.card_le_card_of_injOn (fun z => code n (labelList z)) (fun z hz => ?_)
          fun z _ z' _ (h : code n (labelList z) = code n (labelList z')) => ?_
        · obtain ⟨hxz, hzy, hzrank⟩ := hZmem z hz
          have hzc := numClasses_add_height z
          obtain ⟨e', he', hcode', hheight', -⟩ := hpred z (hzy.lt_of_ne fun h => by
            rw [h] at hzrank; omega)
          simp only [Finset.mem_coe, List.mem_toFinset, List.mem_map]
          refine ⟨e', List.mem_filter.2 ⟨he', ?_⟩, hcode'⟩
          simp only [Bool.and_eq_true, beq_iff_eq]
          refine ⟨by omega, ?_⟩
          rw [hcode, hcode']
          exact le_iff_code.1 hxz
        · exact le_antisymm (le_iff_code.2 (by rw [h, Nat.and_self]))
            (le_iff_code.2 (by rw [h, Nat.and_self]))
      · -- the gap ends below the last member but one
        obtain ⟨a, hap, hya, hmax⟩ : ∃ a < p, y ≤ a ∧ ∀ c ∈ C.erase p, c ≤ a := by
          rcases (C.erase p).eq_empty_or_nonempty with h0 | hne
          · exact ⟨y, hlt, le_rfl, by simp [h0]⟩
          obtain ⟨a, ha, hmax⟩ := exists_max_of_isChain hne hC'
          have hap := (hCp a (Finset.mem_of_mem_erase ha)).lt_of_ne (Finset.ne_of_mem_erase ha)
          rcases hside a (Finset.mem_of_mem_erase ha) with h | h
          · exact ⟨y, hlt, le_rfl, fun c hc => (hmax c hc).trans (h.trans hgap.1)⟩
          · exact ⟨a, hap, h, hmax⟩
        obtain ⟨e, he, -, -, -, hgapped⟩ := hpred a hap
        exact (hgapped _ x y hC' hmax hgap hya fun c hc =>
          hside c (Finset.mem_of_mem_erase hc)).mono fun u hu => by
            simp [testBit_union (f := Entry.gapped) he hu]

end LeafSearch

open scoped Classical in
/-- For at most seven points, let `G` and `C` be chains of noncrossing partitions such that `G`
has no member strictly inside an interval from `x` to `y` of rank three with at least five covers
of `x`. Then there are neighbours `i`, `j` on the cycle such that, in every member of `G` and of
`C`, the point `i` is alone in its block or in the block of `j`. -/
theorem exists_leafPair {n : ℕ} (hn : n ≤ 7) {G C : Finset (NoncrossingPartition n)}
    (hG : IsChain (· ≤ ·) (G : Set (NoncrossingPartition n)))
    (hC : IsChain (· ≤ ·) (C : Set (NoncrossingPartition n)))
    {x y : NoncrossingPartition n} (hxy : x ≤ y)
    (hrank : numClasses y.1 + 3 = numClasses x.1)
    (hfive : ∃ Z : Finset (NoncrossingPartition n), 5 ≤ Z.card ∧
      ∀ z ∈ Z, x ≤ z ∧ z ≤ y ∧ numClasses z.1 + 1 = numClasses x.1)
    (hgap : ∀ g ∈ G, g ≤ x ∨ y ≤ g) :
    ∃ i j : Fin n, (((i : ℕ) + 1) % n = j ∨ ((j : ℕ) + 1) % n = i) ∧
      ∀ p ∈ G ∪ C, p.1 i j ∨ ∀ k, p.1 i k → k = i := by
  have hn0 : 0 < n := by
    have := numClasses_add_height x
    omega
  let top : NoncrossingPartition n := ⟨⊤, fun _ _ _ _ _ _ _ _ _ => trivial⟩
  have hle : ∀ p, p ≤ top := fun p _ _ _ => trivial
  have htop : height n (labelList top) < n := by
    have h := numClasses_add_height top
    have : 0 < numClasses top.1 :=
      have : Nonempty (Quotient top.1) := ⟨Quotient.mk _ ⟨0, hn0⟩⟩
      Nat.card_pos
    omega
  obtain ⟨e, he, -, -, hch, hgapped⟩ := LeafSearch.exists_entry n top htop
  obtain ⟨u, hu, hU, huC⟩ := hch C hC fun c _ => hle c
  obtain ⟨v, hv, hV, hvG⟩ :=
    hgapped G x y hG (fun c _ => hle c) ⟨hxy, hrank, hfive⟩ (hle y) hgap
  have hcheck := LeafSearch.check_eq_true n hn
  rw [LeafSearch.check, beq_iff_eq] at hcheck
  have hne : u &&& v ≠ 0 := fun h0 => by
    have hd := testBit_disjointMasks
      (U := 1 <<< (2 ^ (2 * n) - 1) ||| LeafSearch.union (LeafSearch.entriesBelow n n)
        LeafSearch.Entry.chains) (by simp [LeafSearch.testBit_union
          (f := LeafSearch.Entry.chains) he hU]) hu hv h0
    simpa [hd, LeafSearch.testBit_union (f := LeafSearch.Entry.gapped) he hV] using
      congrArg (Nat.testBit · v) hcheck
  obtain ⟨q, hq⟩ := Nat.exists_testBit_of_ne_zero hne
  rw [Nat.testBit_and, Bool.and_eq_true] at hq
  have hqlt : q < 2 * n := by
    by_contra h
    have := Nat.testBit_lt_two_pow (hu.trans_le (Nat.pow_le_pow_right two_pos (not_lt.1 h)))
    simp [this] at hq
  have hi : q / 2 < n := by omega
  have hj : leafEnd n q < n := by
    unfold leafEnd
    rcases q % 2 == 0 <;> exact Nat.mod_lt _ hn0
  refine ⟨⟨q / 2, hi⟩, ⟨leafEnd n q, hj⟩, ?_, fun p hp => ?_⟩
  · rcases Nat.mod_two_eq_zero_or_one q with h | h
    · exact .inl (by simp [leafEnd, h])
    · refine .inr ?_
      simp only [leafEnd, h, show ((1 : ℕ) == 0) = false from rfl, cond_false]
      rw [Nat.mod_add_mod, show q / 2 + (n - 1) + 1 = q / 2 + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt hi]
  · rcases Finset.mem_union.1 hp with hp | hp
    · exact of_testBit_leafMask p rfl rfl (hvG p hp q hq.2)
    · exact of_testBit_leafMask p rfl rfl (huC p hp q hq.1)

end GarsideBaxter
