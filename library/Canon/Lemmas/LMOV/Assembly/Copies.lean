/-
Parallel copies of the classes of a labelled word.
-/
import Canon.Lemmas.LMOV.Assembly.BundledMoments
import Canon.Lemmas.LMOV.Cable.ExpandWrithe
import Canon.Lemmas.LMOV.Configuration.Flip.Crossing
import Canon.Lemmas.LMOV.Configuration.Ordinary

/-!
# Parallel copies

Given a labelled word, a number of copies of each class and a bundle size of each copy, the
parallel copies form a labelled word in which each copy is a class.  The value of a set `S` of
copies is that of the original word with every class drawn as one bundle of all its copies in `S`
and decorated with their decorations side by side.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `LMOV.Configuration.Bundled.IsValid.copies`: each copy is one cycle.
* `LMOV.Configuration.Bundled.classes_copies`, `card_positions_copies`: classes and positions.
* `LMOV.Configuration.Bundled.classWrithe_copies`: copies cross as their classes do, and twice
  as often as a class crosses itself.
* `LMOV.Configuration.Bundled.value_copies`: the values.
* `LMOV.Configuration.Bundled.blockTrace_juxtDeco`: the block traces of the juxtaposed decoration.
-/

noncomputable section

namespace LMOV.Configuration.Bundled

open Finset Congruence Cable HeckeAlgebraB HeckeAlgebraB.ContentRep SymmetricFunction YoungDiagram

/-- The group of a place when the position `p` is split into `parts p` places. -/
def groupOf (parts : ℕ → ℕ) (q : ℕ) : ℕ :=
  open Classical in if h : ∃ p, q < offset parts (p + 1) then Nat.find h else q

/-- The group of a place of a group. -/
theorem groupOf_eq {parts : ℕ → ℕ} {p j : ℕ} (hj : j < parts p) :
    groupOf parts (offset parts p + j) = p := by
  classical
  have hex : ∃ p', offset parts p + j < offset parts (p' + 1) :=
    ⟨p, by rw [offset_succ]; omega⟩
  rw [groupOf, dif_pos hex, Nat.find_eq_iff]
  refine ⟨by rw [offset_succ]; omega, fun m hm h => ?_⟩
  have := offset_mono parts (show m + 1 ≤ p by omega)
  omega

variable (B : Bundled) (m : ℕ → ℕ) (b : ℕ → ℕ → ℕ)

/-- The parallel copies: `m c` copies of the class `c`, the copy `j` with bundles of `b c j`
strands, its class `Nat.pair c j`. -/
def copies : Bundled where
  k := offset (m ∘ B.lab) B.k
  word := expandWord B.word (m ∘ B.lab)
  lab q := Nat.pair (B.lab (groupOf (m ∘ B.lab) q))
    (q - offset (m ∘ B.lab) (groupOf (m ∘ B.lab) q))
  size c := b c.unpair.1 c.unpair.2

/-- The size of the copy `j` of `c` in a set of copies. -/
def subSize (S : Finset ℕ) (c j : ℕ) : ℕ := if Nat.pair c j ∈ S then b c j else 0

/-- The original word with each class drawn as all its copies in `S`. -/
def merged (S : Finset ℕ) : Bundled where
  k := B.k
  word := B.word
  lab := B.lab
  size c := offset (subSize b S c) (m c)

variable {B m b}

/-- The class of a place. -/
theorem lab_copies {p j : ℕ} (hj : j < m (B.lab p)) :
    (B.copies m b).lab (offset (m ∘ B.lab) p + j) = Nat.pair (B.lab p) j := by
  have h := groupOf_eq (parts := m ∘ B.lab) hj
  simp only [copies, h, Nat.add_sub_cancel_left]

/-- The size of a copy. -/
theorem size_copies (c j : ℕ) : (B.copies m b).size (Nat.pair c j) = b c j := by
  simp [copies, Nat.unpair_pair]

/-- A copy lies on the places with its index in the groups of its class. -/
theorem exists_of_lab_copies {q c j : ℕ} (hq : q < (B.copies m b).k)
    (h : (B.copies m b).lab q = Nat.pair c j) :
    ∃ p < B.k, B.lab p = c ∧ j < m c ∧ q = offset (m ∘ B.lab) p + j := by
  obtain ⟨p, hp, i, hi, rfl⟩ := exists_offset_le hq
  rw [lab_copies hi, Nat.pair_eq_pair] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨p, hp, rfl, hi, rfl⟩

/-- The copies that occur. -/
theorem classes_copies : (B.copies m b).classes =
    B.classes.biUnion fun c => (Finset.range (m c)).image (Nat.pair c) := by
  ext d
  simp only [classes, mem_image, Finset.mem_range, mem_biUnion]
  constructor
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨p, hp, j, hj, rfl⟩ := exists_offset_le hq
    exact ⟨B.lab p, ⟨p, hp, rfl⟩, j, hj, (lab_copies hj).symm⟩
  · rintro ⟨_, ⟨p, hp, rfl⟩, j, hj, rfl⟩
    exact ⟨offset (m ∘ B.lab) p + j, lt_offset hp hj, lab_copies hj⟩

/-- A copy has as many positions as its class. -/
theorem card_positions_copies {c j : ℕ} (hj : j < m c) :
    ((Finset.range (B.copies m b).k).filter fun q => (B.copies m b).lab q = Nat.pair c j).card =
      ((Finset.range B.k).filter fun p => B.lab p = c).card := by
  refine (card_bij (fun p _ => offset (m ∘ B.lab) p + j) (fun p hp => ?_) (fun p hp q hq e => ?_)
    fun q hq => ?_).symm
  · obtain ⟨hp', rfl⟩ := mem_filter.1 hp
    exact mem_filter.2
      ⟨Finset.mem_range.2 (lt_offset (Finset.mem_range.1 hp') hj), lab_copies hj⟩
  · obtain ⟨-, hpc⟩ := mem_filter.1 hp
    obtain ⟨-, hqc⟩ := mem_filter.1 hq
    exact (group_unique (parts := m ∘ B.lab) (show j < m (B.lab p) by rw [hpc]; exact hj)
      (show j < m (B.lab q) by rw [hqc]; exact hj) e).1
  · obtain ⟨hq, hqc⟩ := mem_filter.1 hq
    obtain ⟨p, hp, hpc, -, rfl⟩ := exists_of_lab_copies (Finset.mem_range.1 hq) hqc
    exact ⟨p, mem_filter.2 ⟨Finset.mem_range.2 hp, hpc⟩, rfl⟩

/-- The word keeps a function of the classes. -/
theorem sizesAfter_comp_lab {α : Type*} (hB : B.IsValid) (f : ℕ → α) :
    sizesAfter B.word (f ∘ B.lab) = f ∘ B.lab := by
  rw [sizesAfter_eq]
  funext p
  by_cases hp : p < B.k
  · exact congrArg f (hB.lab_perm p hp)
  · exact congrArg (f ∘ B.lab) (wordPerm_of_le hB (not_lt.1 hp))

/-- The word moves a copy as it moves its class. -/
theorem wordPerm_copies (hB : B.IsValid) {p j : ℕ} (hp : p < B.k) (hj : j < m (B.lab p)) :
    wordPerm (B.copies m b).word (offset (m ∘ B.lab) p + j) =
      offset (m ∘ B.lab) (wordPerm B.word p) + j := by
  have h := wordPerm_expandWord hB.isWordOn (parts := m ∘ B.lab) (q := p) (j := j) hp
    (by rw [sizesAfter_comp_lab hB]; exact hj)
  rwa [sizesAfter_comp_lab hB] at h

/-- **Each copy is one cycle.** -/
theorem IsValid.copies (hB : B.IsValid) : (B.copies m b).IsValid where
  isWordOn := hB.isWordOn.expandWord _
  lab_perm q hq := by
    obtain ⟨p, hp, j, hj, rfl⟩ := exists_offset_le hq
    have hj' : j < m (B.lab (wordPerm B.word p)) := by rw [hB.lab_perm p hp]; exact hj
    rw [wordPerm_copies hB hp hj, lab_copies hj', lab_copies hj, hB.lab_perm p hp]
  sameCycle q hq q' hq' e := by
    obtain ⟨p, hp, j, hj, rfl⟩ := exists_offset_le hq
    rw [lab_copies hj] at e
    obtain ⟨p', hp', hlab, -, rfl⟩ := exists_of_lab_copies hq' e.symm
    have hiter : ∀ (r : ℕ), r < B.k → j < m (B.lab r) → ∀ i : ℕ,
        (wordPerm (B.copies m b).word ^ i) (offset (m ∘ B.lab) r + j) =
          offset (m ∘ B.lab) ((wordPerm B.word ^ i) r) + j := by
      intro r hr hjr i
      induction i with
      | zero => rfl
      | succ i ih =>
        obtain ⟨h1, h2⟩ := zpow_wordPerm_mem hB (i : ℤ) hr rfl
        rw [zpow_natCast] at h1 h2
        rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih,
          wordPerm_copies hB h1 (by rw [h2]; exact hjr)]
    obtain ⟨z, hz⟩ := hB.sameCycle p hp p' hp' hlab.symm
    rcases Int.eq_nat_or_neg z with ⟨i, rfl | rfl⟩
    · exact ⟨i, by rw [zpow_natCast, hiter p hp hj, ← hz, zpow_natCast]⟩
    · refine Equiv.Perm.SameCycle.symm ⟨i, ?_⟩
      rw [zpow_natCast, hiter p' hp' (by rw [hlab]; exact hj), ← hz, zpow_neg, zpow_natCast,
        Equiv.Perm.inv_def, Equiv.apply_symm_apply]

/-- **Copies cross as their classes do**, and two copies of one class twice as often as the class
crosses itself. -/
theorem classWrithe_copies (hB : B.IsValid) {c c' i i' : ℕ} (hi : i < m c) (hi' : i' < m c') :
    classWrithe (Nat.pair c i) (Nat.pair c' i') (B.copies m b).word (B.copies m b).lab =
      (if c = c' ∧ i ≠ i' then 2 else 1) * classWrithe c c' B.word B.lab :=
  classWrithe_expandWord m Nat.pair
    (fun _ _ _ _ h => Nat.pair_eq_pair.1 h) hi hi' hB.isWordOn (parts := m ∘ B.lab) (fun _ => rfl)
    fun _ _ _ hj => lab_copies hj

/-- The original word with other sizes is valid. -/
theorem IsValid.merged (hB : B.IsValid) (S : Finset ℕ) : (B.merged m b S).IsValid :=
  ⟨hB.isWordOn, hB.lab_perm, hB.sameCycle⟩

/-- The size of a place in a set of copies. -/
theorem sizes_copies (S : Finset ℕ) {p j : ℕ} (hp : p < B.k) (hj : j < m (B.lab p)) :
    (B.copies m b).sizes S (offset (m ∘ B.lab) p + j) = subSize b S (B.lab p) j := by
  rw [sizes, lab_copies hj, subSize, size_copies]
  exact if_congr (and_iff_right (lt_offset hp hj)) rfl rfl

/-- The size of a position of the merged word. -/
theorem sizes_merged (S : Finset ℕ) {p : ℕ} (hp : p < B.k) :
    (B.merged m b S).sizes (B.merged m b S).classes p =
      offset (subSize b S (B.lab p)) (m (B.lab p)) :=
  if_pos ⟨hp, mem_image_of_mem _ (Finset.mem_range.2 hp)⟩

/-- The first strands of the groups. -/
theorem offset_sizes_copies (S : Finset ℕ) {p : ℕ} (hp : p ≤ B.k) :
    offset ((B.copies m b).sizes S) (offset (m ∘ B.lab) p) =
      offset ((B.merged m b S).sizes (B.merged m b S).classes) p := by
  rw [← offset_sum_parts]
  refine offset_congr fun q hq => ?_
  rw [sizes_merged S (hq.trans_le hp)]
  exact sum_congr rfl fun j hj => sizes_copies S (hq.trans_le hp) (Finset.mem_range.1 hj)

/-- The strands of a set of copies. -/
theorem strands_copies (S : Finset ℕ) :
    (B.copies m b).strands S = (B.merged m b S).strands (B.merged m b S).classes :=
  offset_sizes_copies S le_rfl

/-- The first place of a copy is in the group of the first position of its class. -/
theorem forall_lt_lab_copies_iff {p j : ℕ} (hp : p < B.k) (hj : j < m (B.lab p)) :
    (∀ q < offset (m ∘ B.lab) p + j,
        (B.copies m b).lab q ≠ (B.copies m b).lab (offset (m ∘ B.lab) p + j)) ↔
      ∀ q < p, B.lab q ≠ B.lab p := by
  constructor
  · intro h q hq e
    have hjq : j < m (B.lab q) := by rw [e]; exact hj
    have := offset_add_le (m ∘ B.lab) hq
    refine h (offset (m ∘ B.lab) q + j) (by simp only [Function.comp_apply] at this; omega) ?_
    rw [lab_copies hjq, lab_copies hj, e]
  · intro h q hq e
    rw [lab_copies hj] at e
    have hlt := lt_offset (parts := m ∘ B.lab) hp hj
    obtain ⟨p', -, hlab, -, rfl⟩ := exists_of_lab_copies (hq.trans hlt) e
    rcases lt_trichotomy p' p with hlt' | rfl | hlt'
    · exact h p' hlt' hlab
    · omega
    · have := offset_add_le (m ∘ B.lab) hlt'
      simp only [Function.comp_apply] at this
      omega

section Deco

variable {R : Type*} [CommRing R] (s : Rˣ) (circle param : R) (S : Finset ℕ)
  (D : ∀ d, Hk s ((B.copies m b).size d))

/-- The element of the copy `j` of `c` in a set of copies, on no strand outside it. -/
def copyElt (c j : ℕ) : Σ l, Hk s l :=
  if Nat.pair c j ∈ S then ⟨(B.copies m b).size (Nat.pair c j), D (Nat.pair c j)⟩ else ⟨0, 1⟩

/-- The decorations of the copies of a class side by side. -/
def juxtDeco (c : ℕ) : Hk s ((B.merged m b S).size c) :=
  ((List.range (m c)).map fun j =>
    slot _ _ _ (offset (subSize b S c) j) (copyElt s S D c j).2).prod

/-- The strands of the element of a copy. -/
theorem fst_copyElt (c j : ℕ) : (copyElt s S D c j).1 = subSize b S c j := by
  rw [copyElt, subSize]
  split_ifs
  exacts [size_copies (B := B) (m := m) c j, rfl]

variable {s S D}

/-- **The value of a set of copies** is that of the merged word with the decorations side by
side. -/
theorem value_copies (hB : B.IsValid) {N : ℕ} (hN : (B.copies m b).strands S ≤ N) :
    (B.copies m b).value s circle param N D S =
      (B.merged m b S).value s circle param N (juxtDeco s S D) (B.merged m b S).classes := by
  set Q := B.merged m b S with hQ
  have hbraid : wordBraid N (B.copies m b).word ((B.copies m b).sizes S) =
      wordBraid N Q.word (Q.sizes Q.classes) :=
    wordBraid_expandWord hB.isWordOn ((strands_copies S).symm.trans_le hN)
      fun p hp => (offset_sizes_copies S hp).symm
  have hdeco : (B.copies m b).decoProd s N S D = Q.decoProd s N Q.classes (juxtDeco s S D) := by
    unfold decoProd
    refine (prod_map_range_offset (m ∘ B.lab) _ B.k).trans (congrArg List.prod
      (List.map_congr_left fun p hp => ?_))
    have hp : p < B.k := List.mem_range.1 hp
    have hmem : Q.lab p ∈ Q.classes := mem_image_of_mem _ (Finset.mem_range.2 hp)
    by_cases hfirst : ∀ q < p, B.lab q ≠ B.lab p
    · rw [if_pos ⟨hmem, hfirst⟩]
      set o := offset (Q.sizes Q.classes) p with ho
      have hfit : o + Q.size (B.lab p) ≤ N := by
        have := offset_add_size_le (B := Q) (S := Q.classes)
          ((strands_copies S).symm.trans_le hN) hp hmem
        exact this
      show _ = slot _ _ N o (juxtDeco s S D (B.lab p))
      rw [← Flip.slotHom_apply _ _ hfit, juxtDeco, map_list_prod, List.map_map]
      refine congrArg List.prod (List.map_congr_left fun j hj => ?_)
      have hj : j < m (B.lab p) := List.mem_range.1 hj
      have hqk := lt_offset (parts := m ∘ B.lab) hp hj
      have hpos : offset ((B.copies m b).sizes S) (offset (m ∘ B.lab) p + j) =
          o + offset (subSize b S (B.lab p)) j := by
        rw [offset_add, offset_sizes_copies S hp.le, ho]
        exact congrArg _ (offset_congr fun i hi => sizes_copies S hp (hi.trans hj))
      have hsub : offset (subSize b S (B.lab p)) j + subSize b S (B.lab p) j ≤ Q.size (B.lab p) :=
        offset_add_le _ hj
      rw [Function.comp_apply, Flip.slotHom_apply,
        Flip.slot_slot _ _ hfit (by rw [fst_copyElt]; exact hsub)]
      simp only [forall_lt_lab_copies_iff hp hj, hpos]
      rw [lab_copies hj]
      unfold copyElt
      by_cases hS : Nat.pair (B.lab p) j ∈ S
      · rw [if_pos hS, if_pos ⟨hS, hfirst⟩]
      · rw [if_neg hS, if_neg fun h => hS h.1]
        exact (slot_one_eq s N _).symm
    · rw [if_neg fun h => hfirst h.2]
      refine List.prod_eq_one fun x hx => ?_
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
      have hj : j < m (B.lab p) := List.mem_range.1 hj
      simp only [forall_lt_lab_copies_iff hp hj]
      rw [if_neg fun h => hfirst h.2]
  rw [value, value, strands_copies, hbraid, hdeco]

end Deco

section Field

variable {K : Type*} [Field K] [CharZero K] {u : Kˣ} (ht : Admissible (u ^ 2)) {S : Finset ℕ}
  {D : ∀ d, Hk u ((B.copies m b).size d)}

/-- **The block traces of the decorations side by side** are the products of the scalars times
the characters at the sum of the types. -/
theorem blockTrace_juxtDeco [DecidableEq YoungDiagram] (κ : ℕ → K) (μ : ℕ → ℕ →₀ ℕ) {c : ℕ}
    (hμ : ∀ j < m c, Nat.pair c j ∈ S → Finsupp.weight partWeight (μ j) = b c j)
    (hD : ∀ j < m c, Nat.pair c j ∈ S → ∀ A : YoungDiagram,
      A.card = (B.copies m b).size (Nat.pair c j) →
      Matrix.blockTrace (seminormalRep ht _ (D (Nat.pair c j))) Std.shape A =
        κ j * (symmetricCharacter A (μ j) : K))
    {A : YoungDiagram} (hA : A.card = (B.merged m b S).size c) :
    Matrix.blockTrace (seminormalRep ht _ (juxtDeco u S D c)) Std.shape A =
      (∏ j ∈ (Finset.range (m c)).filter fun j => Nat.pair c j ∈ S, κ j) *
        (symmetricCharacter A (∑ j ∈ (Finset.range (m c)).filter fun j => Nat.pair c j ∈ S, μ j)
          : K) := by
  set e := fun j => copyElt u S D c j
  have he : (fun j => (e j).1) = subSize b S c := funext fun j => fst_copyElt u S D c j
  have h := blockTrace_bundleTuple ht (fun j => (e j).1) (fun j => (e j).2)
    (fun j => if Nat.pair c j ∈ S then κ j else 1)
    (fun j => if Nat.pair c j ∈ S then μ j else 0) (m c) (fun j hj => ?_) (fun j hj A hA => ?_)
    (N := (B.merged m b S).size c) (by rw [he]; rfl) A hA
  · rw [prod_filter, sum_filter]
    have hb : bundleTuple ((B.merged m b S).size c) (fun j => (e j).1) (fun j => (e j).2) (m c) =
        juxtDeco u S D c := by
      exact congrArg List.prod (List.map_congr_left fun j _ =>
        congrArg (fun o => slot _ _ _ o (e j).2) (congrFun (congrArg offset he) j))
    rw [hb] at h
    exact h
  · show _ = (copyElt u S D c j).1
    rw [fst_copyElt, subSize]
    split_ifs with h
    · exact hμ j hj h
    · exact map_zero _
  · change A.card = (e j).1 at hA
    show Matrix.blockTrace (seminormalRep ht (e j).1 (e j).2) _ _ = _
    generalize hz : e j = z at hA ⊢
    by_cases h : Nat.pair c j ∈ S
    · obtain rfl : z = ⟨(B.copies m b).size (Nat.pair c j), D (Nat.pair c j)⟩ :=
        hz.symm.trans (if_pos h)
      rw [if_pos h, if_pos h]
      exact hD j hj h A hA
    · obtain rfl : z = ⟨0, 1⟩ := hz.symm.trans (if_neg h)
      obtain rfl : A = ⊥ := card_eq_zero_iff.1 hA
      have h0 := blockTrace_bundleTuple ht (fun _ => 0) (fun _ => (1 : Hk u 0)) (fun _ => 1)
        (fun _ => 0) 0 (by simp) (by simp) (N := 0) rfl ⊥ hA
      rw [if_neg h, if_neg h]
      simpa [bundleTuple] using h0

end Field

end LMOV.Configuration.Bundled
