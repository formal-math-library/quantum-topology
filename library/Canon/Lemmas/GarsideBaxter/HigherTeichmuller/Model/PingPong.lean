/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Tactic.Group
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Push

/-!
# Ping-pong for a symmetric polygon model

A circle carries `2n` sides `Side i`, the translates of one of them by a rotation, and in each
side a band `Band (i + 1)`.  The generators `gen i` map the complement of the opposite side into
the side `i` and carry bands to neighbouring bands along two chains.  A reduced word therefore
either follows a chain or sends a band into the part of a side outside the bands.

The axioms are those of `GarsideBaxter.HigherTeichmuller.CircleModel`; only a group acting on a
set is used.

## Main results

* `CircleModel.exists_path_of_meets`: an element of the free group whose image moves a band to
  meet a band follows a chain.
* `CircleModel.toFree_injective`: the generators generate a free group.
* `CircleModel.exists_zpow_of_meets_self`: the stabiliser of a band is cyclic.
-/

open scoped Pointwise

namespace GarsideBaxter.HigherTeichmuller

/-- The data of a symmetric polygon model: a rotation `rot` of order dividing `2n`, an element
`hyp` fixing the band `band`, an involution `flip` reversing it, the side `side` whose translates
are disjoint, and a point `mid` of the band. -/
structure CircleModel (G X : Type*) [Group G] [MulAction G X] (n : ℕ) where
  /-- The rotation. -/
  rot : G
  /-- The translation along the band. -/
  hyp : G
  /-- The involution reversing the band. -/
  flip : G
  /-- The band cut off by the axis of `hyp`. -/
  band : Set X
  /-- A side of the polygon, seen on the circle. -/
  side : Set X
  /-- A point of the band. -/
  mid : X
  /-- Half the number of sides is odd. -/
  odd : Odd n
  /-- There are at least six sides. -/
  three_le : 3 ≤ n
  /-- The rotation has order dividing `2n`. -/
  rot_pow : rot ^ (2 * n) = 1
  /-- `rot⁻¹ * hyp` is an involution. -/
  inv_rot_mul_hyp_sq : (rot⁻¹ * hyp) * (rot⁻¹ * hyp) = 1
  /-- `flip` is an involution. -/
  flip_mul_flip : flip * flip = 1
  /-- `flip` inverts `hyp`. -/
  flip_mul_hyp : flip * hyp * flip = hyp⁻¹
  /-- The translates of the side by the rotations are disjoint. -/
  disjoint_side : ∀ i : ℕ, 0 < i → i < 2 * n → Disjoint side (rot ^ i • side)
  /-- The band lies in the side before the side `0`. -/
  band_subset : band ⊆ rot⁻¹ • side
  /-- `hyp` keeps the band. -/
  hyp_smul_band : hyp • band = band
  /-- The side pairing carries the complement of the opposite side into the side. -/
  hyp_smul_mem : ∀ x, x ∉ rot ^ n • side → (hyp * (rot ^ (n + 1))⁻¹) • x ∈ side
  /-- No power of `hyp` but `1` keeps the next band. -/
  eq_zero_of_hyp_zpow : ∀ q : ℤ, hyp ^ q • (rot • band) = rot • band → q = 0
  /-- `flip` carries a translate of the band that misses the band into the band. -/
  flip_smul_subset : ∀ a : G, Disjoint (a • band) band → (flip * a) • band ⊆ band
  /-- `mid` lies in the band. -/
  mid_mem : mid ∈ band

namespace CircleModel

variable {G X : Type*} [Group G] [MulAction G X] {n : ℕ} (M : CircleModel G X n)

include M in
/-- The index group `ZMod (2n)` is finite. -/
lemma neZero : NeZero (2 * n) :=
  ⟨by have := M.three_le; omega⟩

/-- The rotations, indexed by `ZMod (2n)`. -/
def turn (i : ZMod (2 * n)) : G := M.rot ^ i.val

/-- The sides. -/
def sideAt (i : ZMod (2 * n)) : Set X := M.turn i • M.side

/-- The bands. -/
def bandAt (i : ZMod (2 * n)) : Set X := M.turn i • M.band

/-- The part of the side `i` outside its band. -/
def inner (i : ZMod (2 * n)) : Set X := M.sideAt i \ M.bandAt (i + 1)

/-- The side pairings. -/
def gen (i : ZMod (2 * n)) : G := M.turn i * M.hyp * M.turn (-(i + n + 1))

/-- The element of the chain that moves the band `j` by `q` steps. -/
def path (j : ZMod (2 * n)) (q : ℤ) : G :=
  M.turn (j + q * (n + 1)) * M.hyp ^ (-q) * M.turn (-j)

/-- The homomorphism of the free group given by the side pairings. -/
def toFree : FreeGroup (Fin n) →* G :=
  FreeGroup.lift fun i => M.gen ((i : ℕ) : ZMod (2 * n))

/-- A natural power of the rotation is a turn. -/
lemma turn_natCast (k : ℕ) : M.turn (k : ZMod (2 * n)) = M.rot ^ k := by
  rw [turn, ZMod.val_natCast]
  exact (pow_eq_pow_mod k M.rot_pow).symm

/-- Turns compose by addition of their indices. -/
lemma turn_add (i j : ZMod (2 * n)) : M.turn (i + j) = M.turn i * M.turn j := by
  have := M.neZero
  rw [turn, turn, turn, ← pow_add, ZMod.val_add]
  exact (pow_eq_pow_mod _ M.rot_pow).symm

/-- The turn of index zero is trivial. -/
@[simp]
lemma turn_zero : M.turn 0 = 1 := by simp [turn]

/-- The turn of index one is the rotation. -/
lemma turn_one : M.turn 1 = M.rot := by
  simpa using M.turn_natCast 1

/-- Opposite turns are inverse. -/
lemma turn_neg (i : ZMod (2 * n)) : M.turn (-i) = (M.turn i)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← M.turn_add, neg_add_cancel, turn_zero]

/-- The half turn is of order two in the index group. -/
lemma half_add_half (i : ZMod (2 * n)) : i + n + n = i := by
  rw [add_assoc, ← Nat.cast_add, ← two_mul, ZMod.natCast_self, add_zero]

/-- An even index times half the period vanishes. -/
lemma natCast_mul_half {j : ℕ} (hj : Even j) : (j : ZMod (2 * n)) * n = 0 := by
  obtain ⟨c, rfl⟩ := hj
  rw [← Nat.cast_mul, show (c + c) * n = c * (2 * n) by ring, Nat.cast_mul, ZMod.natCast_self,
    mul_zero]

include M in
/-- Half the period times the step of the chain vanishes. -/
lemma half_mul_succ : (n : ZMod (2 * n)) * (n + 1) = 0 := by
  have h := natCast_mul_half (n := n) M.odd.add_one
  push_cast at h
  linear_combination h

include M in
/-- The residue of `j` modulo `n`, times the step of the chain, is `j` or the index opposite
to it, by the parity of `j`. -/
lemma natCast_mod_mul_succ (j : ℕ) :
    ((j % n : ℕ) : ZMod (2 * n)) * (n + 1) = j + if Even j then 0 else (n : ZMod (2 * n)) := by
  have hdiv : ((j % n : ℕ) : ZMod (2 * n)) + (n : ZMod (2 * n)) * (j / n : ℕ) = j := by
    rw [← Nat.cast_mul, ← Nat.cast_add, Nat.mod_add_div]
  have h : (j : ZMod (2 * n)) * n = if Even j then 0 else (n : ZMod (2 * n)) := by
    split_ifs with hj
    · exact natCast_mul_half hj
    · obtain ⟨c, rfl⟩ := Nat.not_even_iff_odd.1 hj
      rw [Nat.cast_add, Nat.cast_one, add_mul, natCast_mul_half (even_two_mul c), one_mul, zero_add]
  linear_combination (n + 1 : ZMod (2 * n)) * hdiv + h -
    ((j / n : ℕ) : ZMod (2 * n)) * M.half_mul_succ

/-- A turn composed with a translate. -/
lemma turn_smul_bandAt (i j : ZMod (2 * n)) : M.turn i • M.bandAt j = M.bandAt (i + j) := by
  rw [bandAt, bandAt, smul_smul, turn_add]

/-- Powers of `hyp` fix the band. -/
lemma hyp_zpow_smul_band (q : ℤ) : M.hyp ^ q • M.band = M.band := by
  have h : M.hyp ∈ MulAction.stabilizer G M.band := M.hyp_smul_band
  exact (MulAction.stabilizer G M.band).zpow_mem h q

/-- A chain element carries a band to a band. -/
lemma path_smul_bandAt (j : ZMod (2 * n)) (q : ℤ) :
    M.path j q • M.bandAt j = M.bandAt (j + q * (n + 1)) := by
  rw [path, mul_smul, turn_smul_bandAt, neg_add_cancel, bandAt, turn_zero, one_smul, mul_smul,
    hyp_zpow_smul_band, bandAt]

/-- The chain element of length zero is trivial. -/
@[simp]
lemma path_zero (j : ZMod (2 * n)) : M.path j 0 = 1 := by
  simp [path, turn_neg]

/-- Opposite side pairings are inverse. -/
lemma gen_add_half (i : ZMod (2 * n)) : M.gen (i + n) = (M.gen i)⁻¹ := by
  have hs : M.hyp * M.rot⁻¹ = M.rot * M.hyp⁻¹ := by
    have h := M.inv_rot_mul_hyp_sq
    calc M.hyp * M.rot⁻¹
        = M.rot * ((M.rot⁻¹ * M.hyp) * (M.rot⁻¹ * M.hyp)) * M.hyp⁻¹ := by group
      _ = M.rot * M.hyp⁻¹ := by rw [h, mul_one]
  have h1 : -(i + n + n + 1) = -1 + -i := by rw [half_add_half]; ring
  rw [gen, gen, h1]
  simp only [mul_inv_rev, turn_neg, inv_inv, turn_add, turn_one, mul_assoc]
  rw [← mul_assoc M.hyp, hs, mul_assoc]

/-- A side pairing undoes the pairing of the opposite side. -/
lemma gen_mul_gen_add_half (i : ZMod (2 * n)) : M.gen i * M.gen (i + n) = 1 := by
  rw [gen_add_half, mul_inv_cancel]

/-- A side pairing moves the band past the opposite side to the band of its index. -/
lemma gen_smul_bandAt_succ (i : ZMod (2 * n)) :
    M.gen i • M.bandAt (i + n + 1) = M.bandAt i := by
  rw [gen, mul_smul, turn_smul_bandAt, neg_add_cancel, bandAt, turn_zero, one_smul, mul_smul,
    M.hyp_smul_band, bandAt]

/-- A side pairing moves the band before the opposite side to the band in its side. -/
lemma gen_smul_bandAt (i : ZMod (2 * n)) : M.gen i • M.bandAt (i + n) = M.bandAt (i + 1) := by
  conv_lhs => rw [← M.gen_smul_bandAt_succ (i + n), half_add_half, smul_smul,
    gen_mul_gen_add_half, one_smul]

/-- A side pairing maps the complement of the opposite side into its side. -/
lemma gen_smul_mem {x : X} {i : ZMod (2 * n)} (hx : x ∉ M.sideAt (i + n)) :
    M.gen i • x ∈ M.sideAt i := by
  have h : M.gen i • x = M.turn i • (M.hyp * (M.rot ^ (n + 1))⁻¹) • (M.turn i)⁻¹ • x := by
    have h2 : -(i + n + 1) = -((n + 1 : ℕ) : ZMod (2 * n)) + -i := by push_cast; ring
    rw [gen, h2, turn_add, turn_neg, turn_natCast, turn_neg, smul_smul, smul_smul]
    simp only [mul_assoc]
  rw [h, sideAt]
  refine Set.smul_mem_smul_set (M.hyp_smul_mem _ fun hmem => hx ?_)
  rw [sideAt, turn_add, turn_natCast, mul_smul]
  exact Set.mem_smul_set_iff_inv_smul_mem.2 hmem

/-- Distinct sides are disjoint. -/
lemma disjoint_sideAt {i j : ZMod (2 * n)} (h : i ≠ j) : Disjoint (M.sideAt i) (M.sideAt j) := by
  have := M.neZero
  have hk : M.sideAt j = M.turn i • (M.turn (j - i) • M.side) := by
    rw [smul_smul, ← turn_add, add_sub_cancel, sideAt]
  rw [hk, sideAt, Set.disjoint_smul_set, turn]
  refine M.disjoint_side _ (Nat.pos_of_ne_zero fun h0 => h ?_) (ZMod.val_lt _)
  exact (sub_eq_zero.1 ((ZMod.val_eq_zero _).1 h0)).symm

/-- A band lies in the side before it. -/
lemma bandAt_subset (j : ZMod (2 * n)) : M.bandAt j ⊆ M.sideAt (j - 1) := by
  rw [sub_eq_add_neg, bandAt, sideAt, turn_add, M.turn_neg 1, turn_one, mul_smul]
  exact Set.smul_set_mono M.band_subset

/-- Distinct bands are disjoint. -/
lemma disjoint_bandAt {i j : ZMod (2 * n)} (h : i ≠ j) : Disjoint (M.bandAt i) (M.bandAt j) :=
  (M.disjoint_sideAt (by simpa using h)).mono (M.bandAt_subset i) (M.bandAt_subset j)

/-- The inner part of a side misses every band. -/
lemma disjoint_inner_bandAt (i j : ZMod (2 * n)) : Disjoint (M.inner i) (M.bandAt j) := by
  rcases eq_or_ne j (i + 1) with rfl | h
  · exact disjoint_sdiff_self_left
  · refine (M.disjoint_sideAt ?_).mono Set.sdiff_subset (M.bandAt_subset j)
    exact fun h' => h (by rw [h', sub_add_cancel])

/-- A set missing the opposite side and the band before it is moved into the inner part. -/
lemma gen_smul_subset_inner {S : Set X} {i : ZMod (2 * n)}
    (h₁ : Disjoint S (M.sideAt (i + n))) (h₂ : Disjoint S (M.bandAt (i + n))) :
    M.gen i • S ⊆ M.inner i := by
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨M.gen_smul_mem (h₁.notMem_of_mem_left hx), fun hmem => ?_⟩
  rw [← M.gen_smul_bandAt i] at hmem
  exact h₂.notMem_of_mem_left hx (Set.smul_mem_smul_set_iff.1 hmem)

/-- A band other than the two next to the opposite side is moved into the inner part. -/
lemma gen_smul_bandAt_subset_inner {i j : ZMod (2 * n)} (h₁ : j ≠ i + n) (h₂ : j ≠ i + n + 1) :
    M.gen i • M.bandAt j ⊆ M.inner i := by
  refine M.gen_smul_subset_inner ((M.disjoint_sideAt ?_).mono_left (M.bandAt_subset j))
    (M.disjoint_bandAt h₁)
  exact fun h => h₂ (by rw [← h, sub_add_cancel])

/-- Going on along a chain in the negative sense. -/
lemma gen_mul_path_sub {i j : ZMod (2 * n)} {q : ℤ} (h : j + q * (n + 1) = i + n + 1) :
    M.gen i * M.path j q = M.path j (q - 1) ∧ i = j + (q - 1 : ℤ) * (n + 1) := by
  have hi : i = j + (q - 1 : ℤ) * (n + 1) := by
    push_cast
    linear_combination -h
  refine ⟨?_, hi⟩
  rw [path, path, gen, ← hi, h, M.turn_neg (i + n + 1), neg_sub, sub_eq_add_neg, zpow_add,
    zpow_one]
  simp only [mul_assoc, inv_mul_cancel_left]

/-- Going on along a chain in the positive sense. -/
lemma gen_mul_path_add {i j : ZMod (2 * n)} {q : ℤ} (h : j + q * (n + 1) = i + n) :
    M.gen i * M.path j q = M.path j (q + 1) ∧ j + (q + 1 : ℤ) * (n + 1) = i + 1 := by
  have hi : j + (q + 1 : ℤ) * (n + 1) = i + 1 := by
    push_cast
    linear_combination h + (half_add_half i)
  refine ⟨?_, hi⟩
  have := (M.gen_mul_path_sub (i := i + n) (j := j) (q := q + 1)
    (by rw [hi, half_add_half])).1
  rw [add_sub_cancel_right, gen_add_half, inv_mul_eq_iff_eq_mul] at this
  exact this.symm

/-- The trichotomy of ping-pong: a reduced word starting with `a` either moves the band `j` into
the inner part of the side `a`, or follows a chain in one of the two senses. -/
lemma word_cases (j : ZMod (2 * n)) :
    ∀ (a : ZMod (2 * n)) (l : List (ZMod (2 * n))),
      (a :: l).IsChain (fun b c : ZMod (2 * n) => c ≠ b + n) →
      ((a :: l).map M.gen).prod • M.bandAt j ⊆ M.inner a ∨
      ∃ q : ℤ, ((a :: l).map M.gen).prod = M.path j q ∧
        ((q < 0 ∧ j + q * (n + 1) = a) ∨ (0 < q ∧ j + q * (n + 1) = a + 1)) := by
  intro a l
  induction l generalizing a with
  | nil =>
    intro _
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    by_cases h₁ : j = a + n
    · have h := M.gen_mul_path_add (i := a) (j := j) (q := 0) (by simpa using h₁)
      rw [path_zero, mul_one] at h
      exact Or.inr ⟨_, h.1, Or.inr ⟨by norm_num, h.2⟩⟩
    by_cases h₂ : j = a + n + 1
    · have h := M.gen_mul_path_sub (i := a) (j := j) (q := 0) (by simpa using h₂)
      rw [path_zero, mul_one] at h
      exact Or.inr ⟨_, h.1, Or.inl ⟨by norm_num, h.2.symm⟩⟩
    exact Or.inl (M.gen_smul_bandAt_subset_inner h₁ h₂)
  | cons b l ih =>
    intro hl
    obtain ⟨hab, hl⟩ := List.isChain_cons_cons.1 hl
    rw [List.map_cons, List.prod_cons, mul_smul]
    rcases ih b hl with h | ⟨q, hq, hsign⟩
    · left
      refine (Set.smul_set_mono h).trans (M.gen_smul_subset_inner ?_ (M.disjoint_inner_bandAt _ _))
      exact (M.disjoint_sideAt hab).mono_left Set.sdiff_subset
    rw [hq, path_smul_bandAt]
    by_cases h₁ : j + q * (n + 1) = a + n
    · refine Or.inr ⟨q + 1, (M.gen_mul_path_add h₁).1, Or.inr ⟨?_, (M.gen_mul_path_add h₁).2⟩⟩
      rcases hsign with ⟨-, h⟩ | ⟨hq0, -⟩
      · exact absurd (h.symm.trans h₁) hab
      · omega
    by_cases h₂ : j + q * (n + 1) = a + n + 1
    · refine Or.inr ⟨q - 1, (M.gen_mul_path_sub h₂).1,
        Or.inl ⟨?_, (M.gen_mul_path_sub h₂).2.symm⟩⟩
      rcases hsign with ⟨hq0, -⟩ | ⟨-, h⟩
      · omega
      · exact absurd (add_right_cancel (h.symm.trans h₂)) hab
    exact Or.inl (M.gen_smul_bandAt_subset_inner h₁ h₂)

/-- The letter of a signed generator. -/
def letter (p : Fin n × Bool) : ZMod (2 * n) := cond p.2 (p.1 : ℕ) ((p.1 : ℕ) + n)

/-- The letters of a reduced word form a reduced chain. -/
lemma letter_ne {p p' : Fin n × Bool} (h : p.1 = p'.1 → p.2 = p'.2) :
    letter p' ≠ letter p + n := by
  have inj : Function.Injective (letter (n := n)) := by
    rintro ⟨i, b⟩ ⟨k, c⟩ he
    have hn := i.2
    have hk := k.2
    cases b <;> cases c <;> simp only [letter, cond_true, cond_false] at he <;> norm_cast at he <;>
      rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)] at he <;>
      simp [Fin.ext_iff] <;> omega
  have hflip : letter p + n = letter (p.1, !p.2) := by
    obtain ⟨i, b⟩ := p
    cases b
    · exact half_add_half _
    · rfl
  intro he
  rw [hflip] at he
  simp [inj he] at h

/-- The image of a word is the product of the pairings of its letters. -/
lemma toFree_eq_prod (x : FreeGroup (Fin n)) :
    M.toFree x = ((x.toWord.map letter).map M.gen).prod := by
  conv_lhs => rw [← FreeGroup.mk_toWord (x := x), toFree, FreeGroup.lift_mk]
  rw [List.map_map]
  congr 1
  refine List.map_congr_left fun p _ => ?_
  rcases p with ⟨i, b⟩
  cases b
  · exact (M.gen_add_half _).symm
  · rfl

/-- An element whose image moves the band `j` to meet the band `k` follows a chain from `j` to
`k`, and it is trivial when the chain has length zero. -/
theorem exists_path_of_meets (x : FreeGroup (Fin n)) {j k : ZMod (2 * n)}
    (h : ¬ Disjoint (M.toFree x • M.bandAt j) (M.bandAt k)) :
    ∃ q : ℤ, M.toFree x = M.path j q ∧ k = j + q * (n + 1) ∧ (q = 0 → x = 1) := by
  rcases hw : x.toWord with _ | ⟨p, l⟩
  · obtain rfl : x = 1 := FreeGroup.toWord_eq_nil_iff.1 hw
    refine ⟨0, by simp, ?_, fun _ => rfl⟩
    by_contra hne
    exact h (by rw [map_one, one_smul]; exact M.disjoint_bandAt fun e => hne (by simp [e]))
  have hc : ((p :: l).map letter).IsChain fun b c : ZMod (2 * n) => c ≠ b + n := by
    rw [List.isChain_map, ← hw]
    exact (FreeGroup.isReduced_toWord (x := x)).imp fun _ _ => letter_ne
  have hx : M.toFree x = ((letter p :: l.map letter).map M.gen).prod := by
    rw [toFree_eq_prod, hw, List.map_cons]
  rcases M.word_cases j _ _ hc with hin | ⟨q, hq, hsign⟩
  · exact absurd ((M.disjoint_inner_bandAt _ k).mono_left (hx ▸ hin)) h
  refine ⟨q, hx.trans hq, ?_, fun h0 => ?_⟩
  · by_contra hne
    rw [hx, hq, path_smul_bandAt] at h
    exact h (M.disjoint_bandAt (Ne.symm hne))
  · rcases hsign with ⟨h', -⟩ | ⟨h', -⟩ <;> omega

/-- A translate of a band that meets a band is that band. -/
theorem smul_bandAt_eq_of_meets (x : FreeGroup (Fin n)) {j k : ZMod (2 * n)}
    (h : ¬ Disjoint (M.toFree x • M.bandAt j) (M.bandAt k)) :
    M.toFree x • M.bandAt j = M.bandAt k := by
  obtain ⟨q, hq, rfl, -⟩ := M.exists_path_of_meets x h
  rw [hq, path_smul_bandAt]

/-- The stabiliser of a band consists of the powers of the boundary element of that band. -/
theorem exists_zpow_of_meets_self (x : FreeGroup (Fin n)) {j : ZMod (2 * n)}
    (h : ¬ Disjoint (M.toFree x • M.bandAt j) (M.bandAt j)) :
    ∃ p : ℤ, M.toFree x = (M.turn j * M.hyp ^ n * (M.turn j)⁻¹) ^ p := by
  obtain ⟨q, hq, hj, -⟩ := M.exists_path_of_meets x h
  have h0 : ((q * (n + 1) : ℤ) : ZMod (2 * n)) = 0 := by
    push_cast
    linear_combination -hj
  have hdvd : (n : ℤ) ∣ q * (n + 1) :=
    (dvd_mul_left (n : ℤ) 2).trans (by exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h0)
  have hdvd' : (n : ℤ) ∣ -q := by
    rw [mul_add, mul_one] at hdvd
    simpa using (Int.dvd_add_right (dvd_mul_left _ q)).1 hdvd
  obtain ⟨p, hp⟩ := hdvd'
  refine ⟨p, ?_⟩
  rw [hq, path, ← hj, hp, conj_zpow, ← zpow_natCast, ← zpow_mul, turn_neg]

/-- No element moves a band to meet the next one: their indices differ in parity. -/
theorem disjoint_smul_bandAt_succ (x : FreeGroup (Fin n)) (j : ZMod (2 * n)) :
    Disjoint (M.toFree x • M.bandAt j) (M.bandAt (j + 1)) := by
  by_contra h
  obtain ⟨q, -, hj, -⟩ := M.exists_path_of_meets x h
  have h1 : ((q * (n + 1) - 1 : ℤ) : ZMod (2 * n)) = 0 := by
    push_cast
    linear_combination -hj
  have h2 : (2 : ℤ) ∣ q * (n + 1) - 1 :=
    (dvd_mul_right 2 (n : ℤ)).trans
      (by exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h1)
  obtain ⟨r, hr⟩ := M.odd
  obtain ⟨c, hc⟩ := h2
  subst hr
  push_cast at hc
  ring_nf at hc
  omega

/-- An element whose image moves each band to meet itself is trivial. -/
theorem eq_one_of_forall_meets (x : FreeGroup (Fin n))
    (h : ∀ j, ¬ Disjoint (M.toFree x • M.bandAt j) (M.bandAt j)) : x = 1 := by
  obtain ⟨q, hq, hj, hone⟩ := M.exists_path_of_meets x (h 0)
  refine hone ?_
  have h1 := M.smul_bandAt_eq_of_meets x (h 1)
  rw [hq, path, ← hj, turn_zero, neg_zero, turn_zero, one_mul, mul_one, bandAt, turn_one] at h1
  simpa using M.eq_zero_of_hyp_zpow (-q) h1

/-- The bands are not empty. -/
lemma turn_smul_mid_mem (j : ZMod (2 * n)) : M.turn j • M.mid ∈ M.bandAt j :=
  Set.smul_mem_smul_set M.mid_mem

/-- The side pairings generate a free group. -/
theorem toFree_injective : Function.Injective M.toFree := by
  refine (injective_iff_map_eq_one _).2 fun x hx => M.eq_one_of_forall_meets x fun j hd => ?_
  rw [hx, one_smul, disjoint_self] at hd
  have := M.turn_smul_mid_mem j
  rw [hd] at this
  exact this

end CircleModel

end GarsideBaxter.HigherTeichmuller
