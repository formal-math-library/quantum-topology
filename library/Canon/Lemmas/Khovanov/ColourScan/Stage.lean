/-
Complexes of a partly scanned diagram in colour coordinates.
-/
import Canon.Lemmas.Khovanov.ColourScan.Restrict
import Canon.Lemmas.Khovanov.ColourScan.Split

/-!
# Stages of a scan

A stage of a scan is a finite list of generators of the reduced complex of the scanned crossings.
A generator carries the transpositions that turn the circles of a state, the scanned crossings
`0`-smoothed, into its own; its chains in a state of the other crossings are the chains on these
circles with the interior points dead.  The differential adds the entries of the generators to
the saddles at the crossings that are not scanned.

* `KhovanovB.ColourScan.Stage.complex`: the filtered family of chains of a stage.
* `KhovanovB.ColourScan.Stage.diff`: the differential.
* `KhovanovB.ColourScan.isFiltered_of_stageOK`: a checked stage is a filtered complex.
-/

namespace KhovanovB

namespace ColourScan

open ColourCycle Equiv

/-- Chains of a stage: values at a generator, a state and a colouring. -/
abbrev Chain (N : ℕ) : Type := ℕ → (ℕ → Bool) → (Fin N → Bool) → ℂ

/-- A generator: its transpositions, height, degree and entries of the differential. -/
structure Gen where
  /-- The transpositions. -/
  moves : List (ℕ × ℕ)
  /-- The height among the scanned crossings. -/
  height : ℕ
  /-- The degree. -/
  deg : ℤ
  /-- The entries of the differential, before division by the denominator. -/
  out : List (ℕ × Coefficient)

/-- A stage of a scan. -/
structure Stage where
  /-- The crossings below this number are scanned. -/
  pos : ℕ
  /-- The number of generators. -/
  size : ℕ
  /-- The denominator of the differential. -/
  delta : ℤ
  /-- The dead points. -/
  dead : List ℕ
  /-- The generators. -/
  gen : ℕ → Gen

/-- A number as a complete binary tree of values. -/
inductive Store (β : Type) where
  /-- One value. -/
  | tip (b : β)
  /-- The values at even and at odd numbers. -/
  | fork (even odd : Store β)

/-- The value at a number. -/
noncomputable def Store.get {β : Type} (t : Store β) : ℕ → β :=
  Store.rec (motive := fun _ => ℕ → β) (fun b _ => b)
    (fun _ _ il ir i => force (Nat.div i 2) fun j =>
      Bool.rec (ir j) (il j) (Nat.beq (Nat.mod i 2) 0)) t

/-- One list before another. -/
def cat {β : Type} (l r : List β) : List β :=
  List.rec (motive := fun _ => List β) r (fun a _ ih => a :: ih) l

/-- One list before another is their concatenation. -/
@[simp] theorem cat_eq {β : Type} (l r : List β) : cat l r = l ++ r := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (a :: ·) ih

/-- The states that smooth only crossings from a position on. -/
def Admissible (n k : ℕ) (s : ℕ → Bool) : Prop :=
  ∀ c, s c = true → k ≤ c ∧ c < n

/-- The crossings from a position on. -/
def tail (n k : ℕ) : List ℕ := List.range' k (n - k)

/-- The number of 1-smoothed crossings from a position on. -/
def ones (n k : ℕ) (s : ℕ → Bool) : ℕ := (tail n k).countP s

/-- A crossing from a position on. -/
theorem mem_tail {n k c : ℕ} : c ∈ tail n k ↔ k ≤ c ∧ c < n := by
  rw [tail, List.mem_range'_1]
  omega

/-- Smoothing a crossing from a position on to `0` keeps admissibility, both ways. -/
theorem admissible_update {n k c : ℕ} (hc : c ∈ tail n k) (s : ℕ → Bool) :
    Admissible n k (Function.update s c false) ↔ Admissible n k s := by
  constructor <;> intro h d hd <;> by_cases e : d = c
  · exact e ▸ mem_tail.1 hc
  · exact h d (by rwa [Function.update_of_ne e])
  · rw [e, Function.update_self] at hd; exact absurd hd Bool.false_ne_true
  · exact h d (by rwa [Function.update_of_ne e] at hd)

/-- Smoothing a 1-smoothed crossing to `0` lowers the count by one. -/
theorem ones_update {n k c : ℕ} (hc : c ∈ tail n k) {s : ℕ → Bool} (hs : s c = true) :
    ones n k (Function.update s c false) + 1 = ones n k s := by
  suffices ∀ L : List ℕ, L.Nodup → c ∈ L →
      L.countP (Function.update s c false) + 1 = L.countP s from
    this _ List.nodup_range' hc
  intro L
  induction L with
  | nil => simp
  | cons a L ih =>
    intro hnd hmem
    obtain ⟨ha, hnd'⟩ := List.nodup_cons.1 hnd
    rcases List.mem_cons.1 hmem with rfl | hmem'
    · have h1 : L.countP (Function.update s c false) = L.countP s :=
        List.countP_congr fun z hz => by rw [Function.update_of_ne fun e : z = c => ha (e ▸ hz)]
      simp [hs, h1]
    · have hne : a ≠ c := fun e => ha (e ▸ hmem')
      simp only [List.countP_cons, Function.update_of_ne hne]
      have := ih hnd' hmem'
      omega

variable {N : ℕ} [NeZero N]

/-- The dead points of a stage. -/
def Stage.deadSet (T : Stage) (N : ℕ) [NeZero N] : Finset (Fin N) :=
  (T.dead.map (point N)).toFinset

variable (n : ℕ) (π : (ℕ → Bool) → Perm (Fin N))

/-- The permutation of a generator in a state. -/
def Stage.perm (T : Stage) (g : ℕ) (s : ℕ → Bool) : Perm (Fin N) :=
  π s * swapsPerm N (T.gen g).moves

/-- The degree and filtration conditions of one value of a chain. -/
def Stage.InPlace (T : Stage) (h : ℤ) (g : ℕ) (s : ℕ → Bool) : Prop :=
  g < T.size ∧ Admissible n T.pos s ∧ ((T.gen g).height : ℤ) + ones n T.pos s = h

open Classical in
/-- The chains of a stage in a degree and filtration. -/
noncomputable def Stage.complex (T : Stage) (h p : ℤ) : Submodule ℂ (Chain N) :=
  ⨅ g, ⨅ s, (if T.InPlace n h g s then
      RFil (T.deadSet N) (T.perm π g s) (p - (T.gen g).deg - ones n T.pos s) else ⊥).comap
    (LinearMap.proj s ∘ₗ LinearMap.proj g)

variable {n π}

/-- Membership in the chains of a stage, value by value. -/
theorem Stage.mem_complex {T : Stage} {h p : ℤ} {u : Chain N} :
    u ∈ T.complex n π h p ↔ ∀ g s, (T.InPlace n h g s →
      u g s ∈ RFil (T.deadSet N) (T.perm π g s) (p - (T.gen g).deg - ones n T.pos s)) ∧
        (¬ T.InPlace n h g s → u g s = 0) := by
  simp only [Stage.complex, Submodule.mem_iInf, Submodule.mem_comap, LinearMap.comp_apply,
    LinearMap.proj_apply]
  refine forall₂_congr fun g s => ?_
  split_ifs with hh <;> simp [hh]

variable (n)

/-- The entries of the differential that reach a generator, at one state. -/
noncomputable def Stage.inner (T : Stage) : Chain N →ₗ[ℂ] Chain N where
  toFun u g' s κ := ∑ g ∈ Finset.range T.size, ((T.gen g).out.map fun e =>
    if e.1 = g' then e.2.value (onNumbers κ) * u g s κ else 0).sum
  map_add' u v := by
    funext g' s κ
    simp only [Pi.add_apply, ← Finset.sum_add_distrib, ← List.sum_map_add]
    refine Finset.sum_congr rfl fun g _ => congrArg List.sum (List.map_congr_left fun e _ => ?_)
    split_ifs <;> ring
  map_smul' c u := by
    funext g' s κ
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum,
      ← List.sum_map_mul_left]
    refine Finset.sum_congr rfl fun g _ => congrArg List.sum (List.map_congr_left fun e _ => ?_)
    split_ifs <;> ring

/-- The saddles at the crossings that are not scanned. -/
noncomputable def Stage.outer (T : Stage) : Chain N →ₗ[ℂ] Chain N where
  toFun u g s κ :=
    (-1) ^ (T.gen g).height * edgeSum (onNumbers κ) (tail n T.pos) s fun s' => u g s' κ
  map_add' u v := by
    funext g s κ
    simp only [Pi.add_apply, edgeSum_add, mul_add]
  map_smul' c u := by
    funext g s κ
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, edgeSum_mul]
    ring

/-- The differential of a stage. -/
noncomputable def Stage.diff (T : Stage) : Chain N →ₗ[ℂ] Chain N :=
  ((T.delta : ℂ)⁻¹) • T.inner + T.outer n

variable {n}

/-! ### Checks -/

/-- Both points of every pair lie below a bound and differ. -/
def pairsBelow (m : ℕ) (l : List (ℕ × ℕ)) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun q _ ih => Bool.rec false
    (Bool.rec false (Bool.rec ih false (Nat.beq q.1 q.2)) (Nat.ble (Nat.succ q.2) m))
    (Nat.ble (Nat.succ q.1) m)) l

/-- The numbers below `128` in fields of `7` bits, each in its own field. -/
def fieldsIdentity : ℕ :=
  0xfffbefcf7ebcf8efdbaf4e7cb8f0dfbb6ecd7ab4e8cf9b2e4c78b0e0bf7aedcb76acd8af5aad4a74a8d09f3a6cc972a4c88f1a2c4870a0c07ef9ebc76e9cb86ed9ab466c98b05eb96ac56a94a84e992a446890a03e78e9c3668c982e58a9426488901e3868c16284880e182840608080

/-- The field of a number in a packed table. -/
def fieldAt (A i : ℕ) : ℕ := Nat.mod (Nat.shiftRight A (Nat.mul 7 i)) 128

/-- A packed table with two fields exchanged. -/
def swapFields (A : ℕ) (q : ℕ × ℕ) : ℕ :=
  force (Nat.xor (fieldAt A q.1) (fieldAt A q.2)) fun d =>
    Nat.xor A (Nat.xor (Nat.shiftLeft d (Nat.mul 7 q.1)) (Nat.shiftLeft d (Nat.mul 7 q.2)))

/-- A packed table with the fields exchanged by the transpositions of a list, the first one
first. -/
def packMoves (l : List (ℕ × ℕ)) : ℕ → ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ) (fun A => A)
    (fun q _ ih A => force (swapFields A q) ih) l

/-- The check that the transpositions of one list, then of a second, move the numbers as those of
a third do, all below `128`.  Equal lists give equal terms here, so the kernel packs each once. -/
def sameMovesThen (f g f' : List (ℕ × ℕ)) : Bool :=
  pairsBelow 128 f && pairsBelow 128 g && pairsBelow 128 f' &&
    Nat.beq (packMoves g (packMoves f fieldsIdentity)) (packMoves f' fieldsIdentity)

/-- The check that two lists of transpositions have one product. -/
def sameMoves (f f' : List (ℕ × ℕ)) : Bool := sameMovesThen f [] f'

/-- The pairs below a bound. -/
theorem of_pairsBelow {m : ℕ} {l : List (ℕ × ℕ)} (h : pairsBelow m l = true) :
    ∀ q ∈ l, q.1 < m ∧ q.2 < m ∧ q.1 ≠ q.2 := by
  induction l with
  | nil => simp
  | cons p l ih =>
    change (Bool.rec false (Bool.rec false (Bool.rec (pairsBelow m l) false (Nat.beq p.1 p.2))
      (Nat.ble (Nat.succ p.2) m)) (Nat.ble (Nat.succ p.1) m) : Bool) = true at h
    cases h1 : Nat.ble (Nat.succ p.1) m <;> cases h2 : Nat.ble (Nat.succ p.2) m <;>
      cases h3 : Nat.beq p.1 p.2 <;> rw [h1, h2, h3] at h <;>
      simp only [Bool.false_eq_true] at h
    intro q hq
    rcases List.mem_cons.1 hq with rfl | hq
    · exact ⟨Nat.le_of_ble_eq_true h1, Nat.le_of_ble_eq_true h2,
        fun e => by rw [e, Nat.beq_refl] at h3; cases h3⟩
    · exact ih h q hq

/-- The field of a packed table bit by bit. -/
theorem testBit_fieldAt (A i j : ℕ) :
    (fieldAt A i).testBit j = (decide (j < 7) && A.testBit (7 * i + j)) := by
  show ((A >>> (7 * i)) % 2 ^ 7).testBit j = _
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]

/-- Exchanged fields. -/
theorem fieldAt_swapFields (A : ℕ) (q : ℕ × ℕ) (x : ℕ) :
    fieldAt (swapFields A q) x = fieldAt A (swapStep q x) := by
  have hd : ∀ j, 7 ≤ j → (fieldAt A q.1 ^^^ fieldAt A q.2).testBit j = false := fun j hj => by
    simp [Nat.testBit_xor, testBit_fieldAt, show ¬ j < 7 by omega]
  have hs : swapStep q x = if x = q.1 then q.2 else if x = q.2 then q.1 else x := by
    show Bool.rec (motive := fun _ => ℕ) _ _ _ = _
    cases h1 : Nat.beq x q.1 <;> cases h2 : Nat.beq x q.2
    · rw [if_neg (Nat.ne_of_beq_eq_false h1), if_neg (Nat.ne_of_beq_eq_false h2)]
    · rw [if_neg (Nat.ne_of_beq_eq_false h1), if_pos (Nat.eq_of_beq_eq_true h2)]
    · rw [if_pos (Nat.eq_of_beq_eq_true h1)]
    · rw [if_pos (Nat.eq_of_beq_eq_true h1)]
  refine Nat.eq_of_testBit_eq fun j => ?_
  rw [hs, swapFields, force_eq]
  simp only [testBit_fieldAt]
  by_cases hj : j < 7
  swap
  · simp [hj]
  simp only [hj, decide_true, Bool.true_and]
  show (A ^^^ ((fieldAt A q.1 ^^^ fieldAt A q.2) <<< (7 * q.1) ^^^
    (fieldAt A q.1 ^^^ fieldAt A q.2) <<< (7 * q.2))).testBit (7 * x + j) = _
  have key : ∀ a, ((fieldAt A q.1 ^^^ fieldAt A q.2) <<< (7 * a)).testBit (7 * x + j) =
      (decide (x = a) && ((A.testBit (7 * q.1 + j)) ^^ (A.testBit (7 * q.2 + j)))) := by
    intro a
    rw [Nat.testBit_shiftLeft]
    rcases Nat.lt_trichotomy x a with h | rfl | h
    · simp [show ¬ 7 * a ≤ 7 * x + j by omega, h.ne]
    · simp [Nat.testBit_xor, testBit_fieldAt, hj]
    · simp [show 7 * a ≤ 7 * x + j by omega, h.ne', hd _ (show 7 ≤ 7 * x + j - 7 * a by omega)]
  rw [Nat.testBit_xor, Nat.testBit_xor, key, key]
  by_cases h1 : x = q.1 <;> by_cases h2 : x = q.2
  · rw [if_pos h1, ← h1, ← h2]
    simp
  · rw [if_pos h1, decide_eq_true h1, decide_eq_false h2, h1]
    cases A.testBit (7 * q.1 + j) <;> cases A.testBit (7 * q.2 + j) <;> rfl
  · rw [if_neg h1, if_pos h2, decide_eq_false h1, decide_eq_true h2, h2]
    cases A.testBit (7 * q.1 + j) <;> cases A.testBit (7 * q.2 + j) <;> rfl
  · rw [if_neg h1, if_neg h2, decide_eq_false h1, decide_eq_false h2]
    simp

/-- A packed table read through the transpositions. -/
theorem fieldAt_packMoves : ∀ (l : List (ℕ × ℕ)) (A x : ℕ),
    fieldAt (packMoves l A) x = fieldAt A (swaps l x) := by
  intro l
  induction l with
  | nil => exact fun A x => rfl
  | cons q l ih =>
    intro A x
    show fieldAt (force (swapFields A q) (packMoves l)) x =
        fieldAt A (force (swaps l x) (swapStep q))
    rw [force_eq, force_eq, ih, fieldAt_swapFields]

/-- The fields of the identity. -/
theorem fieldAt_fieldsIdentity : ∀ x < 128, fieldAt fieldsIdentity x = x := by
  decide +kernel

/-- A packed table of two lists, one after the other. -/
theorem packMoves_append : ∀ (f g : List (ℕ × ℕ)) (A : ℕ),
    packMoves (f ++ g) A = packMoves g (packMoves f A) := by
  intro f g
  induction f with
  | nil => exact fun A => rfl
  | cons q f ih =>
    intro A
    show force (swapFields A q) (packMoves (f ++ g)) =
      packMoves g (force (swapFields A q) (packMoves f))
    rw [force_eq, force_eq, ih]

/-- Lists that pass the check give equal permutations. -/
theorem swapsPerm_eq_of_sameMovesThen {f g f' : List (ℕ × ℕ)}
    (hf : ∀ q ∈ f ++ g, q.1 < N ∧ q.2 < N) (hf' : ∀ q ∈ f', q.1 < N ∧ q.2 < N)
    (h : sameMovesThen f g f' = true) : swapsPerm N (f ++ g) = swapsPerm N f' := by
  simp only [sameMovesThen, Bool.and_eq_true, Nat.beq_eq, ← packMoves_append] at h
  obtain ⟨⟨⟨hb, hg⟩, hb'⟩, he⟩ := h
  have hfg : ∀ q ∈ f ++ g, q.1 < 128 ∧ q.2 < 128 := fun q hq => by
    rcases List.mem_append.1 hq with hq | hq
    · exact ⟨(of_pairsBelow hb q hq).1, (of_pairsBelow hb q hq).2.1⟩
    · exact ⟨(of_pairsBelow hg q hq).1, (of_pairsBelow hg q hq).2.1⟩
  have hf128 : ∀ q ∈ f', q.1 < 128 ∧ q.2 < 128 := fun q hq =>
    ⟨(of_pairsBelow hb' q hq).1, (of_pairsBelow hb' q hq).2.1⟩
  refine Equiv.ext fun z => ?_
  obtain ⟨x, hx, rfl⟩ : ∃ x, x < N ∧ point N x = z :=
    ⟨z.val, z.isLt, Fin.ext (Nat.mod_eq_of_lt z.isLt)⟩
  rw [(swapsPerm_point hf hx).1, (swapsPerm_point hf' hx).1]
  congr 1
  by_cases hx128 : x < 128
  · rw [← fieldAt_fieldsIdentity _ (swapsPerm_point (N := 128) hfg hx128).2,
      ← fieldAt_fieldsIdentity _ (swapsPerm_point (N := 128) hf128 hx128).2,
      ← fieldAt_packMoves, ← fieldAt_packMoves, he]
  · rw [swaps_eq_self fun q hq => by have := hfg q hq; omega,
      swaps_eq_self fun q hq => by have := hf128 q hq; omega]

/-- Two lists that pass the check give equal permutations. -/
theorem swapsPerm_eq_of_sameMoves {f f' : List (ℕ × ℕ)} (hf : ∀ q ∈ f, q.1 < N ∧ q.2 < N)
    (hf' : ∀ q ∈ f', q.1 < N ∧ q.2 < N) (h : sameMoves f f' = true) :
    swapsPerm N f = swapsPerm N f' := by
  simpa using swapsPerm_eq_of_sameMovesThen (g := []) (by simpa using hf) hf' h

/-- The comparison of a natural number with an integer. -/
noncomputable def natLeInt (a : ℕ) (d : ℤ) : Bool :=
  Int.rec (motive := fun _ => Bool) (fun b => Nat.ble a b) (fun _ => false) d

/-- The comparison of a natural number with an integer is that of integers. -/
theorem natLeInt_iff {a : ℕ} : ∀ {d : ℤ}, natLeInt a d = true ↔ (a : ℤ) ≤ d
  | .ofNat b => by
    show Nat.ble a b = true ↔ (a : ℤ) ≤ (b : ℤ)
    rw [Nat.ble_eq, Int.ofNat_le]
  | .negSucc b => by
    show false = true ↔ (a : ℤ) ≤ Int.negSucc b
    simp only [Bool.false_eq_true, false_iff]
    omega

/-- The check of an entry between two lists of moves with a bound on its degree. -/
noncomputable def entryOK (N : ℕ) (E : Coefficient) (f f' : List (ℕ × ℕ)) (d : ℤ) : Bool :=
  pairsBelow N E.flips && sameMovesThen f E.flips f' &&
    allOf (fun t => natLeInt (E.flips.length + 2 * t.2.length) d) E.terms

/-- The check of a stage. -/
noncomputable def stageOK (N n : ℕ) (T : Stage) : Bool :=
  Nat.ble (2 * n) N && Nat.ble T.pos n && !(T.delta == 0) &&
    (List.range T.size).all fun g₀ => force g₀ fun g =>
      pairsBelow (2 * T.pos) (T.gen g).moves &&
        allOf (fun e => force e.1 fun t => Nat.blt t T.size &&
          Nat.beq (T.gen t).height ((T.gen g).height + 1) &&
          entryOK N e.2 (T.gen g).moves (T.gen t).moves ((T.gen t).deg - (T.gen g).deg))
          (T.gen g).out

/-- An entry maps the chains of one generator to those of another. -/
theorem entry_mul_mem {E : Coefficient} {f f' : List (ℕ × ℕ)} {d : ℤ}
    (hf : ∀ q ∈ f, q.1 < N ∧ q.2 < N) (hf' : ∀ q ∈ f', q.1 < N ∧ q.2 < N)
    (h : entryOK N E f f' d = true) {P : Finset (Fin N)} {e : Perm (Fin N)} {M M' : ℤ}
    (hM : M' ≤ M - d) {v : (Fin N → Bool) → ℂ} (hv : v ∈ RFil P (e * swapsPerm N f) M) :
    (fun κ => E.value (onNumbers κ) * v κ) ∈ RFil P (e * swapsPerm N f') M' := by
  simp only [entryOK, Bool.and_eq_true, allOf_eq_true, natLeInt_iff] at h
  obtain ⟨⟨hfl, hsame⟩, hd⟩ := h
  have hfl' := of_pairsBelow hfl
  have e1 : e * swapsPerm N f * swapsPerm N E.flips = e * swapsPerm N f' := by
    rw [mul_assoc, ← swapsPerm_eq_of_sameMovesThen (fun q hq => ?_) hf' hsame]
    · simp [swapsPerm]
    · rcases List.mem_append.1 hq with hq | hq
      · exact hf q hq
      · exact ⟨(hfl' q hq).1, (hfl' q hq).2.1⟩
  refine mul_mem_rfil (fun w hw => ?_) hv
  have h1 := coefficient_mul_mem_fil (E := E) (d := d) (fun t ht => by exact_mod_cast hd t ht)
    (fun q hq hh => (hfl' q hq).2.2 (point_injective (hfl' q hq).1 (hfl' q hq).2.1 hh)) hw
  rw [e1] at h1
  exact fil_antitone _ (by omega) h1

omit [NeZero N] in
/-- What a checked stage satisfies. -/
theorem stage_spec {T : Stage} (h : stageOK N n T = true) :
    2 * n ≤ N ∧ T.pos ≤ n ∧ T.delta ≠ 0 ∧ ∀ g < T.size,
      (∀ q ∈ (T.gen g).moves, q.1 < 2 * T.pos ∧ q.2 < 2 * T.pos) ∧
      ∀ e ∈ (T.gen g).out, e.1 < T.size ∧ (T.gen e.1).height = (T.gen g).height + 1 ∧
        entryOK N e.2 (T.gen g).moves (T.gen e.1).moves ((T.gen e.1).deg - (T.gen g).deg) =
          true := by
  simp only [stageOK, force_eq, Bool.and_eq_true, List.all_eq_true, List.mem_range, Nat.ble_eq,
    allOf_eq_true, Nat.blt_eq, Nat.beq_eq, Bool.not_eq_true', beq_eq_false_iff_ne] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  exact ⟨h1, h2, h3, fun g hg => ⟨fun q hq => ⟨(of_pairsBelow (h4 g hg).1 q hq).1,
    (of_pairsBelow (h4 g hg).1 q hq).2.1⟩, fun e he =>
      ⟨((h4 g hg).2 e he).1.1, ((h4 g hg).2 e he).1.2, ((h4 g hg).2 e he).2⟩⟩⟩

/-- The circles of a state, with the saddle of each crossing. -/
structure IsSetting (n : ℕ) (t₀ : List (ℕ × ℕ)) (π : (ℕ → Bool) → Perm (Fin N)) : Prop where
  /-- The table is the circles at a 0-smoothed crossing. -/
  table : ∀ s x, x < 2 * n → s (x / 2) = false → π s (point N x) = point N (follow t₀ x)
  /-- A saddle multiplies by the transposition of the points at the crossing. -/
  update : ∀ s c, c < n → s c = false →
    π (Function.update s c true) = π s * swap (point N (2 * c)) (point N (2 * c + 1))

/-- The transposition of a crossing commutes with moves below it. -/
theorem swap_mul_swapsPerm {f : List (ℕ × ℕ)} {a b : ℕ} (ha : a < N) (hb : b < N)
    (hf : ∀ q ∈ f, (q.1 < N ∧ q.2 < N) ∧ q.1 ≠ a ∧ q.1 ≠ b ∧ q.2 ≠ a ∧ q.2 ≠ b) :
    swap (point N a) (point N b) * swapsPerm N f =
      swapsPerm N f * swap (point N a) (point N b) := by
  induction f with
  | nil => simp [swapsPerm]
  | cons q f ih =>
    obtain ⟨⟨h1, h2⟩, h3, h4, h5, h6⟩ := hf q List.mem_cons_self
    have hd : Perm.Disjoint (swap (point N a) (point N b)) (swap (point N q.1) (point N q.2)) := by
      intro z
      by_cases hz : z = point N a ∨ z = point N b
      · refine Or.inr (swap_apply_of_ne_of_ne ?_ ?_) <;> rcases hz with rfl | rfl <;> intro e
        · exact h3 (point_injective h1 ha e.symm)
        · exact h4 (point_injective h1 hb e.symm)
        · exact h5 (point_injective h2 ha e.symm)
        · exact h6 (point_injective h2 hb e.symm)
      · exact Or.inl (swap_apply_of_ne_of_ne (fun e => hz (Or.inl e)) fun e => hz (Or.inr e))
    have e1 : swapsPerm N (q :: f) = swap (point N q.1) (point N q.2) * swapsPerm N f := by
      simp [swapsPerm]
    rw [e1, ← mul_assoc, hd.commute, mul_assoc, ih fun r hr => hf r (List.mem_cons_of_mem _ hr),
      ← mul_assoc]

/-- A sum over a list of chains lies in a submodule that holds each. -/
theorem listSum_mem {M : Type*} [AddCommMonoid M] [Module ℂ M] {p : Submodule ℂ M} {l : List M}
    (h : ∀ x ∈ l, x ∈ p) : l.sum ∈ p := by
  induction l with
  | nil => exact p.zero_mem
  | cons a l ih =>
    rw [List.sum_cons]
    exact p.add_mem (h a List.mem_cons_self) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

/-- A signed sum of saddles of chains lies in a submodule that holds each. -/
theorem edgeSum_mem {P : Submodule ℂ ((Fin N → Bool) → ℂ)} {s : ℕ → Bool}
    {G : (ℕ → Bool) → (Fin N → Bool) → ℂ} : ∀ {L : List ℕ}, (∀ c ∈ L, s c = true →
      (fun κ => pairValue (onNumbers κ) (2 * c, 2 * c + 1) * G (Function.update s c false) κ) ∈ P) →
    (fun κ => edgeSum (onNumbers κ) L s fun s' => G s' κ) ∈ P := by
  intro L
  induction L with
  | nil => exact fun _ => P.zero_mem
  | cons c L ih =>
    intro h
    have h2 := ih fun d hd => h d (List.mem_cons_of_mem _ hd)
    cases hc : s c
    · convert h2 using 1
      funext κ
      simp [edgeSum, hc]
    · convert P.add_mem (h c List.mem_cons_self hc) (P.smul_mem (-1 : ℂ) h2) using 1
      funext κ
      simp [edgeSum, hc]

omit [NeZero N] in
/-- A signed sum of saddles of vanishing values vanishes. -/
theorem edgeSum_eq_zero {k : ℕ → Bool} {s : ℕ → Bool} {G : (ℕ → Bool) → ℂ} : ∀ {L : List ℕ},
    (∀ c ∈ L, s c = true → G (Function.update s c false) = 0) → edgeSum k L s G = 0 := by
  intro L
  induction L with
  | nil => exact fun _ => rfl
  | cons c L ih =>
    intro h
    rw [edgeSum, ih fun d hd => h d (List.mem_cons_of_mem _ hd), mul_zero, add_zero]
    cases hc : s c
    · rfl
    · rw [if_pos rfl, h c List.mem_cons_self hc, mul_zero]

/-- The saddles at the crossings that are not scanned raise the degree by one. -/
theorem outer_mem {t₀ : List (ℕ × ℕ)} (hπ : IsSetting n t₀ π) {T : Stage} (hn : 2 * n ≤ N)
    (hT : ∀ g < T.size, ∀ q ∈ (T.gen g).moves, q.1 < 2 * T.pos ∧ q.2 < 2 * T.pos) {h p : ℤ}
    {u : Chain N} (hu : u ∈ T.complex n π h p) :
    T.outer n u ∈ T.complex n π (h + 1) p := by
  rw [Stage.mem_complex] at hu ⊢
  intro g s
  have key : ∀ c ∈ tail n T.pos, s c = true →
      (u g (Function.update s c false) = 0 ∨ T.InPlace n h g (Function.update s c false)) :=
    fun c _ _ => (em _).elim Or.inr fun hh => Or.inl ((hu g _).2 hh)
  have houter : T.outer n u g s = ((-1 : ℂ) ^ (T.gen g).height) •
      fun κ => edgeSum (onNumbers κ) (tail n T.pos) s fun s' => u g s' κ := rfl
  rw [houter]
  refine ⟨fun hip => Submodule.smul_mem _ _ (edgeSum_mem fun c hc hs => ?_), fun hip => ?_⟩
  · obtain hz | hip' := key c hc hs
    · rw [hz]
      convert Submodule.zero_mem _ using 1
      funext κ
      simp
    have hmem := (hu g _).1 hip'
    obtain ⟨hc1, hc2⟩ := mem_tail.1 hc
    have hperm : T.perm π g s = T.perm π g (Function.update s c false) *
        swap (point N (2 * c)) (point N (2 * c + 1)) := by
      have e : s = Function.update (Function.update s c false) c true := by
        rw [Function.update_idem, ← hs, Function.update_eq_self]
      conv_lhs => rw [Stage.perm, e, hπ.update _ c hc2 (Function.update_self ..)]
      rw [Stage.perm, mul_assoc, mul_assoc,
        swap_mul_swapsPerm (by omega) (by omega) fun q hq => ?_]
      have := hT g hip'.1 q hq
      omega
    have hdeg := ones_update hc hs
    refine mul_mem_rfil (fun w hw => ?_) hmem
    have h1 := flip_mem_fil hw (fun e => by
      have := point_injective (N := N) (x := 2 * c) (y := 2 * c + 1) (by omega) (by omega) e
      omega : point N (2 * c) ≠ point N (2 * c + 1))
    rw [← hperm] at h1
    exact fil_antitone _ (by omega) h1
  · funext κ
    show _ * _ = (0 : ℂ)
    refine mul_eq_zero_of_right _ (edgeSum_eq_zero fun c hc hs => ?_)
    obtain hz | hip' := key c hc hs
    · rw [hz]; rfl
    · refine absurd ⟨hip'.1, (admissible_update hc s).1 hip'.2.1, ?_⟩ hip
      have := ones_update hc hs
      have := hip'.2.2
      omega

/-- The entries of a checked stage raise the height and keep the degree. -/
theorem inner_mem {T : Stage} (h : stageOK N n T = true) {i p : ℤ} {u : Chain N}
    (hu : u ∈ T.complex n π i p) : T.inner u ∈ T.complex n π (i + 1) p := by
  obtain ⟨hn, hpos, -, hT⟩ := stage_spec h
  rw [Stage.mem_complex] at hu ⊢
  intro g' s
  have hterm : ∀ g < T.size, ∀ e ∈ (T.gen g).out, ∀ (q : Submodule ℂ ((Fin N → Bool) → ℂ)),
      (e.1 = g' → T.InPlace n i g s → (fun κ => e.2.value (onNumbers κ) * u g s κ) ∈ q) →
      (fun κ => if e.1 = g' then e.2.value (onNumbers κ) * u g s κ else 0) ∈ q := by
    intro g _ e _ q hq
    by_cases he : e.1 = g'
    · simp only [he, if_true]
      by_cases hg : T.InPlace n i g s
      · exact hq he hg
      · rw [(hu g s).2 hg]
        convert q.zero_mem using 1
        funext κ
        simp
    · simp only [he, if_false]
      exact q.zero_mem
  have hsum : ∀ (q : Submodule ℂ ((Fin N → Bool) → ℂ)), (∀ g < T.size, ∀ e ∈ (T.gen g).out,
      e.1 = g' → T.InPlace n i g s → (fun κ => e.2.value (onNumbers κ) * u g s κ) ∈ q) →
      T.inner u g' s ∈ q := by
    intro q hq
    have e1 : T.inner u g' s = ∑ g ∈ Finset.range T.size, ((T.gen g).out.map
        fun e : ℕ × Coefficient => (fun κ : Fin N → Bool =>
          if e.1 = g' then e.2.value (onNumbers κ) * u g s κ else (0 : ℂ))).sum := by
      funext κ
      simp only [Stage.inner, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply]
      refine Finset.sum_congr rfl fun g _ => ?_
      induction (T.gen g).out with
      | nil => rfl
      | cons a l ih =>
        simp only [List.map_cons, List.sum_cons, Pi.add_apply, ih]
    rw [e1]
    refine Submodule.sum_mem _ fun g hg => listSum_mem fun x hx => ?_
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
    exact hterm g (Finset.mem_range.1 hg) e he q (hq g (Finset.mem_range.1 hg) e he)
  refine ⟨fun hip => hsum _ fun g hg e he heq hg' => ?_, fun hip => ?_⟩
  · obtain ⟨-, hht, hE⟩ := (hT g hg).2 e he
    subst heq
    refine entry_mul_mem (fun q hq => ?_) (fun q hq => ?_) hE (le_of_eq ?_) ((hu g s).1 hg')
    · have := (hT g hg).1 q hq; omega
    · have := (hT _ hip.1).1 q hq; omega
    · ring
  · refine (Submodule.mem_bot ℂ).1 (hsum ⊥ fun g hg e he heq hg' => absurd ?_ hip)
    obtain ⟨hlt, hht, -⟩ := (hT g hg).2 e he
    refine heq ▸ ⟨hlt, hg'.2.1, ?_⟩
    have := hg'.2.2
    omega

/-- The degree of the chains of a stage can be lowered. -/
theorem complex_antitone (T : Stage) (h : ℤ) {p q : ℤ} (hpq : p ≤ q) :
    T.complex n π h q ≤ T.complex n π h p := fun u hu => by
  rw [Stage.mem_complex] at hu ⊢
  exact fun g s => ⟨fun hip => rfil_antitone _ _ (by omega) ((hu g s).1 hip), (hu g s).2⟩

/-- **A checked stage is a filtered complex.** -/
theorem isFiltered_of_stageOK {t₀ : List (ℕ × ℕ)} (hπ : IsSetting n t₀ π) {T : Stage}
    (h : stageOK N n T = true) : IsFiltered (T.diff n) (T.complex n π) where
  anti i p q hpq := complex_antitone T i hpq
  map_mem i p v hv := by
    obtain ⟨hn, -, -, hT⟩ := stage_spec (N := N) h
    simp only [Stage.diff, LinearMap.add_apply, LinearMap.smul_apply]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (inner_mem h hv))
      (outer_mem hπ hn (fun g hg => (hT g hg).1) hv)

end ColourScan

end KhovanovB
