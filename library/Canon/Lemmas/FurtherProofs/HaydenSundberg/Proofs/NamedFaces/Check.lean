/-
Checked lists of flips between tables of tetrahedra.
-/
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.NamedFaces.Flips
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.NamedFaces.Tables

/-!
# Checked lists of flips

The kernel checks a list of flips between two tables of tetrahedra: the first table is written into
slots with names for the faces, the flips are made one by one, and the second table is compared with
what is then in the slots.  A flip takes a few hundred steps, whatever the size of the table.

## Main definitions

* `FurtherProofs.HaydenSundberg.NamedTetra.Flip`
* `FurtherProofs.HaydenSundberg.NamedTetra.checkFlips`

## Main results

* `FurtherProofs.HaydenSundberg.NamedTetra.nonempty_homeomorph_of_checkFlips`
-/

noncomputable section

open Set Topology

namespace FurtherProofs.HaydenSundberg.NamedTetra

open VolumeConjecture.Expansion.TableKernel (force force_eq lane digit digit_eq look look_eq upTo
  mem_upTo)
open Canon.GluedTetrahedra (Table Cell Space target across isIdeal permOf)

/-! ### Tables and slots -/

/-- A face matches that across it. -/
def checkFace (S : ℕ) (σ : ℕ → ℕ) (n i a w z : ℕ) : Bool :=
  force (Nat.div z 256) fun u => force (Nat.mod z 256) fun c => force (digit c a) fun b =>
  force (lane (slot S (σ u)) b) fun w' =>
  force (Nat.mod w 32) fun r => force (Nat.mod w' 32) fun r' =>
    Nat.ble (Nat.succ u) n && !(Nat.beq u i && Nat.beq b a) &&
    Nat.beq (Nat.div w' 32) (Nat.div w 32) &&
    Nat.beq (image r' 0) (digit c (image r 0)) && Nat.beq (image r' 1) (digit c (image r 1)) &&
    Nat.beq (image r' 2) (digit c (image r 2)) && Nat.beq (image r' 3) (digit c (image r 3))

theorem of_checkFace {S : ℕ} {σ : ℕ → ℕ} {n i w z : ℕ} {a : Fin 4}
    (h : checkFace S σ n i a w z = true) : z / 256 < n ∧ (z / 256 = i → permOf (z % 256) a ≠ a) ∧
      (ofNat (slot S (σ (z / 256)))).name (permOf (z % 256) a) = w / 32 ∧
      ∀ t, (ofNat (slot S (σ (z / 256)))).order (permOf (z % 256) a) t =
        permOf (z % 256) (turn (w % 32) t) := by
  have hm : ∀ w, Nat.mod w 32 = w % 32 := fun _ => rfl
  have hi : ∀ w, ∀ t : Fin 4, image (w % 32) t = (turn (w % 32) t : ℕ) := fun w =>
    image_eq _ (Nat.mod_lt _ (by norm_num))
  have hi0 := fun w => hi w 0
  have hi1 := fun w => hi w 1
  have hi2 := fun w => hi w 2
  have hi3 := fun w => hi w 3
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at hi0 hi1 hi2
  change ∀ w, image (w % 32) 3 = _ at hi3
  simp only [checkFace, force_eq, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, Bool.not_eq_true', hm,
    hi0, hi1, hi2, hi3, digit_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  refine ⟨h1, fun e e' => ?_, h3, forall_four (Fin.ext h4) (Fin.ext h5) (Fin.ext h6) (Fin.ext h7)⟩
  have e1 : Nat.beq (Nat.div z 256) i = true := Nat.beq_eq.symm ▸ e
  have e2 : Nat.beq (permOf (Nat.mod z 256) a : ℕ) a = true := Nat.beq_eq.symm ▸ congrArg Fin.val e'
  rw [e1, e2] at h2
  exact Bool.noConfusion h2

/-- The tetrahedra of a table, from the number `i` on, match those in slots. -/
def checkTable (S : ℕ) (σ : ℕ → ℕ) (n : ℕ) (A : Table) : ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → Bool) (fun i => Nat.beq i n)
    (fun X _ r i => force (slot S (σ i)) fun Z => Nat.beq (lane Z 4) X.ideal &&
      checkFace S σ n i 0 (lane Z 0) X.face₀ && checkFace S σ n i 1 (lane Z 1) X.face₁ &&
      checkFace S σ n i 2 (lane Z 2) X.face₂ && checkFace S σ n i 3 (lane Z 3) X.face₃ &&
      force (Nat.succ i) r) A

theorem of_checkTable {S : ℕ} {σ : ℕ → ℕ} {n : ℕ} {A : Table} : ∀ {i : ℕ},
    checkTable S σ n A i = true → i + A.length = n ∧ ∀ j < A.length,
      lane (slot S (σ (i + j))) 4 = (A.getD j default).ideal ∧ ∀ a : Fin 4,
        checkFace S σ n (i + j) a (lane (slot S (σ (i + j))) a)
          ((A.getD j default).face a) = true := by
  induction A with
  | nil => exact fun {i} h => ⟨Nat.beq_eq ▸ h, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  | cons X A ih =>
    intro i h
    change (force (slot S (σ i)) fun Z => Nat.beq (lane Z 4) X.ideal &&
      checkFace S σ n i 0 (lane Z 0) X.face₀ && checkFace S σ n i 1 (lane Z 1) X.face₁ &&
      checkFace S σ n i 2 (lane Z 2) X.face₂ && checkFace S σ n i 3 (lane Z 3) X.face₃ &&
      force (Nat.succ i) (checkTable S σ n A)) = true at h
    simp only [force_eq, Bool.and_eq_true, Nat.beq_eq] at h
    obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h⟩ := h
    obtain ⟨h6, h7⟩ := ih h
    refine ⟨by rw [List.length_cons]; omega, fun j hj => ?_⟩
    cases j with
    | zero => exact ⟨h1, forall_four h2 h3 h4 h5⟩
    | succ j =>
      rw [← Nat.succ_add_eq_add_succ]
      exact h7 j (Nat.lt_of_succ_lt_succ hj)

/-- The listed slots are different, and the others are free. -/
def clears (L : List ℕ) : ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → Bool) (fun S => Nat.beq S 0)
    (fun i _ r S => force (slot S i) fun X => Nat.ble 1 X && force (change S i X) r) L

theorem of_clears {L : List ℕ} : ∀ {S : ℕ}, clears L S = true →
    L.Nodup ∧ ∀ j, slot S j ≠ 0 ↔ j ∈ L := by
  induction L with
  | nil =>
    intro S h
    obtain rfl : S = 0 := Nat.beq_eq ▸ h
    refine ⟨List.nodup_nil, fun j => ?_⟩
    simp [slot_eq]
  | cons i L ih =>
    intro S h
    change (force (slot S i) fun X => Nat.ble 1 X && force (change S i X) (clears L)) = true at h
    simp only [force_eq, Bool.and_eq_true, Nat.ble_eq] at h
    obtain ⟨h1, h⟩ := h
    obtain ⟨h2, h3⟩ := ih h
    rw [slot_clear rfl] at h3
    have hi : i ∉ L := fun hi => (h3 i).2 hi (Function.update_self _ _ _)
    refine ⟨List.nodup_cons.2 ⟨hi, h2⟩, fun j => ?_⟩
    rw [List.mem_cons, ← h3 j, Function.update_apply]
    split_ifs with e
    · simp only [e, true_or, iff_true]
      omega
    · simp [e]


theorem isTable_of_checks {S : ℕ} {σ : ℕ → ℕ} {A : Table} {L : List ℕ}
    (h : checkTable S σ A.length A 0 = true) (hL : clears L S = true) (hpos : 0 < A.length)
    (hlen : L.length = A.length) (hσ : ∀ (i : ℕ) (hi : i < L.length), L[i] = σ i) :
    IsTable A (slots S) σ fun i => ofNat (slot S (σ i)) := by
  obtain ⟨hnd, hL⟩ := of_clears hL
  have hmem : ∀ i < A.length, slot S (σ i) ≠ 0 := fun i hi =>
    (hL _).2 (hσ i (hlen ▸ hi) ▸ List.getElem_mem _)
  have hface : ∀ i < A.length, lane (slot S (σ i)) 4 = (A.getD i default).ideal ∧ ∀ a : Fin 4,
      checkFace S σ A.length i a (lane (slot S (σ i)) a) ((A.getD i default).face a) = true := by
    simpa only [Nat.zero_add] using (of_checkTable h).2
  refine ⟨hpos, fun i hi => slots_eq rfl (hmem i hi), fun i hi j hj e => ?_, fun j X hX => ?_,
    fun i hi a => (of_checkFace ((hface i hi).2 a)).1,
    fun i hi a => (of_checkFace ((hface i hi).2 a)).2.1,
    fun i hi a => (of_checkFace ((hface i hi).2 a)).2.2.1,
    fun i hi a => (of_checkFace ((hface i hi).2 a)).2.2.2,
    fun i hi a => congrArg (fun m => Nat.testBit m a) (hface i hi).1⟩
  · rw [← hlen] at hi hj
    rw [← hσ i hi, ← hσ j hj] at e
    exact (hnd.getElem_inj_iff).1 e
  · obtain ⟨i, hi, e⟩ := List.getElem_of_mem ((hL j).1 (mem_slots hX).1)
    exact ⟨i, hlen ▸ hi, by rw [← hσ i hi, e]⟩

/-! ### Names of faces -/

/-- A face is opposite its last corner, and its number is one of the two listed for its name. -/
def checkName (W N i a w : ℕ) : Bool :=
  force (Nat.div w 32) fun k =>
  force (Nat.mod (Nat.shiftRight W (Nat.mul 32 k)) 4294967296) fun v =>
  force (Nat.add (Nat.mul 4 i) a) fun p => Nat.beq (image (Nat.mod w 32) 3) a &&
    Nat.ble (Nat.succ k) N &&
    (Nat.beq (Nat.mod v 65536) p || Nat.beq (Nat.div v 65536) p)

/-- The faces of the tetrahedra in the listed slots are named. -/
def checkNames (S W N : ℕ) (L : List ℕ) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun i _ r => (force (slot S i) fun X =>
    checkName W N i 0 (lane X 0) && checkName W N i 1 (lane X 1) && checkName W N i 2 (lane X 2) &&
      checkName W N i 3 (lane X 3)) && r) L

theorem of_checkNames {S W N : ℕ} {L : List ℕ} (h : checkNames S W N L = true) :
    ∀ i ∈ L, ∀ a : Fin 4, checkName W N i a (lane (slot S i) a) = true := by
  induction L with
  | nil => exact fun i hi => absurd hi List.not_mem_nil
  | cons i L ih =>
    change ((force (slot S i) fun X => checkName W N i 0 (lane X 0) &&
      checkName W N i 1 (lane X 1) && checkName W N i 2 (lane X 2) &&
      checkName W N i 3 (lane X 3)) && checkNames S W N L) = true at h
    simp only [force_eq, Bool.and_eq_true] at h
    exact List.forall_mem_cons.2 ⟨forall_four h.1.1.1.1 h.1.1.1.2 h.1.1.2 h.1.2, ih h.2⟩

theorem isNamed_of_checks {S W N : ℕ} {L : List ℕ} (hL : clears L S = true)
    (h : checkNames S W N L = true) : IsNamed (slots S) N := by
  have key : ∀ i, ∀ X ∈ slots S i, ∀ a : Fin 4, X.order a 3 = a ∧ X.name a < N ∧
      ((W >>> (32 * X.name a)) % 4294967296 % 65536 = 4 * i + a ∨
        (W >>> (32 * X.name a)) % 4294967296 / 65536 = 4 * i + a) := fun i X hX a => by
    obtain ⟨h0, rfl⟩ := mem_slots hX
    have h1 := of_checkNames h i (((of_clears hL).2 i).1 h0) a
    simp only [checkName, force_eq, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, Nat.ble_eq] at h1
    exact ⟨Fin.ext ((image_eq _ (Nat.mod_lt _ (by norm_num)) 3).symm.trans h1.1.1), h1.1.2, h1.2⟩
  refine ⟨fun i X hX a => (key i X hX a).1, fun i X hX a => (key i X hX a).2.1,
    fun i X hX a j Y hY b k Z hZ c e e' => ?_⟩
  have h1 := (key i X hX a).2.2
  have h2 := (key j Y hY b).2.2
  have h3 := (key k Z hZ c).2.2
  rw [← e] at h2
  rw [← e'] at h3
  simp only [Fin.ext_iff]
  omega

/-! ### Lists of flips -/

/-- Moves of tetrahedra in slots, with the numbers of the permutations of their corners. -/
inductive Flip
  /-- The tetrahedra `i` and `j` with a common face become three, in the slots `i`, `j` and `k`. -/
  | cut (i j k p q : ℕ)
  /-- The tetrahedra `i`, `j` and `k` round an edge become two, in the slots `i` and `j`. -/
  | join (i j k p q r : ℕ)
  /-- The tetrahedra `i`, `j`, `k` and `l` round a vertex become one, in the slot `i`. -/
  | merge (i j k l p q r t : ℕ)

/-- Make the moves and continue. -/
def run (next : ℕ → Bool) (ms : List Flip) : ℕ → ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → Bool) (fun S _ => next S)
    (fun m _ r S N => Flip.rec (motive := fun _ => Bool) (fun i j k p q => cut S N i j k p q r)
      (fun i j k p q t => join S N i j k p q t r)
      (fun i j k l p q t u => merge S N i j k l p q t u r) m) ms

theorem exists_of_run {next : ℕ → Bool} {ms : List Flip} : ∀ {S N : ℕ}, IsNamed (slots S) N →
    run next ms S N = true → ∃ S' N', next S' = true ∧ IsNamed (slots S') N' ∧
      Nonempty (space (slots S) ≃ₜ space (slots S')) := by
  induction ms with
  | nil => exact fun {S N} hf h => ⟨S, N, h, hf, ⟨Homeomorph.refl _⟩⟩
  | cons m ms ih =>
    intro S N hf h
    have key : ∃ S' N', run next ms S' N' = true ∧ IsNamed (slots S') N' ∧
        Nonempty (space (slots S) ≃ₜ space (slots S')) := by
      cases m with
      | cut => exact exists_of_cut hf h
      | join => exact exists_of_join hf h
      | merge => exact exists_of_merge hf h
    obtain ⟨S₁, N₁, h₁, hf₁, ⟨e₁⟩⟩ := key
    obtain ⟨S₂, N₂, h₂, hf₂, ⟨e₂⟩⟩ := ih hf₁ h₁
    exact ⟨S₂, N₂, h₂, hf₂, ⟨e₁.trans e₂⟩⟩

/-- Collect a number from the cells of a table and continue. -/
def collect (g : ℕ → Cell → ℕ) (A : Table) (next : ℕ → Bool) : ℕ → ℕ → Bool :=
  List.rec (motive := fun _ => ℕ → ℕ → Bool) (fun _ S => next S)
    (fun X _ r i S => force (Nat.add S (g i X)) fun S' => force (Nat.succ i) fun j => r j S') A

theorem exists_of_collect {g : ℕ → Cell → ℕ} {A : Table} {next : ℕ → Bool} : ∀ {i S : ℕ},
    collect g A next i S = true → ∃ S', next S' = true := by
  induction A with
  | nil => exact fun {i S} h => ⟨S, h⟩
  | cons X A ih =>
    intro i S h
    change (force (Nat.add S (g i X)) fun S' => force (Nat.succ i) fun j =>
      collect g A next j S') = true at h
    rw [force_eq, force_eq] at h
    exact ih h

/-- The number of the permutation with a code. -/
def codeTable : ℕ :=
  ofRows [
    0x80018000000000000000000000000000000000, 0x4000000000080000002800000000,
    0x1c00300000000000000, 0x900000020000000b000000000050000,
    0xf00000000007000000180000006800000000, 0x110020000000000000000000000,
    0x150000005000000000024004c0000000, 0x17002c0]

/-- A face with the number `p` and the face across it: names are the smaller of the two numbers. -/
def faceOf (p a z : ℕ) : ℕ :=
  force (Nat.mod z 256) fun c => force (digit c a) fun b =>
  force (Nat.add (Nat.mul 4 (Nat.div z 256)) b) fun q => Bool.rec (motive := fun _ => ℕ)
    (Nat.add (Nat.mul 32 q) (quotient (Nat.mod (Nat.shiftRight codeTable (Nat.mul 5 c)) 32)
      (Nat.add (Nat.mul 6 b) 5)))
    (Nat.add (Nat.mul 32 p) (Nat.add (Nat.mul 6 a) 5)) (Nat.ble p q)

/-- The tetrahedron of a cell in its slot. -/
def cellOf (i : ℕ) (X : Cell) : ℕ :=
  force (Nat.mul 4 i) fun p => Nat.shiftLeft (tetra (faceOf p 0 X.face₀)
    (faceOf (Nat.add p 1) 1 X.face₁) (faceOf (Nat.add p 2) 2 X.face₂)
    (faceOf (Nat.add p 3) 3 X.face₃) X.ideal) (Nat.mul 120 i)

/-- The numbers of two glued faces, at the place of their name. -/
def pairOf (p a z : ℕ) : ℕ :=
  force (Nat.add (Nat.mul 4 (Nat.div z 256)) (digit (Nat.mod z 256) a)) fun q =>
  Bool.rec (motive := fun _ => ℕ) 0
    (Nat.shiftLeft (Nat.add p (Nat.mul 65536 q)) (Nat.mul 32 p)) (Nat.ble p q)

/-- The pairs of faces of a cell. -/
def pairsOf (i : ℕ) (X : Cell) : ℕ :=
  force (Nat.mul 4 i) fun p => Nat.add (Nat.add (pairOf p 0 X.face₀)
    (pairOf (Nat.add p 1) 1 X.face₁)) (Nat.add (pairOf (Nat.add p 2) 2 X.face₂)
    (pairOf (Nat.add p 3) 3 X.face₃))

/-- The moves lead from a table to another, whose tetrahedra are found at given places. -/
def checkFlips (A B : Table) (ms : List Flip) (places : List ℕ) : Bool :=
  force A.length fun n => Nat.ble 1 n && Nat.ble 1 B.length && Nat.beq places.length B.length &&
    collect cellOf A (fun S => collect pairsOf A (fun W => clears (upTo 0 n) S &&
      force (Nat.mul 4 n) fun N => checkNames S W N (upTo 0 n) && checkTable S (fun i => i) n A 0 &&
        run (fun S' => clears places S' && checkTable S' (look places) B.length B 0)
          ms S N) 0 0) 0 0

/-- **A checked list of flips** gives a homeomorphism of the glued spaces of two tables. -/
theorem nonempty_homeomorph_of_checkFlips {A B : Table} {ms : List Flip} {places : List ℕ}
    (h : checkFlips A B ms places = true) : Nonempty (Space A ≃ₜ Space B) := by
  simp only [checkFlips, force_eq, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at h
  obtain ⟨⟨⟨hA, hB⟩, hlen⟩, h⟩ := h
  obtain ⟨S, h⟩ := exists_of_collect h
  obtain ⟨W, h⟩ := exists_of_collect h
  simp only [Bool.and_eq_true] at h
  obtain ⟨hS, ⟨hW, hSA⟩, h⟩ := h
  have hf := isNamed_of_checks hS hW
  obtain ⟨S', N', h, hf', ⟨e⟩⟩ := exists_of_run hf h
  rw [Bool.and_eq_true] at h
  have hup : ∀ m a, (upTo a m).length = m ∧ ∀ (i : ℕ) (hi : i < (upTo a m).length),
      (upTo a m)[i] = a + i := by
    intro m
    induction m with
    | zero => exact fun a => ⟨rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
    | succ m ih =>
      refine fun a => ⟨congrArg Nat.succ (ih (Nat.succ a)).1, fun i hi => ?_⟩
      cases i with
      | zero => rfl
      | succ i =>
        exact ((ih (Nat.succ a)).2 i (Nat.lt_of_succ_lt_succ hi)).trans
          (Nat.succ_add_eq_add_succ a i)
  obtain ⟨e₁⟩ := (isTable_of_checks hSA hS hA (hup _ 0).1 fun i hi =>
    ((hup _ 0).2 i hi).trans (Nat.zero_add i)).nonempty_homeomorph hf
  obtain ⟨e₂⟩ := (isTable_of_checks h.2 h.1 hB hlen fun i hi => by
    rw [look_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
      Option.getD_some]).nonempty_homeomorph hf'
  exact ⟨e₁.trans (e.trans e₂.symm)⟩

end FurtherProofs.HaydenSundberg.NamedTetra

end
