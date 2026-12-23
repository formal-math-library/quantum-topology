/-
Flips of tetrahedra with named faces, as computed.
-/
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.NamedFaces.Numbers

/-!
# Flips

Two tetrahedra with a common face become three round an edge, three round an edge become two, and
four round a vertex become one.  Each flip looks only at the slots that take part.

## Main definitions

* `FurtherProofs.HaydenSundberg.NamedTetra.cut`, `FurtherProofs.HaydenSundberg.NamedTetra.join`
* `FurtherProofs.HaydenSundberg.NamedTetra.merge`

## Main results

* `FurtherProofs.HaydenSundberg.NamedTetra.exists_of_cut`
* `FurtherProofs.HaydenSundberg.NamedTetra.exists_of_join`
* `FurtherProofs.HaydenSundberg.NamedTetra.exists_of_merge`
-/

noncomputable section

open Set Topology

namespace FurtherProofs.HaydenSundberg.NamedTetra

open VolumeConjecture.Expansion.TableKernel (force force_eq lane bitTo bitTo_eq)
open Canon.GluedTetrahedra (testBit_maskSum)

/-! ### Ideal corners -/

/-- The ideal corners, moved back by `p`. -/
def ideals (X p : ℕ) : ℕ := force (lane X 4) fun m =>
  Nat.add (bitTo m (image p 0) 1) (Nat.add (bitTo m (image p 1) 2)
    (Nat.add (bitTo m (image p 2) 4) (bitTo m (image p 3) 8)))

theorem ideals_eq {p : ℕ} (hp : p < 32) (X : ℕ) : ideals X p = ([0, 1, 2, 3].map fun a : Fin 4 =>
    if (ofNat X).ideal (turn p a) then 2 ^ a.val else 0).sum := by
  have h : ∀ t : Fin 4, image p t = (turn p t : ℕ) := image_eq p hp
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at h0 h1 h2
  change image p 3 = _ at h3
  simp only [ideals, force_eq, h0, h1, h2, h3, bitTo_eq]
  rfl

theorem testBit_ideals {p : ℕ} (hp : p < 32) (X : ℕ) (a : Fin 4) :
    (ideals X p).testBit a = (ofNat X).ideal (turn p a) := by
  rw [ideals_eq hp]
  exact testBit_maskSum (fun b => (ofNat X).ideal (turn p b)) a

theorem ideals_lt {p : ℕ} (hp : p < 32) (X : ℕ) : ideals X p < 16 := by
  rw [ideals_eq hp]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  split_ifs <;> simp

/-- The number with the bits `v` and `4` exchanged. -/
def swapBit (v m : ℕ) : ℕ :=
  force (Nat.land (Nat.xor (Nat.shiftRight m v) (Nat.shiftRight m 4)) 1) fun d =>
    Nat.xor m (Nat.add (Nat.shiftLeft d v) (Nat.shiftLeft d 4))

theorem testBit_swapBit : ∀ m < 16, ∀ v : Fin 5, (∀ a : Fin 4,
    (swapBit v m).testBit (vertex v a) = m.testBit a) ∧ (swapBit v m).testBit v = false ∧
      swapBit v m < 32 := by decide +kernel

theorem testBit_land_swapBit : ∀ m < 32, ∀ (v : Fin 5) (a : Fin 4),
    (Nat.land (swapBit v m) 15).testBit a = m.testBit (vertex v a) := by decide +kernel

theorem testBit_vertex {r : ℕ} (hr : r < 32) (X : ℕ) (v : Fin 5) (a : Fin 4) :
    (swapBit v (ideals X r)).testBit (vertex v a) = (ofNat X).ideal (turn r a) := by
  rw [(testBit_swapBit _ (ideals_lt hr X) v).1 a, testBit_ideals hr]

theorem exists_of_testBit {r X : ℕ} (hr : r < 32) {v u : Fin 5}
    (h : (swapBit v (ideals X r)).testBit u = true) :
    ∃ a, vertex v a = u ∧ (ofNat X).ideal (turn r a) := by
  have hv : ∀ v u : Fin 5, u ≠ v → ∃ a, vertex v a = u := by decide
  obtain ⟨a, rfl⟩ := hv v u fun e => by
    rw [e, (testBit_swapBit _ (ideals_lt hr X) v).2.1] at h
    exact Bool.false_ne_true h
  exact ⟨a, rfl, by rwa [testBit_vertex hr] at h⟩

theorem land_lt (m : ℕ) : Nat.land m 15 < 16 := Nat.lt_succ_of_le Nat.and_le_right

/-! ### Faces of tetrahedra -/

theorem turn_face_last {S N i X p : ℕ} (hf : IsNamed (slots S) N) (hX : slot S i = X) (h0 : X ≠ 0)
    (hp : p < 32) (a : Fin 4) : turn (face X p a % 32) 3 = a := by
  rw [turn_face hp, Equiv.Perm.mul_apply, hf.last i _ (slots_eq hX h0)]
  exact (turn p).symm_apply_apply a

theorem relabel_last {p z : ℕ} (hp : p < 32) {a b : Fin 4} (hz : turn (z % 32) 3 = a)
    (hb : turn p b = a) : turn (relabel p z % 32) 3 = b := by
  rw [turn_relabel hp, Equiv.Perm.mul_apply, hz, ← hb]
  exact (turn p).symm_apply_apply b

/-- Codes of one face. -/
theorem four_of_eq {z z' : ℕ} (h : z = z') :
    z / 32 = z' / 32 ∧ turn (z % 32) = turn (z' % 32) := by
  subst h
  exact ⟨rfl, rfl⟩

theorem swap_of_relabel {p z z' : ℕ} {v w : Fin 4} (h : z' = relabel p z) (hp : p < 32)
    (ht : turn p = Equiv.swap v w) :
    z' / 32 = z / 32 ∧ turn (z' % 32) = Equiv.swap v w * turn (z % 32) := by
  rw [h, relabel_div, turn_relabel hp, ht, Equiv.swap_inv]
  exact ⟨rfl, rfl⟩

theorem swap_of_relabel' {p z z' : ℕ} {v w : Fin 4} (h : z' = relabel p z) (hp : p < 32)
    (ht : turn p = Equiv.swap v w) :
    z / 32 = z' / 32 ∧ turn (z % 32) = Equiv.swap v w * turn (z' % 32) := by
  obtain ⟨h1, h2⟩ := swap_of_relabel h hp ht
  rw [h1, h2, ← mul_assoc, Equiv.swap_mul_self, one_mul]
  exact ⟨rfl, rfl⟩

theorem swap_of_new {N z z' c c' : ℕ} {v w : Fin 4} (h : z = 32 * N + c) (h' : z' = 32 * N + c')
    (hc : c / 32 = c' / 32) (ht : turn (c % 32) = Equiv.swap v w * turn (c' % 32)) :
    z / 32 = z' / 32 ∧ turn (z % 32) = Equiv.swap v w * turn (z' % 32) := by
  rw [h, h', Nat.mul_add_div (by norm_num), Nat.mul_add_div (by norm_num), Nat.mul_add_mod,
    Nat.mul_add_mod, hc, ht]
  exact ⟨rfl, rfl⟩

theorem forall_lt_four {P : Fin 4 → Fin 4 → Prop} (h01 : P 0 1) (h02 : P 0 2) (h03 : P 0 3)
    (h12 : P 1 2) (h13 : P 1 3) (h23 : P 2 3) (v w : Fin 4) (h : v < w) : P v w := by
  fin_cases v <;> fin_cases w <;> first | assumption | exact absurd h (by decide)

theorem forall_two {G : Fin 5 → Prop} (h3 : G 3) (h4 : G 4) :
    ∀ v ∈ ({3, 4} : Finset (Fin 5)), G v := by
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
  exact ⟨h3, h4⟩

theorem forall_three {G : Fin 5 → Prop} (h0 : G 0) (h1 : G 1) (h2 : G 2) :
    ∀ v ∈ ({0, 1, 2} : Finset (Fin 5)), G v := by
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
  exact ⟨h0, h1, h2⟩

/-! ### The moves -/

theorem forall_four {G : Fin 4 → Prop} (h0 : G 0) (h1 : G 1) (h2 : G 2) (h3 : G 3) (a : Fin 4) :
    G a := by
  fin_cases a
  exacts [h0, h1, h2, h3]

theorem injOn_two {s : Fin 5 → ℕ} (h : s 3 ≠ s 4) : Set.InjOn s ({3, 4} : Finset (Fin 5)) :=
  forall_two (G := fun v => ∀ ⦃w⦄, w ∈ ({3, 4} : Finset (Fin 5)) → s v = s w → v = w)
    (forall_two (fun _ => rfl) fun e => absurd e h)
    (forall_two (fun e => absurd e.symm h) fun _ => rfl)

theorem injOn_three {s : Fin 5 → ℕ} (h : s 0 ≠ s 1) (h' : s 0 ≠ s 2) (h'' : s 1 ≠ s 2) :
    Set.InjOn s ({0, 1, 2} : Finset (Fin 5)) :=
  forall_three (G := fun v => ∀ ⦃w⦄, w ∈ ({0, 1, 2} : Finset (Fin 5)) → s v = s w → v = w)
    (forall_three (fun _ => rfl) (fun e => absurd e h) fun e => absurd e h')
    (forall_three (fun e => absurd e.symm h) (fun _ => rfl) fun e => absurd e h'')
    (forall_three (fun e => absurd e.symm h') (fun e => absurd e.symm h'') fun _ => rfl)

theorem turn_new {N z c : ℕ} (h : z = 32 * N + c) {a : Fin 4} (hc : turn (c % 32) 3 = a) :
    turn (z % 32) 3 = a := by
  rw [h, Nat.mul_add_mod, hc]

theorem div_new {N N' z c e : ℕ} (h : z = 32 * N + c) (hc : c / 32 = e) (he : N + e < N') :
    z / 32 = N + e ∧ N + e < N' := by
  rw [h, Nat.mul_add_div (by norm_num), hc]
  exact ⟨rfl, he⟩

theorem testBit_lor_left {m m' b : ℕ} (h : m.testBit b = true) :
    (Nat.lor m m').testBit b = true := by
  show (m ||| m').testBit b = true
  rw [Nat.testBit_or, h, Bool.true_or]

theorem testBit_lor_right {m m' b : ℕ} (h : m'.testBit b = true) :
    (Nat.lor m m').testBit b = true := by
  show (m ||| m').testBit b = true
  rw [Nat.testBit_or, h, Bool.or_true]

theorem of_testBit_lor {m m' b : ℕ} (h : (Nat.lor m m').testBit b = true) :
    m.testBit b = true ∨ m'.testBit b = true :=
  Bool.or_eq_true_iff.1 ((Nat.testBit_or m m' b).symm.trans h)

theorem ideal_tetra {X m : ℕ} {v : Fin 5} (h : lane X 4 = Nat.land (swapBit v m) 15) (hm : m < 32)
    (a : Fin 4) : (ofNat X).ideal a = m.testBit (vertex v a) :=
  (congrArg (fun m => m.testBit a) h).trans (testBit_land_swapBit m hm v a)

/-- The numbers of the three common faces round an edge. -/
def round : Fin 5 → Fin 4 → ℕ :=
  ![![0, 2, 1, 0], ![2, 0, 0, 0], ![1, 0, 0, 0], 0, 0]

theorem round_eq : ∀ v ∈ ({0, 1, 2} : Finset (Fin 5)), ∀ a,
    vertex v a ∈ ({0, 1, 2} : Finset (Fin 5)) → ∀ w ∈ ({0, 1, 2} : Finset (Fin 5)), ∀ b,
    vertex w b ∈ ({0, 1, 2} : Finset (Fin 5)) → round w b = round v a →
      (w = v ∧ b = a) ∨ (w = vertex v a ∧ vertex w b = v) := by
  decide +kernel

/-- Two tetrahedra with a common face become three round the edge that joins the opposite
corners. -/
def cut (S N i j k p q : ℕ) (next : ℕ → ℕ → Bool) : Bool :=
  force (slot S i) fun X => force (slot S j) fun Y =>
    Nat.ble p 31 && Nat.ble q 31 && Nat.ble N 500000 && Nat.ble 1 X && Nat.ble 1 Y &&
    Nat.beq (slot S k) 0 && !Nat.beq i j && Nat.beq (face X p 3) (face Y q 3) &&
    force (Nat.lor (swapBit 4 (ideals X p)) (swapBit 3 (ideals Y q))) fun m =>
    force (Nat.mul 32 N) fun n =>
    force (change (change (change S
      i (Nat.xor X (tetra (face X p 0) (Nat.add n 75) (Nat.add n 49) (relabel 5 (face Y q 0))
        (Nat.land (swapBit 0 m) 15))))
      j (Nat.xor Y (tetra (Nat.add n 68) (face X p 1) (Nat.add n 17) (relabel 11 (face Y q 1))
        (Nat.land (swapBit 1 m) 15))))
      k (tetra (Nat.add n 33) (Nat.add n 9) (face X p 2) (relabel 17 (face Y q 2))
        (Nat.land (swapBit 2 m) 15))) fun S' => next S' (Nat.add N 3)

theorem exists_of_cut {S N i j k p q : ℕ} {next : ℕ → ℕ → Bool} (hf : IsNamed (slots S) N)
    (h : cut S N i j k p q next = true) : ∃ S' N', next S' N' = true ∧ IsNamed (slots S') N' ∧
      Nonempty (space (slots S) ≃ₜ space (slots S')) := by
  simp only [cut, force_eq, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, Bool.not_eq_true',
    ← Bool.not_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hp, hq⟩, hN⟩, hX⟩, hY⟩, hk⟩, hij⟩, h3⟩, h⟩ := h
  refine ⟨_, _, h, ?_⟩
  clear h
  set X := slot S i with hXdef
  set Y := slot S j with hYdef
  set m := Nat.lor (swapBit 4 (ideals X p)) (swapBit 3 (ideals Y q)) with hm
  have hn : ∀ c < 100, Nat.add (Nat.mul 32 N) c = 32 * N + c ∧ 32 * N + c < 2 ^ 24 :=
    fun c hc => ⟨rfl, by norm_num; omega⟩
  have hij' : i ≠ j := fun e => hij (Nat.beq_eq.symm ▸ e)
  have hki : k ≠ i := fun e => by rw [e, ← hXdef] at hk; omega
  have hkj : k ≠ j := fun e => by rw [e, ← hYdef] at hk; omega
  have hp' : p < 32 := by omega
  have hq' : q < 32 := by omega
  rw [(hn 75 (by norm_num)).1, (hn 49 (by norm_num)).1, (hn 68 (by norm_num)).1,
    (hn 17 (by norm_num)).1, (hn 33 (by norm_num)).1, (hn 9 (by norm_num)).1]
  obtain ⟨a0, a1, a2, a3, a4, a5⟩ := lane_tetra (face_lt X p 0) (hn 75 (by norm_num)).2
    (hn 49 (by norm_num)).2 (relabel_lt (p := 5) (face_lt Y q 0)) (land_lt (swapBit 0 m))
  obtain ⟨b0, b1, b2, b3, b4, b5⟩ := lane_tetra (hn 68 (by norm_num)).2 (face_lt X p 1)
    (hn 17 (by norm_num)).2 (relabel_lt (p := 11) (face_lt Y q 1)) (land_lt (swapBit 1 m))
  obtain ⟨c0, c1, c2, c3, c4, c5⟩ := lane_tetra (hn 33 (by norm_num)).2 (hn 9 (by norm_num)).2
    (face_lt X p 2) (relabel_lt (p := 17) (face_lt Y q 2)) (land_lt (swapBit 2 m))
  set A := tetra (face X p 0) (32 * N + 75) (32 * N + 49) (relabel 5 (face Y q 0))
    (Nat.land (swapBit 0 m) 15)
  set B := tetra (32 * N + 68) (face X p 1) (32 * N + 17) (relabel 11 (face Y q 1))
    (Nat.land (swapBit 1 m) 15)
  set C := tetra (32 * N + 33) (32 * N + 9) (face X p 2) (relabel 17 (face Y q 2))
    (Nat.land (swapBit 2 m) 15)
  have e1 : slot (change S i (Nat.xor X A)) = _ := slot_exchange hXdef.symm a5
  have e2 := slot_exchange (S := change S i (Nat.xor X A)) (i := j)
    (by rw [e1, Function.update_of_ne hij'.symm]) b5
  rw [e1] at e2
  have hslot := slot_fill (S := change (change S i (Nat.xor X A)) j (Nat.xor Y B)) (i := k)
    (by rw [e2, Function.update_of_ne hkj, Function.update_of_ne hki, hk]) c5
  rw [e2] at hslot
  clear_value A B C
  have hm' : m < 32 := Nat.or_lt_two_pow (n := 5) (testBit_swapBit _ (ideals_lt hp' X) 4).2.2
    (testBit_swapBit _ (ideals_lt hq' Y) 3).2.2
  have hX0 : X ≠ 0 := by omega
  have hY0 : Y ≠ 0 := by omega
  have hlX := turn_face_last hf hXdef.symm hX0 hp'
  have hlY := turn_face_last hf hYdef.symm hY0 hq'
  refine IsStep.sound (P := {3, 4}) (Q := {0, 1, 2}) (s := ![i, j, k, j, i]) (X := ![A, B, C, Y, X])
    (r := ![23, 23, 23, q, p]) (n := ![fun a => lane A a, fun a => lane B a, fun a => lane C a,
      fun a => face Y q a, fun a => face X p a])
    (c := round) (m := m) ?_ hf
  have hl : ∀ (Z : ℕ) (a : Fin 4), lane Z a = lane Z a := fun _ _ => rfl
  have hg : ∀ (Z p : ℕ) (a : Fin 4), face Z p a = face Z p a := fun _ _ _ => rfl
  refine ⟨by decide, by decide, by decide, Nat.le_add_right N 3, forall_two hq' hp',
    forall_three rfl rfl rfl, forall_two hY0 hX0, forall_two rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_,
    forall_two (hg Y q) (hg X p), forall_three (hl A) (hl B) (hl C),
    ?_, ?_, ?_, ?_, round_eq, ?_, ?_, ?_⟩
  · rw [hslot]
    exact forall_three (by simp [hki.symm, hij']) (by simp [hkj.symm]) (by simp)
  · exact injOn_two hij'.symm
  · exact injOn_three hij' hki.symm hkj.symm
  · intro t ht
    rw [hslot]
    exact (Function.update_of_ne (ht 2).symm _ _).trans
      ((Function.update_of_ne (ht 1).symm _ _).trans (Function.update_of_ne (ht 0).symm _ _))
  · exact forall_two (fun h => absurd rfl (h 1 (by decide))) fun h => absurd rfl (h 0 (by decide))
  · exact forall_three (fun h => absurd rfl (h 4 (by decide)))
      (fun h => absurd rfl (h 3 (by decide))) fun _ => hk
  · refine forall_three (forall_four ?_ (turn_new a1 (by decide)) (turn_new a2 (by decide)) ?_)
      (forall_four (turn_new b0 (by decide)) ?_ (turn_new b2 (by decide)) ?_)
      (forall_four (turn_new c0 (by decide)) (turn_new c1 (by decide)) ?_ ?_)
    · exact (congrArg (fun z => turn (z % 32) 3) a0).trans (hlX 0)
    · exact (congrArg (fun z => turn (z % 32) 3) a3).trans
        (relabel_last (by norm_num) (hlY 0) (by decide))
    · exact (congrArg (fun z => turn (z % 32) 3) b1).trans (hlX 1)
    · exact (congrArg (fun z => turn (z % 32) 3) b3).trans
        (relabel_last (by norm_num) (hlY 1) (by decide))
    · exact (congrArg (fun z => turn (z % 32) 3) c2).trans (hlX 2)
    · exact (congrArg (fun z => turn (z % 32) 3) c3).trans
        (relabel_last (by norm_num) (hlY 2) (by decide))
  · exact forall_four (four_of_eq a0) (four_of_eq b1) (four_of_eq c2) (four_of_eq h3.symm)
  · exact forall_lt_four (swap_of_new b0 a1 (by decide) (by decide))
      (swap_of_new c0 a2 (by decide) (by decide)) (swap_of_relabel' a3 (by norm_num) (by decide))
      (swap_of_new c1 b2 (by decide) (by decide)) (swap_of_relabel' b3 (by norm_num) (by decide))
      (swap_of_relabel' c3 (by norm_num) (by decide))
  · have h0 : N + 0 < N + 3 := by omega
    have h1 : N + 1 < N + 3 := by omega
    have h2 : N + 2 < N + 3 := by omega
    exact forall_three
      (forall_four (fun h => absurd h (by decide)) (fun _ => div_new a1 (by decide) h2)
        (fun _ => div_new a2 (by decide) h1) fun h => absurd h (by decide))
      (forall_four (fun _ => div_new b0 (by decide) h2) (fun h => absurd h (by decide))
        (fun _ => div_new b2 (by decide) h0) fun h => absurd h (by decide))
      (forall_four (fun _ => div_new c0 (by decide) h1) (fun _ => div_new c1 (by decide) h0)
        (fun h => absurd h (by decide)) fun h => absurd h (by decide))
  · refine forall_two (fun a h => ?_) fun a h => ?_
    · rw [hm]
      exact testBit_lor_right ((testBit_vertex hq' Y 3 a).trans h)
    · rw [hm]
      exact testBit_lor_left ((testBit_vertex hp' X 4 a).trans h)
  · refine fun u hu => ⟨(by decide : ∀ u, ∃ w ∈ ({0, 1, 2} : Finset (Fin 5)), w ≠ u) u, ?_⟩
    rcases of_testBit_lor hu with hu | hu
    exacts [⟨4, by decide, exists_of_testBit hp' hu⟩, ⟨3, by decide, exists_of_testBit hq' hu⟩]
  · exact forall_three (ideal_tetra a4 hm') (ideal_tetra b4 hm') (ideal_tetra c4 hm')

/-- Three tetrahedra round an edge become two with a common face. -/
def join (S N i j k p q r : ℕ) (next : ℕ → ℕ → Bool) : Bool :=
  force (slot S i) fun X => force (slot S j) fun Y => force (slot S k) fun Z =>
    Nat.ble p 31 && Nat.ble q 31 && Nat.ble r 31 && Nat.ble N 500000 && Nat.ble 1 X &&
    Nat.ble 1 Y && Nat.ble 1 Z && !Nat.beq i j && !Nat.beq i k && !Nat.beq j k &&
    Nat.beq (face Y q 0) (relabel 22 (face X p 1)) &&
    Nat.beq (face Z r 0) (relabel 19 (face X p 2)) &&
    Nat.beq (face Z r 1) (relabel 21 (face Y q 2)) &&
    force (Nat.lor (swapBit 0 (ideals X p)) (Nat.lor (swapBit 1 (ideals Y q))
      (swapBit 2 (ideals Z r)))) fun m =>
    force (Nat.add (Nat.mul 32 N) 23) fun n =>
    force (change (change (change S
      i (Nat.xor X (tetra (relabel 5 (face X p 3)) (relabel 11 (face Y q 3))
        (relabel 17 (face Z r 3)) n (Nat.land (swapBit 3 m) 15))))
      j (Nat.xor Y (tetra (face X p 0) (face Y q 1) (face Z r 2) n (Nat.land (swapBit 4 m) 15))))
      k Z) fun S' => next S' (Nat.add N 1)

theorem exists_of_join {S N i j k p q r : ℕ} {next : ℕ → ℕ → Bool} (hf : IsNamed (slots S) N)
    (h : join S N i j k p q r next = true) : ∃ S' N', next S' N' = true ∧ IsNamed (slots S') N' ∧
      Nonempty (space (slots S) ≃ₜ space (slots S')) := by
  simp only [join, force_eq, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, Bool.not_eq_true',
    ← Bool.not_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp, hq⟩, hr⟩, hN⟩, hX⟩, hY⟩, hZ⟩, hij⟩, hik⟩, hjk⟩, h01⟩, h02⟩, h12⟩, h⟩ := h
  refine ⟨_, _, h, ?_⟩
  clear h
  set X := slot S i with hXdef
  set Y := slot S j with hYdef
  set Z := slot S k with hZdef
  set m := Nat.lor (swapBit 0 (ideals X p)) (Nat.lor (swapBit 1 (ideals Y q))
    (swapBit 2 (ideals Z r))) with hm
  have hn : Nat.add (Nat.mul 32 N) 23 = 32 * N + 23 := rfl
  have hn' : 32 * N + 23 < 2 ^ 24 := by norm_num; omega
  have hij' : i ≠ j := fun e => hij (Nat.beq_eq.symm ▸ e)
  have hik' : i ≠ k := fun e => hik (Nat.beq_eq.symm ▸ e)
  have hjk' : j ≠ k := fun e => hjk (Nat.beq_eq.symm ▸ e)
  have hp' : p < 32 := by omega
  have hq' : q < 32 := by omega
  have hr' : r < 32 := by omega
  rw [hn]
  obtain ⟨a0, a1, a2, a3, a4, a5⟩ := lane_tetra (relabel_lt (p := 5) (face_lt X p 3))
    (relabel_lt (p := 11) (face_lt Y q 3)) (relabel_lt (p := 17) (face_lt Z r 3)) hn'
    (land_lt (swapBit 3 m))
  obtain ⟨b0, b1, b2, b3, b4, b5⟩ := lane_tetra (face_lt X p 0) (face_lt Y q 1) (face_lt Z r 2) hn'
    (land_lt (swapBit 4 m))
  set A := tetra (relabel 5 (face X p 3)) (relabel 11 (face Y q 3)) (relabel 17 (face Z r 3))
    (32 * N + 23) (Nat.land (swapBit 3 m) 15)
  set B := tetra (face X p 0) (face Y q 1) (face Z r 2) (32 * N + 23) (Nat.land (swapBit 4 m) 15)
  have e1 : slot (change S i (Nat.xor X A)) = _ := slot_exchange hXdef.symm a5
  have e2 := slot_exchange (S := change S i (Nat.xor X A)) (i := j)
    (by rw [e1, Function.update_of_ne hij'.symm]) b5
  rw [e1] at e2
  have hslot := slot_clear (S := change (change S i (Nat.xor X A)) j (Nat.xor Y B)) (i := k)
    (X := Z) (by rw [e2, Function.update_of_ne hjk'.symm, Function.update_of_ne hik'.symm])
  rw [e2] at hslot
  clear_value A B
  have hm' : m < 32 := Nat.or_lt_two_pow (n := 5) (testBit_swapBit _ (ideals_lt hp' X) 0).2.2
    (Nat.or_lt_two_pow (n := 5) (testBit_swapBit _ (ideals_lt hq' Y) 1).2.2
      (testBit_swapBit _ (ideals_lt hr' Z) 2).2.2)
  have hX0 : X ≠ 0 := by omega
  have hY0 : Y ≠ 0 := by omega
  have hZ0 : Z ≠ 0 := by omega
  have hlX := turn_face_last hf hXdef.symm hX0 hp'
  have hlY := turn_face_last hf hYdef.symm hY0 hq'
  have hlZ := turn_face_last hf hZdef.symm hZ0 hr'
  refine IsStep.sound (P := {0, 1, 2}) (Q := {3, 4}) (s := ![i, j, k, i, j]) (X := ![X, Y, Z, A, B])
    (r := ![p, q, r, 23, 23]) (n := ![fun a => face X p a, fun a => face Y q a,
      fun a => face Z r a, fun a => lane A a, fun a => lane B a])
    (c := 0) (m := m) ?_ hf
  have hl : ∀ (Z : ℕ) (a : Fin 4), lane Z a = lane Z a := fun _ _ => rfl
  have hg : ∀ (Z p : ℕ) (a : Fin 4), face Z p a = face Z p a := fun _ _ _ => rfl
  refine ⟨by decide, by decide, by decide, Nat.le_add_right N 1, forall_three hp' hq' hr',
    forall_two rfl rfl, forall_three hX0 hY0 hZ0, forall_three rfl rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_,
    forall_three (hg X p) (hg Y q) (hg Z r), forall_two (hl A) (hl B),
    ?_, ?_, ?_, ?_, by decide +kernel, ?_, ?_, ?_⟩
  · rw [hslot]
    exact forall_two (by simp [hik', hij']) (by simp [hjk'])
  · exact injOn_three hij' hik' hjk'
  · exact injOn_two hij'
  · intro t ht
    rw [hslot]
    exact (Function.update_of_ne (ht 2).symm _ _).trans
      ((Function.update_of_ne (ht 1).symm _ _).trans (Function.update_of_ne (ht 0).symm _ _))
  · refine forall_three (fun h => absurd rfl (h 3 (by decide)))
      (fun h => absurd rfl (h 4 (by decide))) fun _ => ?_
    rw [hslot]
    exact Function.update_self _ _ _
  · exact forall_two (fun h => absurd rfl (h 0 (by decide))) fun h => absurd rfl (h 1 (by decide))
  · refine forall_two (forall_four ?_ ?_ ?_ (turn_new a3 (by decide)))
      (forall_four ?_ ?_ ?_ (turn_new b3 (by decide)))
    · exact (congrArg (fun z => turn (z % 32) 3) a0).trans
        (relabel_last (by norm_num) (hlX 3) (by decide))
    · exact (congrArg (fun z => turn (z % 32) 3) a1).trans
        (relabel_last (by norm_num) (hlY 3) (by decide))
    · exact (congrArg (fun z => turn (z % 32) 3) a2).trans
        (relabel_last (by norm_num) (hlZ 3) (by decide))
    · exact (congrArg (fun z => turn (z % 32) 3) b0).trans (hlX 0)
    · exact (congrArg (fun z => turn (z % 32) 3) b1).trans (hlY 1)
    · exact (congrArg (fun z => turn (z % 32) 3) b2).trans (hlZ 2)
  · exact forall_four (four_of_eq b0.symm) (four_of_eq b1.symm) (four_of_eq b2.symm)
      (four_of_eq (a3.trans b3.symm))
  · exact forall_lt_four (swap_of_relabel h01 (by norm_num) (by decide))
      (swap_of_relabel h02 (by norm_num) (by decide)) (swap_of_relabel a0 (by norm_num) (by decide))
      (swap_of_relabel h12 (by norm_num) (by decide)) (swap_of_relabel a1 (by norm_num) (by decide))
      (swap_of_relabel a2 (by norm_num) (by decide))
  · have h0 : N + 0 < N + 1 := by omega
    exact forall_two (forall_four (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
        (fun h => absurd h (by decide)) fun _ => div_new a3 (by decide) h0)
      (forall_four (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
        (fun h => absurd h (by decide)) fun _ => div_new b3 (by decide) h0)
  · refine forall_three (fun a h => ?_) (fun a h => ?_) fun a h => ?_
    · rw [hm]
      exact testBit_lor_left ((testBit_vertex hp' X 0 a).trans h)
    · rw [hm]
      exact testBit_lor_right (testBit_lor_left ((testBit_vertex hq' Y 1 a).trans h))
    · rw [hm]
      exact testBit_lor_right (testBit_lor_right ((testBit_vertex hr' Z 2 a).trans h))
  · refine fun u hu => ⟨(by decide : ∀ u, ∃ w ∈ ({3, 4} : Finset (Fin 5)), w ≠ u) u, ?_⟩
    rcases of_testBit_lor hu with hu | hu
    · exact ⟨0, by decide, exists_of_testBit hp' hu⟩
    rcases of_testBit_lor hu with hu | hu
    exacts [⟨1, by decide, exists_of_testBit hq' hu⟩, ⟨2, by decide, exists_of_testBit hr' hu⟩]
  · exact forall_two (ideal_tetra a4 hm') (ideal_tetra b4 hm')

theorem forall_one {G : Fin 5 → Prop} (h4 : G 4) : ∀ v ∈ ({4} : Finset (Fin 5)), G v := by
  simpa only [Finset.mem_singleton, forall_eq] using h4

theorem forall_others {G : Fin 5 → Prop} (h0 : G 0) (h1 : G 1) (h2 : G 2) (h3 : G 3) :
    ∀ v ∈ ({0, 1, 2, 3} : Finset (Fin 5)), G v := by
  simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
  exact ⟨h0, h1, h2, h3⟩

theorem injOn_others {s : Fin 5 → ℕ} (h01 : s 0 ≠ s 1) (h02 : s 0 ≠ s 2) (h03 : s 0 ≠ s 3)
    (h12 : s 1 ≠ s 2) (h13 : s 1 ≠ s 3) (h23 : s 2 ≠ s 3) :
    Set.InjOn s ({0, 1, 2, 3} : Finset (Fin 5)) :=
  forall_others (G := fun v => ∀ ⦃w⦄, w ∈ ({0, 1, 2, 3} : Finset (Fin 5)) → s v = s w → v = w)
    (forall_others (fun _ => rfl) (fun e => absurd e h01) (fun e => absurd e h02)
      fun e => absurd e h03)
    (forall_others (fun e => absurd e.symm h01) (fun _ => rfl) (fun e => absurd e h12)
      fun e => absurd e h13)
    (forall_others (fun e => absurd e.symm h02) (fun e => absurd e.symm h12) (fun _ => rfl)
      fun e => absurd e h23)
    (forall_others (fun e => absurd e.symm h03) (fun e => absurd e.symm h13)
      (fun e => absurd e.symm h23) fun _ => rfl)

/-- Four tetrahedra round a vertex become one. -/
def merge (S N i j k l p q r t : ℕ) (next : ℕ → ℕ → Bool) : Bool :=
  force (slot S i) fun X => force (slot S j) fun Y => force (slot S k) fun Z =>
    force (slot S l) fun W =>
    Nat.ble p 31 && Nat.ble q 31 && Nat.ble r 31 && Nat.ble t 31 && Nat.ble 1 X &&
    Nat.ble 1 Y && Nat.ble 1 Z && Nat.ble 1 W && !Nat.beq i j && !Nat.beq i k && !Nat.beq i l &&
    !Nat.beq j k && !Nat.beq j l && !Nat.beq k l &&
    Nat.beq (face Y q 0) (relabel 22 (face X p 1)) &&
    Nat.beq (face Z r 0) (relabel 19 (face X p 2)) &&
    Nat.beq (face W t 0) (relabel 5 (face X p 3)) &&
    Nat.beq (face Z r 1) (relabel 21 (face Y q 2)) &&
    Nat.beq (face W t 1) (relabel 11 (face Y q 3)) &&
    Nat.beq (face W t 2) (relabel 17 (face Z r 3)) &&
    force (Nat.lor (swapBit 0 (ideals X p)) (Nat.lor (swapBit 1 (ideals Y q))
      (Nat.lor (swapBit 2 (ideals Z r)) (swapBit 3 (ideals W t))))) fun m => Nat.ble m 15 &&
    force (change (change (change (change S
      i (Nat.xor X (tetra (face X p 0) (face Y q 1) (face Z r 2) (face W t 3)
        (Nat.land (swapBit 4 m) 15)))) j Y) k Z) l W) fun S' => next S' N

theorem exists_of_merge {S N i j k l p q r t : ℕ} {next : ℕ → ℕ → Bool} (hf : IsNamed (slots S) N)
    (h : merge S N i j k l p q r t next = true) : ∃ S' N', next S' N' = true ∧
      IsNamed (slots S') N' ∧ Nonempty (space (slots S) ≃ₜ space (slots S')) := by
  simp only [merge, force_eq, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, Bool.not_eq_true',
    ← Bool.not_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp, hq⟩, hr⟩, ht⟩, hX⟩, hY⟩, hZ⟩, hW⟩, hij⟩, hik⟩, hil⟩, hjk⟩, hjl⟩,
    hkl⟩, h01⟩, h02⟩, h03⟩, h12⟩, h13⟩, h23⟩, hm15, h⟩ := h
  refine ⟨_, _, h, ?_⟩
  clear h
  set X := slot S i with hXdef
  set Y := slot S j with hYdef
  set Z := slot S k with hZdef
  set W := slot S l with hWdef
  set m := Nat.lor (swapBit 0 (ideals X p)) (Nat.lor (swapBit 1 (ideals Y q))
    (Nat.lor (swapBit 2 (ideals Z r)) (swapBit 3 (ideals W t)))) with hm
  have hij' : i ≠ j := fun e => hij (Nat.beq_eq.symm ▸ e)
  have hik' : i ≠ k := fun e => hik (Nat.beq_eq.symm ▸ e)
  have hil' : i ≠ l := fun e => hil (Nat.beq_eq.symm ▸ e)
  have hjk' : j ≠ k := fun e => hjk (Nat.beq_eq.symm ▸ e)
  have hjl' : j ≠ l := fun e => hjl (Nat.beq_eq.symm ▸ e)
  have hkl' : k ≠ l := fun e => hkl (Nat.beq_eq.symm ▸ e)
  have hp' : p < 32 := by omega
  have hq' : q < 32 := by omega
  have hr' : r < 32 := by omega
  have ht' : t < 32 := by omega
  obtain ⟨a0, a1, a2, a3, a4, a5⟩ := lane_tetra (face_lt X p 0) (face_lt Y q 1) (face_lt Z r 2)
    (face_lt W t 3) (land_lt (swapBit 4 m))
  set A := tetra (face X p 0) (face Y q 1) (face Z r 2) (face W t 3) (Nat.land (swapBit 4 m) 15)
  have e1 : slot (change S i (Nat.xor X A)) = _ := slot_exchange hXdef.symm a5
  have e2 := slot_clear (S := change S i (Nat.xor X A)) (i := j) (X := Y)
    (by rw [e1, Function.update_of_ne hij'.symm])
  rw [e1] at e2
  have e3 := slot_clear (S := change (change S i (Nat.xor X A)) j Y) (i := k)
    (X := Z) (by rw [e2, Function.update_of_ne hjk'.symm, Function.update_of_ne hik'.symm])
  rw [e2] at e3
  have hslot := slot_clear (S := change (change (change S i (Nat.xor X A)) j Y) k Z) (i := l)
    (X := W) (by rw [e3, Function.update_of_ne hkl'.symm, Function.update_of_ne hjl'.symm,
      Function.update_of_ne hil'.symm])
  rw [e3] at hslot
  clear_value A
  have hm' : m < 32 := by omega
  have hX0 : X ≠ 0 := by omega
  have hY0 : Y ≠ 0 := by omega
  have hZ0 : Z ≠ 0 := by omega
  have hW0 : W ≠ 0 := by omega
  have hlX := turn_face_last hf hXdef.symm hX0 hp'
  have hlY := turn_face_last hf hYdef.symm hY0 hq'
  have hlZ := turn_face_last hf hZdef.symm hZ0 hr'
  have hlW := turn_face_last hf hWdef.symm hW0 ht'
  refine IsStep.sound (P := {0, 1, 2, 3}) (Q := {4}) (s := ![i, j, k, l, i]) (X := ![X, Y, Z, W, A])
    (r := ![p, q, r, t, 23]) (n := ![fun a => face X p a, fun a => face Y q a,
      fun a => face Z r a, fun a => face W t a, fun a => lane A a])
    (c := 0) (m := m) ?_ hf
  have hl : ∀ (Z : ℕ) (a : Fin 4), lane Z a = lane Z a := fun _ _ => rfl
  have hg : ∀ (Z p : ℕ) (a : Fin 4), face Z p a = face Z p a := fun _ _ _ => rfl
  refine ⟨by decide, by decide, by decide, le_rfl, forall_others hp' hq' hr' ht', forall_one rfl,
    forall_others hX0 hY0 hZ0 hW0, forall_others rfl rfl rfl rfl, ?_, ?_, ?_, ?_, ?_, ?_,
    forall_others (hg X p) (hg Y q) (hg Z r) (hg W t), forall_one (hl A),
    ?_, ?_, ?_, ?_, by decide +kernel, ?_, ?_, ?_⟩
  · rw [hslot]
    exact forall_one (by simp [hil', hij', hik'])
  · exact injOn_others hij' hik' hil' hjk' hjl' hkl'
  · exact Finset.coe_singleton (4 : Fin 5) ▸ Set.injOn_singleton _ _
  · intro t ht
    rw [hslot]
    exact (Function.update_of_ne (ht 3).symm _ _).trans
      ((Function.update_of_ne (ht 2).symm _ _).trans
        ((Function.update_of_ne (ht 1).symm _ _).trans (Function.update_of_ne (ht 0).symm _ _)))
  · rw [hslot]
    exact forall_others (fun h => absurd rfl (h 4 (by decide))) (fun _ => by simp [hjk', hjl'])
      (fun _ => by simp [hkl']) fun _ => by simp
  · exact forall_one fun h => absurd rfl (h 0 (by decide))
  · exact forall_one (forall_four ((congrArg (fun z => turn (z % 32) 3) a0).trans (hlX 0))
      ((congrArg (fun z => turn (z % 32) 3) a1).trans (hlY 1))
      ((congrArg (fun z => turn (z % 32) 3) a2).trans (hlZ 2))
      ((congrArg (fun z => turn (z % 32) 3) a3).trans (hlW 3)))
  · exact forall_four (four_of_eq a0.symm) (four_of_eq a1.symm) (four_of_eq a2.symm)
      (four_of_eq a3.symm)
  · have h : (22 < 32 ∧ 19 < 32 ∧ 5 < 32) ∧ 21 < 32 ∧ 11 < 32 ∧ 17 < 32 := by norm_num
    exact forall_lt_four (swap_of_relabel h01 h.1.1 (by decide))
      (swap_of_relabel h02 h.1.2.1 (by decide)) (swap_of_relabel h03 h.1.2.2 (by decide))
      (swap_of_relabel h12 h.2.1 (by decide)) (swap_of_relabel h13 h.2.2.1 (by decide))
      (swap_of_relabel h23 h.2.2.2 (by decide))
  · exact forall_one (forall_four (fun h => absurd h (by decide)) (fun h => absurd h (by decide))
      (fun h => absurd h (by decide)) fun h => absurd h (by decide))
  · refine forall_others (fun a h => ?_) (fun a h => ?_) (fun a h => ?_) fun a h => ?_
    · rw [hm]
      exact testBit_lor_left ((testBit_vertex hp' X 0 a).trans h)
    · rw [hm]
      exact testBit_lor_right (testBit_lor_left ((testBit_vertex hq' Y 1 a).trans h))
    · rw [hm]
      exact testBit_lor_right (testBit_lor_right (testBit_lor_left
        ((testBit_vertex hr' Z 2 a).trans h)))
    · rw [hm]
      exact testBit_lor_right (testBit_lor_right (testBit_lor_right
        ((testBit_vertex ht' W 3 a).trans h)))
  · refine fun u hu => ⟨⟨4, Finset.mem_singleton_self 4, fun e => ?_⟩, ?_⟩
    · rw [← e] at hu
      exact Bool.false_ne_true ((Nat.testBit_lt_two_pow (i := 4) (by omega)).symm.trans hu)
    rcases of_testBit_lor hu with hu | hu
    · exact ⟨0, by decide, exists_of_testBit hp' hu⟩
    rcases of_testBit_lor hu with hu | hu
    · exact ⟨1, by decide, exists_of_testBit hq' hu⟩
    rcases of_testBit_lor hu with hu | hu
    exacts [⟨2, by decide, exists_of_testBit hr' hu⟩, ⟨3, by decide, exists_of_testBit ht' hu⟩]
  · exact forall_one (ideal_tetra a4 hm')

end FurtherProofs.HaydenSundberg.NamedTetra

end
