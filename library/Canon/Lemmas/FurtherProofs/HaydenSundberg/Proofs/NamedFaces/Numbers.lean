/-
Tetrahedra with named faces in one number.
-/
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.NamedFaces.Names

/-!
# Tetrahedra in slots of one number

A slot has 120 bits: four lanes for the faces and one for the ideal corners.  A lane for a face has
the name and the number of a permutation, which lists the corners in order.  A step replaces the
numbers in the slots that take part and leaves the others.

## Main definitions

* `FurtherProofs.HaydenSundberg.NamedTetra.slots`

## Main results

* `FurtherProofs.HaydenSundberg.NamedTetra.IsStep.sound`
-/

noncomputable section

open Set Topology

namespace FurtherProofs.HaydenSundberg.NamedTetra

open VolumeConjecture.Expansion.TableKernel (force force_eq lane)

/-! ### Permutations of the corners by numbers -/

/-- The permutations of the corners, numbered. -/
def turn (n : ℕ) : Equiv.Perm (Fin 4) :=
  Equiv.swap 3 (Fin.ofNat 4 (n / 6)) * Equiv.swap 2 (Fin.ofNat 4 (n / 2 % 3)) *
    Equiv.swap 1 (Fin.ofNat 4 (n % 2))

/-- The images of the corners, two bits each, eight for each permutation. -/
def imageTable : ℕ :=
  35413186103514142268896850086427204523044440150069237452703437085959494972985

/-- The image of a corner. -/
def image (p t : ℕ) : ℕ :=
  Nat.land (Nat.shiftRight imageTable (Nat.add (Nat.mul 8 p) (Nat.mul 2 t))) 3

/-- A number from its digits of 160 bits. -/
def ofRows (L : List ℕ) : ℕ := List.rec 0 (fun a _ r => Nat.add a (Nat.shiftLeft r 160)) L

/-- For each `p` the numbers of `p⁻¹ q`, five bits for each `q`. -/
def quotientTable : ℕ :=
  ofRows [
    0x6959cad773dac8454b31d09188a4006959cad7, 0x4a272a56f66b1cf8c0a41882031d4b4a272a56f6,
    0x8c253b5eb431d4b4a062290016b1cf8c253b5eb4, 0x846b4bda53188a4004c752d2873dac846b4bda53,
    0x82d794e9552cc7425cf6b21129062082d794e95, 0x426f6ad27229062081ac73e3052cc7426f6ad272,
    0xb5dee8c18d10c20214e64256aa5672b5dee8c18d, 0xbd98d845ee399095a843080859ca95bd98d845ee,
    0xad0e64256a636117b8850044394ed7ad0e64256a, 0x94c43080857ba306356a4a0e6ad2f694c4308085,
    0xa556a4a0e62140110d8d845eeb5e53a556a4a0e6, 0x9c885004435a928399ee8c18dbdab49c88500443,
    0x29211635cf424e652e959cad70804329211635cf, 0x52e307b9ac0804329272a56f6424e652e307b9ac,
    0x73d285a8c70048518a53b5eb48458d73d285a8c7, 0x6b001214624a16a31eb4bda538c1ee6b00121462,
    0x189093994b8458d73ed794e9500485189093994b, 0x31c2010ca48c1ee6b2f6ad2724a16a31c2010ca4,
    0x215cf6b211a5672b5d093994b10c20215cf6b211, 0x5a9ac73e309ca95bd82010ca4399095a9ac73e30,
    0x7b8c752d2894ed7ad00121462636117b8c752d28, 0x6346229001ad2f694d285a8c77ba306346229001,
    0x10d4b31d09b5e53a5611635cf2140110d4b31d09, 0x398a418820bdab49ca307b9ac5a928398a418820,
    0x6959cad773dac8454b31d09188a4006959cad7, 0x4a272a56f66b1cf8c0a41882031d4b4a272a56f6,
    0x8c253b5eb431d4b4a062290016b1cf8c253b5eb4, 0x846b4bda53188a4004c752d2873dac846b4bda53,
    0x82d794e9552cc7425cf6b21129062082d794e95, 0x426f6ad27229062081ac73e3052cc7426f6ad272,
    0xb5dee8c18d10c20214e64256aa5672b5dee8c18d, 0xbd98d845ee399095a843080859ca95bd98d845ee]

/-- The number of `p⁻¹ q`. -/
def quotient (p q : ℕ) : ℕ :=
  Nat.land (Nat.shiftRight quotientTable (Nat.add (Nat.mul 160 p) (Nat.mul 5 q))) 31

theorem image_eq : ∀ p < 32, ∀ t : Fin 4, image p t = (turn p t : ℕ) := by decide +kernel

theorem quotient_lt (p q : ℕ) : quotient p q < 32 := Nat.lt_succ_of_le Nat.and_le_right

theorem turn_quotient {p q : ℕ} (hp : p < 32) (hq : q < 32) :
    turn (quotient p q) = (turn p)⁻¹ * turn q := by
  have h : ((List.range 32).all fun p => (List.range 32).all fun q => (List.range 4).all fun t =>
      Nat.beq (image p (image (quotient p q) t)) (image q t)) = true := by decide +kernel
  simp only [List.all_eq_true, List.mem_range, Nat.beq_eq] at h
  rw [eq_inv_mul_iff_mul_eq]
  refine Equiv.ext fun t => Fin.ext ?_
  rw [Equiv.Perm.mul_apply, ← image_eq p hp, ← image_eq _ (quotient_lt p q),
    h p hp q hq t t.isLt, image_eq q hq]

/-! ### Tetrahedra by numbers -/

/-- The code of a face after moving the corners by the inverse of `p`. -/
def relabel (p z : ℕ) : ℕ := force (Nat.land z 31) fun r => Nat.add (Nat.sub z r) (quotient p r)

theorem land_eq (z : ℕ) : Nat.land z 31 = z % 32 := Nat.and_two_pow_sub_one_eq_mod z 5

theorem relabel_eq (p z : ℕ) : relabel p z = 32 * (z / 32) + quotient p (z % 32) := by
  rw [relabel, force_eq, land_eq]
  show z - z % 32 + _ = _
  omega

theorem relabel_div (p z : ℕ) : relabel p z / 32 = z / 32 := by
  have := quotient_lt p (z % 32)
  rw [relabel_eq]
  omega

theorem turn_relabel {p : ℕ} (hp : p < 32) (z : ℕ) :
    turn (relabel p z % 32) = (turn p)⁻¹ * turn (z % 32) := by
  have := quotient_lt p (z % 32)
  rw [relabel_eq, show (32 * (z / 32) + quotient p (z % 32)) % 32 = quotient p (z % 32) by omega,
    turn_quotient hp (Nat.mod_lt _ (by norm_num))]

theorem relabel_lt {p z : ℕ} (hz : z < 2 ^ 24) : relabel p z < 2 ^ 24 := by
  have := quotient_lt p (z % 32)
  rw [relabel_eq]
  omega

/-- The code of the face opposite the corner `p a`, with the corners moved back by `p`. -/
def face (X p a : ℕ) : ℕ := force (lane X (image p a)) fun z => relabel p z

/-- The tetrahedron of a number: four lanes with the faces, one with the ideal corners. -/
def ofNat (X : ℕ) : NamedTetra where
  name a := lane X a / 32
  order a := turn (lane X a % 32)
  ideal a := (lane X 4).testBit a

theorem face_div {p : ℕ} (hp : p < 32) (X : ℕ) (a : Fin 4) :
    face X p a / 32 = (ofNat X).name (turn p a) := by
  rw [face, force_eq, relabel_div, image_eq p hp]
  rfl

theorem turn_face {p : ℕ} (hp : p < 32) (X : ℕ) (a : Fin 4) :
    turn (face X p a % 32) = (turn p)⁻¹ * (ofNat X).order (turn p a) := by
  rw [face, force_eq, turn_relabel hp, image_eq p hp]
  rfl

theorem face_lt (X p a : ℕ) : face X p a < 2 ^ 24 := by
  rw [face, force_eq]
  exact relabel_lt (Nat.mod_lt _ (by norm_num))

/-- The number with given lanes. -/
def tetra (a b c d m : ℕ) : ℕ :=
  Nat.add a (Nat.shiftLeft (Nat.add b (Nat.shiftLeft (Nat.add c (Nat.shiftLeft (Nat.add d
    (Nat.shiftLeft m 24)) 24)) 24)) 24)

theorem shiftLeft_eq (x k : ℕ) : Nat.shiftLeft x k = 2 ^ k * x := by
  rw [Nat.mul_comm]
  exact Nat.shiftLeft_eq x k

theorem tetra_eq (a b c d m : ℕ) : tetra a b c d m =
    a + 2 ^ 24 * (b + 2 ^ 24 * (c + 2 ^ 24 * (d + 2 ^ 24 * m))) := by
  unfold tetra
  rw [shiftLeft_eq, shiftLeft_eq, shiftLeft_eq, shiftLeft_eq]
  rfl

theorem lane_tetra {a b c d m : ℕ} (ha : a < 2 ^ 24) (hb : b < 2 ^ 24) (hc : c < 2 ^ 24)
    (hd : d < 2 ^ 24) (hm : m < 16) : lane (tetra a b c d m) 0 = a ∧
      lane (tetra a b c d m) 1 = b ∧ lane (tetra a b c d m) 2 = c ∧
      lane (tetra a b c d m) 3 = d ∧ lane (tetra a b c d m) 4 = m ∧
      tetra a b c d m < 2 ^ 120 := by
  simp only [VolumeConjecture.Expansion.TableKernel.lane_def, tetra_eq, Nat.shiftRight_eq_div_pow]
  norm_num at ha hb hc hd ⊢
  omega

/-! ### Slots in one number -/

/-- The number in a slot. -/
def slot (S i : ℕ) : ℕ :=
  Nat.land (Nat.shiftRight S (Nat.mul 120 i)) 1329227995784915872903807060280344575

theorem slot_eq (S i : ℕ) : slot S i = (S >>> (120 * i)) % 2 ^ 120 :=
  Nat.and_two_pow_sub_one_eq_mod _ 120

theorem slot_lt (S i : ℕ) : slot S i < 2 ^ 120 := by
  rw [slot_eq]
  exact Nat.mod_lt _ (by positivity)

theorem testBit_slot (S i b : ℕ) :
    (slot S i).testBit b = (decide (b < 120) && S.testBit (120 * i + b)) := by
  rw [slot_eq, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]

/-- The number with the bits `d` of a slot changed. -/
def change (S i d : ℕ) : ℕ := Nat.xor S (Nat.shiftLeft d (Nat.mul 120 i))

theorem slot_change {d : ℕ} (hd : d < 2 ^ 120) (S i : ℕ) :
    slot (change S i d) = Function.update (slot S) i (slot S i ^^^ d) := by
  refine funext fun j => Nat.eq_of_testBit_eq fun b => ?_
  have hc : change S i d = S ^^^ (d <<< (120 * i)) := rfl
  have h0 : ∀ b, 120 ≤ b → d.testBit b = false := fun b hb =>
    Nat.testBit_lt_two_pow (hd.trans_le (Nat.pow_le_pow_right (by norm_num) hb))
  rw [testBit_slot, hc, Nat.testBit_xor, Nat.testBit_shiftLeft, Function.update_apply]
  by_cases hb : b < 120
  · split_ifs with h
    · subst h
      simp [hb, Nat.testBit_xor, testBit_slot, Nat.mul_comm]
    · rw [testBit_slot]
      by_cases hle : 120 * i ≤ 120 * j + b
      · simp [hb, h0 (120 * j + b - 120 * i) (by omega)]
      · simp [hb, hle]
  · split_ifs with h
    · simp [hb, Nat.testBit_xor, testBit_slot, h0 b (by omega)]
    · simp [hb, testBit_slot]

theorem slot_exchange {S i X Y : ℕ} (hX : slot S i = X) (hY : Y < 2 ^ 120) :
    slot (change S i (Nat.xor X Y)) = Function.update (slot S) i Y := by
  have h : Nat.xor X Y < 2 ^ 120 := Nat.xor_lt_two_pow (hX ▸ slot_lt S i) hY
  have e : X ^^^ Nat.xor X Y = Y := by
    show X ^^^ (X ^^^ Y) = Y
    rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
  rw [slot_change h, hX, e]

theorem slot_fill {S i Y : ℕ} (h : slot S i = 0) (hY : Y < 2 ^ 120) :
    slot (change S i Y) = Function.update (slot S) i Y := by
  rw [slot_change hY, h, Nat.zero_xor]

theorem slot_clear {S i X : ℕ} (h : slot S i = X) :
    slot (change S i X) = Function.update (slot S) i 0 := by
  rw [slot_change (h ▸ slot_lt S i), h, Nat.xor_self]

/-- The tetrahedra of a number; a slot with the number zero is free. -/
def slots (S : ℕ) : Slots := fun i => if slot S i = 0 then none else some (ofNat (slot S i))

theorem mem_slots {S i : ℕ} {X : NamedTetra} (h : X ∈ slots S i) :
    slot S i ≠ 0 ∧ X = ofNat (slot S i) := by
  by_cases h0 : slot S i = 0
  · rw [slots, if_pos h0] at h
    exact absurd h (Option.not_mem_none _)
  · rw [slots, if_neg h0] at h
    exact ⟨h0, (Option.mem_some_iff.1 h).symm⟩

theorem slots_eq {S i X : ℕ} (h : slot S i = X) (h0 : X ≠ 0) : slots S i = some (ofNat X) := by
  rw [slots, h, if_neg h0]

theorem slots_congr {S S' i : ℕ} (h : slot S i = slot S' i) : slots S i = slots S' i := by
  rw [slots, slots, h]

/-- The numbers `n v a` are the codes of the faces of five tetrahedra with the vertices of a
4-simplex; those opposite the vertices in `P` are in the slots of `S₁`, the others in those of
`S₂`, and the common faces of the latter have new names. -/
structure IsStep (S₁ S₂ N N' : ℕ) (P Q : Finset (Fin 5)) (s X r : Fin 5 → ℕ)
    (n c : Fin 5 → Fin 4 → ℕ) (m : ℕ) : Prop where
  mem_iff : ∀ u, u ∈ P ↔ u ∉ Q
  nonempty : P.Nonempty
  nonempty' : Q.Nonempty
  le : N ≤ N'
  turn_lt : ∀ v ∈ P, r v < 32
  turn_eq : ∀ v ∈ Q, r v = 23
  ne_zero : ∀ v ∈ P, X v ≠ 0
  slot_eq : ∀ v ∈ P, slot S₁ (s v) = X v
  slot_eq' : ∀ v ∈ Q, slot S₂ (s v) = X v
  injOn : Set.InjOn s P
  injOn' : Set.InjOn s Q
  rest : ∀ i, (∀ v, s v ≠ i) → slot S₂ i = slot S₁ i
  free : ∀ v ∈ P, (∀ w ∈ Q, s w ≠ s v) → slot S₂ (s v) = 0
  free' : ∀ v ∈ Q, (∀ w ∈ P, s w ≠ s v) → slot S₁ (s v) = 0
  face_eq : ∀ v ∈ P, ∀ a : Fin 4, n v a = face (X v) (r v) a
  lane_eq : ∀ v ∈ Q, ∀ a : Fin 4, n v a = lane (X v) a
  last : ∀ v ∈ Q, ∀ a, turn (n v a % 32) 3 = a
  four : ∀ v : Fin 4, n v.castSucc v / 32 = n 4 v / 32 ∧
    turn (n v.castSucc v % 32) = turn (n 4 v % 32)
  swap : ∀ v w : Fin 4, v < w → n w.castSucc v / 32 = n v.castSucc w / 32 ∧
    turn (n w.castSucc v % 32) = Equiv.swap v w * turn (n v.castSucc w % 32)
  new : ∀ v ∈ Q, ∀ a, vertex v a ∈ Q → n v a / 32 = N + c v a ∧ N + c v a < N'
  eq_of_new : ∀ v ∈ Q, ∀ a, vertex v a ∈ Q → ∀ w ∈ Q, ∀ b, vertex w b ∈ Q → c w b = c v a →
    (w = v ∧ b = a) ∨ (w = vertex v a ∧ vertex w b = v)
  ideal : ∀ v ∈ P, ∀ a, (ofNat (X v)).ideal (turn (r v) a) → m.testBit (vertex v a)
  exists_ideal : ∀ u : Fin 5, m.testBit u → (∃ w ∈ Q, w ≠ u) ∧
    ∃ v ∈ P, ∃ a, vertex v a = u ∧ (ofNat (X v)).ideal (turn (r v) a)
  ideal_eq : ∀ v ∈ Q, ∀ a, (ofNat (X v)).ideal a = m.testBit (vertex v a)

theorem IsStep.sound {S₁ S₂ N N' : ℕ} {P Q : Finset (Fin 5)} {s X r : Fin 5 → ℕ}
    {n c : Fin 5 → Fin 4 → ℕ} {m : ℕ} (h : IsStep S₁ S₂ N N' P Q s X r n c m)
    (hf : IsNamed (slots S₁) N) :
    IsNamed (slots S₂) N' ∧ Nonempty (space (slots S₁) ≃ₜ space (slots S₂)) := by
  have h1 : turn 23 = 1 := by decide
  have hvert : ∀ v a, vertex v a ≠ v := by decide
  have hR : ∀ v ∈ Q, turn (r v) = 1 := fun v hv => by rw [h.turn_eq v hv, h1]
  have hname : ∀ v a, (ofNat (X v)).name (turn (r v) a) = n v a / 32 := fun v a => by
    by_cases hv : v ∈ Q
    · rw [hR v hv, h.lane_eq v hv]
      rfl
    · have hP := (h.mem_iff v).2 hv
      rw [h.face_eq v hP, face_div (h.turn_lt v hP)]
  have horder : ∀ v a, (turn (r v))⁻¹ * (ofNat (X v)).order (turn (r v) a) = turn (n v a % 32) :=
    fun v a => by
    by_cases hv : v ∈ Q
    · rw [hR v hv, h.lane_eq v hv, inv_one, one_mul]
      rfl
    · have hP := (h.mem_iff v).2 hv
      rw [h.face_eq v hP, turn_face (h.turn_lt v hP)]
  have hne : ∀ v ∈ Q, X v ≠ 0 := fun v hv e => by
    have := h.last v hv 1
    rw [h.lane_eq v hv, e] at this
    revert this
    decide
  have hslot : ∀ v ∈ P, slots S₁ (s v) = some (ofNat (X v)) := fun v hv =>
    slots_eq (h.slot_eq v hv) (h.ne_zero v hv)
  have hlast : ∀ v a, (ofNat (X v)).order a 3 = a := fun v a => by
    by_cases hv : v ∈ Q
    · have := h.last v hv a
      rwa [h.lane_eq v hv] at this
    · exact hf.last _ _ (hslot v ((h.mem_iff v).2 hv)) a
  have hT : IsFourSimplex (fun v => ofNat (X v)) fun v b => vertex v ((turn (r v))⁻¹ b) :=
    isFourSimplex_of_faces hlast (fun v => by simpa only [hname, horder] using h.four v)
      fun v w hvw => by simpa only [hname, horder] using h.swap v w hvw
  have hex : IsExchange (slots S₁) (slots S₂) P Q s (fun v => ofNat (X v))
      (fun v b => vertex v ((turn (r v))⁻¹ b)) N N' := by
    refine ⟨h.mem_iff, h.nonempty, h.nonempty', h.le, hslot,
      fun v hv => slots_eq (h.slot_eq' v hv) (hne v hv), h.injOn, h.injOn', ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i Z hZ hi
      have hQ : ∀ v ∈ Q, s v ≠ i := fun v hv e => (mem_slots hZ).1 (by
        rw [← e]
        exact h.free' v hv fun w hw => by rw [e]; exact hi w hw)
      refine ⟨?_, hQ⟩
      rw [slots_congr (h.rest i fun v => ?_)]
      · exact hZ
      · by_cases hv : v ∈ Q
        exacts [hQ v hv, hi v ((h.mem_iff v).2 hv)]
    · intro i Z hZ hi
      have hP : ∀ v ∈ P, s v ≠ i := fun v hv e => (mem_slots hZ).1 (by
        rw [← e]
        exact h.free v hv fun w hw => by rw [e]; exact hi w hw)
      refine ⟨?_, hP⟩
      rw [← slots_congr (h.rest i fun v => ?_)]
      · exact hZ
      · by_cases hv : v ∈ Q
        exacts [hi v hv, hP v ((h.mem_iff v).2 hv)]
    · intro v hv a ha
      rw [hR v hv, inv_one] at ha
      have := h.new v hv a ha
      have e := hname v a
      rw [hR v hv] at e
      change (ofNat (X v)).name a = _ at e
      rw [e]
      omega
    · intro v hv a ha w hw b hb e
      rw [hR v hv, inv_one] at ha
      rw [hR w hw, inv_one] at hb
      have e₁ := hname v a
      have e₂ := hname w b
      rw [hR v hv] at e₁
      rw [hR w hw] at e₂
      change (ofNat (X v)).name a = _ at e₁
      change (ofNat (X w)).name b = _ at e₂
      have h₁ := h.new v hv a ha
      have h₂ := h.new w hw b hb
      rw [hR v hv, hR w hw, inv_one]
      exact h.eq_of_new v hv a ha w hw b hb (by omega)
    · intro v hv b hb
      obtain ⟨a, rfl⟩ := (turn (r v)).surjective b
      obtain ⟨⟨w, hw, hne⟩, -⟩ := h.exists_ideal _ (h.ideal v hv a hb)
      obtain ⟨c, hc⟩ := hT.exists_apply_eq hne.symm
      refine ⟨w, hw, c, ?_, ?_⟩
      · rw [h.ideal_eq w hw]
        have hc' : vertex w c = vertex v a := by
          simpa only [hR w hw, inv_one, Equiv.Perm.one_apply] using hc
        rw [hc']
        exact h.ideal v hv a hb
      · show vertex w ((turn (r w))⁻¹ c) = vertex v ((turn (r v)).symm (turn (r v) a))
        rw [Equiv.symm_apply_apply]
        exact hc
    · intro v hv b hb
      rw [h.ideal_eq v hv] at hb
      obtain ⟨-, w, hw, a, ha, hi⟩ := h.exists_ideal _ hb
      refine ⟨w, hw, _, hi, ?_⟩
      show vertex w ((turn (r w)).symm (turn (r w) a)) = vertex v ((turn (r v))⁻¹ b)
      rw [Equiv.symm_apply_apply, ha, hR v hv]
      rfl
  exact ⟨hex.isNamed hT hf, hex.nonempty_homeomorph hT hf⟩

end FurtherProofs.HaydenSundberg.NamedTetra

end
