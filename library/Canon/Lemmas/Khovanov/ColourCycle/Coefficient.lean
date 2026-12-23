/-
Coefficients of tangle reductions in colour coordinates, evaluated on bit masks.
-/
import Canon.Lemmas.Khovanov.ColourCycle.Basic
import Canon.Lemmas.Khovanov.ColourCycle.Lanes

/-!
# Coefficients in colour coordinates

A coefficient is a product of saddle factors of pairs of points times a sum of integral multiples
of monomials in the colours.  A sum of products of two coefficients vanishes on the colourings
that are constant on given pairs of points as soon as four integers vanish at every colouring of
the classes that these pairs generate.

* `KhovanovB.ColourCycle.Coefficient.value`: the value at a colouring of the natural numbers.
* `KhovanovB.ColourCycle.sum_value_eq_zero`: soundness of the evaluation on bit masks.
-/

namespace KhovanovB

namespace ColourCycle

open LeeCube

/-- A product of saddle factors times a combination of monomials in the colours. -/
structure Coefficient where
  /-- The pairs of points of the saddles. -/
  flips : List (ℕ × ℕ)
  /-- The monomials with their coefficients. -/
  terms : List (ℤ × List ℕ)

/-- The factor of a saddle at a colouring of the numbers. -/
noncomputable def pairValue (k : ℕ → Bool) (p : ℕ × ℕ) : ℂ :=
  if k p.1 = k p.2 then root (k p.1) else 0

/-- The value of a monomial at a colouring of the numbers. -/
noncomputable def monValue (k : ℕ → Bool) (S : List ℕ) : ℂ :=
  (S.map fun x => (sg (k x) : ℂ)).prod

/-- The value of a coefficient at a colouring of the numbers. -/
noncomputable def Coefficient.value (E : Coefficient) (k : ℕ → Bool) : ℂ :=
  (E.flips.map (pairValue k)).prod *
    (E.terms.map fun t => (t.1 : ℂ) * monValue k t.2).sum

/-- A product of an integer and two coefficients. -/
abbrev Summand : Type := ℤ × Coefficient × Coefficient

/-- The value of a product. -/
noncomputable def summandValue (k : ℕ → Bool) (t : Summand) : ℂ :=
  (t.1 : ℂ) * t.2.1.value k * t.2.2.value k

/-- A nonzero coefficient gives the two points of each saddle one colour. -/
theorem Coefficient.eq_of_value_ne_zero {E : Coefficient} {k : ℕ → Bool} (h : E.value k ≠ 0)
    {p : ℕ × ℕ} (hp : p ∈ E.flips) : k p.1 = k p.2 := by
  by_contra hne
  apply h
  have h0 : (E.flips.map (pairValue k)).prod = 0 :=
    List.prod_eq_zero (List.mem_map.2 ⟨p, hp, if_neg hne⟩)
  rw [Coefficient.value, h0, zero_mul]

/-- A function applied to a number that the kernel evaluates first. -/
def force {β : Type} (n : ℕ) (f : ℕ → β) : β :=
  Nat.rec (motive := fun _ => β) (f 0) (fun m _ => f (Nat.succ m)) n

/-- Forcing changes nothing. -/
theorem force_eq {β : Type} (n : ℕ) (f : ℕ → β) : force n f = f n := by
  cases n <;> rfl

/-- The bit `x` of a mask as a number.  The functions of the checks are written with the
eliminators and operations that the kernel evaluates fastest. -/
def bitNum (A x : ℕ) : ℕ := Nat.mod (Nat.shiftRight A x) 2

/-- The bit `x` of a mask. -/
def bit (A x : ℕ) : Bool := Nat.beq (bitNum A x) 1

/-- The bit of a mask is the test of the bit. -/
theorem bit_eq_testBit (A x : ℕ) : bit A x = A.testBit x := by
  have h0 : bitNum A x = A >>> x % 2 := rfl
  rw [Nat.testBit, bit, h0, Nat.one_and_eq_mod_two]
  rcases Nat.mod_two_eq_zero_or_one (A >>> x) with h | h <;> rw [h] <;> rfl

/-- The bit as a number. -/
theorem bitNum_eq (A x : ℕ) : bitNum A x = if bit A x then 1 else 0 := by
  have h0 : bitNum A x = A >>> x % 2 := rfl
  unfold bit
  rcases Nat.mod_two_eq_zero_or_one (A >>> x) with h | h <;> rw [h0, h] <;> rfl

/-! ### The points of coefficients -/

/-- The points of a coefficient. -/
def Coefficient.points (E : Coefficient) : List ℕ :=
  E.flips.foldr (fun p l => p.1 :: p.2 :: l) (E.terms.flatMap Prod.snd)

/-- The points of the saddles are points of the coefficient. -/
theorem Coefficient.mem_points_of_flip {E : Coefficient} {p : ℕ × ℕ} (h : p ∈ E.flips) :
    p.1 ∈ E.points ∧ p.2 ∈ E.points := by
  unfold Coefficient.points
  revert h
  induction E.flips with
  | nil => simp
  | cons q l ih =>
    intro h
    rcases List.mem_cons.1 h with rfl | h
    · simp
    · exact ⟨List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (ih h).1),
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (ih h).2)⟩

/-- The points of the monomials are points of the coefficient. -/
theorem Coefficient.mem_points_of_term {E : Coefficient} {t : ℤ × List ℕ} (h : t ∈ E.terms)
    {x : ℕ} (hx : x ∈ t.2) : x ∈ E.points := by
  unfold Coefficient.points
  induction E.flips with
  | nil => exact List.mem_flatMap.2 ⟨t, h, hx⟩
  | cons q l ih => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ih)

/-- A point of a coefficient is one of a saddle or of a monomial. -/
theorem Coefficient.exists_of_mem_points {E : Coefficient} {x : ℕ} (h : x ∈ E.points) :
    (∃ p ∈ E.flips, x = p.1 ∨ x = p.2) ∨ ∃ t ∈ E.terms, x ∈ t.2 := by
  obtain ⟨fl, ts⟩ := E
  unfold Coefficient.points at h
  induction fl with
  | nil => exact Or.inr (List.mem_flatMap.1 h)
  | cons q l ih =>
    simp only [List.foldr_cons, List.mem_cons] at h
    rcases h with rfl | rfl | h
    · exact Or.inl ⟨q, List.mem_cons_self, Or.inl rfl⟩
    · exact Or.inl ⟨q, List.mem_cons_self, Or.inr rfl⟩
    · rcases ih h with ⟨p, hp, hx⟩ | hx
      · exact Or.inl ⟨p, List.mem_cons_of_mem _ hp, hx⟩
      · exact Or.inr hx

/-- The value depends only on the colours of the points. -/
theorem Coefficient.value_congr {E : Coefficient} {k k' : ℕ → Bool}
    (h : ∀ x ∈ E.points, k x = k' x) : E.value k = E.value k' := by
  unfold Coefficient.value
  congr 1
  · refine congrArg List.prod (List.map_congr_left fun p hp => ?_)
    simp only [pairValue, h _ (Coefficient.mem_points_of_flip hp).1,
      h _ (Coefficient.mem_points_of_flip hp).2]
  · refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
    refine congrArg _ (congrArg List.prod (List.map_congr_left fun x hx => ?_))
    rw [h _ (Coefficient.mem_points_of_term ht hx)]

/-- Merge the classes that meet a mask. -/
def absorb (m : ℕ) (l : List ℕ) : List ℕ :=
  List.rec (motive := fun _ => ℕ → List ℕ) (fun m => [m])
    (fun K _ ih m => Bool.rec (ih (Nat.lor K m)) (K :: ih m) (Nat.beq (Nat.land K m) 0)) l m

/-- The merge of a longer list. -/
theorem absorb_cons (m K : ℕ) (l : List ℕ) :
    absorb m (K :: l) = if K &&& m = 0 then K :: absorb m l else absorb (K ||| m) l := by
  show Bool.rec (motive := fun _ => List ℕ) (absorb (K ||| m) l) (K :: absorb m l) (Nat.beq (K &&& m) 0) = _
  split_ifs with h
  · rw [h]; rfl
  · cases hb : Nat.beq (K &&& m) 0
    · rfl
    · exact absurd (Nat.eq_of_beq_eq_true hb) h

/-- The classes generated by pairs of points, added to given classes. -/
def classes (ps : List (ℕ × ℕ)) : List ℕ :=
  List.rec (motive := fun _ => List ℕ → List ℕ) (fun l => l)
    (fun p _ ih l => ih (absorb (Nat.lor (Nat.shiftLeft 1 p.1) (Nat.shiftLeft 1 p.2)) l)) ps []

/-- The union of masks. -/
def unionMask (l : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun K _ ih => Nat.lor K ih) l

/-- A point gets a class of its own unless it is covered; the covered points are kept in a
mask. -/
def addPoint (x : ℕ) (st : ℕ × List ℕ) : ℕ × List ℕ :=
  match st with
  | (c, l) => Bool.rec (Nat.lor c (Nat.shiftLeft 1 x), Nat.shiftLeft 1 x :: l) (c, l) (bit c x)

/-- Every point of a list gets a class. -/
def addPoints (xs : List ℕ) (st : ℕ × List ℕ) : ℕ × List ℕ :=
  List.rec (motive := fun _ => ℕ × List ℕ → ℕ × List ℕ) (fun st => st)
    (fun x _ ih st => ih (addPoint x st)) xs st

/-- Both points of every pair of a list get a class. -/
def addPairs (ps : List (ℕ × ℕ)) (st : ℕ × List ℕ) : ℕ × List ℕ :=
  List.rec (motive := fun _ => ℕ × List ℕ → ℕ × List ℕ) (fun st => st)
    (fun p _ ih st => ih (addPoint p.2 (addPoint p.1 st))) ps st

/-- Every point of a coefficient gets a class. -/
def addCoefficient (E : Coefficient) (st : ℕ × List ℕ) : ℕ × List ℕ :=
  List.rec (motive := fun _ => ℕ × List ℕ → ℕ × List ℕ) (fun st => st)
    (fun t _ ih st => ih (addPoints t.2 st)) E.terms (addPairs E.flips st)

/-- Every point of every coefficient of a sum gets a class. -/
def addSummands (l : List Summand) (st : ℕ × List ℕ) : ℕ × List ℕ :=
  List.rec (motive := fun _ => ℕ × List ℕ → ℕ × List ℕ) (fun st => st)
    (fun t _ ih st => ih (addCoefficient t.2.2 (addCoefficient t.2.1 st))) l st

/-- A mask is constant for a colouring. -/
def ConstantOn (k : ℕ → Bool) (K : ℕ) : Prop :=
  ∀ x y, bit K x = true → bit K y = true → k x = k y

/-- The bit of a single point. -/
theorem bit_one_shiftLeft (x y : ℕ) : bit (1 <<< x) y = true ↔ x = y := by
  rw [bit_eq_testBit, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
  simp

/-- The bit of a union of masks. -/
theorem bit_lor (A B x : ℕ) : bit (A ||| B) x = (bit A x || bit B x) := by
  simp [bit_eq_testBit, Nat.testBit_or]

/-- Merged classes are still constant. -/
theorem constantOn_absorb {k : ℕ → Bool} : ∀ (l : List ℕ) (m : ℕ), ConstantOn k m →
    (∀ K ∈ l, ConstantOn k K) → ∀ K ∈ absorb m l, ConstantOn k K := by
  intro l
  induction l with
  | nil =>
    intro m hm _ K hK
    rw [show absorb m [] = [m] from rfl, List.mem_singleton] at hK
    rwa [hK]
  | cons K' l ih =>
    intro m hm hl K hK
    have hK' : ConstantOn k K' := hl K' List.mem_cons_self
    have hl' : ∀ K ∈ l, ConstantOn k K := fun L hL => hl L (List.mem_cons_of_mem _ hL)
    rw [absorb_cons] at hK
    split_ifs at hK with hd
    · rcases List.mem_cons.1 hK with rfl | hK
      · exact hK'
      · exact ih m hm hl' K hK
    · refine ih _ ?_ hl' K hK
      have hne : K' &&& m ≠ 0 := hd
      obtain ⟨z, hz⟩ : ∃ z, (K' &&& m).testBit z = true := by
        by_contra hz
        push Not at hz
        exact hne (Nat.eq_of_testBit_eq fun i => by simp [Bool.eq_false_iff.2 (hz i)])
      rw [Nat.testBit_and, Bool.and_eq_true, ← bit_eq_testBit, ← bit_eq_testBit] at hz
      intro x y hx hy
      have key : ∀ w, bit (K' ||| m) w = true → k w = k z := by
        intro w hw
        rw [bit_lor, Bool.or_eq_true] at hw
        exact hw.elim (fun h => hK' w z h hz.1) (fun h => hm w z h hz.2)
      rw [key x hx, key y hy]

/-- The classes of pairs of one colour are constant. -/
theorem constantOn_classes {k : ℕ → Bool} (ps : List (ℕ × ℕ))
    (h : ∀ p ∈ ps, k p.1 = k p.2) : ∀ K ∈ classes ps, ConstantOn k K := by
  suffices ∀ l, (∀ K ∈ l, ConstantOn k K) → ∀ K ∈ List.rec (motive := fun _ => List ℕ → List ℕ)
      (fun l => l) (fun p _ ih l =>
        ih (absorb (Nat.lor (Nat.shiftLeft 1 p.1) (Nat.shiftLeft 1 p.2)) l)) ps l,
      ConstantOn k K from
    this [] (by simp)
  induction ps with
  | nil => exact fun l hl => hl
  | cons p ps ih =>
    intro l hl
    refine ih (fun q hq => h q (List.mem_cons_of_mem _ hq)) _ (constantOn_absorb _ _ ?_ hl)
    have hp := h p List.mem_cons_self
    intro x y hx hy
    have e : Nat.lor (Nat.shiftLeft 1 p.1) (Nat.shiftLeft 1 p.2) = (1 <<< p.1) ||| (1 <<< p.2) := rfl
    simp only [e, bit_lor, Bool.or_eq_true, bit_one_shiftLeft] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> first | rfl | exact hp | exact hp.symm

/-- The union of masks has the bits of each. -/
theorem exists_bit_of_bit_unionMask : ∀ {l : List ℕ} {x : ℕ}, bit (unionMask l) x = true →
    ∃ K ∈ l, bit K x = true := by
  intro l
  induction l with
  | nil =>
    intro x hx
    rw [show unionMask [] = 0 from rfl, bit_eq_testBit, Nat.zero_testBit] at hx
    cases hx
  | cons K l ih =>
    intro x hx
    rw [show unionMask (K :: l) = K ||| unionMask l from rfl, bit_lor, Bool.or_eq_true] at hx
    rcases hx with hx | hx
    · exact ⟨K, List.mem_cons_self, hx⟩
    · obtain ⟨L, hL, hLx⟩ := ih hx
      exact ⟨L, List.mem_cons_of_mem _ hL, hLx⟩

/-- Classes with a mask of covered points. -/
def Covered (k : ℕ → Bool) (st : ℕ × List ℕ) : Prop :=
  (∀ K ∈ st.2, ConstantOn k K) ∧ ∀ x, bit st.1 x = true → ∃ K ∈ st.2, bit K x = true

/-- A point is covered after it is added, and nothing is lost. -/
theorem Covered.addPoint {k : ℕ → Bool} {st : ℕ × List ℕ} (h : Covered k st) (x : ℕ) :
    Covered k (addPoint x st) ∧ bit (ColourCycle.addPoint x st).1 x = true ∧
      ∀ y, bit st.1 y = true → bit (ColourCycle.addPoint x st).1 y = true := by
  obtain ⟨c, l⟩ := st
  cases hx : bit c x
  · have e : ColourCycle.addPoint x (c, l) = (c ||| (1 <<< x), (1 <<< x) :: l) := by
      simp only [ColourCycle.addPoint, hx]
      rfl
    rw [e]
    refine ⟨⟨fun K hK => ?_, fun y hy => ?_⟩, ?_, fun y hy => ?_⟩
    · rcases List.mem_cons.1 hK with rfl | hK
      · intro u v hu hv
        rw [bit_one_shiftLeft] at hu hv
        rw [← hu, hv]
      · exact h.1 K hK
    · rw [bit_lor, Bool.or_eq_true] at hy
      rcases hy with hy | hy
      · obtain ⟨K, hK, hKy⟩ := h.2 y hy
        exact ⟨K, List.mem_cons_of_mem _ hK, hKy⟩
      · exact ⟨_, List.mem_cons_self, hy⟩
    · rw [bit_lor, (bit_one_shiftLeft x x).2 rfl, Bool.or_true]
    · rw [bit_lor]
      simp [show bit c y = true from hy]
  · have e : ColourCycle.addPoint x (c, l) = (c, l) := by
      simp only [ColourCycle.addPoint, hx]
    rw [e]
    exact ⟨h, hx, fun y hy => hy⟩

/-- The points of a list are covered after they are added. -/
theorem Covered.addPoints {k : ℕ → Bool} : ∀ (xs : List ℕ) {st : ℕ × List ℕ}, Covered k st →
    Covered k (addPoints xs st) ∧ (∀ x ∈ xs, bit (ColourCycle.addPoints xs st).1 x = true) ∧
      ∀ y, bit st.1 y = true → bit (ColourCycle.addPoints xs st).1 y = true := by
  intro xs
  induction xs with
  | nil => exact fun h => ⟨h, by simp, fun y hy => hy⟩
  | cons x xs ih =>
    intro st h
    obtain ⟨h1, h2, h3⟩ := h.addPoint x
    obtain ⟨h4, h5, h6⟩ := ih h1
    refine ⟨h4, fun y hy => ?_, fun y hy => h6 y (h3 y hy)⟩
    rcases List.mem_cons.1 hy with rfl | hy
    · exact h6 _ h2
    · exact h5 y hy

/-- The points of pairs are covered after they are added. -/
theorem Covered.addPairs {k : ℕ → Bool} : ∀ (ps : List (ℕ × ℕ)) {st : ℕ × List ℕ},
    Covered k st → Covered k (addPairs ps st) ∧
      (∀ p ∈ ps, bit (ColourCycle.addPairs ps st).1 p.1 = true ∧
        bit (ColourCycle.addPairs ps st).1 p.2 = true) ∧
      ∀ y, bit st.1 y = true → bit (ColourCycle.addPairs ps st).1 y = true := by
  intro ps
  induction ps with
  | nil => exact fun h => ⟨h, by simp, fun y hy => hy⟩
  | cons p ps ih =>
    intro st h
    obtain ⟨a1, a2, a3⟩ := h.addPoint p.1
    obtain ⟨b1, b2, b3⟩ := a1.addPoint p.2
    obtain ⟨h4, h5, h6⟩ := ih b1
    refine ⟨h4, fun q hq => ?_, fun y hy => h6 y (b3 y (a3 y hy))⟩
    rcases List.mem_cons.1 hq with rfl | hq
    · exact ⟨h6 _ (b3 _ a2), h6 _ b2⟩
    · exact h5 q hq

/-- The points of a coefficient are covered after they are added. -/
theorem Covered.addCoefficient {k : ℕ → Bool} (E : Coefficient) {st : ℕ × List ℕ}
    (h : Covered k st) :
    Covered k (addCoefficient E st) ∧
      (∀ x ∈ E.points, bit (ColourCycle.addCoefficient E st).1 x = true) ∧
      ∀ y, bit st.1 y = true → bit (ColourCycle.addCoefficient E st).1 y = true := by
  obtain ⟨h1, h2, h3⟩ := h.addPairs E.flips
  have key : ∀ (ts : List (ℤ × List ℕ)) (st' : ℕ × List ℕ), Covered k st' →
      Covered k (List.rec (motive := fun _ => ℕ × List ℕ → ℕ × List ℕ) (fun st => st)
          (fun t _ ih st => ih (ColourCycle.addPoints t.2 st)) ts st') ∧
        (∀ t ∈ ts, ∀ x ∈ t.2, bit (List.rec (motive := fun _ => ℕ × List ℕ → ℕ × List ℕ)
          (fun st => st) (fun t _ ih st => ih (ColourCycle.addPoints t.2 st)) ts st').1 x = true) ∧
        ∀ y, bit st'.1 y = true → bit (List.rec (motive := fun _ => ℕ × List ℕ → ℕ × List ℕ)
          (fun st => st) (fun t _ ih st => ih (ColourCycle.addPoints t.2 st)) ts st').1 y = true := by
    intro ts
    induction ts with
    | nil => exact fun st' h' => ⟨h', by simp, fun y hy => hy⟩
    | cons t ts ih =>
      intro st' h'
      obtain ⟨c1, c2, c3⟩ := h'.addPoints t.2
      obtain ⟨c4, c5, c6⟩ := ih _ c1
      refine ⟨c4, fun u hu x hx => ?_, fun y hy => c6 y (c3 y hy)⟩
      rcases List.mem_cons.1 hu with rfl | hu
      · exact c6 x (c2 x hx)
      · exact c5 u hu x hx
  obtain ⟨k1, k2, k3⟩ := key E.terms _ h1
  refine ⟨k1, fun x hx => ?_, fun y hy => k3 y (h3 y hy)⟩
  rcases Coefficient.exists_of_mem_points hx with ⟨p, hp, rfl | rfl⟩ | ⟨t, ht, hxt⟩
  · exact k3 _ (h2 p hp).1
  · exact k3 _ (h2 p hp).2
  · exact k2 t ht x hxt

/-- The points of a sum are covered after they are added. -/
theorem Covered.addSummands {k : ℕ → Bool} : ∀ (l : List Summand) {st : ℕ × List ℕ},
    Covered k st → Covered k (addSummands l st) ∧
      (∀ t ∈ l, ∀ x ∈ t.2.1.points ++ t.2.2.points,
        bit (ColourCycle.addSummands l st).1 x = true) ∧
      ∀ y, bit st.1 y = true → bit (ColourCycle.addSummands l st).1 y = true := by
  intro l
  induction l with
  | nil => exact fun h => ⟨h, by simp, fun y hy => hy⟩
  | cons t l ih =>
    intro st h
    obtain ⟨a1, a2, a3⟩ := h.addCoefficient t.2.1
    obtain ⟨b1, b2, b3⟩ := a1.addCoefficient t.2.2
    obtain ⟨h4, h5, h6⟩ := ih b1
    refine ⟨h4, fun u hu x hx => ?_, fun y hy => h6 y (b3 y (a3 y hy))⟩
    rcases List.mem_cons.1 hu with rfl | hu
    · rcases List.mem_append.1 hx with hx | hx
      · exact h6 x (b3 x (a2 x hx))
      · exact h6 x (b2 x hx)
    · exact h5 u hu x hx

/-! ### Evaluation on all lanes -/

/-- The pattern of the first class at a point. -/
def lookupPattern (ps : List (ℕ × ℕ)) (x : ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun q _ ih => Bool.rec ih q.2 (bit q.1 x)) ps

/-- A lane of patterns reads a colouring: every pattern is packed and has at that lane the colour
of its class. -/
def ReadsAt (k : ℕ → Bool) (n : ℕ) (ps : List (ℕ × ℕ)) (j : ℕ) : Prop :=
  j < n ∧ ∀ q ∈ ps, ∃ b, q.2 = lanes n b ∧ ∀ x, bit q.1 x = true → b j = k x

/-- The pattern at a point of a class reads its colour. -/
theorem exists_lookupPattern {k : ℕ → Bool} {n j : ℕ} : ∀ {ps : List (ℕ × ℕ)},
    ReadsAt k n ps j → ∀ {x : ℕ}, (∃ q ∈ ps, bit q.1 x = true) →
      ∃ b, lookupPattern ps x = lanes n b ∧ b j = k x := by
  intro ps
  induction ps with
  | nil => intro _ x hx; simp at hx
  | cons q ps ih =>
    intro h x hx
    rw [show lookupPattern (q :: ps) x =
      Bool.rec (motive := fun _ => ℕ) (lookupPattern ps x) q.2 (bit q.1 x) from rfl]
    cases hq : bit q.1 x
    · obtain ⟨r, hr, hrx⟩ := hx
      rcases List.mem_cons.1 hr with rfl | hr
      · rw [hq] at hrx
        cases hrx
      · exact ih ⟨h.1, fun s hs => h.2 s (List.mem_cons_of_mem _ hs)⟩ ⟨r, hr, hrx⟩
    · obtain ⟨b, hb, hbx⟩ := h.2 q List.mem_cons_self
      exact ⟨b, hb, hbx x hq⟩

/-- The factors of some saddles on all lanes: whether they see one colour, and the parities of
the number of those of colour `true` and of half of it. -/
def flipsLanes (ps : List (ℕ × ℕ)) (one : ℕ) (l : List (ℕ × ℕ)) (out : ℕ → ℕ → ℕ → ℤ) :
    ℕ → ℕ → ℕ → ℤ :=
  List.rec (motive := fun _ => ℕ → ℕ → ℕ → ℤ) out
    (fun p _ ih ok lo hi =>
      force (lookupPattern ps p.1) fun u => force (lookupPattern ps p.2) fun v =>
        force (Nat.land ok (Nat.xor one (Nat.xor u v))) fun ok' =>
          force (Nat.xor hi (Nat.land lo u)) fun hi' => force (Nat.xor lo u) fun lo' =>
            ih ok' lo' hi') l

/-- Whether saddles see one colour each. -/
def allEqual (k : ℕ → Bool) (l : List (ℕ × ℕ)) : Bool := l.all fun p => k p.1 == k p.2

/-- The number of saddles that start at colour `true`. -/
def trueCount (k : ℕ → Bool) (l : List (ℕ × ℕ)) : ℕ := l.countP fun p => k p.1

/-- The factors of saddles at one colouring. -/
theorem prod_pairValue (k : ℕ → Bool) (l : List (ℕ × ℕ)) :
    (l.map (pairValue k)).prod = if allEqual k l then
      (Real.sqrt 2 : ℂ) ^ l.length * Complex.I ^ trueCount k l else 0 := by
  induction l with
  | nil => simp [allEqual, trueCount]
  | cons p l ih =>
    rw [List.map_cons, List.prod_cons, ih,
      show allEqual k (p :: l) = (k p.1 == k p.2 && allEqual k l) from rfl,
      show trueCount k (p :: l) = trueCount k l + if k p.1 then 1 else 0 from List.countP_cons,
      List.length_cons]
    simp only [pairValue]
    by_cases hp : k p.1 = k p.2
    · rcases Bool.eq_false_or_eq_true (k p.1) with hc | hc <;>
        rcases Bool.eq_false_or_eq_true (allEqual k l) with hA | hA <;>
          simp [hc, hp.symm.trans hc, hA, root, pow_succ] <;> ring
    · simp [hp]

/-- The saddle factors on the lanes are those of the colouring at its lane. -/
theorem exists_flipsLanes {k : ℕ → Bool} {n j : ℕ} {ps : List (ℕ × ℕ)} (h : ReadsAt k n ps j)
    (out : ℕ → ℕ → ℕ → ℤ) : ∀ (l : List (ℕ × ℕ)),
    (∀ p ∈ l, (∃ q ∈ ps, bit q.1 p.1 = true) ∧ ∃ q ∈ ps, bit q.1 p.2 = true) →
    ∀ (ok lo hi : ℕ → Bool) (m : ℕ), lo j = (m % 2 == 1) → hi j = (m / 2 % 2 == 1) →
    ∃ ok' lo' hi', flipsLanes ps (lanes n fun _ => true) l out (lanes n ok) (lanes n lo)
        (lanes n hi) = out (lanes n ok') (lanes n lo') (lanes n hi') ∧
      ok' j = (ok j && allEqual k l) ∧ lo' j = ((m + trueCount k l) % 2 == 1) ∧
      hi' j = ((m + trueCount k l) / 2 % 2 == 1) := by
  intro l
  induction l with
  | nil =>
    intro _ ok lo hi m h1 h2
    exact ⟨ok, lo, hi, rfl, by simp [allEqual], by simpa [trueCount] using h1,
      by simpa [trueCount] using h2⟩
  | cons p l ih =>
    intro hl ok lo hi m h1 h2
    obtain ⟨hp, hq⟩ := hl p List.mem_cons_self
    obtain ⟨u, hu, huj⟩ := exists_lookupPattern h hp
    obtain ⟨v, hv, hvj⟩ := exists_lookupPattern h hq
    have e : flipsLanes ps (lanes n fun _ => true) (p :: l) out (lanes n ok) (lanes n lo)
        (lanes n hi) = flipsLanes ps (lanes n fun _ => true) l out
          (lanes n fun i => ok i && xor true (xor (u i) (v i)))
          (lanes n fun i => xor (lo i) (u i)) (lanes n fun i => xor (hi i) (lo i && u i)) := by
      rw [show flipsLanes ps (lanes n fun _ => true) (p :: l) out (lanes n ok) (lanes n lo)
        (lanes n hi) = force (lookupPattern ps p.1) (fun u => force (lookupPattern ps p.2) fun v =>
          force (Nat.land (lanes n ok) (Nat.xor (lanes n fun _ => true) (Nat.xor u v))) fun ok' =>
            force (Nat.xor (lanes n hi) (Nat.land (lanes n lo) u)) fun hi' =>
              force (Nat.xor (lanes n lo) u) fun lo' =>
                flipsLanes ps (lanes n fun _ => true) l out ok' lo' hi') from rfl]
      simp only [force_eq, hu, hv, land_lanes, xor_lanes]
    have hlo : xor (lo j) (u j) = ((m + if k p.1 then 1 else 0) % 2 == 1) := by
      rw [huj, h1]
      cases k p.1
      · simp
      · rcases Nat.mod_two_eq_zero_or_one m with e | e <;>
          simp [e, Nat.add_mod]
    have hhi : xor (hi j) (lo j && u j) =
        ((m + if k p.1 then 1 else 0) / 2 % 2 == 1) := by
      rw [huj, h1, h2]
      cases k p.1
      · simp
      · rcases Nat.mod_two_eq_zero_or_one m with e | e
        · have : (m + 1) / 2 = m / 2 := by omega
          simp [e, this]
        · have : (m + 1) / 2 = m / 2 + 1 := by omega
          rcases Nat.mod_two_eq_zero_or_one (m / 2) with e' | e' <;>
            simp [e, this, e', Nat.add_mod]
    obtain ⟨ok', lo', hi', e', o1, o2, o3⟩ := ih (fun q hq => hl q (List.mem_cons_of_mem _ hq))
      (fun i => ok i && xor true (xor (u i) (v i))) (fun i => xor (lo i) (u i))
      (fun i => xor (hi i) (lo i && u i)) (m + if k p.1 then 1 else 0) hlo hhi
    refine ⟨ok', lo', hi', e.trans e', ?_, ?_, ?_⟩
    · rw [o1, huj, hvj]
      simp only [allEqual, List.all_cons]
      cases k p.1 <;> cases k p.2 <;> simp
    · rw [o2]
      simp only [trueCount, List.countP_cons]
      congr 2
      cases k p.1 <;> simp <;> omega
    · rw [o3]
      simp only [trueCount, List.countP_cons]
      congr 3
      omega

/-- The parities of monomials on all lanes. -/
def dotsLanes (ps : List (ℕ × ℕ)) (S : List ℕ) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun x _ ih => Nat.xor (lookupPattern ps x) ih) S

/-- The parities at the lane of a colouring. -/
theorem exists_dotsLanes {k : ℕ → Bool} {n j : ℕ} {ps : List (ℕ × ℕ)} (h : ReadsAt k n ps j) :
    ∀ (S : List ℕ), (∀ x ∈ S, ∃ q ∈ ps, bit q.1 x = true) →
      ∃ d, dotsLanes ps S = lanes n d ∧ monValue k S = if d j then -1 else 1 := by
  intro S
  induction S with
  | nil => exact fun _ => ⟨fun _ => false, (lanes_false n).symm, by simp [monValue]⟩
  | cons x S ih =>
    intro hS
    obtain ⟨b, hb, hbx⟩ := exists_lookupPattern h (hS x List.mem_cons_self)
    obtain ⟨d, hd, hdv⟩ := ih fun y hy => hS y (List.mem_cons_of_mem _ hy)
    refine ⟨fun i => xor (b i) (d i), ?_, ?_⟩
    · rw [show dotsLanes ps (x :: S) = Nat.xor (lookupPattern ps x) (dotsLanes ps S) from rfl,
        hb, hd, xor_lanes]
    · simp only [monValue, List.map_cons, List.prod_cons] at hdv ⊢
      rw [hdv, ← hbx]
      rcases Bool.eq_false_or_eq_true (b j) with h | h <;>
        rcases Bool.eq_false_or_eq_true (d j) with h' | h' <;> simp [h, h', sg]

/-- The part of two monomials with the product of their coefficients: on the first half of the
lanes where the count of colour `true` is even, on the second half where it is odd. -/
def pairLanes (sh one ok lo hi d d' : ℕ) (c : ℤ) : ℤ :=
  force (Nat.land ok (Nat.xor one lo)) fun e => force (Nat.land ok lo) fun o =>
    force (Nat.xor hi (Nat.xor d d')) fun s =>
      Int.mul c (Int.subNatNat (Nat.add e (Nat.mul sh o))
        (Nat.mul 2 (Nat.add (Nat.land e s) (Nat.mul sh (Nat.land o s)))))

/-- The parts of all pairs of monomials of two sums. -/
def monomialLanes (ps : List (ℕ × ℕ)) (sh one : ℕ) (c : ℤ) (T T' : List (ℤ × List ℕ))
    (ok lo hi : ℕ) : ℤ :=
  List.rec (motive := fun _ => ℤ) (Int.ofNat 0)
    (fun t _ ih => force (dotsLanes ps t.2) fun d =>
      List.rec (motive := fun _ => ℤ) ih
        (fun t' _ ih' => force (dotsLanes ps t'.2) fun d' =>
          Int.add (pairLanes sh one ok lo hi d d' (Int.mul c (Int.mul t.1 t'.1))) ih') T') T

/-- The power of `√2` in a product, as a factor on the lanes. -/
def lengthFactor (sh : ℕ) (L : ℕ) : ℕ :=
  Nat.mul (Nat.pow 2 (Nat.div L 2)) (Bool.rec (Nat.mul sh sh) 1 (Nat.beq (Nat.mod L 2) 0))

/-- The part of a product on four copies of the lanes, for the four numbers `1`, `i`, `√2`,
`√2 i`. -/
def summandLanes (ps : List (ℕ × ℕ)) (sh one : ℕ) (t : Summand) : ℤ :=
  Int.mul (Int.ofNat (lengthFactor sh (Nat.add t.2.1.flips.length t.2.2.flips.length)))
    (flipsLanes ps one t.2.1.flips
      (flipsLanes ps one t.2.2.flips
        (monomialLanes ps sh one t.1 t.2.1.terms t.2.2.terms)) one 0 0)

/-- A bound for the entries of the part of a product. -/
def summandBound (t : Summand) : ℕ :=
  Nat.mul (Nat.pow 2 (Nat.div (Nat.add t.2.1.flips.length t.2.2.flips.length) 2))
    (List.rec (motive := fun _ => ℕ) 0
      (fun u _ ih => List.rec (motive := fun _ => ℕ) ih
        (fun u' _ ih' => Nat.add (Int.natAbs (Int.mul t.1 (Int.mul u.1 u'.1))) ih') t.2.2.terms)
      t.2.1.terms)

/-- The number that four copies of the lanes hold at one lane. -/
noncomputable def quadValue (n j : ℕ) (f : ℕ → ℤ) : ℂ :=
  f j + f (n + j) * Complex.I + f (n + n + j) * (Real.sqrt 2 : ℂ) +
    f (n + n + (n + j)) * ((Real.sqrt 2 : ℂ) * Complex.I)

/-- The part of two monomials is packed, small and has their value at the lane. -/
theorem exists_pairLanes {n j : ℕ} (hj : j < n) (ok lo hi d d' : ℕ → Bool) (c : ℤ) (m : ℕ)
    (h1 : lo j = (m % 2 == 1)) (h2 : hi j = (m / 2 % 2 == 1)) :
    ∃ f : ℕ → ℤ, pairLanes (laneBase ^ n) (lanes n fun _ => true) (lanes n ok) (lanes n lo)
        (lanes n hi) (lanes n d) (lanes n d') c = packed (n + n) f ∧
      (∀ i, (f i).natAbs ≤ c.natAbs) ∧
      (f j : ℂ) + f (n + j) * Complex.I = if ok j then
        (c : ℂ) * Complex.I ^ m * (if d j then -1 else 1) * (if d' j then -1 else 1) else 0 := by
  set e := fun i => ok i && xor true (lo i) with he
  set o := fun i => ok i && lo i with ho
  set s := fun i => xor (hi i) (xor (d i) (d' i)) with hs
  set M := fun i => if i < n then e i else o (i - n) with hM
  set S := fun i => if i < n then e i && s i else o (i - n) && s (i - n) with hS
  refine ⟨fun i => c * (((M i).toNat : ℤ) - 2 * ((S i).toNat : ℤ)), ?_, fun i => ?_, ?_⟩
  · rw [packed_mul, show (fun i => ((M i).toNat : ℤ) - 2 * ((S i).toNat : ℤ)) =
      fun i => ((M i).toNat : ℤ) + (-2) * ((S i).toNat : ℤ) by funext i; ring,
      packed_add, packed_mul, packed_toNat, packed_toNat, hM, hS,
      lanes_append n n e o, lanes_append n n (fun i => e i && s i) (fun i => o i && s i)]
    unfold pairLanes
    simp only [force_eq, land_lanes, xor_lanes, Int.subNatNat_eq_coe, he, ho, hs, Nat.add_eq,
      Nat.mul_eq]
    show c * _ = _
    push_cast
    ring
  · rw [Int.natAbs_mul]
    refine (Nat.mul_le_mul_left _ ?_).trans (Nat.mul_one _).le
    simp only [hM, hS]
    split_ifs
    · cases e i <;> cases s i <;> simp
    · cases o (i - n) <;> cases s (i - n) <;> simp
  · have hn : ¬ n + j < n := by omega
    simp only [hM, hS, if_pos hj, if_neg hn, Nat.add_sub_cancel_left, he, ho, hs, h1, h2]
    have hm : Complex.I ^ m = (-1) ^ (m / 2) * Complex.I ^ (m % 2) := by
      rw [← Complex.I_sq, ← pow_mul, ← pow_add, Nat.div_add_mod]
    have hmm : ((-1 : ℂ)) ^ (m / 2) = if m / 2 % 2 == 1 then -1 else 1 := by
      rw [← Nat.mod_add_div (m / 2) 2, pow_add, pow_mul]
      rcases Nat.mod_two_eq_zero_or_one (m / 2) with e | e <;> simp [e]
    rw [hm, hmm]
    cases ok j
    · simp
    · rcases Nat.mod_two_eq_zero_or_one m with e | e <;>
        rcases Nat.mod_two_eq_zero_or_one (m / 2) with e' | e' <;>
          cases d j <;> cases d' j <;> simp [e, e'] <;> ring

/-- The parts of the pairs of monomials are packed, small and have their value at the lane. -/
theorem exists_monomialLanes {k : ℕ → Bool} {n j : ℕ} {ps : List (ℕ × ℕ)} (h : ReadsAt k n ps j)
    (ok lo hi : ℕ → Bool) (m : ℕ) (h1 : lo j = (m % 2 == 1)) (h2 : hi j = (m / 2 % 2 == 1))
    (c : ℤ) (T' : List (ℤ × List ℕ)) (hT' : ∀ t ∈ T', ∀ x ∈ t.2, ∃ q ∈ ps, bit q.1 x = true) :
    ∀ T : List (ℤ × List ℕ), (∀ t ∈ T, ∀ x ∈ t.2, ∃ q ∈ ps, bit q.1 x = true) →
    ∃ f : ℕ → ℤ, monomialLanes ps (laneBase ^ n) (lanes n fun _ => true) c T T' (lanes n ok)
        (lanes n lo) (lanes n hi) = packed (n + n) f ∧
      (∀ i, (f i).natAbs ≤ List.rec (motive := fun _ => ℕ) 0
        (fun u _ ih => List.rec (motive := fun _ => ℕ) ih
          (fun u' _ ih' => Nat.add (Int.natAbs (Int.mul c (Int.mul u.1 u'.1))) ih') T') T) ∧
      (f j : ℂ) + f (n + j) * Complex.I = if ok j then (c : ℂ) * Complex.I ^ m *
        ((T.map fun t => (t.1 : ℂ) * monValue k t.2).sum *
          (T'.map fun t => (t.1 : ℂ) * monValue k t.2).sum) else 0 := by
  intro T
  induction T with
  | nil => exact fun _ => ⟨fun _ => 0, (packed_zero _).symm, fun i => le_rfl, by simp⟩
  | cons t T ih =>
    intro hT
    obtain ⟨f, hf, hfb, hfv⟩ := ih fun u hu => hT u (List.mem_cons_of_mem _ hu)
    obtain ⟨d, hd, hdv⟩ := exists_dotsLanes h t.2 (hT t List.mem_cons_self)
    have inner : ∀ R : List (ℤ × List ℕ), (∀ u ∈ R, ∀ x ∈ u.2, ∃ q ∈ ps, bit q.1 x = true) →
        ∃ g : ℕ → ℤ, (List.rec (motive := fun _ => ℤ)
            (monomialLanes ps (laneBase ^ n) (lanes n fun _ => true) c T T' (lanes n ok)
              (lanes n lo) (lanes n hi))
            (fun t' _ ih' => force (dotsLanes ps t'.2) fun d' =>
              Int.add (pairLanes (laneBase ^ n) (lanes n fun _ => true) (lanes n ok) (lanes n lo)
                (lanes n hi) (lanes n d) d' (Int.mul c (Int.mul t.1 t'.1))) ih') R) =
              packed (n + n) g ∧
          (∀ i, (g i).natAbs ≤ List.rec (motive := fun _ => ℕ)
            (List.rec (motive := fun _ => ℕ) 0
              (fun u _ ih => List.rec (motive := fun _ => ℕ) ih
                (fun u' _ ih' => Nat.add (Int.natAbs (Int.mul c (Int.mul u.1 u'.1))) ih') T') T)
            (fun u' _ ih' => Nat.add (Int.natAbs (Int.mul c (Int.mul t.1 u'.1))) ih') R) ∧
          (g j : ℂ) + g (n + j) * Complex.I = if ok j then (c : ℂ) * Complex.I ^ m *
            ((T.map fun t => (t.1 : ℂ) * monValue k t.2).sum *
              (T'.map fun t => (t.1 : ℂ) * monValue k t.2).sum +
            (t.1 : ℂ) * monValue k t.2 * (R.map fun t => (t.1 : ℂ) * monValue k t.2).sum)
              else 0 := by
      intro R
      induction R with
      | nil => exact fun _ => ⟨f, hf, hfb, by simpa using hfv⟩
      | cons u R ihR =>
        intro hR
        obtain ⟨g, hg, hgb, hgv⟩ := ihR fun w hw => hR w (List.mem_cons_of_mem _ hw)
        obtain ⟨d', hd', hdv'⟩ := exists_dotsLanes h u.2 (hR u List.mem_cons_self)
        obtain ⟨p, hp, hpb, hpv⟩ :=
          exists_pairLanes h.1 ok lo hi d d' (Int.mul c (Int.mul t.1 u.1)) m h1 h2
        refine ⟨fun i => p i + g i, ?_, fun i => ?_, ?_⟩
        · rw [packed_add, ← hp, ← hg]
          show force (dotsLanes ps u.2) _ = _
          rw [force_eq, hd']
          rfl
        · exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add (hpb i) (hgb i))
        · push_cast
          rw [add_mul, add_add_add_comm, hpv, hgv, List.map_cons, List.sum_cons, hdv, hdv']
          cases ok j
          · simp
          · simp only [if_true]
            rw [show Int.mul c (Int.mul t.1 u.1) = c * (t.1 * u.1) from rfl]
            push_cast
            ring
    obtain ⟨g, hg, hgb, hgv⟩ := inner T' hT'
    refine ⟨g, ?_, hgb, ?_⟩
    · rw [← hg]
      show force (dotsLanes ps t.2) (fun d => List.rec (motive := fun _ => ℤ)
        (monomialLanes ps (laneBase ^ n) (lanes n fun _ => true) c T T' (lanes n ok) (lanes n lo)
          (lanes n hi))
        (fun t' _ ih' => force (dotsLanes ps t'.2) fun d' =>
          Int.add (pairLanes (laneBase ^ n) (lanes n fun _ => true) (lanes n ok) (lanes n lo)
            (lanes n hi) d d' (Int.mul c (Int.mul t.1 t'.1))) ih') T') = _
      rw [force_eq, hd]
    · rw [hgv, List.map_cons, List.sum_cons]
      split_ifs <;> ring

/-- The part of a product is packed, small and has its value at the lane. -/
theorem exists_summandLanes {k : ℕ → Bool} {n j : ℕ} {ps : List (ℕ × ℕ)} (h : ReadsAt k n ps j)
    (t : Summand)
    (ht : ∀ x ∈ t.2.1.points ++ t.2.2.points, ∃ q ∈ ps, bit q.1 x = true) :
    ∃ f : ℕ → ℤ, summandLanes ps (laneBase ^ n) (lanes n fun _ => true) t =
        packed (n + n + (n + n)) f ∧
      (∀ i, (f i).natAbs ≤ summandBound t) ∧ quadValue n j f = summandValue k t := by
  obtain ⟨c, E, E'⟩ := t
  have hfl : ∀ (F : Coefficient), (∀ x ∈ F.points, ∃ q ∈ ps, bit q.1 x = true) →
      ∀ p ∈ F.flips, (∃ q ∈ ps, bit q.1 p.1 = true) ∧ ∃ q ∈ ps, bit q.1 p.2 = true :=
    fun F hF p hp => ⟨hF _ (Coefficient.mem_points_of_flip hp).1,
      hF _ (Coefficient.mem_points_of_flip hp).2⟩
  have hE : ∀ x ∈ E.points, ∃ q ∈ ps, bit q.1 x = true :=
    fun x hx => ht x (List.mem_append_left _ hx)
  have hE' : ∀ x ∈ E'.points, ∃ q ∈ ps, bit q.1 x = true :=
    fun x hx => ht x (List.mem_append_right _ hx)
  obtain ⟨ok, lo, hi, e1, a1, b1, c1⟩ := exists_flipsLanes h
    (flipsLanes ps (lanes n fun _ => true) E'.flips
      (monomialLanes ps (laneBase ^ n) (lanes n fun _ => true) c E.terms E'.terms))
    E.flips (hfl E hE) (fun _ => true) (fun _ => false) (fun _ => false) 0 (by simp) (by simp)
  obtain ⟨ok', lo', hi', e2, a2, b2, c2⟩ := exists_flipsLanes h
    (monomialLanes ps (laneBase ^ n) (lanes n fun _ => true) c E.terms E'.terms)
    E'.flips (hfl E' hE') ok lo hi (0 + trueCount k E.flips) b1 c1
  obtain ⟨g, hg, hgb, hgv⟩ := exists_monomialLanes h ok' lo' hi' _ b2 c2 c E'.terms
    (fun u hu x hx => hE' x (Coefficient.mem_points_of_term hu hx)) E.terms
    (fun u hu x hx => hE x (Coefficient.mem_points_of_term hu hx))
  rw [lanes_false] at e1
  set L := E.flips.length + E'.flips.length with hL
  set f : ℕ → ℤ := fun i =>
    ((2 ^ (L / 2) : ℕ) : ℤ) * (if L % 2 = 0 then (if i < n + n then g i else 0)
      else (if i < n + n then 0 else g (i - (n + n)))) with hf
  have hlow : ∀ (M : ℕ) (u : ℕ → ℤ), packed (M + M) (fun i => if i < M then u i else 0) =
      packed M u ∧ packed (M + M) (fun i => if i < M then 0 else u (i - M)) =
        (laneBase : ℤ) ^ M * packed M u := by
    intro M u
    have key : ∀ (a b : ℕ) (v w : ℕ → ℤ),
        packed (a + b) (fun i => if i < a then v i else w (i - a)) =
          packed a v + (laneBase : ℤ) ^ a * packed b w := by
      intro a
      induction a with
      | zero => intro b v w; simp [packed]
      | succ a ih =>
        intro b v w
        rw [Nat.succ_add, packed, packed, pow_succ]
        have e : (fun i => if i + 1 < a + 1 then v (i + 1) else w (i + 1 - (a + 1))) =
            fun i => if i < a then v (i + 1) else w (i - a) := by
          funext i
          by_cases hi : i < a <;> simp [hi]
        rw [e, ih b (fun i => v (i + 1)) w]
        simp
        ring
    have h1 := key M M u (fun _ => 0)
    have h2 := key M M (fun _ => 0) u
    rw [packed_zero, mul_zero, add_zero] at h1
    rw [packed_zero, zero_add] at h2
    exact ⟨h1, h2⟩
  refine ⟨f, ?_, fun i => ?_, ?_⟩
  · rw [hf, packed_mul]
    show Int.mul _ (flipsLanes ps _ E.flips _ _ 0 0) = _
    rw [e1, e2, hg]
    show ((lengthFactor (laneBase ^ n) L : ℕ) : ℤ) * _ = _
    rcases Nat.mod_two_eq_zero_or_one L with hp | hp
    · simp only [hp, if_true, (hlow (n + n) g).1]
      have : lengthFactor (laneBase ^ n) L = 2 ^ (L / 2) := by
        show 2 ^ (L / 2) * Bool.rec _ 1 (Nat.beq (L % 2) 0) = _
        rw [hp]
        exact Nat.mul_one _
      rw [this]
    · simp only [hp, Nat.one_ne_zero, if_false, (hlow (n + n) g).2]
      have : lengthFactor (laneBase ^ n) L = 2 ^ (L / 2) * (laneBase ^ n * laneBase ^ n) := by
        show 2 ^ (L / 2) * Bool.rec (laneBase ^ n * laneBase ^ n) 1 (Nat.beq (L % 2) 0) = _
        rw [hp]
        rfl
      rw [this, ← pow_add]
      push_cast
      ring
  · rw [hf, Int.natAbs_mul, Int.natAbs_natCast]
    refine Nat.mul_le_mul_left _ ?_
    split_ifs
    · exact hgb i
    · exact Nat.zero_le _
    · exact Nat.zero_le _
    · exact hgb (i - (n + n))
  · have hj := h.1
    have i1 : j < n + n := by omega
    have i2 : n + j < n + n := by omega
    have i3 : ¬ n + n + j < n + n := by omega
    have i4 : ¬ n + n + (n + j) < n + n := by omega
    have hr : (Real.sqrt 2 : ℂ) ^ L = 2 ^ (L / 2) * (Real.sqrt 2 : ℂ) ^ (L % 2) := by
      have h2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
        rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
        norm_num
      rw [← h2, ← pow_mul, ← pow_add, Nat.div_add_mod]
    have hv : summandValue k (c, E, E') = (Real.sqrt 2 : ℂ) ^ L *
        ((g j : ℂ) + g (n + j) * Complex.I) := by
      rw [hgv, a2, a1]
      simp only [summandValue, Coefficient.value, prod_pairValue, Bool.true_and, Nat.zero_add]
      cases allEqual k E.flips <;> cases allEqual k E'.flips <;>
        simp [hL, pow_add] <;> ring
    rw [hv, hr]
    simp only [quadValue, hf, if_pos i1, if_pos i2, if_neg i3, if_neg i4, Nat.add_sub_cancel_left]
    rcases Nat.mod_two_eq_zero_or_one L with hp | hp <;> simp [hp] <;> ring

/-- The sum of the parts of products. -/
def totalLanes (ps : List (ℕ × ℕ)) (sh one : ℕ) (l : List Summand) : ℤ :=
  List.rec (motive := fun _ => ℤ) (Int.ofNat 0)
    (fun t _ ih => Int.add (summandLanes ps sh one t) ih) l

/-- The sum of the bounds of products. -/
def totalBound (l : List Summand) : ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun t _ ih => Nat.add (summandBound t) ih) l

/-- The sum of the parts is packed, small and has the value at the lane. -/
theorem exists_totalLanes {k : ℕ → Bool} {n j : ℕ} {ps : List (ℕ × ℕ)} (h : ReadsAt k n ps j) :
    ∀ l : List Summand,
    (∀ t ∈ l, ∀ x ∈ t.2.1.points ++ t.2.2.points, ∃ q ∈ ps, bit q.1 x = true) →
    ∃ f : ℕ → ℤ, totalLanes ps (laneBase ^ n) (lanes n fun _ => true) l =
        packed (n + n + (n + n)) f ∧
      (∀ i, (f i).natAbs ≤ totalBound l) ∧ quadValue n j f = (l.map (summandValue k)).sum := by
  intro l
  induction l with
  | nil => exact fun _ => ⟨fun _ => 0, (packed_zero _).symm, fun i => le_rfl, by simp [quadValue]⟩
  | cons t l ih =>
    intro hl
    obtain ⟨f, hf, hfb, hfv⟩ := ih fun u hu => hl u (List.mem_cons_of_mem _ hu)
    obtain ⟨g, hg, hgb, hgv⟩ := exists_summandLanes h t (hl t List.mem_cons_self)
    refine ⟨fun i => g i + f i, ?_, fun i => ?_, ?_⟩
    · rw [packed_add, ← hg, ← hf]
      rfl
    · exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add (hgb i) (hfb i))
    · rw [List.map_cons, List.sum_cons, ← hgv, ← hfv]
      simp only [quadValue]
      push_cast
      ring

/-- Packed patterns for all colourings of some classes, handed to a continuation with the shift
past all lanes and the number with every lane set. -/
def withPatterns {β : Type} (l : List ℕ) (out : ℕ → ℕ → List (ℕ × ℕ) → β) : β :=
  List.rec (motive := fun _ => (ℕ → ℕ → List (ℕ × ℕ) → β) → β)
    (fun out => out laneBase 1 [])
    (fun K _ ih out => ih fun sh one ps =>
      force (Nat.mul one sh) fun top => force (Nat.add one top) fun one' =>
        force (Nat.mul sh sh) fun sh' =>
          out sh' one' ((K, top) :: List.rec (motive := fun _ => List (ℕ × ℕ)) []
            (fun q _ r => force (Nat.add q.2 (Nat.mul sh q.2)) fun P => (q.1, P) :: r) ps))
    l out

/-- The continuation gets patterns with a lane for every colouring that is constant on the
classes. -/
theorem exists_withPatterns {β : Type} {k : ℕ → Bool} : ∀ (l : List ℕ),
    (∀ K ∈ l, ConstantOn k K) → ∀ (out : ℕ → ℕ → List (ℕ × ℕ) → β),
    ∃ n ps j, withPatterns l out = out (laneBase ^ n) (lanes n fun _ => true) ps ∧
      ReadsAt k n ps j ∧ ∀ K ∈ l, ∃ q ∈ ps, q.1 = K := by
  intro l
  induction l with
  | nil =>
    intro _ out
    refine ⟨1, [], 0, ?_, ⟨Nat.one_pos, by simp⟩, by simp⟩
    rw [pow_one]
    rfl
  | cons K l ih =>
    intro hl out
    obtain ⟨n, ps, j, he, ⟨hj, hps⟩, hmem⟩ := ih (fun L hL => hl L (List.mem_cons_of_mem _ hL))
      fun sh one ps => force (Nat.mul one sh) fun top => force (Nat.add one top) fun one' =>
        force (Nat.mul sh sh) fun sh' =>
          out sh' one' ((K, top) :: List.rec (motive := fun _ => List (ℕ × ℕ)) []
            (fun q _ r => force (Nat.add q.2 (Nat.mul sh q.2)) fun P => (q.1, P) :: r) ps)
    set ps' := ps.map fun q => (q.1, q.2 + laneBase ^ n * q.2) with hps'
    have hrec : (List.rec (motive := fun _ => List (ℕ × ℕ)) []
        (fun q _ r => (q.1, Nat.add q.2 (Nat.mul (laneBase ^ n) q.2)) :: r) ps) = ps' := by
      rw [hps']
      clear he hps hmem hps'
      induction ps with
      | nil => rfl
      | cons q ps ihp =>
        rw [List.map_cons, ← ihp]
        rfl
    have hone : (lanes (n + n) fun _ => true) =
        (lanes n fun _ => true) + laneBase ^ n * lanes n fun _ => true := by
      rw [← lanes_append]
      simp
    refine ⟨n + n, (K, laneBase ^ n * lanes n fun _ => true) :: ps', ?_⟩
    have hbody : withPatterns (K :: l) out =
        out (laneBase ^ (n + n)) (lanes (n + n) fun _ => true)
          ((K, laneBase ^ n * lanes n fun _ => true) :: ps') := by
      refine he.trans ?_
      simp only [force_eq, hrec]
      rw [hone, pow_add, mul_comm (laneBase ^ n) (lanes n _)]
      rfl
    have hcov : ∀ L ∈ K :: l, ∃ q ∈ (K, laneBase ^ n * lanes n fun _ => true) :: ps',
        q.1 = L := by
      intro L hL
      rcases List.mem_cons.1 hL with rfl | hL
      · exact ⟨_, List.mem_cons_self, rfl⟩
      · obtain ⟨q, hq, rfl⟩ := hmem L hL
        exact ⟨_, List.mem_cons_of_mem _ (List.mem_map.2 ⟨q, hq, rfl⟩), rfl⟩
    obtain ⟨col, hcol⟩ : ∃ col : Bool, ∀ x, bit K x = true → k x = col := by
      by_cases hx : ∃ x, bit K x = true
      · obtain ⟨z, hz⟩ := hx
        exact ⟨k z, fun x hx => hl K List.mem_cons_self x z hx hz⟩
      · exact ⟨false, fun x hx' => absurd ⟨x, hx'⟩ hx⟩
    refine ⟨if col then n + j else j, hbody, ⟨by cases col <;> simp <;> omega, ?_⟩, hcov⟩
    intro q hq
    rcases List.mem_cons.1 hq with rfl | hq
    · refine ⟨fun i => if i < n then false else true, ?_, fun x hx => ?_⟩
      · rw [lanes_append n n (fun _ => false) (fun _ => true), lanes_false, Nat.zero_add]
      · rw [hcol x hx]
        cases col <;> simp [hj]
    · rw [hps', List.mem_map] at hq
      obtain ⟨r, hr, rfl⟩ := hq
      obtain ⟨b, hb, hbx⟩ := hps r hr
      refine ⟨fun i => if i < n then b i else b (i - n), ?_, fun x hx => ?_⟩
      · rw [lanes_append n n b b, ← hb]
      · rw [← hbx x hx]
        cases col <;> simp [hj]

/-- The classes that meet used points, and the uncovered singletons of these. -/
def selectClasses (cs : List ℕ) (used : ℕ) (single : List ℕ) : List ℕ :=
  force (unionMask cs) fun cover =>
    List.rec (motive := fun _ => List ℕ)
      (List.rec (motive := fun _ => List ℕ) []
        (fun K _ ih => Bool.rec (K :: ih) ih (Nat.beq (Nat.land K cover) K)) single)
      (fun K _ ih => force K fun K' => Bool.rec (K' :: ih) ih (Nat.beq (Nat.land K' used) 0)) cs

/-- The selected classes are constant and cover the used points. -/
theorem selectClasses_spec {k : ℕ → Bool} {cs : List ℕ} {st : ℕ × List ℕ}
    (hc : ∀ K ∈ cs, ConstantOn k K) (hst : Covered k st) :
    (∀ K ∈ selectClasses cs st.1 st.2, ConstantOn k K) ∧
      ∀ x, bit st.1 x = true → ∃ K ∈ selectClasses cs st.1 st.2, bit K x = true := by
  have key : ∀ (l acc : List ℕ) (K : ℕ), K ∈ List.rec (motive := fun _ => List ℕ) acc
      (fun K _ ih => force K fun K' => Bool.rec (K' :: ih) ih (Nat.beq (Nat.land K' st.1) 0)) l ↔
        (K ∈ l ∧ K &&& st.1 ≠ 0) ∨ K ∈ acc := by
    intro l acc K
    induction l with
    | nil => simp
    | cons L l ih =>
      show K ∈ force L _ ↔ _
      rw [force_eq, show Nat.land L st.1 = L &&& st.1 from rfl]
      cases hb : Nat.beq (L &&& st.1) 0
      · have hne : L &&& st.1 ≠ 0 := fun e => by rw [e] at hb; simp at hb
        simp only [List.mem_cons, ih]
        constructor
        · rintro (rfl | ⟨h1, h2⟩ | h)
          · exact Or.inl ⟨Or.inl rfl, hne⟩
          · exact Or.inl ⟨Or.inr h1, h2⟩
          · exact Or.inr h
        · rintro (⟨rfl | h1, h2⟩ | h)
          · exact Or.inl rfl
          · exact Or.inr (Or.inl ⟨h1, h2⟩)
          · exact Or.inr (Or.inr h)
      · have he := Nat.eq_of_beq_eq_true hb
        simp only [List.mem_cons, ih]
        constructor
        · rintro (⟨h1, h2⟩ | h)
          · exact Or.inl ⟨Or.inr h1, h2⟩
          · exact Or.inr h
        · rintro (⟨rfl | h1, h2⟩ | h)
          · exact absurd he h2
          · exact Or.inl ⟨h1, h2⟩
          · exact Or.inr h
  have key' : ∀ (l : List ℕ) (C K : ℕ), K ∈ List.rec (motive := fun _ => List ℕ) []
      (fun K _ ih => Bool.rec (K :: ih) ih (Nat.beq (Nat.land K C) K)) l ↔
        K ∈ l ∧ K &&& C ≠ K := by
    intro l C K
    induction l with
    | nil => simp
    | cons L l ih =>
      show K ∈ Bool.rec (motive := fun _ => List ℕ) (L :: List.rec (motive := fun _ => List ℕ) []
        (fun K _ ih => Bool.rec (K :: ih) ih (Nat.beq (Nat.land K C) K)) l)
        (List.rec (motive := fun _ => List ℕ) []
          (fun K _ ih => Bool.rec (K :: ih) ih (Nat.beq (Nat.land K C) K)) l)
        (Nat.beq (L &&& C) L) ↔ _
      cases hb : Nat.beq (L &&& C) L
      · have hne : L &&& C ≠ L := fun e => by rw [e] at hb; simp at hb
        simp only [List.mem_cons, ih]
        constructor
        · rintro (rfl | ⟨h1, h2⟩)
          · exact ⟨Or.inl rfl, hne⟩
          · exact ⟨Or.inr h1, h2⟩
        · rintro ⟨rfl | h1, h2⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨h1, h2⟩
      · have he := Nat.eq_of_beq_eq_true hb
        simp only [List.mem_cons, ih]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨Or.inr h1, h2⟩
        · rintro ⟨rfl | h1, h2⟩
          · exact absurd he h2
          · exact ⟨h1, h2⟩
  unfold selectClasses
  rw [force_eq]
  refine ⟨fun K hK => ?_, fun x hx => ?_⟩
  · rcases (key _ _ _).1 hK with ⟨h1, -⟩ | h1
    · exact hc K h1
    · exact hst.1 K ((key' _ _ _).1 h1).1
  · by_cases hcov : bit (unionMask cs) x = true
    · obtain ⟨K, hK, hKx⟩ := exists_bit_of_bit_unionMask hcov
      refine ⟨K, (key _ _ _).2 (Or.inl ⟨hK, fun e => ?_⟩), hKx⟩
      have h0 : (K &&& st.1).testBit x = true := by
        rw [Nat.testBit_and, ← bit_eq_testBit, ← bit_eq_testBit, hKx, hx]
        rfl
      rw [e, Nat.zero_testBit] at h0
      cases h0
    · obtain ⟨K, hK, hKx⟩ := hst.2 x hx
      refine ⟨K, (key _ _ _).2 (Or.inr ((key' _ _ _).2 ⟨hK, fun e => hcov ?_⟩)), hKx⟩
      have h0 : (K &&& unionMask cs).testBit x = true := by rw [e, ← bit_eq_testBit, hKx]
      rw [Nat.testBit_and, Bool.and_eq_true] at h0
      rw [bit_eq_testBit]
      exact h0.2

/-- The evaluation of a sum of products at all colourings of the classes. -/
def checkVanishes (ps : List (ℕ × ℕ)) (l : List Summand) : Bool :=
  match addSummands l (0, []) with
  | (used, single) =>
    withPatterns (selectClasses (classes ps) used single) fun sh one pat =>
      Bool.rec false (Nat.beq (Int.natAbs (totalLanes pat sh one l)) 0)
        (Nat.blt (totalBound l) laneBase)

/-- **Soundness of the evaluation.** -/
theorem sum_value_eq_zero {ps : List (ℕ × ℕ)} {l : List Summand}
    (hc : checkVanishes ps l = true) {k : ℕ → Bool} (hk : ∀ p ∈ ps, k p.1 = k p.2) :
    (l.map (summandValue k)).sum = 0 := by
  obtain ⟨hst, hpts, -⟩ := Covered.addSummands (k := k) l (st := (0, []))
    ⟨by simp, fun x hx => by simp [bit_eq_testBit] at hx⟩
  obtain ⟨h1, h2⟩ := selectClasses_spec (constantOn_classes ps hk) hst
  obtain ⟨n, pat, j, he, hr, hmem⟩ := exists_withPatterns
    (selectClasses (classes ps) (addSummands l (0, [])).1 (addSummands l (0, [])).2) h1
    (fun sh one pat => Bool.rec (motive := fun _ => Bool) false
      (Nat.beq (Int.natAbs (totalLanes pat sh one l)) 0) (Nat.blt (totalBound l) laneBase))
  rw [show checkVanishes ps l = _ from he] at hc
  obtain ⟨f, hf, hfb, hfv⟩ := exists_totalLanes hr l fun t ht x hx => by
    obtain ⟨K, hK, hKx⟩ := h2 x (hpts t ht x hx)
    obtain ⟨q, hq, rfl⟩ := hmem K hK
    exact ⟨q, hq, hKx⟩
  cases hb : Nat.blt (totalBound l) laneBase
  · rw [hb] at hc
    cases hc
  rw [hb, hf] at hc
  have hzero : packed (n + n + (n + n)) f = 0 := Int.natAbs_eq_zero.1 (Nat.eq_of_beq_eq_true hc)
  have hlt : totalBound l < laneBase := Nat.blt_eq ▸ hb
  have h0 := eq_zero_of_packed_eq_zero _ f (fun i _ => (hfb i).trans_lt hlt) hzero
  have hj := hr.1
  rw [← hfv, quadValue, h0 j (by omega), h0 (n + j) (by omega), h0 (n + n + j) (by omega),
    h0 (n + n + (n + j)) (by omega)]
  simp

end ColourCycle

end KhovanovB
