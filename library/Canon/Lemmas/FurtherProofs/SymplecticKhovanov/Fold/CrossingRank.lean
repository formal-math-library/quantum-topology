/-
Values of pairs of crossingless matchings, and of such pairs with one half twist.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Fold.ArcCalculus

/-!
# One half twist

In a calculus of small arcs and half twists let a half twist of a small arc keep values.  A pair of
crossingless matchings then has the value of a few circles, and so has such a pair with one half
twist: the crossing can always be undone.

## Main definitions

* `SeidelSmith.ArcCalculus.IsTurning`: half twists of small arcs keep values.

## Main results

* `SeidelSmith.ArcCalculus.IsTurning.exists_capped`: a small arc against a word of arcs.
* `SeidelSmith.ArcCalculus.IsTurning.pairing_arcs`: crossingless matchings.
* `SeidelSmith.ArcCalculus.IsTurning.pairing_arcs_twist`: the same with one half twist.
* `SeidelSmith.ArcCalculus.IsTurning.exists_pairing_eq_circles`: the value is that of some circles.
-/

open SymplecticKhovanov.ArcWord List

namespace SeidelSmith.ArcCalculus

variable {Obj V : Type*} (S : ArcCalculus Obj V) {A B O : Obj} {i j l p r : ℕ} {b c : Bool}
  {u v : List ℕ}

/-- The half twist of a small arc does not change values. -/
structure IsTurning : Prop where
  left : ∀ {i b A B}, S.size B = S.size A + 1 → i ≤ 2 * S.size A →
    S.pairing (S.twist i b (S.cup i A)) B = S.pairing (S.cup i A) B
  right : ∀ {i b A B}, S.size A = S.size B + 1 → i ≤ 2 * S.size B →
    S.pairing A (S.twist i b (S.cup i B)) = S.pairing A (S.cup i B)

variable {S}

/-- A half twist of an arc and a neighbouring point. -/
theorem twist_cup_succ (b : Bool) (hi : i < 2 * S.size A) :
    S.twist i b (S.cup (i + 1) A) = S.twist (i + 1) (!b) (S.cup i A) := by
  rw [S.cup_succ (!b) hi]
  have h := S.twist_not (j := i) (b := !b) (A := S.twist (i + 1) (!b) (S.cup i A)) (by simp; omega)
  rwa [Bool.not_not] at h

/-- A half twist of an arc and a neighbouring point. -/
theorem twist_succ_cup (b : Bool) (hi : i < 2 * S.size A) :
    S.twist (i + 1) b (S.cup i A) = S.twist i (!b) (S.cup (i + 1) A) := by
  rw [twist_cup_succ _ hi, Bool.not_not]

/-- **The other snake.** -/
theorem IsTurning.pairing_cup_symm (h : S.IsTurning) (hs : S.size A = S.size B)
    (hi : i < 2 * S.size A) : S.pairing (S.cup (i + 1) A) (S.cup i B) = S.pairing A B := by
  have h1 := h.right (i := i) (b := true) (A := S.cup (i + 1) A) (B := B) (by simp [hs]) (by omega)
  rw [← h1, S.pairing_twist_right _ (by simp [hs]) (by simp; omega), Bool.not_true,
    twist_cup_succ _ hi, Bool.not_false, ← Bool.not_false,
    ← S.pairing_twist_right _ (by simp [hs]) (by simp; omega), twist_succ_cup _ (hs ▸ hi),
    S.pairing_twist_right _ (by simp [hs]) (by simp; omega), h.left (by simp [hs]) (by omega),
    S.pairing_cup hs hi]

/-- A point that passes others on the left of an arc. -/
theorem exists_pairing_pull (hi : r + l + 1 ≤ i) (hA : i ≤ 2 * S.size A) :
    ∃ A', S.size A' = S.size A ∧
      (∀ C, S.size C = S.size A + 1 →
        S.pairing (S.cup i A) (S.pull r b l C) = S.pairing (S.cup i A') C) ∧
      ∀ D, S.size D = S.size A → S.pairing A (S.pull r b l D) = S.pairing A' D := by
  induction l with
  | zero => exact ⟨A, rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  | succ l ih =>
    obtain ⟨A', h, h1, h2⟩ := ih (by omega)
    refine ⟨S.twist (r + l) (!b) A', by simp [h], fun C hC => ?_, fun D hD => ?_⟩
    · rw [pull, h1 _ (by simpa using hC), S.pairing_twist_right _ (by simp [h, hC])
        (by simp; omega), S.cup_twist_left (by omega) (by omega)]
    · rw [pull, h2 _ (by simpa using hD), S.pairing_twist_right _ (by simp [h, hD]) (by omega)]

/-- **A snake round a block on the other side.** -/
theorem IsTurning.pairing_cup_arcs_left (h : S.IsTurning) (hu : IsBlock p u)
    (hs : S.size A = S.size B + u.length) (hp : p < 2 * S.size B) :
    S.pairing (S.cup (p + 2 * u.length + 1) A) (S.arcs (u.map (· + 1)) (S.cup p B)) =
      S.pairing A (S.arcs (u.map (· + 1)) B) := by
  obtain ⟨A', h0, h1, h2⟩ := S.exists_pairing_pull (r := p) (l := 2 * u.length) (b := true)
    (i := p + 2 * u.length + 1) (A := A) le_rfl (by omega)
  rw [S.arcs_succ hu true (by simp; omega), h1 _ (by simp; omega), S.arcs_succ hu true hp,
    h2 _ (by simp; omega), S.arcs_cup hu le_rfl hp.le,
    h.pairing_cup_symm (by simp; omega) (by omega)]

/-! ### Words of arcs -/

theorem IsBlock.map_add (hu : IsBlock r u) (k : ℕ) : IsBlock (r + k) (u.map (· + k)) := by
  induction u with
  | nil => trivial
  | cons i u ih =>
    exact ⟨Nat.add_le_add_right hu.1 k, by have := hu.2.1; simp; omega, ih hu.2.2⟩

/-- An arc on the left of a block. -/
theorem cup_arcs (hu : IsBlock r u) (hi : i ≤ r) (hr : r ≤ 2 * S.size A) :
    S.cup i (S.arcs u A) = S.arcs (u.map (· + 2)) (S.cup i A) := by
  induction u with
  | nil => rfl
  | cons j u ih =>
    obtain ⟨h, h', hu⟩ := hu
    change S.cup i (S.cup j (S.arcs u A)) = S.cup (j + 2) (S.arcs _ _)
    rw [S.cup_cup (by omega) (by simp; omega), ih hu]

/-- Every arc of the word is put in on the left of the last point. -/
def IsLeft : List ℕ → Prop
  | [] => True
  | i :: u => i ≤ 2 * u.length + 1 ∧ IsLeft u

theorem IsBlock.isLeft (hv : IsBlock r v) (hu : IsLeft u) (hr : r ≤ 2 * u.length + 1) :
    IsLeft (v ++ u) := by
  induction v with
  | nil => exact hu
  | cons i v ih => exact ⟨by have := hv.2.1; simp; omega, ih hv.2.2⟩

/-- **Two neighbouring points in a word of arcs:** they are joined, or the second one is joined to a
point on its right, or the first one to a point on its left. -/
theorem exists_block (hO : S.size O = 1) (hu : IsLeft u) (hi : i + 1 ≤ 2 * u.length) :
    ∃ v u', IsLeft u' ∧ v.length + u'.length + 1 = u.length ∧
      (v = [] ∧ S.arcs u O = S.cup i (S.arcs u' O) ∨
        IsBlock i v ∧ i ≤ 2 * u'.length + 1 ∧
          S.arcs u O = S.arcs (v.map (· + 2)) (S.cup (i + 1) (S.arcs u' O)) ∨
        ∃ p, IsBlock p v ∧ i = p + 2 * v.length + 1 ∧
          S.arcs u O = S.arcs (v.map (· + 1)) (S.cup p (S.arcs u' O))) := by
  induction u generalizing i with
  | nil => simp at hi
  | cons a u ih =>
    obtain ⟨ha, hu⟩ := hu
    rw [List.length_cons] at hi ⊢
    change ∃ v u', _ ∧ _ ∧ (_ ∧ S.cup a (S.arcs u O) = _ ∨ _ ∧ _ ∧ S.cup a (S.arcs u O) = _ ∨
      ∃ p, _ ∧ _ ∧ S.cup a (S.arcs u O) = _)
    obtain h | rfl | rfl | rfl | h : i + 2 ≤ a ∨ a = i + 1 ∨ a = i ∨ i = a + 1 ∨ a + 2 ≤ i := by
      omega
    · obtain ⟨v, u', hu', hl, ⟨rfl, h1⟩ | ⟨hv, h2, h1⟩ | ⟨p, hv, rfl, h1⟩⟩ :=
        ih hu (i := i) (by omega)
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ a by omega)
        rw [List.length_nil] at hl
        exact ⟨[], k :: u', ⟨by omega, hu'⟩, by simp; omega, .inl ⟨rfl, by
          rw [h1]
          exact (S.cup_cup (by omega) (by simp [hO]; omega)).symm⟩⟩
      · by_cases h3 : a ≤ i + 2 + 2 * v.length
        · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ a by omega)
          exact ⟨k :: v, u', hu', by simp; omega, .inr (.inl ⟨⟨by omega, by omega, hv⟩, h2, by
            rw [h1]
            rfl⟩)⟩
        · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 * v.length + 2 ≤ a by omega)
          refine ⟨v, k :: u', ⟨by omega, hu'⟩, by simp; omega, .inr (.inl ⟨hv, by simp; omega, ?_⟩)⟩
          have h4 := S.arcs_cup (A := S.cup (i + 1) (S.arcs u' O)) (i := k + 2) (hv.map_add 2)
            (by omega) (by simp [hO]; omega)
          rw [List.length_map, ← S.cup_cup (by omega) (by simp [hO]; omega)] at h4
          rw [h1]
          refine Eq.trans ?_ h4.symm
          congr 1
          omega
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 * v.length + 2 ≤ a by omega)
        refine ⟨v, k :: u', ⟨by omega, hu'⟩, by simp; omega, .inr (.inr ⟨p, hv, rfl, ?_⟩)⟩
        have h4 := S.arcs_cup (A := S.cup p (S.arcs u' O)) (i := k + 2) (hv.map_add 1)
          (by omega) (by simp [hO]; omega)
        rw [List.length_map, ← S.cup_cup (by omega) (by simp [hO]; omega)] at h4
        rw [h1]
        refine Eq.trans ?_ h4.symm
        congr 1
        omega
    · exact ⟨[], u, hu, by simp, .inr (.inl ⟨trivial, by omega, rfl⟩)⟩
    · exact ⟨[], u, hu, by simp, .inl ⟨rfl, rfl⟩⟩
    · exact ⟨[], u, hu, by simp, .inr (.inr ⟨a, trivial, rfl, rfl⟩)⟩
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ i by omega)
      obtain ⟨v, u', hu', hl, ⟨rfl, h1⟩ | ⟨hv, h2, h1⟩ | ⟨p, hv, rfl, h1⟩⟩ :=
        ih hu (i := k) (by omega)
      · rw [List.length_nil] at hl
        exact ⟨[], a :: u', ⟨by omega, hu'⟩, by simp; omega, .inl ⟨rfl, by
          rw [h1]
          exact S.cup_cup (by omega) (by simp [hO]; omega)⟩⟩
      · refine ⟨v.map (· + 2), a :: u', ⟨by omega, hu'⟩, by simp; omega,
          .inr (.inl ⟨hv.map_add 2, by simp; omega, ?_⟩)⟩
        rw [h1, cup_arcs (hv.map_add 2) (by omega) (by simp [hO]; omega),
          S.cup_cup (by omega) (by simp [hO]; omega)]
        rfl
      · by_cases h3 : a ≤ p
        · refine ⟨v.map (· + 2), a :: u', ⟨by omega, hu'⟩, by simp; omega,
            .inr (.inr ⟨p + 2, hv.map_add 2, by simp; omega, ?_⟩)⟩
          rw [h1, cup_arcs (hv.map_add 1) (by omega) (by simp [hO]; omega),
            S.cup_cup (by omega) (by simp [hO]; omega)]
          simp [arcs, List.map_map, Function.comp_def, Nat.add_right_comm]
        · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ a by omega)
          exact ⟨l :: v, u', hu', by simp; omega, .inr (.inr ⟨p, ⟨by omega, by omega, hv⟩,
            by simp; omega, by
              rw [h1]
              rfl⟩)⟩

/-- The values of the pairs in the opposite order. -/
def IsTurning.op (h : S.IsTurning) : ArcCalculus Obj V where
  __ := S
  pairing A B := S.pairing B A
  pairing_twist hs hj := S.pairing_twist hs.symm (hs ▸ hj)
  pairing_cup hs hi := h.pairing_cup_symm hs.symm (hs ▸ hi)

theorem IsTurning.isTurning_op (h : S.IsTurning) : h.op.IsTurning where
  left := h.right
  right := h.left

/-- **A small arc against a word of arcs** closes a circle, or it can be pulled straight. -/
theorem IsTurning.exists_capped (h : S.IsTurning) (hO : S.size O = 1) (hu : IsLeft u)
    (hi : i + 1 ≤ 2 * u.length) : ∃ u', IsLeft u' ∧ u'.length + 1 = u.length ∧
      (S.arcs u O = S.cup i (S.arcs u' O) ∨ ∀ A, S.size A = u.length →
        S.pairing (S.cup i A) (S.arcs u O) = S.pairing A (S.arcs u' O)) := by
  obtain ⟨v, u', hu', hl, ⟨rfl, h1⟩ | ⟨hv, h2, h1⟩ | ⟨p, hv, rfl, h1⟩⟩ := exists_block hO hu hi
  · exact ⟨u', hu', by simpa using hl, .inl h1⟩
  · refine ⟨v ++ u', hv.isLeft hu' h2, by simpa using hl, .inr fun A hA => ?_⟩
    rw [h1, S.pairing_cup_arcs hv (by simp [hO]; omega) (by simp [hO]; omega), arcs, arcs, arcs,
      List.foldr_append]
  · refine ⟨v.map (· + 1) ++ u', (hv.map_add 1).isLeft hu' (by omega), by simpa using hl,
      .inr fun A hA => ?_⟩
    rw [h1, h.pairing_cup_arcs_left hv (by simp [hO]; omega) (by simp [hO]; omega), arcs, arcs,
      arcs, List.foldr_append]

section Property

variable {P : V → Prop} {O' : Obj} {w : List ℕ} (h : S.IsTurning)
  (hP : ∀ {i A B}, S.size A = S.size B → i ≤ 2 * S.size A → P (S.pairing A B) →
    P (S.pairing (S.cup i A) (S.cup i B))) (hO : S.size O = 1) (hO' : S.size O' = 1)
  (h0 : P (S.pairing O O'))

include h hP hO hO' h0

/-- **Crossingless matchings.**  A property of values that circles keep. -/
theorem IsTurning.pairing_arcs (hu : IsLeft u) (hv : IsLeft v) (hl : u.length = v.length) :
    P (S.pairing (S.arcs u O) (S.arcs v O')) := by
  induction v generalizing u with
  | nil =>
    obtain rfl := List.length_eq_zero_iff.1 hl
    exact h0
  | cons i v ih =>
    obtain ⟨hi, hv⟩ := hv
    rw [List.length_cons] at hl
    obtain ⟨u', hu', hl', h1 | h1⟩ := h.isTurning_op.exists_capped hO hu (i := i) (by omega)
    · change S.arcs u O = S.cup i (S.arcs u' O) at h1
      change P (S.pairing _ (S.cup i (S.arcs v O')))
      rw [h1]
      exact hP (by simp [hO, hO']; omega) (by simp [hO]; omega) (ih hu' hv (by omega))
    · exact (h1 (S.arcs v O') ((S.size_arcs _ _).trans (by omega))).symm ▸ ih hu' hv (by omega)

/-- **One crossing.**  The same for crossingless matchings with one half twist. -/
theorem IsTurning.pairing_arcs_twist (hu : IsLeft u) (hv : IsLeft (v ++ w))
    (hl : u.length = v.length + w.length) (hj : j + 1 ≤ 2 * w.length) :
    P (S.pairing (S.arcs u O) (S.arcs v (S.twist j b (S.arcs w O')))) := by
  generalize hn : u.length = n
  induction n generalizing u v w j b with
  | zero => omega
  | succ n ih =>
    have hw : IsLeft w := by
      clear hl ih
      induction v with
      | nil => exact hv
      | cons i v ih => exact ih hv.2
    -- an arc after the half twist
    have key : ∀ {i v w j b}, IsLeft (v ++ w) → i + 1 ≤ 2 * u.length →
        u.length = v.length + w.length + 1 → j + 1 ≤ 2 * w.length →
        P (S.pairing (S.arcs u O) (S.cup i (S.arcs v (S.twist j b (S.arcs w O'))))) := by
      intro i v w j b hv hi hl hj
      obtain ⟨u', hu', hl', h1 | h1⟩ := h.isTurning_op.exists_capped hO hu hi
      · change S.arcs u O = S.cup i (S.arcs u' O) at h1
        rw [h1]
        exact hP (by simp [hO, hO']; omega) (by simp [hO]; omega)
          (ih hu' hv (by omega) hj (by omega))
      · have h2 : S.size (S.arcs v (S.twist j b (S.arcs w O'))) = u.length := by
          simp [hO']
          omega
        exact (h1 _ h2).symm ▸ ih hu' hv (by omega) hj (by omega)
    obtain _ | ⟨i, v⟩ := v
    · -- the half twist comes last
      obtain _ | ⟨c, w⟩ := w
      · simp at hj
      obtain _ | ⟨a, u⟩ := u
      · simp at hl
      have hc := hw.1
      have ha := hu.1
      simp only [List.length_cons, List.length_nil] at hj hl hn key
      have hA : S.size (S.arcs u O) = S.size (S.arcs w O') := by simp [hO, hO']; omega
      have hA' : S.size (S.arcs u O) = u.length + 1 := by simp [hO, Nat.add_comm]
      change P (S.pairing (S.cup a (S.arcs u O)) (S.twist j b (S.cup c (S.arcs w O'))))
      obtain h1 | rfl | h1 | hcj : j + 2 ≤ c ∨ c = j ∨ c + 2 ≤ j ∨
          c = j + 1 ∨ j = c + 1 := by omega
      · rw [← S.cup_twist_left h1 (by omega)]
        exact key (v := []) hw.2 (by omega) (by simp; omega) (by omega)
      · rw [h.right (by simp [hA]) (by omega)]
        exact h.pairing_arcs hP hO hO' h0 hu hw (by simp; omega)
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ j by omega)
        rw [← S.cup_twist_right (by omega) (by omega)]
        exact key (v := []) hw.2 (by omega) (by simp; omega) (by omega)
      -- the same on the other side
      change P (S.pairing _ (S.twist j b (S.arcs (c :: w) O')))
      have hB : S.size (S.arcs (c :: w) O') = u.length + 2 := by simp [hO']; omega
      have key' : ∀ {k b}, k + 1 ≤ 2 * u.length → a + 1 ≤ 2 * (w.length + 1) →
          P (S.pairing (S.cup a (S.twist k (!b) (S.arcs u O))) (S.arcs (c :: w) O')) := by
        intro k b hk ha
        obtain ⟨w', hw', hl', h2⟩ := h.exists_capped hO' hw (i := a) (by simpa using ha)
        have h3 : P (S.pairing (S.twist k (!b) (S.arcs u O)) (S.arcs w' O')) := by
          rw [← S.pairing_twist_right _ (by simp [hO, hO']; simp at hl'; omega) (by omega)]
          exact ih hu.2 (v := []) hw' (by simp at hl' ⊢; omega) (by simp at hl'; omega) (by omega)
        obtain h2 | h2 := h2
        · rw [h2]
          exact hP (by simp [hO, hO']; simp at hl'; omega) (by simp [hO]; omega) h3
        · rwa [h2 _ (by simp [hO]; omega)]
      obtain h2 | rfl | h2 | h2 | h2 : j + 2 ≤ a ∨ a = j ∨ a + 2 ≤ j ∨ a = j + 1 ∨ j = a + 1 := by
        omega
      · rw [S.pairing_twist_right _ (by simp [hB]; omega) (by simp; omega),
          ← S.cup_twist_left h2 (by omega)]
        exact key' (by omega) (by omega)
      · rw [S.pairing_twist_right _ (by simp [hB]; omega) (by simp; omega),
          h.left (by simp [hB]; omega) (by omega)]
        exact h.pairing_arcs hP hO hO' h0 hu hw (by simp; omega)
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ j by omega)
        rw [S.pairing_twist_right _ (by simp [hB]; omega) (by simp; omega),
          ← S.cup_twist_right (by omega) (by omega)]
        exact key' (by omega) (by omega)
      · subst h2
        change P (S.pairing _ (S.twist j b (S.cup c (S.arcs w O'))))
        obtain rfl | rfl := hcj
        · rw [twist_cup_succ _ (by omega), S.pairing_twist_right _ (by simp [hA]) (by simp; omega),
            h.left (by simp [hA]) (by omega), h.pairing_cup_symm hA (by omega)]
          exact h.pairing_arcs hP hO hO' h0 hu.2 hw.2 (by omega)
        · rw [twist_succ_cup _ (by omega), S.pairing_twist_right _ (by simp [hA]) (by simp; omega),
            ← S.cup_twist_left le_rfl (by omega),
            h.pairing_cup_symm (by simp [hA]) (by simp; omega),
            ← S.pairing_twist_right _ hA (by omega)]
          exact ih hu.2 (v := []) hw.2 (by simp; omega) (by omega) (by omega)
      · subst h2
        change P (S.pairing _ (S.twist (a + 1) b (S.cup c (S.arcs w O'))))
        obtain rfl | hc' := hcj
        · rw [twist_cup_succ _ (by omega), S.pairing_twist_right _ (by simp [hA]) (by simp; omega),
            ← S.cup_twist_right le_rfl (by omega), S.pairing_cup (by simp [hA]) (by simp; omega),
            ← S.pairing_twist_right _ hA (by omega)]
          exact ih hu.2 (v := []) hw.2 (by simp; omega) (by omega) (by omega)
        · obtain rfl : a = c := by omega
          rw [twist_succ_cup _ (by omega), S.pairing_twist_right _ (by simp [hA]) (by simp; omega),
            h.left (by simp [hA]) (by omega), S.pairing_cup hA (by omega)]
          exact h.pairing_arcs hP hO hO' h0 hu.2 hw.2 (by omega)
    · exact key hv.2 (by have := hv.1; simp at this hl; omega) (by simp at hl; omega) hj

end Property

/-! ### Circles -/

variable {O' : Obj} {n : ℕ} {w : List ℕ}

variable (S)

/-- Circles can be moved to the left. -/
theorem pairing_cup_eq (hs : S.size A = S.size B) (hi : i ≤ 2 * S.size A) :
    S.pairing (S.cup i A) (S.cup i B) = S.pairing (S.cup 0 A) (S.cup 0 B) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [S.cup_succ true hi, S.cup_succ true (hs ▸ hi), S.pairing_twist (by simp [hs])
      (by simp; omega), S.pairing_twist (by simp [hs]) (by simp; omega), ih (by omega)]

theorem arcs_replicate_cup (hi : i ≤ 2 * S.size A) :
    S.arcs (replicate n 0) (S.cup i A) = S.cup (i + 2 * n) (S.arcs (replicate n 0) A) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change S.cup 0 (S.arcs (replicate n 0) _) = S.cup _ (S.cup 0 (S.arcs (replicate n 0) A))
    rw [ih, S.cup_cup (Nat.zero_le _) (by simp; omega)]
    rfl

theorem arcs_replicate_twist (hj : j + 2 ≤ 2 * S.size A) :
    S.arcs (replicate n 0) (S.twist j b A) = S.twist (j + 2 * n) b (S.arcs (replicate n 0) A) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change S.cup 0 (S.arcs (replicate n 0) _) = S.twist _ b (S.cup 0 (S.arcs (replicate n 0) A))
    rw [ih, S.cup_twist_right (Nat.zero_le _) (by simp; omega)]
    rfl

/-- The values of pairs with circles added on the left. -/
def withCircles : ArcCalculus Obj (ℕ → V) where
  __ := S
  pairing A B n := S.pairing (S.arcs (replicate n 0) A) (S.arcs (replicate n 0) B)
  pairing_twist hs hj := funext fun n => by
    rw [S.arcs_replicate_twist hj, S.arcs_replicate_twist (hs ▸ hj),
      S.pairing_twist (by simpa using hs) (by simp; omega)]
  pairing_cup hs hi := funext fun n => by
    rw [S.arcs_replicate_cup hi.le, S.arcs_replicate_cup (hs ▸ hi), Nat.add_right_comm,
      S.pairing_cup (by simpa using hs) (by simp; omega)]

variable {S}

theorem IsTurning.withCircles (h : S.IsTurning) : S.withCircles.IsTurning where
  left {i b A B} (hs : S.size B = S.size A + 1) (hi : i ≤ 2 * S.size A) := funext fun n => by
    change S.pairing (S.arcs _ (S.twist i b (S.cup i A))) _ = S.pairing (S.arcs _ (S.cup i A)) _
    rw [S.arcs_replicate_twist (by simp; omega), S.arcs_replicate_cup hi,
      h.left (by simp [hs, Nat.add_right_comm]) (by simp; omega)]
  right {i b A B} (hs : S.size A = S.size B + 1) (hi : i ≤ 2 * S.size B) := funext fun n => by
    change S.pairing _ (S.arcs _ (S.twist i b (S.cup i B))) = S.pairing _ (S.arcs _ (S.cup i B))
    rw [S.arcs_replicate_twist (by simp; omega), S.arcs_replicate_cup hi,
      h.right (by simp [hs, Nat.add_right_comm]) (by simp; omega)]

/-- **A pair of crossingless matchings with one half twist** has the value of some circles. -/
theorem IsTurning.exists_pairing_eq_circles (h : S.IsTurning) (hO : S.size O = 1)
    (hO' : S.size O' = 1) (hu : IsLeft u) (hv : IsLeft (v ++ w))
    (hl : u.length = v.length + w.length) (hj : j + 1 ≤ 2 * w.length) :
    ∃ c, S.pairing (S.arcs u O) (S.arcs v (S.twist j b (S.arcs w O'))) =
      S.pairing (S.arcs (replicate c 0) O) (S.arcs (replicate c 0) O') := by
  let P (f : ℕ → V) : Prop := ∃ c, ∀ k, f k =
    S.pairing (S.arcs (replicate (k + c) 0) O) (S.arcs (replicate (k + c) 0) O')
  obtain ⟨c, hc⟩ : P (S.withCircles.pairing (S.withCircles.arcs u O)
      (S.withCircles.arcs v (S.withCircles.twist j b (S.withCircles.arcs w O')))) :=
    h.withCircles.pairing_arcs_twist (fun {i A B} hs hi ⟨c, hc⟩ => ⟨c + 1, fun k => by
      change S.size A = S.size B at hs
      change i ≤ 2 * S.size A at hi
      change S.pairing (S.arcs (replicate k 0) (S.cup i A)) (S.arcs (replicate k 0) (S.cup i B)) = _
      rw [S.arcs_replicate_cup hi, S.arcs_replicate_cup (hs ▸ hi),
        S.pairing_cup_eq (by simpa using hs) (by simp; omega), ← Nat.add_assoc, Nat.add_right_comm]
      exact hc (k + 1)⟩)
      hO hO' ⟨0, fun k => rfl⟩ hu hv hl hj
  exact ⟨c, (hc 0).trans (by rw [Nat.zero_add])⟩

end SeidelSmith.ArcCalculus
