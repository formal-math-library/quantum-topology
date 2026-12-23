/-
The relations of the twists of six generators crossing in a hexagon.
-/
import Canon.Lemmas.GenusTwoDAHA.Bracket
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Data.ZMod.Basic

/-!
# Twists of a hexagon of generators

Six generators of an algebra, indexed cyclically, form a hexagon when non-neighbours commute,
neighbours satisfy the q-Serre relations and opposite triples have the same double q-commutator.
A twist family has, for each index, an automorphism sending each neighbouring generator to its
q-commutator with that generator and fixing the others. Such a family satisfies the commutation
and braid relations, and the product of five consecutive twists rotates the hexagon. It follows
that this product has order six, that the reversed product is its inverse, and that the full
twist of three consecutive twists is the square of the opposite one.
-/

namespace GenusTwoDAHA

/-- Two indices of the hexagon are neighbours. -/
abbrev HexAdjacent (i l : ZMod 6) : Prop := l = i + 1 ∨ l = i - 1

variable {K : Type*} [Field K] {R : Type*} [Ring R] [Algebra K R]

/-- A family of twists of a hexagon of generators. -/
structure IsHexagonTwist (r : K) (x : ZMod 6 → R) (τ : ZMod 6 → (R ≃ₐ[K] R)) : Prop where
  /-- Generators that are not neighbours commute. -/
  comm : ∀ i l, ¬ HexAdjacent i l → Commute (x i) (x l)
  /-- The q-Serre relation of two neighbours. -/
  serre : ∀ i l, HexAdjacent i l → qBracket r (x i) (qBracket r (x l) (x i)) = x l
  /-- Opposite descending triples agree. -/
  triple_desc : ∀ i, qBracket r (x (i + 2)) (qBracket r (x (i + 1)) (x i)) =
    qBracket r (qBracket r (x (i - 1)) (x (i - 2))) (x (i - 3))
  /-- Opposite ascending triples agree. -/
  triple_asc : ∀ i, qBracket r (x (i - 2)) (qBracket r (x (i - 1)) (x i)) =
    qBracket r (qBracket r (x (i + 1)) (x (i + 2))) (x (i + 3))
  /-- A twist moves each neighbour to a q-commutator. -/
  adjacent : ∀ i l, HexAdjacent i l → τ i (x l) = qBracket r (x l) (x i)
  /-- A twist fixes every other generator. -/
  fixed : ∀ i l, ¬ HexAdjacent i l → τ i (x l) = x l
  /-- The six elements generate the algebra. -/
  adjoin_eq_top : Algebra.adjoin K (Set.range x) = ⊤

namespace IsHexagonTwist

variable {r : K} {x : ZMod 6 → R} {τ : ZMod 6 → (R ≃ₐ[K] R)} (h : IsHexagonTwist r x τ)

include h

/-- Reflecting the indices gives another hexagon. -/
theorem reflect (c : ZMod 6) :
    IsHexagonTwist r (fun i => x (c - i)) (fun i => τ (c - i)) := by
  have hadj : ∀ i l, HexAdjacent (c - i) (c - l) ↔ HexAdjacent i l := by
    intro i l; revert c i l; decide
  refine ⟨fun i l hl => h.comm _ _ ((hadj i l).not.mpr hl),
    fun i l hl => h.serre _ _ ((hadj i l).mpr hl), fun i => ?_, fun i => ?_,
    fun i l hl => h.adjacent _ _ ((hadj i l).mpr hl),
    fun i l hl => h.fixed _ _ ((hadj i l).not.mpr hl), ?_⟩
  · simpa only [sub_add_eq_sub_sub, sub_sub_eq_add_sub, add_sub_right_comm] using
      h.triple_asc (c - i)
  · simpa only [sub_add_eq_sub_sub, sub_sub_eq_add_sub, add_sub_right_comm] using
      h.triple_desc (c - i)
  · refine le_antisymm le_top (h.adjoin_eq_top.ge.trans (Algebra.adjoin_mono ?_))
    rintro _ ⟨i, rfl⟩
    exact ⟨c - i, by simp⟩

/-- Automorphisms that agree on the generators are equal. -/
theorem ext {f g : R ≃ₐ[K] R} (hfg : ∀ l, f (x l) = g (x l)) : f = g := by
  have e : f.toAlgHom = g.toAlgHom :=
    AlgHom.ext_of_adjoin_eq_top h.adjoin_eq_top fun v ⟨l, hl⟩ => by subst hl; exact hfg l
  exact AlgEquiv.ext fun v => DFunLike.congr_fun e v

/-- A twist fixes its own generator. -/
theorem fixed_self (i : ZMod 6) : τ i (x i) = x i := h.fixed i i (by revert i; decide)

/-- A twist carries the q-commutator of a neighbour with its generator to the neighbour's
partner. -/
theorem apply_apply {i l : ZMod 6} (hil : HexAdjacent i l) : τ i (τ l (x i)) = x l := by
  rw [h.adjacent l i (by revert i l; decide), map_qBracket, h.fixed_self, h.adjacent i l hil]
  exact h.serre i l hil

/-- Twists of generators that are not neighbours commute. -/
theorem commute {i k : ZMod 6} (hik : ¬ HexAdjacent i k) : Commute (τ i) (τ k) := by
  have hki : ¬ HexAdjacent k i := by revert i k; decide
  refine h.ext fun l => ?_
  simp only [AlgEquiv.mul_apply]
  by_cases hi : HexAdjacent i l <;> by_cases hk : HexAdjacent k l
  · rw [h.adjacent k l hk, h.adjacent i l hi, map_qBracket, map_qBracket, h.adjacent i l hi,
      h.adjacent k l hk, h.fixed i k hik, h.fixed k i hki, qBracket_right_comm (h.comm i k hik)]
  · rw [h.fixed k l hk, h.adjacent i l hi, map_qBracket, h.fixed k l hk, h.fixed k i hki]
  · rw [h.fixed i l hi, h.adjacent k l hk, map_qBracket, h.fixed i l hi, h.fixed i k hik]
  · rw [h.fixed k l hk, h.fixed i l hi, h.fixed k l hk]

/-- Twists of neighbours satisfy the braid relation. -/
theorem braid {i k : ZMod 6} (hik : HexAdjacent i k) :
    τ i * τ k * τ i = τ k * τ i * τ k := by
  have hki : HexAdjacent k i := by revert i k; decide
  refine h.ext fun l => ?_
  simp only [AlgEquiv.mul_apply]
  by_cases hi : HexAdjacent i l <;> by_cases hk : HexAdjacent k l
  · exact ((by decide : ∀ i k l : ZMod 6, HexAdjacent i k → HexAdjacent i l → ¬ HexAdjacent k l)
      i k l hik hi hk).elim
  · rcases eq_or_ne l k with rfl | hlk
    · rw [h.fixed_self, h.apply_apply hki, h.fixed_self]
    have hc : Commute (x l) (x k) := h.comm l k (by revert i k l; decide)
    rw [h.fixed k l hk, h.adjacent i l hi]
    simp only [map_qBracket]
    rw [h.fixed k l hk, h.apply_apply hik, h.adjacent i l hi, h.adjacent k i hki]
    exact qBracket_assoc hc
  · rcases eq_or_ne l i with rfl | hli
    · rw [h.fixed_self, h.apply_apply hik, h.fixed_self]
    have hc : Commute (x l) (x i) := h.comm l i (by revert i k l; decide)
    rw [h.fixed i l hi, h.adjacent k l hk]
    simp only [map_qBracket]
    rw [h.fixed i l hi, h.apply_apply hki, h.adjacent k l hk, h.adjacent i k hik]
    exact (qBracket_assoc hc).symm
  · rw [h.fixed i l hi, h.fixed k l hk, h.fixed i l hi, h.fixed k l hk]

/-- The product of five consecutive twists rotates the generators. -/
theorem rotation_apply (l : ZMod 6) :
    (τ 1 * τ 2 * τ 3 * τ 4 * τ 5) (x l) = x (l + 1) := by
  obtain rfl | rfl | rfl | rfl | rfl | rfl :
      l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 ∨ l = 5 ∨ l = 0 := by revert l; decide
  all_goals simp only [AlgEquiv.mul_apply]
  · rw [h.fixed 5 1 (by decide), h.fixed 4 1 (by decide), h.fixed 3 1 (by decide),
      h.apply_apply (i := 1) (l := 2) (by decide)]
    rfl
  · rw [h.fixed 5 2 (by decide), h.fixed 4 2 (by decide),
      h.apply_apply (i := 2) (l := 3) (by decide), h.fixed 1 3 (by decide)]
    rfl
  · rw [h.fixed 5 3 (by decide), h.apply_apply (i := 3) (l := 4) (by decide),
      h.fixed 2 4 (by decide), h.fixed 1 4 (by decide)]
    rfl
  · rw [h.apply_apply (i := 4) (l := 5) (by decide), h.fixed 3 5 (by decide),
      h.fixed 2 5 (by decide), h.fixed 1 5 (by decide)]
    rfl
  · have e : qBracket r (x 5) (qBracket r (x 4) (x 3)) =
        qBracket r (qBracket r (x 2) (x 1)) (x 0) := h.triple_desc 3
    rw [h.fixed_self, h.adjacent 4 5 (by decide), map_qBracket, h.fixed 3 5 (by decide),
      h.adjacent 3 4 (by decide), e, map_qBracket (τ 2), map_qBracket (τ 2), h.fixed_self,
      h.adjacent 2 1 (by decide), h.serre 2 1 (by decide), h.fixed 2 0 (by decide), map_qBracket,
      h.fixed_self, h.adjacent 1 0 (by decide), h.serre 1 0 (by decide)]
    rfl
  · have e : qBracket r (x 0) (qBracket r (x 5) (x 4)) =
        qBracket r (qBracket r (x 3) (x 2)) (x 1) := h.triple_desc 4
    rw [h.adjacent 5 0 (by decide), map_qBracket, h.fixed 4 0 (by decide),
      h.adjacent 4 5 (by decide), e, map_qBracket (τ 3), map_qBracket (τ 3), h.fixed_self,
      h.adjacent 3 2 (by decide), h.serre 3 2 (by decide), h.fixed 3 1 (by decide), map_qBracket (τ 2),
      h.fixed_self, h.adjacent 2 1 (by decide), h.serre 2 1 (by decide), h.fixed_self]
    rfl

/-- A power of the rotation moves the generators by as many steps. -/
theorem rotation_pow_apply (n : ℕ) (l : ZMod 6) :
    ((τ 1 * τ 2 * τ 3 * τ 4 * τ 5) ^ n) (x l) = x (l + n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', AlgEquiv.mul_apply, ih, h.rotation_apply, Nat.cast_succ, add_assoc]

/-- The rotation has order six. -/
theorem rotation_pow_six : (τ 1 * τ 2 * τ 3 * τ 4 * τ 5) ^ 6 = 1 := by
  refine h.ext fun l => ?_
  rw [h.rotation_pow_apply, show ((6 : ℕ) : ZMod 6) = 0 from rfl]
  simp

/-- The reversed product of five twists is the inverse of the rotation. -/
theorem reversed_mul_rotation :
    τ 5 * τ 4 * τ 3 * τ 2 * τ 1 * (τ 1 * τ 2 * τ 3 * τ 4 * τ 5) = 1 := by
  refine h.ext fun l => ?_
  have h' := (h.reflect 0).rotation_apply (0 - (l + 1))
  simp only [show (0 : ZMod 6) - 1 = 5 by decide, show (0 : ZMod 6) - 2 = 4 by decide,
    show (0 : ZMod 6) - 3 = 3 by decide, show (0 : ZMod 6) - 4 = 2 by decide,
    show (0 : ZMod 6) - 5 = 1 by decide] at h'
  rw [AlgEquiv.mul_apply, h.rotation_apply]
  convert h' using 2 <;> simp

/-- Conjugation by the rotation moves each twist by one step. -/
theorem rotation_conj (i : ZMod 6) :
    (τ 1 * τ 2 * τ 3 * τ 4 * τ 5) * τ i = τ (i + 1) * (τ 1 * τ 2 * τ 3 * τ 4 * τ 5) := by
  refine h.ext fun l => ?_
  rw [AlgEquiv.mul_apply _ (τ i), AlgEquiv.mul_apply (τ (i + 1)), h.rotation_apply]
  have hadj : HexAdjacent (i + 1) (l + 1) ↔ HexAdjacent i l := by revert i l; decide
  by_cases hl : HexAdjacent i l
  · rw [h.adjacent i l hl, map_qBracket, h.rotation_apply, h.rotation_apply,
      h.adjacent _ _ (hadj.mpr hl)]
  · rw [h.fixed i l hl, h.rotation_apply, h.fixed _ _ (hadj.not.mpr hl)]

/-- The twists of two neighbours, three times over, fix both generators. -/
theorem pair_pow_three_apply {i k : ZMod 6} (hik : HexAdjacent i k) :
    ((τ i * τ k) ^ 3) (x i) = x i := by
  have e : (τ i * τ k) ^ 3 = τ i * τ k * τ i * (τ k * τ i * τ k) := by
    simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  have hki : HexAdjacent k i := (by decide : ∀ i k : ZMod 6, HexAdjacent i k → HexAdjacent k i) i k hik
  have d₁ : (τ i * τ k * τ i) (x i) = x k := by
    rw [AlgEquiv.mul_apply, h.fixed_self, AlgEquiv.mul_apply, h.apply_apply hik]
  have d₂ : (τ k * τ i * τ k) (x k) = x i := by
    rw [AlgEquiv.mul_apply, h.fixed_self, AlgEquiv.mul_apply, h.apply_apply hki]
  rw [e, AlgEquiv.mul_apply, ← h.braid hik, d₁]
  rw [← h.braid hik] at d₂
  exact d₂

/-- The outer twist of a chain of three, applied to the generator beyond it. -/
theorem chain_apply_outer : (τ 3 * τ 2 * τ 1 * (τ 1 * τ 2 * τ 3)) (x 4) = (τ 5 ^ 2) (x 4) := by
  have hP' : (τ 5 * τ 4) * (τ 3 * τ 2 * τ 1 * (τ 1 * τ 2 * τ 3)) * (τ 4 * τ 5) = 1 := by
    simpa only [mul_assoc] using h.reversed_mul_rotation
  have hU : τ 3 * τ 2 * τ 1 * (τ 1 * τ 2 * τ 3) = (τ 5 * τ 4)⁻¹ * (τ 4 * τ 5)⁻¹ :=
    eq_mul_inv_iff_mul_eq.mpr (eq_inv_of_mul_eq_one_right (by simpa only [mul_assoc] using hP'))
  have hfix : (τ 4 * τ 5) ^ 3 = τ 4 * τ 5 ^ 2 * τ 4 * τ 5 ^ 2 := by
    calc (τ 4 * τ 5) ^ 3
        = τ 4 * τ 5 * (τ 4 * τ 5 * τ 4) * τ 5 := by
          simp only [pow_succ, pow_zero, one_mul, mul_assoc]
      _ = τ 4 * τ 5 * (τ 5 * τ 4 * τ 5) * τ 5 := by rw [h.braid (i := 4) (by decide)]
      _ = τ 4 * τ 5 ^ 2 * τ 4 * τ 5 ^ 2 := by simp only [sq, mul_assoc]
  have e : (τ 5 * τ 4)⁻¹ * (τ 4 * τ 5)⁻¹ = τ 5 ^ 2 * ((τ 4 * τ 5) ^ 3)⁻¹ := by
    rw [hfix]
    simp only [sq, mul_inv_rev, mul_assoc, mul_inv_cancel_left]
  rw [hU, e]
  have e45 : (((τ 4 * τ 5) ^ 3)⁻¹) (x 4) = x 4 := by
    conv_lhs => rw [← h.pair_pow_three_apply (i := 4) (k := 5) (by decide)]
    exact ((τ 4 * τ 5) ^ 3).symm_apply_apply _
  rw [AlgEquiv.mul_apply, e45]

/-- The full twist of three consecutive twists is the square of the opposite one. -/
theorem chain_pow_four : (τ 1 * τ 2 * τ 3) ^ 4 = τ 5 ^ 2 := by
  have c : ∀ i k, ¬ HexAdjacent i k → τ i * τ k = τ k * τ i := fun i k hik => h.commute hik
  have hl := braid_pow_four_left (h.braid (i := 1) (k := 2) (by decide))
    (h.braid (i := 2) (k := 3) (by decide)) (c 1 3 (by decide))
  have hr := braid_pow_four_right (h.braid (i := 1) (k := 2) (by decide))
    (h.braid (i := 2) (k := 3) (by decide)) (c 1 3 (by decide))
  set Q := τ 1 * τ 2 * τ 3
  have q₁ : Q (x 1) = x 2 := by
    rw [AlgEquiv.mul_apply, h.fixed 3 1 (by decide), AlgEquiv.mul_apply,
      h.apply_apply (i := 1) (l := 2) (by decide)]
  have q₂ : Q (x 2) = x 3 := by
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, h.apply_apply (i := 2) (l := 3) (by decide),
      h.fixed 1 3 (by decide)]
  have q₃ : (Q * Q) (x 3) = x 1 := by
    have e : Q * Q = τ 1 * τ 2 * τ 1 * (τ 3 * τ 2 * τ 3) := by
      calc Q * Q = τ 1 * τ 2 * (τ 3 * τ 1) * τ 2 * τ 3 := by simp only [Q, mul_assoc]
        _ = τ 1 * τ 2 * (τ 1 * τ 3) * τ 2 * τ 3 := by rw [c 1 3 (by decide)]
        _ = _ := by simp only [mul_assoc]
    simp only [e, AlgEquiv.mul_apply, h.fixed_self,
      h.apply_apply (i := 3) (l := 2) (by decide), h.apply_apply (i := 2) (l := 1) (by decide)]
  have fixed_by : ∀ (f : R ≃ₐ[K] R) (n : ℕ) (v : R), f v = v → (f ^ n) v = v := by
    intro f n v hv
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ, AlgEquiv.mul_apply, hv, ih]
  refine h.ext fun l => ?_
  have hQ4 : Q ^ 4 = Q * Q * (Q * Q) := by simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  obtain rfl | rfl | rfl | rfl | rfl | rfl :
      l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 5 ∨ l = 4 ∨ l = 0 := by revert l; decide
  · rw [fixed_by (τ 5) 2 (x 1) (h.fixed _ _ (by decide)), hQ4, AlgEquiv.mul_apply,
      AlgEquiv.mul_apply Q Q (x 1), q₁, q₂, q₃]
  · rw [fixed_by (τ 5) 2 (x 2) (h.fixed _ _ (by decide)), hQ4, AlgEquiv.mul_apply,
      AlgEquiv.mul_apply Q Q (x 2), q₂, AlgEquiv.mul_apply]
    have := congrArg Q q₃
    rw [AlgEquiv.mul_apply, q₁] at this
    exact this
  · rw [fixed_by (τ 5) 2 (x 3) (h.fixed _ _ (by decide)), hQ4, AlgEquiv.mul_apply, q₃,
      AlgEquiv.mul_apply, q₁, q₂]
  · rw [fixed_by (τ 5) 2 (x 5) (h.fixed_self 5),
      fixed_by Q 4 (x 5) (by simp [Q, h.fixed _ 5 (show ¬ HexAdjacent 1 5 by decide),
        h.fixed _ 5 (show ¬ HexAdjacent 2 5 by decide),
        h.fixed _ 5 (show ¬ HexAdjacent 3 5 by decide)])]
  · have hu := h.chain_apply_outer
    rw [hl, AlgEquiv.mul_apply, hu]
    have hc : Commute ((τ 1 * τ 2) ^ 3) (τ 5 ^ 2) :=
      ((h.commute (i := 1) (k := 5) (by decide)).mul_left (h.commute (by decide))).pow_pow 3 2
    rw [← AlgEquiv.mul_apply, hc.eq, AlgEquiv.mul_apply, fixed_by (τ 1 * τ 2) 3]
    rw [AlgEquiv.mul_apply, h.fixed 2 4 (by decide), h.fixed 1 4 (by decide)]
  · have hu := (h.reflect 4).chain_apply_outer
    simp only [show (4 : ZMod 6) - 1 = 3 by decide, show (4 : ZMod 6) - 2 = 2 by decide,
      show (4 : ZMod 6) - 3 = 1 by decide, show (4 : ZMod 6) - 4 = 0 by decide,
      show (4 : ZMod 6) - 5 = 5 by decide] at hu
    rw [hr, AlgEquiv.mul_apply, fixed_by (τ 2 * τ 3) 3]
    · exact hu
    · rw [AlgEquiv.mul_apply, h.fixed 3 0 (by decide), h.fixed 2 0 (by decide)]

end IsHexagonTwist

end GenusTwoDAHA
