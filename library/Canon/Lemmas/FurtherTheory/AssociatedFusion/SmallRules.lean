/-
The walk rules of the groups O(1) and O(2).
-/
import Canon.Lemmas.BoxRule.YoungDiagram
import Canon.Lemmas.KazhdanWenzl.BCD.BoxLevel
import Canon.Lemmas.KazhdanWenzl.BCD.BoxWalk
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# The walk rules of `O(1)` and `O(2)`

* `FurtherTheory.AssociatedFusion.exists_isBoxRule_orthogonalOne`: at loop value one there is a walk
  rule on the empty diagram and the one box.
* `FurtherTheory.AssociatedFusion.exists_isBoxRule_orthogonalTwo`: for `r = q` and loop value two
  there is a walk rule on infinitely many diagrams: the rows and, unless `q ^ 2 = -1`, the column
  of two boxes.

Write `a = level y` for the eigenvalue `a` with `1 + η a = y`. The step back has the number
`(r ^ 2 y)⁻¹`, and the next boxes in the row and in the column have `q ^ 2 y` and `(q ^ 2)⁻¹ y`. For
`O(2)` the generating function at a vertex is `1 / (u - level x) + 1 / (u - level x⁻¹)`, and a step
with the number `y`, which is `x` or `x⁻¹`, leads to a vertex with the number `q ^ 2 y` or its
inverse.
-/

open Filter TubaWenzl

namespace FurtherTheory.AssociatedFusion

universe w

variable {k : Type w} [Field k] {P : Param k}

/-- The eigenvalue `a` with `1 + η a = y`. -/
def level (P : Param k) (y : k) : k := (y - 1) / P.eta

/-- The number `y` of an eigenvalue. -/
theorem one_add_level (hη : P.eta ≠ 0) (y : k) : 1 + P.eta * level P y = y := by
  rw [level, mul_div_cancel₀ _ hη, add_sub_cancel]

/-- Different numbers have different eigenvalues. -/
theorem level_injective (hη : P.eta ≠ 0) : Function.Injective (level P) := fun a b h => by
  rw [← one_add_level hη a, h, one_add_level hη]

/-- The distance to an eigenvalue. -/
theorem sub_level (hη : P.eta ≠ 0) (u y : k) : u - level P y = (1 + P.eta * u - y) / P.eta := by
  rw [level]; field_simp; ring

/-- The next step in the row multiplies by `q ^ 2`. -/
theorem right_level (hη : P.eta ≠ 0) (y : k) :
    P.right (level P y) = level P ((P.q : k) ^ 2 * y) := by
  have hq := P.q.ne_zero
  rw [level, level, Param.right, eq_div_iff hη, add_mul, mul_assoc, div_mul_cancel₀ _ hη, Param.eta]
  field_simp; ring

/-- The next step in the column divides by `q ^ 2`. -/
theorem below_level (hη : P.eta ≠ 0) (y : k) :
    P.below (level P y) = level P (((P.q : k) ^ 2)⁻¹ * y) := by
  have hq := P.q.ne_zero
  rw [level, level, Param.below, eq_div_iff hη, add_mul, mul_assoc, div_mul_cancel₀ _ hη, Param.eta]
  field_simp; ring

/-- The step back. -/
theorem conj_level (hη : P.eta ≠ 0) {y : k} (hy : y ≠ 0) :
    P.conj (level P y) = level P (((P.r : k) ^ 2)⁻¹ * y⁻¹) := by
  have hr := P.r.ne_zero
  have h := P.skein
  rw [← Param.eta] at h
  rw [Param.conj, one_add_level hη, level, level, div_eq_div_iff hy hη]
  field_simp
  have h' : (P.r : k) ^ 2 - 1 = P.r * (P.eta * (P.d - 1)) := by rw [← h]; field_simp
  linear_combination h'

/-- The factor of the recursion at the step with the number `y`. -/
theorem factor_level (hη : P.eta ≠ 0) {y : k} (hy : y ≠ 0) (u : k) :
    P.factor (level P y) u =
      (1 + P.eta * u - y) ^ 2 * (1 + P.eta * u - (P.q : k) ^ 2 * (((P.r : k) ^ 2)⁻¹ * y⁻¹)) *
        (1 + P.eta * u - ((P.q : k) ^ 2)⁻¹ * (((P.r : k) ^ 2)⁻¹ * y⁻¹)) /
      ((1 + P.eta * u - ((P.r : k) ^ 2)⁻¹ * y⁻¹) ^ 2 * (1 + P.eta * u - (P.q : k) ^ 2 * y) *
        (1 + P.eta * u - ((P.q : k) ^ 2)⁻¹ * y)) := by
  simp only [Param.factor, conj_level hη hy, right_level hη, below_level hη, sub_level hη, div_pow,
    div_mul_div_comm]
  rw [div_div_div_cancel_right₀]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hη) hη) hη

/-! ### The group `O(1)` -/

/-- Two rows differ by one box when their lengths do. -/
theorem adjacent_hrow {a b : ℕ} :
    Adjacent (YoungDiagram.hrow a) (YoungDiagram.hrow b) ↔ b = a + 1 ∨ a = b + 1 := by
  unfold Adjacent
  rw [YoungDiagram.hrow_le_hrow, YoungDiagram.hrow_le_hrow, YoungDiagram.card_hrow,
    YoungDiagram.card_hrow]
  omega

/-- A row is determined by its length. -/
theorem hrow_injective : Function.Injective YoungDiagram.hrow := fun a b h => by
  simpa [YoungDiagram.card_hrow] using congrArg YoungDiagram.card h

/-- **The walk rule of `O(1)`.** -/
theorem exists_isBoxRule_orthogonalOne (hd : P.d = 1) :
    ∃ (Γ : WalkRule P) (f : Γ.V → YoungDiagram), Γ.IsBoxRule {⊥, oneBox} f := by
  have hc : P.conj 0 = 0 := by simp [Param.conj, hd]
  let Γ : WalkRule P :=
    { V := Bool
      nbr a := {!a}
      root := false
      deg := Bool.toNat
      D _ := 1
      val _ _ := 0
      mem_nbr_symm h := by simp_all
      deg_nbr {a b} h := by cases a <;> simp_all
      deg_root := rfl
      eq_root_of_deg {a} h := by cases a <;> simp_all
      exists_lower {a} h := ⟨!a, by simp, by cases a <;> simp_all⟩
      D_ne _ := one_ne_zero
      D_root := rfl
      sum_D _ := by simp [hd]
      val_root _ := rfl
      one_add_ne _ := by simp
      val_back _ := hc.symm
      val_injOn {a b c} hb hc _ _ _ := by simp_all
      recursion _ := by
        filter_upwards [eventually_cofinite_ne 0, eventually_cofinite_ne (P.right 0),
          eventually_cofinite_ne (P.below 0)] with u h0 h1 h2
        rw [Param.factor, hc, div_self, mul_one]
        · simp
        · exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 (sub_ne_zero.2 h0)) (sub_ne_zero.2 h1))
            (sub_ne_zero.2 h2)
      step {a b c} _ _ h1 h2 := by have := c.toNat_le; omega
      swap {a b c} _ _ h1 h2 := by have := c.toNat_le; omega
      diamond {a b c} h1 h2 := by simp_all }
  refine ⟨Γ, fun a => YoungDiagram.hrow a.toNat,
    ⟨fun a b h => ?_, ?_, YoungDiagram.hrow_zero, fun a b => ?_⟩⟩
  · have := hrow_injective h
    cases a <;> cases b <;> simp_all
  · show Set.range (fun a : Bool => YoungDiagram.hrow a.toNat) = _
    ext μ
    simp [YoungDiagram.hrow_zero, YoungDiagram.hrow_one]
  · rw [adjacent_hrow]
    cases a <;> cases b <;> simp [Γ]

/-! ### The group `O(2)` -/

/-- The generating function of `O(2)` as a product. -/
theorem gen_identity {q p y z U : k} (hqp : q * p = 1) (hyz : y * z = 1) (h0 : U ≠ 0)
    (h1 : U - p ≠ 0) (h2 : U + p ≠ 0) (h3 : U - y ≠ 0) (h4 : U - z ≠ 0) :
    (q - p) / (U - y) + (q - p) / (U - z) + (p / U - (q - p) * U / ((U - p) * (U + p))) =
      q * (U ^ 2 - 1) * ((U - p ^ 2 * y) * (U - p ^ 2 * z)) /
        (U * ((U - p) * (U + p)) * ((U - y) * (U - z))) := by
  field_simp
  linear_combination (p * (y + z) * U ^ 3 + p ^ 3 * y * z - (2 * p + p ^ 3 * y * z) * U ^ 2) * hqp +
    (2 * p - p ^ 3 - q) * U ^ 2 * hyz

/-- The shift for `r = q` and loop value two. -/
theorem shift_eq (hη : P.eta ≠ 0) (hr : P.r = P.q) (hd : P.d = 2) (u : k) :
    P.shift u = (P.q : k)⁻¹ / (1 + P.eta * u) - P.eta * (1 + P.eta * u) /
      ((1 + P.eta * u - (P.q : k)⁻¹) * (1 + P.eta * u + (P.q : k)⁻¹)) := by
  have hq := P.q.ne_zero
  have h : 2 * u + P.eta * u ^ 2 + (P.q : k)⁻¹ * (2 - 1) =
      (1 + P.eta * u - (P.q : k)⁻¹) * (1 + P.eta * u + (P.q : k)⁻¹) / P.eta := by
    rw [eq_div_iff hη]
    have e : P.eta * (P.q : k)⁻¹ = 1 - (P.q : k)⁻¹ ^ 2 := by
      rw [Param.eta]; field_simp
    linear_combination e
  rw [Param.shift, hr, hd, h, div_div_eq_mul_div, mul_comm _ P.eta]

/-- The generating function of `O(2)` at a vertex with the number `x`. -/
def vertexGen (P : Param k) (x u : k) : k := 1 / (u - level P x) + 1 / (u - level P x⁻¹)

/-- It is the same for `x` and for `x⁻¹`. -/
theorem vertexGen_inv (x u : k) : vertexGen P x⁻¹ u = vertexGen P x u := by
  rw [vertexGen, vertexGen, inv_inv, add_comm]

/-- **The recursion of `O(2)`** along a step from `y` to `q ^ 2 y`. -/
theorem recursion_up (hη : P.eta ≠ 0) (hr : P.r = P.q) (hd : P.d = 2) {y : k} (hy : y ≠ 0) :
    ∀ᶠ u : k in cofinite, vertexGen P ((P.q : k) ^ 2 * y) u + P.shift u =
      (vertexGen P y u + P.shift u) * P.factor (level P y) u := by
  have hq := P.q.ne_zero
  have key : ∀ c : k, ∀ᶠ u : k in cofinite, 1 + P.eta * u - c ≠ 0 := fun c => by
    filter_upwards [eventually_cofinite_ne (level P c)] with u hu h0
    exact hu (sub_eq_zero.1 (by rw [sub_level hη, h0, zero_div]))
  filter_upwards [key 0, key (P.q : k)⁻¹, key (-(P.q : k)⁻¹), key y, key y⁻¹,
    key ((P.q : k) ^ 2 * y), key ((P.q : k)⁻¹ ^ 2 * y⁻¹), key ((P.q : k)⁻¹ ^ 2 * y)]
    with u h0 h1 h2 h3 h4 h5 h6 h7
  rw [sub_zero] at h0
  rw [sub_neg_eq_add] at h2
  have e1 := gen_identity (mul_inv_cancel₀ hq) (mul_inv_cancel₀ hy) h0 h1 h2 h3 h4
  have e2 := gen_identity (y := (P.q : k) ^ 2 * y) (z := (P.q : k)⁻¹ ^ 2 * y⁻¹)
    (mul_inv_cancel₀ hq) (by field_simp) h0 h1 h2 h5 h6
  rw [← Param.eta] at e1 e2
  simp only [vertexGen, factor_level hη hy, shift_eq hη hr hd, sub_level hη, one_div_div, hr]
  rw [e1, mul_inv, ← inv_pow, e2,
    show (P.q : k) ^ 2 * ((P.q : k)⁻¹ ^ 2 * y⁻¹) = y⁻¹ by field_simp,
    show (P.q : k)⁻¹ ^ 2 * ((P.q : k) ^ 2 * y) = y by field_simp]
  clear e1 e2 key
  generalize 1 + P.eta * u = U at *
  generalize (P.q : k) ^ 2 * y = y' at *
  generalize (P.q : k)⁻¹ ^ 2 * ((P.q : k)⁻¹ ^ 2 * y⁻¹) = t at *
  generalize (P.q : k)⁻¹ ^ 2 * y⁻¹ = z' at *
  generalize (P.q : k)⁻¹ ^ 2 * y = s at *
  generalize (P.q : k)⁻¹ = p at *
  generalize y⁻¹ = z at *
  field_simp

/-- The recursion of `O(2)` along the step back. -/
theorem recursion_down (hη : P.eta ≠ 0) (hr : P.r = P.q) (hd : P.d = 2) {y : k} (hy : y ≠ 0) :
    ∀ᶠ u : k in cofinite, vertexGen P y u + P.shift u =
      (vertexGen P ((P.q : k) ^ 2 * y) u + P.shift u) *
        P.factor (level P ((P.q : k) ^ 2 * y)⁻¹) u := by
  have hq := P.q.ne_zero
  filter_upwards [recursion_up hη hr hd
    (inv_ne_zero (mul_ne_zero (pow_ne_zero 2 hq) hy))] with u hu
  rwa [vertexGen_inv, show (P.q : k) ^ 2 * ((P.q : k) ^ 2 * y)⁻¹ = y⁻¹ by field_simp,
    vertexGen_inv] at hu

/-- The neighbours in a half line. -/
def lineNbr : ℕ → Finset ℕ
  | 0 => {1}
  | n + 1 => {n, n + 2}

/-- Neighbours differ by one. -/
theorem mem_lineNbr {a b : ℕ} : b ∈ lineNbr a ↔ b = a + 1 ∨ a = b + 1 := by
  cases a <;> (simp [lineNbr]; try omega)

/-- The powers of `-1` are their own inverses. -/
theorem inv_neg_one_pow (n : ℕ) : ((-1 : k) ^ n)⁻¹ = (-1) ^ n := by
  rw [← inv_pow, inv_neg, inv_one]

/-- The generating function of `O(2)` for `q ^ 2 = -1`. -/
theorem sum_lineNbr [CharZero k] (a : ℕ) (u : k) :
    ∑ c ∈ lineNbr a, ((c : k) + 1) / (((a : k) + 1) * (u - level P ((-1) ^ a))) =
      vertexGen P ((-1) ^ a) u := by
  rw [vertexGen, inv_neg_one_pow]
  generalize u - level P ((-1) ^ a) = w
  have ha : (a : k) + 1 ≠ 0 := Nat.cast_add_one_ne_zero a
  have h : ∑ c ∈ lineNbr a, ((c : k) + 1) = 2 * (a + 1) := by
    cases a <;> simp [lineNbr] <;> ring
  rw [← Finset.sum_div, h, mul_comm (2 : k), mul_div_mul_left _ _ ha]
  ring

/-- The walk rule of `O(2)` for `q ^ 2 = -1`. -/
def lineRule [CharZero k] (hr : P.r = P.q) (hd : P.d = 2) (hq : (P.q : k) ^ 2 = -1) :
    WalkRule P :=
  have hη : P.eta ≠ 0 := fun h => by
    have h1 : (P.q : k) ^ 2 = 1 := by
      rw [sq]
      nth_rw 2 [sub_eq_zero.1 h]
      exact mul_inv_cancel₀ P.q.ne_zero
    rw [hq] at h1
    norm_num at h1
  have hs : ∀ a : ℕ, (-1 : k) ^ (a + 1) = (P.q : k) ^ 2 * (-1) ^ a := fun a => by
    rw [hq, pow_succ']
  have hx : ∀ a : ℕ, (-1 : k) ^ a ≠ 0 := fun a => pow_ne_zero _ (by norm_num)
  { V := ℕ
    nbr := lineNbr
    root := 0
    deg := id
    D n := n + 1
    val a _ := level P ((-1) ^ a)
    mem_nbr_symm h := by rw [mem_lineNbr] at *; omega
    deg_nbr h := by rw [mem_lineNbr] at h; exact h
    deg_root := rfl
    eq_root_of_deg h := h
    exists_lower {a} h := ⟨a - 1, mem_lineNbr.2 (by omega), by simp only [id]; omega⟩
    D_ne n := Nat.cast_add_one_ne_zero n
    D_root := by simp
    sum_D a := by
      cases a with
      | zero => simp [lineNbr, hd]; norm_num
      | succ n => simp [lineNbr, hd]; ring
    val_root _ := by simp [level]
    one_add_ne {a b} _ := by
      rw [one_add_level hη]
      exact hx a
    val_back {a b} h := by
      rw [conj_level hη (hx a), inv_neg_one_pow, hr, hq]
      rcases mem_lineNbr.1 h with rfl | rfl
      · rw [pow_succ']; norm_num
      · rw [pow_succ']; norm_num
    val_injOn {a b c} hb hc h1 h2 _ := h1.trans h2.symm
    recursion {a b} h := by
      simp only [sum_lineNbr]
      rcases mem_lineNbr.1 h with rfl | rfl
      · rw [hs]
        exact recursion_up hη hr hd (hx a)
      · have := recursion_down hη hr hd (hx b)
        rwa [← hs, inv_neg_one_pow] at this
    step {a b c} _ _ h1 h2 h := by
      obtain rfl : b = a + 1 := h1
      have e := level_injective hη h
      rw [pow_succ', neg_one_mul, eq_neg_iff_add_eq_zero, ← two_mul] at e
      exact (mul_ne_zero two_ne_zero (hx a)) e
    swap {a b c} _ _ h1 h2 h := by
      obtain rfl : b = a + 1 := h1
      exact absurd (Or.inl (by rw [right_level hη, hs])) h
    diamond {b b' c} _ _ h1 h2 h := absurd (by simp only [id] at h1 h2; omega) h }

/-- The neighbours in a half line with a forked end. -/
def forkNbr : Option ℕ → Finset (Option ℕ)
  | none | some 0 => {some 1}
  | some 1 => {some 0, some 2, none}
  | some (n + 2) => {some (n + 1), some (n + 3)}

/-- The ascending edges of the forked half line. -/
def ForkUp (a b : Option ℕ) : Prop := (∃ n, a = some n ∧ b = some (n + 1)) ∨ a = some 1 ∧ b = none

/-- The edges ascend or descend. -/
theorem mem_forkNbr {a b : Option ℕ} : b ∈ forkNbr a ↔ ForkUp a b ∨ ForkUp b a := by
  rcases a with _ | _ | _ | a <;> rcases b with _ | b <;> simp [forkNbr, ForkUp] <;> omega

/-- The number of boxes at a vertex. -/
def forkDeg (a : Option ℕ) : ℕ := a.getD 2

/-- The dimension at a vertex. -/
def forkDim (k : Type*) [Field k] : Option ℕ → k
  | none | some 0 => 1
  | some (_ + 1) => 2

/-- The number `x` of a vertex: `q ^ (2 n)` at the row of `n` boxes and `1` at the column. -/
def forkParam (P : Param k) (a : Option ℕ) : k := ((P.q : k) ^ 2) ^ a.getD 0

/-- The eigenvalue of a step: `level x` to the next row and `level x⁻¹` to the others. -/
def forkVal (P : Param k) (a b : Option ℕ) : k :=
  if b = some (forkDeg a + 1) then level P (forkParam P a) else level P (forkParam P a)⁻¹

/-- An ascending edge adds one to the degree. -/
theorem ForkUp.deg {a b : Option ℕ} (h : ForkUp a b) : forkDeg b = forkDeg a + 1 := by
  rcases h with ⟨n, rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl

/-- The ascending edges are those that add one to the degree. -/
theorem forkUp_iff {a b : Option ℕ} : ForkUp a b ↔ b ∈ forkNbr a ∧ forkDeg b = forkDeg a + 1 := by
  refine ⟨fun h => ⟨mem_forkNbr.2 (Or.inl h), h.deg⟩, fun ⟨h, h'⟩ => ?_⟩
  refine (mem_forkNbr.1 h).resolve_right fun h'' => ?_
  have := h''.deg
  omega

/-- The generating function of `O(2)` for `q ^ 4 ≠ 1`. -/
theorem sum_forkNbr [CharZero k] (a : Option ℕ) (u : k) :
    ∑ c ∈ forkNbr a, forkDim k c / (forkDim k a * (u - forkVal P a c)) =
      vertexGen P (forkParam P a) u := by
  rcases a with _ | _ | _ | a <;>
    simp only [forkNbr, forkVal, forkParam, vertexGen, forkDeg, forkDim] <;>
    simp [div_eq_mul_inv] <;> ring

/-- An ascending edge has the number `y` of a vertex and leads to one with the number `q ^ 2 y`. -/
theorem ForkUp.exists_val {a b : Option ℕ} (h : ForkUp a b) : ∃ y : k, y ≠ 0 ∧
    forkVal P a b = level P y ∧ forkVal P b a = level P ((P.q : k) ^ 2 * y)⁻¹ ∧
    (∀ u, vertexGen P (forkParam P a) u = vertexGen P y u) ∧
    ∀ u, vertexGen P (forkParam P b) u = vertexGen P ((P.q : k) ^ 2 * y) u := by
  have hq : (P.q : k) ^ 2 ≠ 0 := pow_ne_zero 2 P.q.ne_zero
  rcases h with ⟨n, rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨((P.q : k) ^ 2) ^ n, pow_ne_zero n hq, if_pos rfl,
      (if_neg (by simp [forkDeg]; omega)).trans (by rw [forkParam, Option.getD_some, pow_succ']),
      fun _ => rfl, fun _ => by rw [forkParam, Option.getD_some, pow_succ']⟩
  · exact ⟨((P.q : k) ^ 2)⁻¹, inv_ne_zero hq, by simp [forkVal, forkParam],
      by simp [forkVal, forkParam, forkDeg, hq], fun u => by simp [vertexGen_inv, forkParam],
      fun u => by simp [forkParam, hq]⟩

/-- Two successive ascending edges belong to adjacent boxes. -/
theorem ForkUp.exists_val_trans {a b c : Option ℕ} (h : ForkUp a b) (h' : ForkUp b c) :
    ∃ y : k, y ≠ 0 ∧ forkVal P a b = level P y ∧ (forkVal P b c = level P ((P.q : k) ^ 2 * y) ∨
      forkVal P b c = level P (((P.q : k) ^ 2)⁻¹ * y)) := by
  have hq : (P.q : k) ^ 2 ≠ 0 := pow_ne_zero 2 P.q.ne_zero
  rcases h with ⟨n, rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h' with ⟨m, hm, rfl⟩ | ⟨hm, rfl⟩
  · obtain rfl := Option.some.inj hm
    exact ⟨_, pow_ne_zero n hq, if_pos rfl, Or.inl ((if_pos rfl).trans (by
      rw [forkParam, Option.getD_some, pow_succ']))⟩
  · obtain rfl : n = 0 := by simpa using hm
    exact ⟨1, one_ne_zero, by simp [forkVal, forkDeg, forkParam],
      Or.inr (by simp [forkVal, forkParam])⟩
  · cases hm
  · cases hm

/-- The walk rule of `O(2)` for `q ^ 4 ≠ 1`. -/
def forkRule [CharZero k] (hr : P.r = P.q) (hd : P.d = 2) (hq : ((P.q : k) ^ 2) ^ 2 ≠ 1) :
    WalkRule P :=
  have hq2 : (P.q : k) ^ 2 ≠ 1 := fun h => hq (by rw [h, one_pow])
  have hη : P.eta ≠ 0 := fun h => hq2 (by
    rw [sq]
    nth_rw 2 [sub_eq_zero.1 h]
    exact mul_inv_cancel₀ P.q.ne_zero)
  have hx : ∀ a, forkParam P a ≠ 0 := fun a => pow_ne_zero _ (pow_ne_zero _ P.q.ne_zero)
  { V := Option ℕ
    nbr := forkNbr
    root := some 0
    deg := forkDeg
    D := forkDim k
    val := forkVal P
    mem_nbr_symm h := by rw [mem_forkNbr] at *; exact h.symm
    deg_nbr h := (mem_forkNbr.1 h).imp ForkUp.deg ForkUp.deg
    deg_root := rfl
    eq_root_of_deg {a} h := by
      rcases a with _ | a
      · exact absurd h two_ne_zero
      · exact congrArg some h
    exists_lower {a} h := by
      rcases a with _ | _ | a
      · exact ⟨some 1, by simp [forkNbr], rfl⟩
      · exact absurd rfl h
      · exact ⟨some a, mem_forkNbr.2 (Or.inr (Or.inl ⟨a, rfl, rfl⟩)), rfl⟩
    D_ne a := by rcases a with _ | _ | a <;> simp [forkDim]
    D_root := rfl
    sum_D a := by rcases a with _ | _ | _ | a <;> simp [forkNbr, forkDim, hd] <;> norm_num
    val_root {a} h := by
      obtain rfl : a = some 1 := by simpa [forkNbr] using h
      simp [forkVal, forkDeg, forkParam, level]
    one_add_ne {a b} _ := by
      rw [forkVal]
      split_ifs <;> rw [one_add_level hη]
      exacts [hx a, inv_ne_zero (hx a)]
    val_back {a b} h := by
      rcases mem_forkNbr.1 h with h | h <;> obtain ⟨y, hy, h1, h2, -⟩ := h.exists_val (P := P) <;>
        rw [h1, h2, conj_level hη, hr]
      · rw [mul_inv]
      · exact hy
      · rw [inv_inv, inv_mul_cancel_left₀ (pow_ne_zero 2 P.q.ne_zero)]
      · exact inv_ne_zero (mul_ne_zero (pow_ne_zero 2 P.q.ne_zero) hy)
    val_injOn {a b c} hb hc h1 h2 h := by
      have hne : (P.q : k) ^ 2 ≠ ((P.q : k) ^ 2)⁻¹ := fun e => hq (by
        rw [sq ((P.q : k) ^ 2)]
        nth_rw 2 [e]
        exact mul_inv_cancel₀ (pow_ne_zero 2 P.q.ne_zero))
      rcases forkUp_iff.2 ⟨hb, h1⟩ with ⟨n, rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases forkUp_iff.2 ⟨hc, h2⟩ with ⟨m, hm, rfl⟩ | ⟨hm, rfl⟩
      · rw [Option.some.inj hm]
      · obtain rfl := Option.some.inj hm
        exact absurd (level_injective hη h) (by simpa [forkParam])
      · obtain rfl := Option.some.inj hm
        exact absurd (level_injective hη h).symm (by simpa [forkParam])
      · rfl
    recursion {a b} h := by
      simp only [sum_forkNbr]
      rcases mem_forkNbr.1 h with h | h <;>
        obtain ⟨y, hy, h1, h2, h3, h4⟩ := h.exists_val (P := P) <;> simp only [h1, h2, h3, h4]
      · exact recursion_up hη hr hd hy
      · exact recursion_down hη hr hd hy
    step {a b c} hb hc h1 h2 h := by
      obtain ⟨y, hy, e, e' | e'⟩ := (forkUp_iff.2 ⟨hb, h1⟩).exists_val_trans (P := P)
        (forkUp_iff.2 ⟨hc, h2⟩) <;> rw [e, e'] at h <;> have h := level_injective hη h
      · exact hq2 (mul_right_cancel₀ hy (h.symm.trans (one_mul y).symm))
      · exact hq2 (inv_eq_one.1 (mul_right_cancel₀ hy (h.symm.trans (one_mul y).symm)))
    swap {a b c} hb hc h1 h2 h := by
      obtain ⟨y, hy, e, e'⟩ := (forkUp_iff.2 ⟨hb, h1⟩).exists_val_trans (P := P)
        (forkUp_iff.2 ⟨hc, h2⟩)
      exact absurd (by rwa [Param.Adjacent, e, right_level hη, below_level hη]) h
    diamond {b b' c} hb hc h1 h2 h := by
      have h1 := forkUp_iff.2 ⟨hb, h1⟩
      have h2 := forkUp_iff.2 ⟨hc, h2⟩
      rcases h1 with ⟨n, rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h2 with ⟨m, rfl, h2⟩ | ⟨rfl, h2⟩ <;>
        simp_all }

/-- The diagrams of the forked half line: the rows and the column of two boxes. -/
def forkShape : Option ℕ → YoungDiagram
  | none => (YoungDiagram.hrow 2).transpose
  | some n => YoungDiagram.hrow n

/-- The number of boxes is the degree. -/
theorem card_forkShape (a : Option ℕ) : (forkShape a).card = forkDeg a := by
  rcases a with _ | a
  · exact (YoungDiagram.card_transpose _).trans (YoungDiagram.card_hrow 2)
  · exact YoungDiagram.card_hrow a

/-- The column of two boxes lies in no row. -/
theorem not_forkShape_none_le (n : ℕ) : ¬ forkShape none ≤ forkShape (some n) := fun h => by
  have h1 : (1, 0) ∈ forkShape none :=
    YoungDiagram.mem_transpose.2 (YoungDiagram.mem_hrow.2 ⟨rfl, one_lt_two⟩)
  exact one_ne_zero (YoungDiagram.mem_hrow.1 (h h1)).1

/-- The ascending edges add a box. -/
theorem forkUp_iff_le {a b : Option ℕ} :
    ForkUp a b ↔ forkShape a ≤ forkShape b ∧ (forkShape b).card = (forkShape a).card + 1 := by
  rw [card_forkShape, card_forkShape]
  rcases a with _ | a <;> rcases b with _ | b
  · simp [ForkUp]
  · simp [ForkUp, not_forkShape_none_le]
  · have h : forkShape (some 1) ≤ forkShape none := fun c hc => by
      have hc := YoungDiagram.mem_hrow.1 hc
      exact YoungDiagram.mem_transpose.2 (YoungDiagram.mem_hrow.2
        ⟨Nat.lt_one_iff.1 hc.2, hc.1.trans_lt two_pos⟩)
    constructor
    · rintro (⟨n, -, hn⟩ | ⟨ha, -⟩)
      · cases hn
      · rw [ha]
        exact ⟨h, rfl⟩
    · exact fun h => Or.inr ⟨congrArg some (Nat.succ_injective h.2).symm, rfl⟩
  · simp [ForkUp, forkShape, YoungDiagram.hrow_le_hrow, forkDeg]
    omega

/-- Different vertices have different diagrams. -/
theorem forkShape_injective : Function.Injective forkShape := fun a b h => by
  rcases a with _ | a <;> rcases b with _ | b
  · rfl
  · exact absurd h.le (not_forkShape_none_le b)
  · exact absurd h.ge (not_forkShape_none_le a)
  · exact congrArg some (hrow_injective h)

/-- **The walk rule of `O(2)`** has infinitely many vertices. -/
theorem exists_isBoxRule_orthogonalTwo [CharZero k] (hr : P.r = P.q) (hd : P.d = 2)
    (hq : (P.q : k) ^ 2 ≠ 1) :
    ∃ (Γ : WalkRule P) (S : Set YoungDiagram) (f : Γ.V → YoungDiagram),
      S.Infinite ∧ oneBox ∈ S ∧ Γ.IsBoxRule S f := by
  by_cases h : (P.q : k) ^ 2 = -1
  · refine ⟨lineRule hr hd h, Set.range YoungDiagram.hrow, YoungDiagram.hrow,
      Set.infinite_range_of_injective hrow_injective, ⟨1, YoungDiagram.hrow_one⟩,
      hrow_injective, rfl, YoungDiagram.hrow_zero, fun a b => ?_⟩
    exact mem_lineNbr.trans adjacent_hrow.symm
  · refine ⟨forkRule hr hd fun h' => (sq_eq_one_iff.1 h').elim hq h, Set.range forkShape, forkShape,
      Set.infinite_range_of_injective forkShape_injective, ⟨some 1, YoungDiagram.hrow_one⟩,
      forkShape_injective, rfl, YoungDiagram.hrow_zero, fun a b => ?_⟩
    exact mem_forkNbr.trans (or_congr forkUp_iff_le forkUp_iff_le)

end FurtherTheory.AssociatedFusion
