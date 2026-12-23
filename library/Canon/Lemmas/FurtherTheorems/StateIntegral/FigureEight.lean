/-
The q-difference equations of the state integral of the figure-eight knot.
-/
import Canon.Lemmas.FurtherTheorems.StateIntegral.Exponent
import Canon.Lemmas.FurtherTheorems.StateIntegral.FigureEightMatrices
import Canon.Lemmas.FurtherTheorems.StateIntegral.ShiftFactors

/-!
# The q-difference equations of the figure-eight knot

For the Neumann–Zagier matrices `A = (2 2; 1 1)`, `B = (1 1; 1 0)` and `ν = (2, 1)` of the
figure-eight knot the solutions of the q-difference equations of the state integral are determined
by their values at `l = (m, 0)`, which are the solutions of the equation
`y (m + 1) - (2 - q ^ m) y m + y (m - 1) = 0` of Garoufalidis, Gu and Mariño.
-/

noncomputable section

open scoped Matrix

namespace FurtherTheorems.StateIntegral.FigureEight

variable {K : Type*} [Field K] {q : K}

variable {D : NeumannZagierDatum Bool} (hD : HasMatrices D)

include hD

theorem vecMul_A (u : Bool → ℤ) :
    u ᵥ* D.A = pair (2 * u false + u true) (2 * u false + u true) := by
  funext j
  cases j <;> simp [hD.A, Matrix.vecMul, dotProduct] <;> ring

theorem vecMul_B (u : Bool → ℤ) : u ᵥ* D.B = pair (u false + u true) (u false) := by
  funext j
  cases j <;> simp [hD.B, Matrix.vecMul, dotProduct, add_comm]

theorem dot_ν (u : Bool → ℤ) : u ⬝ᵥ D.ν = 2 * u false + u true := by
  simp [hD.ν, dotProduct]
  ring

omit hD in
/-- The products in the equations act on a function with the two equations of degree one as a power
of `q` times a translation. -/
theorem shiftOperator_shiftFactors (hq : q ≠ 0) {y : (Bool → ℤ) → K}
    (h1 : ∀ a b, y (pair a b) - y (pair (a + 1) b) = -q ^ (a + 1) * y (pair (a + 1) (b + 1)))
    (h2 : ∀ a b, y (pair a b) - y (pair a (b + 1)) = -q ^ (b + 1) * y (pair (a + 1) (b + 1)))
    (c d : ℕ) : ∀ a b : ℤ, shiftOperator (shiftFactors q (pair c d)) y (pair a b) =
      (-1) ^ (c + d : ℤ) * q ^ ((c + d + (c + d) * (c + d) : ℤ) / 2 + (a * c + b * d)) *
        y (pair (a + (c + d)) (b + (c + d))) := by
  have step (n : ℤ) : (n + 1 + (n + 1) * (n + 1)) / 2 = (n + n * n) / 2 + (n + 1) := by
    rw [show n + 1 + (n + 1) * (n + 1) = n + n * n + 2 * (n + 1) by ring,
      Int.add_mul_ediv_left _ _ two_ne_zero]
  have neg (n : ℤ) : (-1 : K) ^ (n + 1) = -(-1) ^ n := by
    rw [zpow_add_one₀ (by norm_num), mul_neg_one]
  have hp (c d : ℕ) : pair c d = fun j => ((fun j => if j then d else c : Bool → ℕ) j : ℤ) := by
    funext j
    cases j <;> rfl
  induction c with
  | zero =>
    induction d with
    | zero => simp [shiftFactors]
    | succ d ih =>
      intro a b
      have := shiftOperator_shiftFactors_add_single q (fun j => if j then d else 0) true y
        (pair a b)
      rw [← hp, single_true, pair_add, ih, ih] at this
      refine (congrArg (fun x => shiftOperator (shiftFactors q x) y _) ?_).trans (this.trans ?_)
      · funext j
        cases j <;> simp
      have e := h2 (a + d) (b + d)
      push_cast
      simp only [zero_add, mul_zero, add_zero, if_true]
      generalize hE : (d + d * d : ℤ) / 2 = E
      rw [step, neg, hE, show E + (b + 1) * d = E + b * d + d by ring, zpow_add₀ hq _ (d : ℤ),
        show E + (d + 1) + b * (d + 1) = E + b * d + (b + d + 1) by ring,
        zpow_add₀ hq _ (b + d + 1), zpow_natCast q, ← add_assoc a, ← add_assoc b,
        add_right_comm b 1]
      have := pow_ne_zero d hq
      field_simp
      linear_combination e
  | succ c ih =>
    intro a b
    have := shiftOperator_shiftFactors_add_single q (fun j => if j then d else c) false y (pair a b)
    rw [← hp, single_false, pair_add, ih, ih] at this
    refine (congrArg (fun x => shiftOperator (shiftFactors q x) y _) ?_).trans (this.trans ?_)
    · funext j
      cases j <;> simp
    have e := h1 (a + (c + d)) (b + (c + d))
    push_cast
    generalize hE : (c + d + (c + d) * (c + d) : ℤ) / 2 = E
    rw [show (c + 1 + d : ℤ) = c + d + 1 by ring, step, neg, hE, add_zero,
      show E + ((a + 1) * c + b * d) = E + (a * c + b * d) + c by ring, zpow_add₀ hq _ (c : ℤ),
      show E + (c + d + 1) + (a * (c + 1) + b * d) =
        E + (a * c + b * d) + (a + (c + d) + 1) by ring,
      zpow_add₀ hq _ (a + (c + d) + 1), zpow_natCast q, ← add_assoc a _ (1 : ℤ),
      ← add_assoc b _ (1 : ℤ), add_right_comm a 1]
    have := pow_ne_zero c hq
    field_simp
    linear_combination e

/-- The equations in explicit form. -/
theorem mem_solutions_iff (hq : q ≠ 0) {y : (Bool → ℤ) → K} :
    y ∈ solutions D q ↔
      (∀ a b, y (pair a b) - y (pair (a + 1) b) = -q ^ (a + 1) * y (pair (a + 1) (b + 1))) ∧
        ∀ a b, y (pair a b) - y (pair a (b + 1)) = -q ^ (b + 1) * y (pair (a + 1) (b + 1)) := by
  rw [mem_solutions]
  constructor
  · intro h
    constructor
    · intro a b
      have := h (pair 0 1) (pair a b)
      rw [vecMul_A hD, vecMul_B hD, dot_ν hD] at this
      simpa [shiftFactors, shiftOperator_one_sub, single_false, pair_add, pair_dot, add_comm]
        using this
    · intro a b
      have := h (pair 1 (-1)) (pair a b)
      rw [vecMul_A hD, vecMul_B hD, dot_ν hD] at this
      simpa [shiftFactors, shiftOperator_one_sub, single_true, pair_add, pair_dot, add_comm]
        using this
  · rintro ⟨h1, h2⟩ u l
    have hF (b : Bool → ℤ) :
        shiftFactors q b = shiftFactors q (pair (b false).toNat (b true).toNat) :=
      Finset.prod_congr rfl fun j _ => by
        cases j <;> simp only [pair_false, pair_true, Int.toNat_natCast]
    have hdiv (n : ℤ) : 2 * ((n + n * n) / 2) = n + n * n :=
      Int.mul_ediv_cancel' (by
        rw [show n + n * n = n * (n + 1) by ring]
        exact (Int.even_mul_succ_self n).two_dvd)
    rw [vecMul_A hD, vecMul_B hD, dot_ν hD, hF, hF (-_), ← pair_eta l, pair_add,
      shiftOperator_shiftFactors hq h1 h2, shiftOperator_shiftFactors hq h1 h2, pair_dot, pair_dot]
    simp only [Pi.neg_apply, pair_false, pair_true]
    obtain ⟨c, c', hc, e1, e2⟩ : ∃ c c' : ℕ, u false + u true = c - c' ∧
        (u false + u true).toNat = c ∧ (-(u false + u true)).toNat = c' :=
      ⟨_, _, by omega, rfl, rfl⟩
    obtain ⟨d, d', hd, e3, e4⟩ : ∃ d d' : ℕ, u false = d - d' ∧
        (u false).toNat = d ∧ (-u false).toNat = d' := ⟨_, _, by omega, rfl, rfl⟩
    rw [e1, e2, e3, e4, show 2 * u false + u true = u false + u true + u false by ring, hc, hd,
      ← mul_add]
    set n : ℤ := c - c' + (d - d') with hn
    have hcd : (c + d : ℤ) = n + (c' + d') := by rw [hn]; ring
    have hE : (c + d + (c + d) * (c + d) : ℤ) / 2 =
        (n + n * n) / 2 + (c' + d' + (c' + d') * (c' + d')) / 2 + n * (c' + d') := by
      refine mul_left_cancel₀ (two_ne_zero' ℤ) ?_
      linear_combination hdiv (c + d) - hdiv n - hdiv (c' + d') + (c + d + n + c' + d' + 1) * hcd
    have hq' (a b a' b' : ℤ) : q ^ (a + b + n * (c' + d') + (a' * c + b' * d)) =
        q ^ (a + (a' * (c - c') + b' * (d - d'))) * q ^ (b + ((a' + n) * c' + (b' + n) * d')) := by
      rw [← zpow_add₀ hq]
      ring_nf
    rw [hE, hcd, hq', zpow_add₀ (by norm_num), add_assoc (l false), add_assoc (l true)]
    ring

omit hD in
/-- Integers are reached from `0` in both directions. -/
theorem int_induction {P : ℤ → Prop} (h0 : P 0) (up : ∀ n, P n → P (n + 1))
    (down : ∀ n, P (n + 1) → P n) (n : ℤ) : P n := by
  induction n with
  | zero => exact h0
  | succ n ih => exact up _ ih
  | pred n ih => exact down _ (by rwa [sub_add_cancel])

/-- On the line `l = (m, 0)` the equation of Garoufalidis, Gu and Mariño holds. -/
theorem recurrence (hq : q ≠ 0) {y : (Bool → ℤ) → K} (hy : y ∈ solutions D q) (m : ℤ) :
    y (pair (m + 1) 0) - (2 - q ^ m) * y (pair m 0) + y (pair (m - 1) 0) = 0 := by
  obtain ⟨h2, h3⟩ := (mem_solutions_iff hD hq).1 hy
  have a := h2 (m - 1) 0
  have b := h2 m 0
  have c := h3 m 0
  rw [sub_add_cancel, zero_add] at a
  rw [zero_add] at b c
  rw [zpow_add_one₀ hq] at b
  rw [zpow_one] at c
  linear_combination a - b + q ^ m * c

/-- A solution is determined by its values on that line. -/
theorem eq_zero_of_line (hq : q ≠ 0) {y : (Bool → ℤ) → K} (hy : y ∈ solutions D q)
    (h : ∀ m, y (pair m 0) = 0) : y = 0 := by
  obtain ⟨h2, h3⟩ := (mem_solutions_iff hD hq).1 hy
  have key : ∀ n m, y (pair m n) = 0 := by
    refine int_induction h (fun n ih m => ?_) fun n ih m => ?_
    · have := h2 (m - 1) n
      rw [ih, ih, sub_zero, sub_add_cancel, zero_eq_mul] at this
      exact this.resolve_left (neg_ne_zero.2 (zpow_ne_zero _ hq))
    · have := h3 m n
      rwa [ih, ih, mul_zero, sub_zero] at this
  funext l
  rw [← pair_eta l, key]
  rfl

omit hD

/-- The equation on the line `l = (m, n)`. -/
def RowEquation (q : K) (n : ℤ) (f : ℤ → K) : Prop :=
  ∀ m, q ^ n * f (m + 1) - (1 + q ^ n - q ^ m) * f m + f (m - 1) = 0

/-- The next line. -/
def up (q : K) (f : ℤ → K) (m : ℤ) : K := -q ^ (-m) * (f (m - 1) - f m)

/-- The line before the line `n + 1`. -/
def down (q : K) (n : ℤ) (g : ℤ → K) (m : ℤ) : K := g m - q ^ (n + 1) * g (m + 1)

theorem down_up (hq : q ≠ 0) {n : ℤ} {f : ℤ → K} (hf : RowEquation q n f) :
    down q n (up q f) = f := by
  funext m
  have := hf m
  simp only [down, up, add_sub_cancel_right, neg_add, zpow_add₀ hq, zpow_neg, zpow_one]
  field_simp
  linear_combination -this

theorem up_down (hq : q ≠ 0) {n : ℤ} {g : ℤ → K} (hg : RowEquation q (n + 1) g) :
    up q (down q n g) = g := by
  funext m
  have := hg m
  simp only [down, up, sub_add_cancel, zpow_neg]
  field_simp
  linear_combination -this

theorem rowEquation_up (hq : q ≠ 0) {n : ℤ} {f : ℤ → K} (hf : RowEquation q n f) :
    RowEquation q (n + 1) (up q f) := fun m => by
  have h (k : ℤ) : up q f k - q ^ (n + 1) * up q f (k + 1) = f k := congrFun (down_up hq hf) k
  have e : up q f m = -q ^ (-m) * (f (m - 1) - f m) := rfl
  rw [← h (m - 1), ← h m, sub_add_cancel, zpow_neg] at e
  have h0 : q ^ m ≠ 0 := zpow_ne_zero _ hq
  have e' := congrArg (q ^ m * ·) e
  simp only [← mul_assoc, mul_neg, mul_inv_cancel₀ h0] at e'
  linear_combination e'

theorem rowEquation_down (hq : q ≠ 0) {n : ℤ} {g : ℤ → K} (hg : RowEquation q (n + 1) g) :
    RowEquation q n (down q n g) := fun m => by
  have h (k : ℤ) : -q ^ (-k) * (down q n g (k - 1) - down q n g k) = g k :=
    congrFun (up_down hq hg) k
  have e : down q n g m = g m - q ^ (n + 1) * g (m + 1) := rfl
  rw [← h m, ← h (m + 1), add_sub_cancel_right, neg_add, zpow_add₀ hq (-m), zpow_add_one₀ hq n,
    zpow_neg, zpow_neg_one] at e
  have h0 : q ^ m ≠ 0 := zpow_ne_zero _ hq
  field_simp at e
  linear_combination e

/-- The passage from a line to the next one is invertible. -/
def nextLine (hq : q ≠ 0) : Equiv.Perm {x : ℤ × (ℤ → K) // RowEquation q x.1 x.2} where
  toFun x := ⟨(x.1.1 + 1, up q x.1.2), rowEquation_up hq x.2⟩
  invFun x := ⟨(x.1.1 - 1, down q (x.1.1 - 1) x.1.2),
    rowEquation_down hq ((sub_add_cancel x.1.1 1).symm ▸ x.2)⟩
  left_inv x := Subtype.ext (Prod.ext (add_sub_cancel_right _ _) (by
    simp only [add_sub_cancel_right]
    exact down_up hq x.2))
  right_inv x := Subtype.ext (Prod.ext (sub_add_cancel _ _)
    (up_down hq ((sub_add_cancel x.1.1 1).symm ▸ x.2)))

/-- Every solution of the equation of a line is one of a family of consecutive lines. -/
theorem exists_lines (hq : q ≠ 0) {f : ℤ → K} (hf : RowEquation q 0 f) :
    ∃ R : ℤ → ℤ → K, R 0 = f ∧ ∀ n, RowEquation q n (R n) ∧ R (n + 1) = up q (R n) := by
  set x : {x : ℤ × (ℤ → K) // RowEquation q x.1 x.2} := ⟨(0, f), hf⟩
  have step (n : ℤ) : (nextLine hq ^ (n + 1)) x = nextLine hq ((nextLine hq ^ n) x) := by
    rw [add_comm, zpow_one_add, Equiv.Perm.mul_apply]
  have h (n : ℤ) : ((nextLine hq ^ n) x).1.1 = n := by
    refine int_induction (P := fun n => ((nextLine hq ^ n) x).1.1 = n) rfl (fun n ih => ?_)
      (fun n ih => ?_) n
    · rw [step]
      exact congrArg (· + 1) ih
    · rw [step] at ih
      exact add_right_cancel (b := 1) ih
  exact ⟨fun n => ((nextLine hq ^ n) x).1.2, rfl, fun n =>
    ⟨by simpa only [h] using ((nextLine hq ^ n) x).2, by simp only [step]; rfl⟩⟩

/-- Every solution of the equation of Garoufalidis, Gu and Mariño extends. -/
theorem exists_solution {D : NeumannZagierDatum Bool} (hD : HasMatrices D) (hq : q ≠ 0)
    {f : ℤ → K} (hf : ∀ m, f (m + 1) - (2 - q ^ m) * f m + f (m - 1) = 0) :
    ∃ y ∈ solutions D q, ∀ m, y (pair m 0) = f m := by
  obtain ⟨R, h0, h⟩ := exists_lines hq (f := f) fun m => by
    linear_combination hf m + (f (m + 1) - f m) * zpow_zero q
  have hu (n m : ℤ) : R (n + 1) m = -q ^ (-m) * (R n (m - 1) - R n m) := congrFun (h n).2 m
  have hd (n m : ℤ) : R n m = R (n + 1) m - q ^ (n + 1) * R (n + 1) (m + 1) := by
    rw [(h n).2]
    exact (congrFun (down_up hq (h n).1) m).symm
  refine ⟨fun l => R (l true) (l false), (mem_solutions_iff hD hq).2 ⟨fun a b => ?_, fun a b => ?_⟩,
    fun m => congrFun h0 m⟩
  · have h0 := zpow_ne_zero (a + 1) hq
    have := hu b (a + 1)
    rw [zpow_neg, add_sub_cancel_right] at this
    simp [this, h0]
  · simp [hd b a]

/-- The recursion of the equation of Garoufalidis, Gu and Mariño, on triples of an index and two
consecutive values. -/
def nextPair (q : K) : Equiv.Perm (ℤ × K × K) where
  toFun x := (x.1 + 1, x.2.2, (2 - q ^ (x.1 + 1)) * x.2.2 - x.2.1)
  invFun x := (x.1 - 1, (2 - q ^ x.1) * x.2.1 - x.2.2, x.2.1)
  left_inv x := by simp
  right_inv x := by simp

/-- The equation has solutions with any two consecutive values. -/
theorem exists_sequence (q a b : K) : ∃ f : ℤ → K, f 0 = a ∧ f 1 = b ∧
    ∀ m, f (m + 1) - (2 - q ^ m) * f m + f (m - 1) = 0 := by
  have step (n : ℤ) :
      (nextPair q ^ (n + 1)) (0, a, b) = nextPair q ((nextPair q ^ n) (0, a, b)) := by
    rw [add_comm, zpow_one_add, Equiv.Perm.mul_apply]
  have h (n : ℤ) : ((nextPair q ^ n) (0, a, b)).1 = n := by
    refine int_induction (P := fun n => ((nextPair q ^ n) (0, a, b)).1 = n) rfl (fun n ih => ?_)
      (fun n ih => ?_) n
    · rw [step]
      exact congrArg (· + 1) ih
    · rw [step] at ih
      exact add_right_cancel ih
  have h' (n : ℤ) : ((nextPair q ^ n) (0, a, b)).2.2 = ((nextPair q ^ (n + 1)) (0, a, b)).2.1 := by
    rw [step]
    rfl
  refine ⟨fun n => ((nextPair q ^ n) (0, a, b)).2.1, rfl, (h' 0).symm, fun m => ?_⟩
  have e : ((nextPair q ^ m) (0, a, b)).2.2 = (2 - q ^ (((nextPair q ^ (m - 1)) (0, a, b)).1 + 1)) *
      ((nextPair q ^ m) (0, a, b)).2.1 - ((nextPair q ^ (m - 1)) (0, a, b)).2.1 := by
    have := step (m - 1)
    rw [sub_add_cancel] at this
    rw [this]
    rfl
  rw [h, sub_add_cancel, h'] at e
  linear_combination e

/-- **The q-difference equations of the figure-eight knot have two independent solutions.** -/
theorem finrank_solutions {D : NeumannZagierDatum Bool} (hD : HasMatrices D) (hq : q ≠ 0) :
    Module.finrank K (solutions D q) = 2 := by
  let φ : solutions D q →ₗ[K] K × K :=
    { toFun y := (y.1 (pair 0 0), y.1 (pair 1 0))
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  have hφ : Function.Bijective φ := by
    refine ⟨(injective_iff_map_eq_zero φ).2 fun y hy => Subtype.ext ?_, fun x => ?_⟩
    · have h0 : y.1 (pair 0 0) = 0 := congrArg Prod.fst hy
      have h1 : y.1 (pair 1 0) = 0 := congrArg Prod.snd hy
      have key (m : ℤ) : y.1 (pair m 0) = 0 ∧ y.1 (pair (m + 1) 0) = 0 := by
        refine int_induction (P := fun m => y.1 (pair m 0) = 0 ∧ y.1 (pair (m + 1) 0) = 0)
          ⟨h0, h1⟩ (fun m ih => ⟨ih.2, ?_⟩) (fun m ih => ⟨?_, ih.1⟩) m
        · have := recurrence hD hq y.2 (m + 1)
          rwa [add_sub_cancel_right, ih.1, ih.2, mul_zero, sub_zero, add_zero] at this
        · have := recurrence hD hq y.2 (m + 1)
          rwa [add_sub_cancel_right, ih.1, ih.2, mul_zero, sub_zero, zero_add] at this
      exact eq_zero_of_line hD hq y.2 fun m => (key m).1
    · obtain ⟨f, h0, h1, hf⟩ := exists_sequence q x.1 x.2
      obtain ⟨y, hy, h⟩ := exists_solution hD hq hf
      exact ⟨⟨y, hy⟩, Prod.ext ((h 0).trans h0) ((h 1).trans h1)⟩
  rw [(LinearEquiv.ofBijective φ hφ).finrank_eq, Module.finrank_prod, Module.finrank_self]

end FurtherTheorems.StateIntegral.FigureEight

end
