/-
Odd roots of non-zero length of a metrized Lie superalgebra.
-/
import Canon.Lemmas.LieSuper.Kac.WeightPairing
import Mathlib.Algebra.Lie.Sl2

/-!
# Odd roots of non-zero length

Let `g` be a finite-dimensional Lie superalgebra over a field of characteristic zero, metrized by
a form `B`, with a Cartan subspace `H`, and let `α` be a linear form on `H` with `(α, α) ≠ 0`
that has an odd weight vector `x ≠ 0`.  Then `[x, x] ≠ 0`, so that `2α` is an even root, the
weight space of `α` is the line spanned by `x`, and the weight space of `2α` is the line spanned
by `[x, x]`.

The proof uses the `sl₂`-triple of the even root `2α`, made of `[x, x]`, `[y, y]` for an odd
vector `y` of weight `-α` with `B x y = 1`, and the vector of `H` that represents `α`.

## Main statements

* `LieSuperalgebraB.IsOddPair`: an odd vector `x` of weight `α` and an odd vector `y` of weight
  `-α` with `B x y = 1`; `LieSuperalgebraB.IsOddPair.isSl2Triple`: the `sl₂`-triple of the pair.
* `LieSuperalgebraB.IsCartanSubspace.bracket_self_ne_zero_of_mem_part_one`: `[x, x] ≠ 0`.
* `LieSuperalgebraB.IsCartanSubspace.weightSpace_eq_span_singleton_of_mem_part_one`: the weight
  space of `α` is the line `K x`.
* `LieSuperalgebraB.IsCartanSubspace.weightSpace_add_self_eq_span_singleton_of_mem_part_one`: the
  weight space of `2α` is the line `K [x, x]`.
-/

namespace LieSuperalgebraB

open Jacobi.Diagram

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K : Type*} [Field K] {L : Type*} [AddCommGroup L] [Module K L]
  {g : LieSuperalgebraB K L} {B : LinearMap.BilinForm K L} {H : Submodule K L}

/-- The bracket of two odd elements is even. -/
theorem bracket_mem_part_zero_of_mem_part_one (g : LieSuperalgebraB K L) {x y : L}
    (hx : x ∈ g.part 1) (hy : y ∈ g.part 1) : g.bracket x y ∈ g.part 0 :=
  g.bracket_mem 1 1 x y hx hy

/-- For odd `x` and `y`, the action of `[x, y]` is the anticommutator of the actions of `x` and
`y`. -/
theorem bracket_bracket_apply_of_mem_part_one (g : LieSuperalgebraB K L) {x y : L}
    (hx : x ∈ g.part 1) (hy : y ∈ g.part 1) (z : L) :
    g.bracket (g.bracket x y) z = g.bracket x (g.bracket y z) + g.bracket y (g.bracket x z) := by
  rw [bracket_bracket_eq_comp_sub hx hy]
  simp [ksgn]

/-- For an even `a`, the action of `[a, b]` is the commutator of the actions of `a` and `b`. -/
theorem bracket_bracket_of_mem_part_zero' (g : LieSuperalgebraB K L) {a : L} (ha : a ∈ g.part 0)
    (b z : L) :
    g.bracket (g.bracket a b) z = g.bracket a (g.bracket b z) - g.bracket b (g.bracket a z) := by
  rw [g.bracket_bracket_of_mem_part_zero ha b z, add_sub_cancel_right]

/-- For an even `a`, the commutator of the actions of `a` and `b` is the action of `[a, b]`. -/
theorem lie_bracket_of_mem_part_zero (g : LieSuperalgebraB K L) {a : L} (ha : a ∈ g.part 0)
    (b : L) : ⁅(g.bracket a : Module.End K L), g.bracket b⁆ = g.bracket (g.bracket a b) := by
  ext v
  rw [Ring.lie_def, LinearMap.sub_apply, Module.End.mul_apply, Module.End.mul_apply,
    g.bracket_bracket_of_mem_part_zero' ha b v]

/-- An **odd pair** for a linear form `α` on the subspace `H`: an odd vector `x` of weight `α`
and an odd vector `y` of weight `-α` with `B x y = 1`. -/
structure IsOddPair (g : LieSuperalgebraB K L) (B : LinearMap.BilinForm K L) (H : Submodule K L)
    (α : Module.Dual K H) (x y : L) : Prop where
  /-- The first vector has weight `α`. -/
  mem_left : x ∈ g.weightSpace H α
  /-- The first vector is odd. -/
  odd_left : x ∈ g.part 1
  /-- The second vector has weight `-α`. -/
  mem_right : y ∈ g.weightSpace H (-α)
  /-- The second vector is odd. -/
  odd_right : y ∈ g.part 1
  /-- The two vectors are dual to each other. -/
  form_eq : B x y = 1

namespace IsOddPair

variable {α : Module.Dual K H} {x y : L}

/-- Every non-zero odd weight vector is the first vector of an odd pair. -/
theorem exists_of_mem (hH : g.IsCartanSubspace H) (h : g.IsMetrized B)
    (hx : x ∈ g.weightSpace H α) (hx1 : x ∈ g.part 1) (hx0 : x ≠ 0) :
    ∃ y : L, g.IsOddPair B H α x y := by
  obtain ⟨w, hw, hw1, hxw⟩ := hH.exists_form_ne_zero_of_mem_part h hx hx1 hx0
  refine ⟨(B x w)⁻¹ • w, hx, hx1, Submodule.smul_mem _ _ hw, Submodule.smul_mem _ _ hw1, ?_⟩
  rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hxw]

/-- The first vector of an odd pair is not zero. -/
theorem ne_zero (P : g.IsOddPair B H α x y) : x ≠ 0 := fun h0 => by
  have h1 := P.form_eq
  rw [h0, map_zero, LinearMap.zero_apply] at h1
  exact zero_ne_one h1

variable [FiniteDimensional K L]

/-- The bracket of an odd pair is the vector of `H` that represents `α`. -/
theorem bracket_eq (hH : g.IsCartanSubspace H) (h : g.IsMetrized B)
    (P : g.IsOddPair B H α x y) : g.bracket x y = (coweight B H α : L) := by
  rw [hH.bracket_eq_form_smul_coweight h P.mem_left P.mem_right, P.form_eq, one_smul]

omit [FiniteDimensional K L] in
/-- The vector that represents `α` acts on `x` by `(α, α)`. -/
theorem bracket_coweight_left (P : g.IsOddPair B H α x y) :
    g.bracket (coweight B H α : L) x = weightForm B H α α • x :=
  P.mem_left (coweight B H α)

omit [FiniteDimensional K L] in
/-- The vector that represents `α` acts on `y` by `-(α, α)`. -/
theorem bracket_coweight_right (P : g.IsOddPair B H α x y) :
    g.bracket (coweight B H α : L) y = -(weightForm B H α α • y) := by
  rw [P.mem_right (coweight B H α), LinearMap.neg_apply, neg_smul]
  rfl

/-- For an odd pair `x`, `y`: `[x, [y, y]] = -2 (α, α) y`. -/
theorem bracket_bracket_self (hH : g.IsCartanSubspace H) (h : g.IsMetrized B)
    (P : g.IsOddPair B H α x y) :
    g.bracket x (g.bracket y y) = -((2 * weightForm B H α α) • y) := by
  have hyt : g.bracket y (coweight B H α : L) = weightForm B H α α • y := by
    rw [← neg_neg (g.bracket y (coweight B H α : L)),
      ← g.bracket_eq_neg_of_mem_part_zero (hH.le_part_zero (coweight B H α).2) y,
      P.bracket_coweight_right, neg_neg]
  have h1 := g.bracket_bracket_apply_of_mem_part_one P.odd_left P.odd_right y
  rw [P.bracket_eq hH h, P.bracket_coweight_right, hyt] at h1
  rw [eq_sub_of_add_eq h1.symm, mul_smul, two_smul]
  abel

/-- For an odd pair `x`, `y`: `[[x, x], y] = -2 (α, α) x`. -/
theorem bracket_self_bracket (hH : g.IsCartanSubspace H) (h : g.IsMetrized B)
    (P : g.IsOddPair B H α x y) :
    g.bracket (g.bracket x x) y = -((2 * weightForm B H α α) • x) := by
  have hxt : g.bracket x (coweight B H α : L) = -(weightForm B H α α • x) := by
    rw [← neg_neg (g.bracket x (coweight B H α : L)),
      ← g.bracket_eq_neg_of_mem_part_zero (hH.le_part_zero (coweight B H α).2) x,
      P.bracket_coweight_left]
  rw [g.bracket_bracket_apply_of_mem_part_one P.odd_left P.odd_left y, P.bracket_eq hH h, hxt,
    mul_smul, two_smul]
  abel

/-- For an odd pair `x`, `y`: `[[x, x], [y, y]] = -4 (α, α) t_α`. -/
theorem bracket_self_bracket_self (hH : g.IsCartanSubspace H) (h : g.IsMetrized B)
    (P : g.IsOddPair B H α x y) :
    g.bracket (g.bracket x x) (g.bracket y y) =
      -((4 * weightForm B H α α) • (coweight B H α : L)) := by
  rw [g.bracket_bracket_apply_of_mem_part_one P.odd_left P.odd_left (g.bracket y y),
    P.bracket_bracket_self hH h, map_neg, map_smul, P.bracket_eq hH h, ← two_smul K, smul_neg,
    smul_smul]
  congr 2
  ring

omit [FiniteDimensional K L] in
/-- The vector that represents `α` acts on `[x, x]` by `2 (α, α)`. -/
theorem bracket_coweight_bracket_self_left (hH : g.IsCartanSubspace H)
    (P : g.IsOddPair B H α x y) :
    g.bracket (coweight B H α : L) (g.bracket x x) =
      (2 * weightForm B H α α) • g.bracket x x := by
  rw [g.bracket_mem_weightSpace hH.le_part_zero P.mem_left P.mem_left (coweight B H α),
    LinearMap.add_apply, two_mul]
  rfl

omit [FiniteDimensional K L] in
/-- The vector that represents `α` acts on `[y, y]` by `-2 (α, α)`. -/
theorem bracket_coweight_bracket_self_right (hH : g.IsCartanSubspace H)
    (P : g.IsOddPair B H α x y) :
    g.bracket (coweight B H α : L) (g.bracket y y) =
      -((2 * weightForm B H α α) • g.bracket y y) := by
  rw [g.bracket_mem_weightSpace hH.le_part_zero P.mem_right P.mem_right (coweight B H α),
    LinearMap.add_apply, LinearMap.neg_apply, ← neg_smul, two_mul, neg_add]
  rfl

variable [CharZero K]

/-- The `sl₂`-triple of an odd pair `x`, `y` for a linear form `α` with `(α, α) ≠ 0`, acting on
the whole Lie superalgebra: `h = t_α / (α, α)`, `e = [x, x]`, `f = -[y, y] / (4 (α, α)²)`. -/
theorem isSl2Triple (hH : g.IsCartanSubspace H) (h : g.IsMetrized B)
    (P : g.IsOddPair B H α x y) (hc : weightForm B H α α ≠ 0) :
    IsSl2Triple (L := Module.End K L)
      (g.bracket ((weightForm B H α α)⁻¹ • (coweight B H α : L)))
      (g.bracket (g.bracket x x))
      (g.bracket (-(4 * weightForm B H α α ^ 2)⁻¹ • g.bracket y y)) := by
  have hE : g.bracket x x ∈ g.part 0 :=
    g.bracket_mem_part_zero_of_mem_part_one P.odd_left P.odd_left
  have ht : (weightForm B H α α)⁻¹ • (coweight B H α : L) ∈ g.part 0 :=
    Submodule.smul_mem _ _ (hH.le_part_zero (coweight B H α).2)
  have hEF : g.bracket (g.bracket x x) (-(4 * weightForm B H α α ^ 2)⁻¹ • g.bracket y y) =
      (weightForm B H α α)⁻¹ • (coweight B H α : L) := by
    rw [map_smul, P.bracket_self_bracket_self hH h]
    match_scalars
    field_simp
  have hhE : g.bracket ((weightForm B H α α)⁻¹ • (coweight B H α : L)) (g.bracket x x) =
      (2 : K) • g.bracket x x := by
    rw [map_smul, LinearMap.smul_apply, P.bracket_coweight_bracket_self_left hH]
    match_scalars
    field_simp
  have hhF : g.bracket ((weightForm B H α α)⁻¹ • (coweight B H α : L))
      (-(4 * weightForm B H α α ^ 2)⁻¹ • g.bracket y y) =
      -((2 : K) • (-(4 * weightForm B H α α ^ 2)⁻¹ • g.bracket y y)) := by
    simp only [map_smul, LinearMap.smul_apply]
    rw [P.bracket_coweight_bracket_self_right hH]
    match_scalars
    field_simp
  refine ⟨fun h0 => P.ne_zero ?_, ?_, ?_, ?_⟩
  · have h1 := LinearMap.congr_fun h0 x
    rwa [map_smul, LinearMap.smul_apply, P.bracket_coweight_left, smul_smul, inv_mul_cancel₀ hc,
      one_smul, LinearMap.zero_apply] at h1
  · rw [g.lie_bracket_of_mem_part_zero hE, hEF]
  · rw [g.lie_bracket_of_mem_part_zero ht, hhE, map_smul, ← Nat.cast_smul_eq_nsmul K,
      Nat.cast_ofNat]
  · rw [g.lie_bracket_of_mem_part_zero ht, hhF, map_neg, map_smul, ← Nat.cast_smul_eq_nsmul K,
      Nat.cast_ofNat]

end IsOddPair

section Sl2

variable [FiniteDimensional K L] [CharZero K] {e f k : Module.End K L}

/-- In a finite-dimensional module with an `sl₂`-triple `(k, e, f)` of endomorphisms, a vector
killed by `f` on which `k` acts by a scalar that is not the negative of a natural number is
zero. -/
theorem eq_zero_of_isSl2Triple_of_apply_eq_zero (t : IsSl2Triple k e f) {v : L} {μ : K}
    (hk : k v = μ • v) (hf : f v = 0) (hμ : ∀ n : ℕ, μ + n ≠ 0) : v = 0 := by
  by_contra hv
  have P : t.symm.HasPrimitiveVectorWith v (-μ) :=
    ⟨hv, by rw [Module.End.lie_apply, LinearMap.neg_apply, hk, neg_smul], hf⟩
  obtain ⟨n, hn⟩ := P.exists_nat
  exact hμ n (by rw [← hn, add_neg_cancel])

end Sl2

/-- For a metrized Lie superalgebra, `B v y = 0` gives `B y v = 0` when `y` is homogeneous. -/
theorem IsMetrized.form_eq_zero_symm (h : g.IsMetrized B) {i : ZMod 2} {v y : L}
    (hy : y ∈ g.part i) (hvy : B v y = 0) : B y v = 0 := by
  obtain ⟨v₀, hv₀, v₁, hv₁, rfl⟩ := LieSuper.exists_add_part g i v
  have hne : i + 1 ≠ i := by
    rcases LieSuper.zmod_two_cases i with rfl | rfl <;> decide
  rw [map_add, LinearMap.add_apply, LieSuper.apply_eq_zero_of_ne h.even hne hv₁ hy,
    add_zero] at hvy
  rw [map_add, LieSuper.apply_eq_zero_of_ne h.even hne.symm hy hv₁, add_zero,
    h.supersymmetric i i y v₀ hy hv₀, hvy, mul_zero]

namespace IsOddPair

variable [FiniteDimensional K L] [CharZero K] {α : Module.Dual K H} {x y : L}

/-- For an odd pair `x`, `y` for `α` with `(α, α) ≠ 0`, a vector of weight `α` that is orthogonal
to `y` is zero. -/
theorem eq_zero_of_form_eq_zero (hH : g.IsCartanSubspace H) (h : g.IsMetrized B)
    (P : g.IsOddPair B H α x y) (hc : weightForm B H α α ≠ 0) {v : L}
    (hv : v ∈ g.weightSpace H α) (hvy : B v y = 0) : v = 0 := by
  have hyv : g.bracket y v = 0 := by
    rw [hH.bracket_eq_form_smul_coweight h P.mem_right (by rwa [neg_neg]),
      h.form_eq_zero_symm P.odd_right hvy, zero_smul]
  refine eq_zero_of_isSl2Triple_of_apply_eq_zero (P.isSl2Triple hH h hc) (μ := 1) ?_ ?_
    fun n => ?_
  · rw [map_smul, LinearMap.smul_apply, hv (coweight B H α), smul_smul, one_smul]
    exact (inv_mul_cancel₀ hc).symm ▸ (one_smul K v)
  · rw [map_smul, LinearMap.smul_apply,
      g.bracket_bracket_apply_of_mem_part_one P.odd_right P.odd_right, hyv, map_zero, add_zero,
      smul_zero]
  · rw [add_comm]
    exact Nat.cast_add_one_ne_zero n

/-- For an odd pair `x`, `y` for `α` with `(α, α) ≠ 0`, the weight space of `α` is the line
spanned by `x`. -/
theorem eq_smul_of_mem_weightSpace (hH : g.IsCartanSubspace H) (h : g.IsMetrized B)
    (P : g.IsOddPair B H α x y) (hc : weightForm B H α α ≠ 0) {v : L}
    (hv : v ∈ g.weightSpace H α) : v = B v y • x :=
  sub_eq_zero.mp (P.eq_zero_of_form_eq_zero hH h hc
    (Submodule.sub_mem _ hv (Submodule.smul_mem _ _ P.mem_left))
    (by rw [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, P.form_eq, smul_eq_mul,
      mul_one, sub_self]))

/-- For an odd pair `x`, `y` for `α` with `(α, α) ≠ 0`: `[x, x] ≠ 0`. -/
theorem bracket_self_ne_zero (hH : g.IsCartanSubspace H) (h : g.IsMetrized B)
    (P : g.IsOddPair B H α x y) (hc : weightForm B H α α ≠ 0) : g.bracket x x ≠ 0 := fun h0 => by
  have h1 := P.bracket_self_bracket hH h
  rw [h0, map_zero, LinearMap.zero_apply, eq_comm, neg_eq_zero, smul_eq_zero] at h1
  exact h1.elim (mul_ne_zero two_ne_zero hc) P.ne_zero

/-- For an odd pair `x`, `y` for `α` with `(α, α) ≠ 0`: `B [x, x] [y, y] ≠ 0`. -/
theorem form_bracket_self_ne_zero (hH : g.IsCartanSubspace H) (h : g.IsMetrized B)
    (P : g.IsOddPair B H α x y) (hc : weightForm B H α α ≠ 0) :
    B (g.bracket x x) (g.bracket y y) ≠ 0 := fun h0 => by
  have hE : g.bracket x x ∈ g.weightSpace H (α + α) :=
    g.bracket_mem_weightSpace hH.le_part_zero P.mem_left P.mem_left
  have hF : g.bracket y y ∈ g.weightSpace H (-(α + α)) := by
    rw [neg_add]
    exact g.bracket_mem_weightSpace hH.le_part_zero P.mem_right P.mem_right
  have h1 := hH.bracket_eq_form_smul_coweight h hE hF
  rw [h0, zero_smul, P.bracket_self_bracket_self hH h, neg_eq_zero, smul_eq_zero] at h1
  rcases h1 with h1 | h1
  · exact mul_ne_zero (by norm_num : (4 : K) ≠ 0) hc h1
  · have h2 : coweight B H α = 0 := Subtype.ext h1
    rw [hH.coweight_eq_zero_iff h] at h2
    exact hc (by rw [h2]; exact LinearMap.zero_apply _)

/-- For an odd pair `x`, `y` for `α` with `(α, α) ≠ 0`, a vector of weight `2α` that is
orthogonal to `[y, y]` is zero. -/
theorem eq_zero_of_form_bracket_self_eq_zero (hH : g.IsCartanSubspace H) (h : g.IsMetrized B)
    (P : g.IsOddPair B H α x y) (hc : weightForm B H α α ≠ 0) {v : L}
    (hv : v ∈ g.weightSpace H (α + α)) (hvy : B v (g.bracket y y) = 0) : v = 0 := by
  have hF : g.bracket y y ∈ g.weightSpace H (-(α + α)) := by
    rw [neg_add]
    exact g.bracket_mem_weightSpace hH.le_part_zero P.mem_right P.mem_right
  have hFv : g.bracket (g.bracket y y) v = 0 := by
    rw [g.bracket_eq_neg_of_mem_part_zero
      (g.bracket_mem_part_zero_of_mem_part_one P.odd_right P.odd_right),
      hH.bracket_eq_form_smul_coweight h hv hF, hvy, zero_smul, neg_zero]
  refine eq_zero_of_isSl2Triple_of_apply_eq_zero (P.isSl2Triple hH h hc) (μ := 2) ?_ ?_
    fun n => ?_
  · rw [map_smul, LinearMap.smul_apply, hv (coweight B H α), smul_smul, LinearMap.add_apply]
    congr 1
    change (weightForm B H α α)⁻¹ * (weightForm B H α α + weightForm B H α α) = 2
    field_simp
    ring
  · rw [map_smul, LinearMap.smul_apply, hFv, smul_zero]
  · exact_mod_cast (by omega : 2 + n ≠ 0)

/-- For an odd pair `x`, `y` for `α` with `(α, α) ≠ 0`, the weight space of `2α` is the line
spanned by `[x, x]`. -/
theorem eq_smul_bracket_self_of_mem_weightSpace (hH : g.IsCartanSubspace H) (h : g.IsMetrized B)
    (P : g.IsOddPair B H α x y) (hc : weightForm B H α α ≠ 0) {v : L}
    (hv : v ∈ g.weightSpace H (α + α)) :
    v = (B v (g.bracket y y) / B (g.bracket x x) (g.bracket y y)) • g.bracket x x :=
  sub_eq_zero.mp (P.eq_zero_of_form_bracket_self_eq_zero hH h hc
    (Submodule.sub_mem _ hv (Submodule.smul_mem _ _
      (g.bracket_mem_weightSpace hH.le_part_zero P.mem_left P.mem_left)))
    (by rw [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      div_mul_cancel₀ _ (P.form_bracket_self_ne_zero hH h hc), sub_self]))

end IsOddPair

namespace IsCartanSubspace

variable [FiniteDimensional K L] [CharZero K] {α : Module.Dual K H} {x : L}

/-- **An odd root of non-zero length: twice the root is a root.** If `x ≠ 0` is an odd vector of
weight `α` and `(α, α) ≠ 0`, then `[x, x] ≠ 0`; it is an even vector of weight `2α`. -/
theorem bracket_self_ne_zero_of_mem_part_one (hH : g.IsCartanSubspace H) (h : g.IsMetrized B)
    (hc : weightForm B H α α ≠ 0) (hx : x ∈ g.weightSpace H α) (hx1 : x ∈ g.part 1)
    (hx0 : x ≠ 0) : g.bracket x x ≠ 0 := by
  obtain ⟨y, P⟩ := IsOddPair.exists_of_mem hH h hx hx1 hx0
  exact P.bracket_self_ne_zero hH h hc

/-- **An odd root of non-zero length has multiplicity one.** If `x ≠ 0` is an odd vector of
weight `α` and `(α, α) ≠ 0`, then the whole weight space of `α` is the line spanned by `x`. -/
theorem weightSpace_eq_span_singleton_of_mem_part_one (hH : g.IsCartanSubspace H)
    (h : g.IsMetrized B) (hc : weightForm B H α α ≠ 0) (hx : x ∈ g.weightSpace H α)
    (hx1 : x ∈ g.part 1) (hx0 : x ≠ 0) : g.weightSpace H α = Submodule.span K {x} := by
  obtain ⟨y, P⟩ := IsOddPair.exists_of_mem hH h hx hx1 hx0
  refine le_antisymm (fun v hv => ?_) ((Submodule.span_singleton_le_iff_mem _ _).mpr hx)
  rw [P.eq_smul_of_mem_weightSpace hH h hc hv]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self x)

/-- The weight space of an odd root of non-zero length has dimension one. -/
theorem finrank_weightSpace_eq_one_of_mem_part_one (hH : g.IsCartanSubspace H)
    (h : g.IsMetrized B) (hc : weightForm B H α α ≠ 0) (hx : x ∈ g.weightSpace H α)
    (hx1 : x ∈ g.part 1) (hx0 : x ≠ 0) : Module.finrank K (g.weightSpace H α) = 1 := by
  rw [hH.weightSpace_eq_span_singleton_of_mem_part_one h hc hx hx1 hx0]
  exact finrank_span_singleton hx0

/-- If `x ≠ 0` is an odd vector of weight `α` and `(α, α) ≠ 0`, then the weight space of `2α` is
the line spanned by `[x, x]`. -/
theorem weightSpace_add_self_eq_span_singleton_of_mem_part_one (hH : g.IsCartanSubspace H)
    (h : g.IsMetrized B) (hc : weightForm B H α α ≠ 0) (hx : x ∈ g.weightSpace H α)
    (hx1 : x ∈ g.part 1) (hx0 : x ≠ 0) :
    g.weightSpace H (α + α) = Submodule.span K {g.bracket x x} := by
  obtain ⟨y, P⟩ := IsOddPair.exists_of_mem hH h hx hx1 hx0
  refine le_antisymm (fun v hv => ?_) ((Submodule.span_singleton_le_iff_mem _ _).mpr
    (g.bracket_mem_weightSpace hH.le_part_zero hx hx))
  rw [P.eq_smul_bracket_self_of_mem_weightSpace hH h hc hv]
  exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)

end IsCartanSubspace

end LieSuperalgebraB
