/-
Small orbits of a root set: the rank-two table, the lengths of the roots, and the first
properties of a small orbit.
-/
import Canon.Lemmas.Algebra.SumIntCast
import Canon.Lemmas.LieSuper.Kac.SmallOrbit
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Root sets and their small orbits: first properties

Let `Phi` be a reduced irreducible root set for a symmetric bilinear form `B` over a field of
characteristic zero, and `X` a small orbit of `Phi`.

## Main statements

* `SmallOrbit.sum_mul_form_mul_form_of_mem_span`: for a finite set of vectors that is stable
  under its reflections and not a union of two orthogonal parts, an invariant sum
  `∑ c g B(w, g) B(v, g)` over the set is a multiple of `B(w, v)` on the span of the set.
* `SmallOrbit.IsRootSet.exists_pos_rat_of_integral`: the square of a non-zero vector of the span
  of `Phi` with integral Cartan numbers is a positive rational multiple of the square of any
  root.
* `SmallOrbit.IsRootSet.coef_mul_coef_cases`: the Cartan numbers `m`, `n` of two roots that are
  neither equal nor opposite satisfy `m n ∈ {0, 1, 2, 3}`.
* `SmallOrbit.IsRootSet.form_self_cases`: the squares of two roots are equal or in the ratio
  `2` or `3`.
* `SmallOrbit.IsSmallOrbit.form_self_eq`, `sum_eq_zero`, `exists_form_ne_zero`, `coef_cases`,
  `root_cases`: the square is constant on `X`, the sum of `X` is zero, no root is orthogonal to
  `X`, the Cartan number of a member `x` of `X` against a root `g` is `0`, `1` or `-1` unless
  `2 x` is a multiple of `g`, and every root is a difference of two members of `X` or a multiple
  of a member.
-/

namespace SmallOrbit

variable {k : Type*} [Field k] {V : Type*} [AddCommGroup V] [Module k V]

variable {B : LinearMap.BilinForm k V} {Phi X : Finset V}

/-! ### Reflections -/

/-- The Cartan number is additive in its first argument. -/
theorem coef_add (u v g : V) : coef B (u + v) g = coef B u g + coef B v g := by
  rw [coef, coef, coef, map_add, LinearMap.add_apply, mul_add, add_div]

/-- The Cartan number is homogeneous in its first argument. -/
theorem coef_smul (c : k) (v g : V) : coef B (c • v) g = c * coef B v g := by
  rw [coef, coef, map_smul, LinearMap.smul_apply, smul_eq_mul, mul_left_comm, mul_div_assoc]

/-- The Cartan number of the opposite vector. -/
theorem coef_neg (v g : V) : coef B (-v) g = -coef B v g := by
  rw [coef, coef, map_neg, LinearMap.neg_apply, mul_neg, neg_div]

/-- The Cartan number of a difference. -/
theorem coef_sub (u v g : V) : coef B (u - v) g = coef B u g - coef B v g := by
  rw [sub_eq_add_neg, coef_add, coef_neg, sub_eq_add_neg]

/-- The Cartan number against the opposite vector. -/
theorem coef_neg_right (v g : V) : coef B v (-g) = -coef B v g := by
  simp only [coef, map_neg, LinearMap.neg_apply, neg_neg, mul_neg, neg_div]

/-- The Cartan number against a vector of non-zero square, cleared of its denominator. -/
theorem coef_mul_form {g : V} (hg : B g g ≠ 0) (v : V) : coef B v g * B g g = 2 * B v g := by
  rw [coef, div_mul_cancel₀ _ hg]

/-- The Cartan number of a vector of non-zero square against itself is `2`. -/
theorem coef_self {g : V} (hg : B g g ≠ 0) : coef B g g = 2 := by
  rw [coef, mul_div_assoc, div_self hg, mul_one]

/-- The reflection in a vector of non-zero square maps it to its opposite. -/
theorem refl_self {g : V} (hg : B g g ≠ 0) : refl B g g = -g := by
  rw [refl, coef_self hg, two_smul]
  abel

/-- A reflection is an involution. -/
theorem refl_refl {g : V} (hg : B g g ≠ 0) (v : V) : refl B g (refl B g v) = v := by
  rw [refl, refl, coef_sub, coef_smul, coef_self hg]
  module

/-- A reflection is self-adjoint for a symmetric pairing. -/
theorem form_refl_comm (hs : ∀ v w, B v w = B w v) {g : V} (hg : B g g ≠ 0) (u v : V) :
    B (refl B g u) v = B u (refl B g v) := by
  simp only [refl, coef, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    smul_eq_mul]
  rw [hs g v]
  field_simp

/-- A reflection preserves a symmetric pairing. -/
theorem form_refl_refl (hs : ∀ v w, B v w = B w v) {g : V} (hg : B g g ≠ 0) (u v : V) :
    B (refl B g u) (refl B g v) = B u v := by
  rw [form_refl_comm hs hg, refl_refl hg]

/-! ### Invariant sums over a set stable under its reflections -/

/-- A sum over a finite set of vectors of non-zero square that is stable under its reflections
does not change when the index is moved by one of these reflections. -/
theorem sum_refl_of_refl_mem (h0 : ∀ g ∈ Phi, B g g ≠ 0)
    (hr : ∀ b ∈ Phi, ∀ g ∈ Phi, refl B g b ∈ Phi) {M : Type*} [AddCommMonoid M] {g : V}
    (hg : g ∈ Phi) (f : V → M) : ∑ b ∈ Phi, f (refl B g b) = ∑ b ∈ Phi, f b := by
  have hg0 := h0 g hg
  exact Finset.sum_nbij' (refl B g) (refl B g) (fun b hb => hr b hb g hg)
    (fun b hb => hr b hb g hg) (fun b _ => refl_refl hg0 b) (fun b _ => refl_refl hg0 b)
    fun b _ => rfl

/-- The sum over the set `Phi` of the products `c g B(v, g) B(w, g)`. -/
private noncomputable def weightedSum (B : LinearMap.BilinForm k V) (Phi : Finset V)
    (c : V → k) (v w : V) : k :=
  ∑ g ∈ Phi, c g * (B v g * B w g)

/-- The weighted sum is symmetric. -/
private theorem weightedSum_comm (c : V → k) (v w : V) :
    weightedSum B Phi c v w = weightedSum B Phi c w v :=
  Finset.sum_congr rfl fun g _ => by rw [mul_comm (B v g)]

/-- The weighted sum is invariant under the reflections of the set when the weight is. -/
private theorem weightedSum_refl_refl (hs : ∀ v w, B v w = B w v) (h0 : ∀ g ∈ Phi, B g g ≠ 0)
    (hr : ∀ b ∈ Phi, ∀ g ∈ Phi, refl B g b ∈ Phi) {g : V} {c : V → k} (hg : g ∈ Phi)
    (hc : ∀ b, c (refl B g b) = c b) (v w : V) :
    weightedSum B Phi c (refl B g v) (refl B g w) = weightedSum B Phi c v w := by
  have hg0 := h0 g hg
  unfold weightedSum
  rw [← sum_refl_of_refl_mem h0 hr hg]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [hc, form_refl_refl hs hg0, form_refl_refl hs hg0]

variable [CharZero k]

/-- The weighted sum of a vector `w` and a member `b` of the set is a multiple of their
pairing. -/
private theorem weightedSum_eq_mul_form (hs : ∀ v w, B v w = B w v)
    (h0 : ∀ g ∈ Phi, B g g ≠ 0) (hr : ∀ b ∈ Phi, ∀ g ∈ Phi, refl B g b ∈ Phi) {b : V}
    {c : V → k} (hb : b ∈ Phi) (hc : ∀ g, c (refl B b g) = c g) (w : V) :
    weightedSum B Phi c w b = weightedSum B Phi c b b / B b b * B w b := by
  have hb0 := h0 b hb
  have h1 := weightedSum_refl_refl hs h0 hr hb hc w b
  have h2 : weightedSum B Phi c (refl B b w) (refl B b b) =
      -weightedSum B Phi c w b + coef B w b * weightedSum B Phi c b b := by
    rw [refl_self hb0, refl]
    unfold weightedSum
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun g _ => ?_
    simp only [map_sub, map_smul, map_neg, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.neg_apply, smul_eq_mul]
    ring
  rw [h2] at h1
  have h3 : 2 * weightedSum B Phi c w b = coef B w b * weightedSum B Phi c b b := by
    linear_combination (-1 : k) * h1
  rw [coef] at h3
  field_simp at h3 ⊢
  linear_combination h3

/-- Let `Phi` be a finite set of vectors of non-zero square for a symmetric pairing `B` that is
stable under its reflections and is not the union of two non-empty mutually orthogonal parts,
and let `c` be a function that is invariant under these reflections.  On the span of `Phi` the
form `(w, v) ↦ ∑ c g B(w, g) B(v, g)`, the sum over the members `g` of `Phi`, is a multiple of
the pairing. -/
theorem sum_mul_form_mul_form_of_mem_span (hs : ∀ v w, B v w = B w v)
    (h0 : ∀ g ∈ Phi, B g g ≠ 0) (hr : ∀ b ∈ Phi, ∀ g ∈ Phi, refl B g b ∈ Phi)
    (hconn : ∀ S : Set V, (∃ g ∈ Phi, g ∈ S) →
      (∀ g ∈ Phi, g ∈ S → ∀ b ∈ Phi, b ∉ S → B g b = 0) → ∀ b ∈ Phi, b ∈ S)
    {c : V → k} (hc : ∀ g ∈ Phi, ∀ v, c (refl B g v) = c v) {e v : V} (he : e ∈ Phi)
    (hv : v ∈ Submodule.span k (Phi : Set V)) (w : V) :
    ∑ g ∈ Phi, c g * (B w g * B v g) =
      (∑ g ∈ Phi, c g * (B e g * B e g)) / B e e * B w v := by
  -- the factor is the same for all members of the set
  have hdiv : ∀ b ∈ Phi,
      weightedSum B Phi c b b / B b b = weightedSum B Phi c e e / B e e := by
    refine hconn {b | weightedSum B Phi c b b / B b b = weightedSum B Phi c e e / B e e}
      ⟨e, he, rfl⟩ fun g hg hgS b hb hbS => ?_
    by_contra hgb
    refine hbS ?_
    have h1 := weightedSum_eq_mul_form hs h0 hr hb (hc b hb) g
    have h2 := weightedSum_eq_mul_form hs h0 hr hg (hc g hg) b
    rw [weightedSum_comm c b g, h1, hs b g] at h2
    have h3 := mul_right_cancel₀ hgb h2
    change weightedSum B Phi c g g / B g g = weightedSum B Phi c e e / B e e at hgS
    change weightedSum B Phi c b b / B b b = weightedSum B Phi c e e / B e e
    rw [h3, hgS]
  change weightedSum B Phi c w v = weightedSum B Phi c e e / B e e * B w v
  induction hv using Submodule.span_induction with
  | mem b hb =>
    rw [weightedSum_eq_mul_form hs h0 hr hb (hc b hb), hdiv b hb]
  | zero =>
    unfold weightedSum
    simp
  | add x y _ _ hx hy =>
    have h1 : weightedSum B Phi c w (x + y) =
        weightedSum B Phi c w x + weightedSum B Phi c w y := by
      unfold weightedSum
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [map_add, LinearMap.add_apply]
      ring
    rw [h1, hx, hy, map_add]
    ring
  | smul a x _ hx =>
    have h1 : weightedSum B Phi c w (a • x) = a * weightedSum B Phi c w x := by
      unfold weightedSum
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
      ring
    rw [h1, hx, map_smul, smul_eq_mul]
    ring

/-- Under the hypotheses of `SmallOrbit.sum_mul_form_mul_form_of_mem_span`, on the span of
`Phi` the sum over `Phi` of the products of the Cartan numbers is a multiple of the pairing. -/
theorem sum_coef_mul_coef_of_mem_span (hs : ∀ v w, B v w = B w v)
    (h0 : ∀ g ∈ Phi, B g g ≠ 0) (hr : ∀ b ∈ Phi, ∀ g ∈ Phi, refl B g b ∈ Phi)
    (hconn : ∀ S : Set V, (∃ g ∈ Phi, g ∈ S) →
      (∀ g ∈ Phi, g ∈ S → ∀ b ∈ Phi, b ∉ S → B g b = 0) → ∀ b ∈ Phi, b ∈ S)
    {e v : V} (he : e ∈ Phi) (hv : v ∈ Submodule.span k (Phi : Set V)) (w : V) :
    ∑ g ∈ Phi, coef B w g * coef B v g =
      (∑ g ∈ Phi, coef B e g * coef B e g) / B e e * B w v := by
  have h1 := sum_mul_form_mul_form_of_mem_span hs h0 hr hconn (c := fun g : V => 4 / B g g ^ 2)
    (fun g hg v => by rw [form_refl_refl hs (h0 g hg)]) he hv w
  have h2 : ∀ u u' : V, ∑ g ∈ Phi, coef B u g * coef B u' g =
      ∑ g ∈ Phi, 4 / B g g ^ 2 * (B u g * B u' g) := fun u u' =>
    Finset.sum_congr rfl fun g _ => by
      unfold coef
      ring
  rw [h2, h2, h1]

/-- The sum of the squares of the Cartan numbers of a member `e` of a finite set is not zero
when `e` has non-zero square and these Cartan numbers are integers. -/
theorem sum_coef_mul_self_ne_zero {e : V} (he : e ∈ Phi) (he0 : B e e ≠ 0)
    (hint : ∀ g ∈ Phi, ∃ n : ℤ, coef B e g = n) : ∑ g ∈ Phi, coef B e g * coef B e g ≠ 0 := by
  intro h1
  have h2 := Finset.eq_zero_of_sum_mul_self_eq_zero_of_intCast hint h1 e he
  rw [coef_self he0] at h2
  exact two_ne_zero h2

/-- For a non-zero vector `v` of the span of a root set with integral Cartan numbers and a
root `e`, the quotient `(v, v) / (e, e)` is a positive rational number. -/
theorem IsRootSet.exists_pos_rat_of_integral (h : IsRootSet B Phi) {e v : V} (he : e ∈ Phi)
    (hv : v ∈ Submodule.span k (Phi : Set V)) (hint : ∀ g ∈ Phi, ∃ n : ℤ, coef B v g = n)
    (hv0 : v ≠ 0) : ∃ q : ℚ, 0 < q ∧ B v v = q * B e e := by
  have he0 := h.ne_zero e he
  obtain ⟨N, hN⟩ := Finset.exists_natCast_sum_mul_self hint
  obtain ⟨M, hM⟩ := Finset.exists_natCast_sum_mul_self (h.integral e he)
  have hM0 : (M : k) ≠ 0 := by
    rw [← hM]
    exact sum_coef_mul_self_ne_zero he he0 (h.integral e he)
  have hN0 : (N : k) ≠ 0 := by
    intro h1
    rw [h1] at hN
    refine hv0 (h.nondegenerate v hv fun g hg => ?_)
    have h2 := Finset.eq_zero_of_sum_mul_self_eq_zero_of_intCast hint hN g hg
    have hg0 := h.ne_zero g hg
    rw [coef, div_eq_zero_iff, or_iff_left hg0, mul_eq_zero, or_iff_right two_ne_zero] at h2
    exact h2
  have h1 := sum_coef_mul_coef_of_mem_span h.symm h.ne_zero h.refl_mem h.connected he hv v
  rw [hN, hM] at h1
  refine ⟨(N : ℚ) / M, div_pos ?_ ?_, ?_⟩
  · exact_mod_cast Nat.pos_of_ne_zero fun h => hN0 (by rw [h, Nat.cast_zero])
  · exact_mod_cast Nat.pos_of_ne_zero fun h => hM0 (by rw [h, Nat.cast_zero])
  · rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast, h1]
    field_simp

/-! ### The table of two roots -/

omit [CharZero k] in
/-- The relation between the Cartan numbers of two roots and their squares. -/
theorem IsRootSet.coef_mul_form_self (h : IsRootSet B Phi) {a b : V} (ha : a ∈ Phi)
    (hb : b ∈ Phi) : coef B a b * B b b = coef B b a * B a a := by
  rw [coef, coef, div_mul_cancel₀ _ (h.ne_zero b hb), div_mul_cancel₀ _ (h.ne_zero a ha),
    h.symm b a]

/-- The Cartan numbers of two roots that are neither equal nor opposite are integers `m`, `n`
with `m n ∈ {0, 1, 2, 3}`, and they vanish together. -/
theorem IsRootSet.coef_mul_coef_cases (h : IsRootSet B Phi) {a b : V} (ha : a ∈ Phi)
    (hb : b ∈ Phi) (hab : a ≠ b) (hab' : a ≠ -b) :
    ∃ m n : ℤ, coef B a b = m ∧ coef B b a = n ∧
      (m * n = 0 ∨ m * n = 1 ∨ m * n = 2 ∨ m * n = 3) ∧ (m = 0 ↔ n = 0) := by
  obtain ⟨m, hm⟩ := h.integral a ha b hb
  obtain ⟨n, hn⟩ := h.integral b hb a ha
  have ha0 := h.ne_zero a ha
  have hb0 := h.ne_zero b hb
  have hrel := h.coef_mul_form_self ha hb
  rw [hm, hn] at hrel
  have hm' : 2 * B a b = m * B b b := by
    rw [← hm, coef, div_mul_cancel₀ _ hb0]
  have hane : a ≠ 0 := fun h0 => ha0 (by rw [h0, map_zero])
  obtain ⟨q, hq, hqa⟩ := h.exists_pos_rat_of_integral hb (Submodule.subset_span ha)
    (fun g hg => h.integral a ha g hg) hane
  -- `m = n q`
  have hmq : (m : ℚ) = n * q := by
    have h1 : ((m : ℚ) : k) = ((n * q : ℚ) : k) := by
      push_cast
      have h2 : (m : k) * B b b = n * q * B b b := by
        rw [hrel, hqa]
        ring
      exact mul_right_cancel₀ hb0 h2
    exact Rat.cast_injective h1
  -- the vector `2 a - m b`
  have hv0 : (2 : k) • a - (m : k) • b ≠ 0 := by
    intro h0
    have h1 : ((m : k) / 2) • b = a := by
      rw [div_eq_inv_mul, mul_smul, ← sub_eq_zero.1 h0, smul_smul, inv_mul_cancel₀ two_ne_zero,
        one_smul]
    rcases h.reduced b hb ((m : k) / 2) (h1 ▸ ha) with h2 | h2
    · exact hab (by rw [← h1, h2, one_smul])
    · exact hab' (by rw [← h1, h2, neg_one_smul])
  obtain ⟨q', hq', hv⟩ := h.exists_pos_rat_of_integral hb
    (Submodule.sub_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ha))
      (Submodule.smul_mem _ _ (Submodule.subset_span hb)))
    (fun g hg => by
      obtain ⟨x, hx⟩ := h.integral a ha g hg
      obtain ⟨y, hy⟩ := h.integral b hb g hg
      refine ⟨2 * x - m * y, ?_⟩
      rw [coef_sub, coef_smul, coef_smul, hx, hy]
      push_cast
      ring) hv0
  have hq'' : q' = 4 * q - m * m := by
    have h1 : ((q' : ℚ) : k) = ((4 * q - m * m : ℚ) : k) := by
      push_cast
      have h2 : (q' : k) * B b b = (4 * q - m * m) * B b b := by
        rw [← hv]
        simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
        rw [h.symm b a, hqa]
        linear_combination (-2 * (m : k)) * hm'
      exact mul_right_cancel₀ hb0 h2
    exact Rat.cast_injective h1
  have h4 : (0 : ℚ) < 4 - m * n := by
    have h5 : q' = q * (4 - m * n) := by
      rw [hq'', hmq]
      ring
    rw [h5] at hq'
    exact (mul_pos_iff_of_pos_left hq).1 hq'
  have h5 : (0 : ℚ) ≤ m * n := by
    have h6 : (m : ℚ) * n = n * n * q := by
      rw [hmq]
      ring
    rw [h6]
    exact mul_nonneg (mul_self_nonneg _) hq.le
  have h6 : m * n < 4 := by
    have h7 : (m : ℚ) * n < 4 := by linarith
    exact_mod_cast h7
  have h7 : 0 ≤ m * n := by exact_mod_cast h5
  refine ⟨m, n, hm, hn, ?_, ?_⟩
  · generalize m * n = p at h6 h7
    omega
  · constructor
    · intro h0
      rw [h0, Int.cast_zero] at hmq
      rcases mul_eq_zero.1 hmq.symm with h8 | h8
      · exact_mod_cast h8
      · exact absurd h8 hq.ne'
    · intro h0
      rw [h0, Int.cast_zero, zero_mul] at hmq
      exact_mod_cast hmq

/-- Some root of the same length as the root `a` is not orthogonal to the root `b`. -/
private theorem IsRootSet.exists_form_ne_zero (h : IsRootSet B Phi) {a b : V} (ha : a ∈ Phi)
    (hb : b ∈ Phi) : ∃ a' ∈ Phi, B a' a' = B a a ∧ B b a' ≠ 0 := by
  refine h.connected {g | ∃ a' ∈ Phi, B a' a' = B a a ∧ B g a' ≠ 0}
    ⟨a, ha, a, ha, rfl, h.ne_zero a ha⟩ (fun g hg hgS c hc hcS => ?_) b hb
  obtain ⟨a', ha', haa', hga'⟩ := hgS
  by_contra hgc
  have hca' : B c a' = 0 := by
    by_contra h0
    exact hcS ⟨a', ha', haa', h0⟩
  refine hcS ⟨refl B g a', h.refl_mem a' ha' g hg, ?_, ?_⟩
  · rw [form_refl_refl h.symm (h.ne_zero g hg), haa']
  · rw [refl, map_sub, map_smul, smul_eq_mul, hca', zero_sub, neg_ne_zero, coef]
    refine mul_ne_zero (div_ne_zero (mul_ne_zero two_ne_zero ?_) (h.ne_zero g hg)) ?_
    · rwa [h.symm a' g]
    · rwa [h.symm c g]

/-- Two non-zero integers whose product is `1`, `2` or `3`. -/
private theorem int_eq_or_of_mul {m n : ℤ}
    (h : m * n = 1 ∨ m * n = 2 ∨ m * n = 3) :
    m = n ∨ m = 2 * n ∨ n = 2 * m ∨ m = 3 * n ∨ n = 3 * m := by
  have h1 : m ∣ m * n := dvd_mul_right m n
  have h2 : -m ∣ m * n := (neg_dvd).2 h1
  have h3 : m ≤ 3 := by
    rcases h with h | h | h <;> rw [h] at h1 <;> have := Int.le_of_dvd (by norm_num) h1 <;> omega
  have h4 : -3 ≤ m := by
    rcases h with h | h | h <;> rw [h] at h2 <;> have := Int.le_of_dvd (by norm_num) h2 <;> omega
  interval_cases m <;> omega

/-- The squares of any two roots are equal or in the ratio `2` or `3`. -/
theorem IsRootSet.form_self_cases (h : IsRootSet B Phi) {a b : V} (ha : a ∈ Phi)
    (hb : b ∈ Phi) :
    B a a = B b b ∨ B a a = 2 * B b b ∨ B b b = 2 * B a a ∨ B a a = 3 * B b b ∨
      B b b = 3 * B a a := by
  obtain ⟨a', ha', haa', hba'⟩ := h.exists_form_ne_zero ha hb
  rw [← haa']
  by_cases h1 : a' = b
  · left
    rw [h1]
  by_cases h2 : a' = -b
  · left
    rw [h2, map_neg, map_neg, LinearMap.neg_apply, neg_neg]
  obtain ⟨m, n, hm, hn, hmn, hz⟩ := h.coef_mul_coef_cases ha' hb h1 h2
  have ha0 := h.ne_zero a' ha'
  have hb0 := h.ne_zero b hb
  have hrel := h.coef_mul_form_self ha' hb
  rw [hm, hn] at hrel
  have hm0 : m ≠ 0 := by
    intro h0
    rw [h0, Int.cast_zero, coef, div_eq_zero_iff, or_iff_left hb0, mul_eq_zero,
      or_iff_right two_ne_zero, h.symm] at hm
    exact hba' hm
  have hn0 : n ≠ 0 := fun h0 => hm0 (hz.2 h0)
  have hm0' : (m : k) ≠ 0 := Int.cast_ne_zero.2 hm0
  have hn0' : (n : k) ≠ 0 := Int.cast_ne_zero.2 hn0
  have hmn' : m * n = 1 ∨ m * n = 2 ∨ m * n = 3 := by
    rcases hmn with h3 | h3 | h3 | h3
    · rcases mul_eq_zero.1 h3 with h4 | h4
      · exact absurd h4 hm0
      · exact absurd h4 hn0
    · exact Or.inl h3
    · exact Or.inr (Or.inl h3)
    · exact Or.inr (Or.inr h3)
  rcases int_eq_or_of_mul hmn' with h3 | h3 | h3 | h3 | h3
  · left
    rw [h3] at hrel
    exact (mul_left_cancel₀ hn0' hrel).symm
  · right; left
    rw [h3] at hrel
    push_cast at hrel
    refine mul_left_cancel₀ hn0' ?_
    linear_combination -hrel
  · right; right; left
    rw [h3] at hrel
    push_cast at hrel
    refine mul_left_cancel₀ hm0' ?_
    linear_combination hrel
  · right; right; right; left
    rw [h3] at hrel
    push_cast at hrel
    refine mul_left_cancel₀ hn0' ?_
    linear_combination -hrel
  · right; right; right; right
    rw [h3] at hrel
    push_cast at hrel
    refine mul_left_cancel₀ hm0' ?_
    linear_combination hrel


omit [CharZero k] in
/-- The opposite of a root is a root. -/
theorem IsRootSet.neg_mem (h : IsRootSet B Phi) {g : V} (hg : g ∈ Phi) : -g ∈ Phi := by
  rw [← refl_self (h.ne_zero g hg)]
  exact h.refl_mem g hg g hg

/-! ### Small orbits -/

omit [CharZero k] in
/-- The square is constant on a small orbit. -/
theorem IsSmallOrbit.form_self_eq (h : IsRootSet B Phi) (hX : IsSmallOrbit B Phi X) {x y : V}
    (hx : x ∈ X) (hy : y ∈ X) : B x x = B y y := by
  refine (hX.transitive {z | B z z = B x x} ⟨x, hx, rfl⟩ (fun z _ hz g hg => ?_) y hy).symm
  change B (refl B g z) (refl B g z) = B x x
  rw [form_refl_refl h.symm (h.ne_zero g hg)]
  exact hz

/-- The sum of a small orbit is zero. -/
theorem IsSmallOrbit.sum_eq_zero (h : IsRootSet B Phi) (hX : IsSmallOrbit B Phi X) :
    ∑ x ∈ X, x = 0 := by
  refine h.nondegenerate _ (Submodule.sum_mem _ fun x hx => hX.mem_span x hx) fun g hg => ?_
  have hg0 := h.ne_zero g hg
  have h1 : ∑ x ∈ X, refl B g x = ∑ x ∈ X, x :=
    Finset.sum_nbij' (refl B g) (refl B g) (fun x hx => hX.refl_mem x hx g hg)
      (fun x hx => hX.refl_mem x hx g hg) (fun x _ => refl_refl hg0 x)
      (fun x _ => refl_refl hg0 x) fun x _ => rfl
  have h2 : ∑ x ∈ X, B (refl B g x) g = -∑ x ∈ X, B x g := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [form_refl_comm h.symm hg0, refl_self hg0, map_neg]
  have h3 : ∑ x ∈ X, B (refl B g x) g = ∑ x ∈ X, B x g := by
    rw [← LinearMap.sum_apply, ← map_sum, h1, map_sum, LinearMap.sum_apply]
  rw [h2] at h3
  rw [map_sum, LinearMap.sum_apply]
  have h4 : (2 : k) * ∑ x ∈ X, B x g = 0 := by linear_combination -h3
  exact (mul_eq_zero.1 h4).resolve_left two_ne_zero

/-- Every root is not orthogonal to some member of a small orbit. -/
theorem IsSmallOrbit.exists_form_ne_zero (h : IsRootSet B Phi) (hX : IsSmallOrbit B Phi X)
    {g : V} (hg : g ∈ Phi) : ∃ x ∈ X, B x g ≠ 0 := by
  refine h.connected {g | ∃ x ∈ X, B x g ≠ 0} ?_ (fun g hg hgS b hb hbS => ?_) g hg
  · obtain ⟨x, hx⟩ := hX.nonempty
    by_contra h0
    refine hX.ne_zero x hx (h.nondegenerate x (hX.mem_span x hx) fun g hg => ?_)
    by_contra h1
    exact h0 ⟨g, hg, x, hx, h1⟩
  · obtain ⟨x, hx, hxg⟩ := hgS
    by_contra hgb
    have hxb : B x b = 0 := by
      by_contra h0
      exact hbS ⟨x, hx, h0⟩
    refine hbS ⟨refl B g x, hX.refl_mem x hx g hg, ?_⟩
    rw [refl, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hxb,
      zero_sub, neg_ne_zero, coef]
    exact mul_ne_zero (div_ne_zero (mul_ne_zero two_ne_zero hxg) (h.ne_zero g hg)) hgb

omit [CharZero k] in
/-- The Cartan number of a member `x` of a small orbit with respect to a root `g` is `0`, `1`
or `-1`, unless `2 x` is a multiple of `g`. -/
theorem IsSmallOrbit.coef_cases (h : IsRootSet B Phi) (hX : IsSmallOrbit B Phi X) {x g : V}
    (hx : x ∈ X) (hg : g ∈ Phi) :
    coef B x g = 0 ∨ coef B x g = 1 ∨ coef B x g = -1 ∨ (2 : k) • x = coef B x g • g := by
  by_cases h0 : coef B x g = 0
  · exact Or.inl h0
  have hg0 : g ≠ 0 := fun h1 => h.ne_zero g hg (by rw [h1, map_zero])
  have hne : x ≠ refl B g x := by
    intro h1
    rw [refl, eq_sub_iff_add_eq, add_eq_left, smul_eq_zero] at h1
    exact h1.elim h0 hg0
  rcases hX.small x hx (refl B g x) (hX.refl_mem x hx g hg) hne with h1 | h1
  · rw [refl, sub_sub_cancel] at h1
    rcases h.reduced g hg _ h1 with h2 | h2
    · exact Or.inr (Or.inl h2)
    · exact Or.inr (Or.inr (Or.inl h2))
  · refine Or.inr (Or.inr (Or.inr ?_))
    rw [refl] at h1
    rw [two_smul, ← sub_eq_zero, ← h1]
    abel

/-- Every root is a difference of two members of a small orbit, or a multiple of a member. -/
theorem IsSmallOrbit.root_cases (h : IsRootSet B Phi) (hX : IsSmallOrbit B Phi X) {g : V}
    (hg : g ∈ Phi) : (∃ x ∈ X, ∃ y ∈ X, g = x - y) ∨ ∃ x ∈ X, ∃ c : k, g = c • x := by
  obtain ⟨x, hx, hxg⟩ := hX.exists_form_ne_zero h hg
  have hc : coef B x g ≠ 0 :=
    div_ne_zero (mul_ne_zero two_ne_zero hxg) (h.ne_zero g hg)
  have hy := hX.refl_mem x hx g hg
  rcases hX.coef_cases h hx hg with h1 | h1 | h1 | h1
  · exact absurd h1 hc
  · refine Or.inl ⟨x, hx, refl B g x, hy, ?_⟩
    rw [refl, h1, one_smul, sub_sub_cancel]
  · refine Or.inl ⟨refl B g x, hy, x, hx, ?_⟩
    rw [refl, h1, neg_one_smul, sub_neg_eq_add, add_sub_cancel_left]
  · refine Or.inr ⟨x, hx, 2 / coef B x g, ?_⟩
    rw [div_eq_inv_mul, mul_smul, h1, smul_smul, inv_mul_cancel₀ hc, one_smul]

end SmallOrbit
