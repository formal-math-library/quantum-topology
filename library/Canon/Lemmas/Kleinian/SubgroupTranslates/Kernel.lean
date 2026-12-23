/-
Rational differentials with simple poles and their potentials, under Möbius transformations.
-/
import Canon.Lemmas.Kleinian.Deformation.Moebius
import Mathlib.LinearAlgebra.Lagrange

/-!
# Potential kernels

For a finite set `B` of `2q - 1` nodes and a point `a`, the kernel
`∏ (a - b) / ((z - a) ∏ (z - b))` is the rational `q`-differential with simple poles at `a` and
the nodes whose residue at `a` is one.  It is equivariant under Möbius transformations, and a
combination of kernels whose weights annihilate the polynomials of degree at most `2q - 2` does not
depend on the nodes.

## Main results

* `Kleinian.SubgroupTranslates.kernelAt_map`: equivariance.
* `Kleinian.SubgroupTranslates.sum_kernelAt`: independence of the nodes.
* `Kleinian.SubgroupTranslates.kernelAt_change`: change of nodes.
* `Kleinian.SubgroupTranslates.sum_weight_eval`, `Kleinian.SubgroupTranslates.sum_weight_div`: the
  residues of a rational differential.
-/

open Finset Polynomial
open Kleinian.Deformation
open scoped MatrixGroups

noncomputable section

namespace Kleinian.SubgroupTranslates

/-- The denominator of a Möbius transformation. -/
def denomAt (g : SL(2, ℂ)) (z : ℂ) : ℂ := g 1 0 * z + g 1 1

/-- The denominator of a product. -/
theorem denomAt_mul (g h : SL(2, ℂ)) {z : ℂ} (hz : denomAt h z ≠ 0) :
    denomAt (g * h) z = denomAt g (moebiusMap h z) * denomAt h z := by
  simp only [denomAt, moebiusMap, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply,
    Fin.sum_univ_two] at hz ⊢
  field_simp
  ring

/-- The map of a product. -/
theorem moebiusMap_mul (g h : SL(2, ℂ)) {z : ℂ} (hz : denomAt h z ≠ 0) :
    moebiusMap (g * h) z = moebiusMap g (moebiusMap h z) := by
  simp only [denomAt, moebiusMap, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply,
    Fin.sum_univ_two] at hz ⊢
  field_simp
  ring

/-- The unit acts trivially. -/
theorem moebiusMap_one (z : ℂ) : moebiusMap 1 z = z ∧ denomAt 1 z = 1 := by
  simp [moebiusMap, denomAt]

/-- The difference of two images. -/
theorem moebiusMap_sub (g : SL(2, ℂ)) {x y : ℂ} (hx : denomAt g x ≠ 0) (hy : denomAt g y ≠ 0) :
    moebiusMap g x - moebiusMap g y = (x - y) / (denomAt g x * denomAt g y) := by
  simp only [denomAt] at hx hy ⊢
  rw [moebiusMap, moebiusMap, div_sub_div _ _ hx hy]
  congr 1
  linear_combination (x - y) * det_entries g

/-- The map is injective off the pole. -/
theorem moebiusMap_injOn (g : SL(2, ℂ)) : Set.InjOn (moebiusMap g) {z | denomAt g z ≠ 0} :=
  fun x hx y hy e => by
    have h := moebiusMap_sub g hx hy
    rw [e, sub_self, eq_comm, div_eq_zero_iff] at h
    exact sub_eq_zero.1 (h.resolve_right (mul_ne_zero hx hy))

/-- The kernel with residue one at `a` and balancing poles at the nodes. -/
def kernelAt (B : Finset ℂ) (a z : ℂ) : ℂ := (∏ b ∈ B, (a - b)) / ((∏ b ∈ B, (z - b)) * (z - a))

/-- The kernel vanishes when the point is a node. -/
theorem kernelAt_of_mem {B : Finset ℂ} {a : ℂ} (ha : a ∈ B) (z : ℂ) : kernelAt B a z = 0 := by
  rw [kernelAt, prod_eq_zero ha (sub_self a), zero_div]

/-- **Equivariance.** The kernel is a `q`-differential in `z` and has weight `1 - q` in `a`. -/
theorem kernelAt_map (h : SL(2, ℂ)) {B : Finset ℂ} {a u : ℂ} {q : ℕ} (hq : 1 ≤ q)
    (hB : B.card = 2 * q - 1) (hb : ∀ b ∈ B, denomAt h b ≠ 0) (ha : denomAt h a ≠ 0)
    (hu : denomAt h u ≠ 0) :
    kernelAt (B.image (moebiusMap h)) (moebiusMap h a) (moebiusMap h u) *
        denomAt h a ^ (2 * q - 2) * (denomAt h u ^ (2 * q))⁻¹ = kernelAt B a u := by
  have hprod : ∀ x, denomAt h x ≠ 0 →
      ∏ b ∈ B.image (moebiusMap h), (moebiusMap h x - b) =
        (∏ b ∈ B, (x - b)) / (denomAt h x ^ (2 * q - 1) * ∏ b ∈ B, denomAt h b) := fun x hx => by
    rw [prod_image fun i hi j hj e => moebiusMap_injOn h (hb i hi) (hb j hj) e,
      prod_congr rfl fun b hb' => moebiusMap_sub h hx (hb b hb'), prod_div_distrib,
      prod_mul_distrib, prod_const, hB]
  rw [kernelAt, kernelAt, hprod a ha, hprod u hu, moebiusMap_sub h hu ha]
  have hP : ∏ b ∈ B, denomAt h b ≠ 0 := prod_ne_zero_iff.2 hb
  obtain ⟨k, rfl⟩ : ∃ k, q = k + 1 := ⟨q - 1, by omega⟩
  rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega, show 2 * (k + 1) - 2 = 2 * k by omega]
  rcases eq_or_ne (∏ b ∈ B, (u - b)) 0 with h0 | h0
  · simp [h0]
  rcases eq_or_ne (u - a) 0 with h1 | h1
  · simp [h1]
  field_simp
  ring

/-- **Independence of the nodes.** Weights annihilating the polynomials of degree less than the
number of nodes see the kernel as `1 / (z - a)`. -/
theorem sum_kernelAt {B A : Finset ℂ} {r : ℂ → ℂ}
    (hr : ∀ p : ℂ[X], p.natDegree < B.card → ∑ x ∈ A, r x * p.eval x = 0) (hB : B.Nonempty)
    {u : ℂ} (huB : u ∉ B) (huA : u ∉ A) :
    ∑ x ∈ A, r x * kernelAt B x u = ∑ x ∈ A, r x / (u - x) := by
  set N := Lagrange.nodal B (id : ℂ → ℂ) with hN
  obtain ⟨Q, hQ⟩ : X - C u ∣ N - C (N.eval u) := dvd_iff_isRoot.2 (by simp)
  have hNu : N.eval u ≠ 0 := by
    rw [hN, Lagrange.eval_nodal]
    exact prod_ne_zero_iff.2 fun b hb => sub_ne_zero.2 fun e => huB (e ▸ hb)
  have hQd : Q.natDegree < B.card := by
    have hcard := hB.card_pos
    rcases eq_or_ne Q 0 with rfl | hQ0
    · simpa using hcard
    have h1 : (N - C (N.eval u)).natDegree = 1 + Q.natDegree := by
      rw [hQ, natDegree_mul (X_sub_C_ne_zero u) hQ0, natDegree_X_sub_C]
    have h2 : (N - C (N.eval u)).natDegree ≤ B.card := by
      rw [natDegree_sub_C, hN, Lagrange.natDegree_nodal]
    omega
  have key : ∀ x ∈ A, r x * kernelAt B x u = r x / (u - x) - r x * Q.eval x / N.eval u := by
    intro x hx
    have hxu : u - x ≠ 0 := sub_ne_zero.2 fun e => huA (e ▸ hx)
    have he := congrArg (eval x) hQ
    simp only [eval_sub, eval_C, eval_mul, eval_X] at he
    have hNx : N.eval x = ∏ b ∈ B, (x - b) := Lagrange.eval_nodal
    have hNu' : N.eval u = ∏ b ∈ B, (u - b) := Lagrange.eval_nodal
    rw [kernelAt, ← hNx, ← hNu']
    field_simp
    linear_combination r x * he
  rw [sum_congr rfl key, sum_sub_distrib, ← sum_div, hr Q hQd, zero_div, sub_zero]

/-- **Change of nodes.** -/
theorem kernelAt_change {B B' : Finset ℂ} (hBB' : B.card = B'.card) (hB : B.Nonempty) {a u : ℂ}
    (huB : u ∉ B) (huB' : u ∉ B') (hua : u ≠ a) :
    kernelAt B a u =
      kernelAt B' a u + ∑ b ∈ B', (Lagrange.basis B' id b).eval a * kernelAt B b u := by
  have hinj : Set.InjOn (id : ℂ → ℂ) (B' : Set ℂ) := Set.injOn_id _
  by_cases ha : a ∈ B'
  · rw [kernelAt_of_mem ha, zero_add, sum_eq_single a]
    · rw [show (Lagrange.basis B' id a).eval a = 1 from Lagrange.eval_basis_self hinj ha, one_mul]
    · intro b _ hb
      rw [show (Lagrange.basis B' id b).eval a = 0 from
        Lagrange.eval_basis_of_ne (v := id) hb ha, zero_mul]
    · exact fun h => absurd ha h
  set r : ℂ → ℂ := fun x => if x = a then 1 else -(Lagrange.basis B' id x).eval a with hr
  have hrb : ∀ b ∈ B', r b = -(Lagrange.basis B' id b).eval a := fun b hb => by
    rw [hr]; exact if_neg fun e : b = a => ha (e ▸ hb)
  have hmom : ∀ p : ℂ[X], p.natDegree < B.card → ∑ x ∈ insert a B', r x * p.eval x = 0 := by
    intro p hp
    have hd : p.degree < (B'.card : WithBot ℕ) :=
      lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast hBB' ▸ hp)
    have e := congrArg (eval a) (Lagrange.eq_interpolate hinj hd)
    rw [Lagrange.interpolate_apply, eval_finsetSum] at e
    rw [sum_insert ha, show r a = 1 from if_pos rfl, one_mul,
      sum_congr rfl fun b hb => by rw [hrb b hb], e, ← sum_add_distrib]
    refine sum_eq_zero fun b _ => ?_
    simp only [eval_mul, eval_C, id]
    ring
  have hu : u ∉ insert a B' := by simp [hua, huB']
  have h1 := sum_kernelAt hmom hB huB hu
  have h2 := sum_kernelAt (B := B') (fun p hp => hmom p (hBB' ▸ hp))
    (card_pos.1 (hBB' ▸ hB.card_pos)) huB' hu
  rw [← h2, sum_insert ha, sum_insert ha, show r a = 1 from if_pos rfl, one_mul, one_mul,
    sum_eq_zero (s := B') (f := fun b => r b * kernelAt B' b u)
      fun b hb => by rw [kernelAt_of_mem hb, mul_zero],
    add_zero, sum_congr rfl fun b hb => by rw [hrb b hb, neg_mul]] at h1
  rw [← h1, sum_neg_distrib]
  ring

/-- The residues of `Q / ∏ (z - x)` annihilate the polynomials of low degree. -/
theorem sum_weight_eval {A : Finset ℂ} {Q p : ℂ[X]} (h : Q.natDegree + p.natDegree + 1 < A.card) :
    ∑ x ∈ A, Lagrange.nodalWeight A id x * Q.eval x * p.eval x = 0 := by
  have hd : (Q * p).degree < (A.card : WithBot ℕ) :=
    lt_of_le_of_lt degree_le_natDegree
      (by exact_mod_cast lt_of_le_of_lt natDegree_mul_le (by omega : _ < A.card))
  have e := Lagrange.coeff_eq_sum (v := id) (Set.injOn_id _) hd
  rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt natDegree_mul_le (by omega))] at e
  rw [eq_comm] at e
  convert e using 2 with x hx
  simp [Lagrange.nodalWeight, prod_inv_distrib, eval_mul]
  ring

/-- The partial fractions of `Q / ∏ (z - x)`. -/
theorem sum_weight_div {A : Finset ℂ} {Q : ℂ[X]} (h : Q.natDegree < A.card) {u : ℂ}
    (hu : u ∉ A) :
    ∑ x ∈ A, Lagrange.nodalWeight A id x * Q.eval x / (u - x) =
      Q.eval u / ∏ x ∈ A, (u - x) := by
  have hx : ∀ x ∈ A, u ≠ id x := fun x hx e => hu (e ▸ hx)
  have e := Lagrange.eval_interpolate_not_at_node (s := A) (v := id) (fun x => Q.eval x) hx
  rw [show Lagrange.interpolate A id (fun x => Q.eval x) = Q from
    (Lagrange.eq_interpolate (Set.injOn_id _)
      (lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast h))).symm, Lagrange.eval_nodal] at e
  simp only [id] at e hx
  rw [e, mul_div_cancel_left₀ _ (prod_ne_zero_iff.2 fun x hx' => sub_ne_zero.2 (hx x hx'))]
  exact sum_congr rfl fun x _ => by rw [div_eq_mul_inv]; ring

end Kleinian.SubgroupTranslates
