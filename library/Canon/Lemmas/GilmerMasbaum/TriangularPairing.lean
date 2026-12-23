/-
Integrality of coordinates from a diagonal pairing and a triangular family.
-/
import Mathlib.Algebra.Field.Basic
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Coordinates from a triangular family and two exponents

A bilinear form is diagonal in a basis `e`, on a set `s` of indices with entries `h ^ N` times
units of a subring `O`.  A family `g` is unitriangular in `e` on `s`, and exponents `k`, `k'` add up
to `N` times the number of indices.  If a set `L` contains the `h ^ (-k t) • g t` and pairs with
`g t` into `h ^ k' t • O`, then the coordinates on `s` of its elements in the `h ^ (-k t) • g t`
lie in `O`.  This is the index count of Gilmer and Masbaum for their two rescaled families.

## Main results

* `GilmerMasbaum.exists_coord_mem_of_triangular_pairing`.
-/

open Finset Matrix Module

namespace GilmerMasbaum

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype ι]

/-- **Coordinates from two exponents.** -/
theorem exists_coord_mem_of_triangular_pairing (O : Subring K) {h : K} (hh : h ≠ 0)
    (Φ : V →ₗ[K] V →ₗ[K] K) (e : Basis ι K V) [DecidableEq ι] {w : ι → K}
    (hdiag : ∀ i j, Φ (e i) (e j) = if i = j then w i else 0) (s : Finset ι) (r : ι → ℕ)
    {g : ι → V}
    (htri : ∀ t ∈ s, g t - e t ∈ Submodule.span K (e '' {u | u ∈ s ∧ r u < r t}))
    {k k' : ι → ℕ} {N : ℕ} (hsum : ∑ t ∈ s, (k t + k' t) = N * s.card)
    (hw : ∀ t ∈ s, ∃ u : Oˣ, w t = h ^ N * ((u : O) : K)) {L : Set V}
    (hgL : ∀ t ∈ s, (h ^ k t)⁻¹ • g t ∈ L)
    (hbound : ∀ x ∈ L, ∀ t ∈ s, ∃ o ∈ O, Φ x (g t) = h ^ k' t * o) {x : V} (hx : x ∈ L) :
    ∃ c : ι → K, (∀ t, c t ∈ O) ∧ ∀ v ∈ s,
      e.repr (∑ t ∈ s, c t • (h ^ k t)⁻¹ • g t) v = e.repr x v := by
  classical
  -- the triangular matrix
  set P : Matrix s s K := Matrix.of fun v t => e.repr (g t) v with hP
  have hsupp : ∀ t ∈ s, ∀ v, e.repr (g t - e t) v ≠ 0 → v ∈ s ∧ r v < r t := fun t ht v hv =>
    e.repr_support_subset_of_mem_span _ (htri t ht) (Finsupp.mem_support_iff.2 hv)
  have hcoord : ∀ t ∈ s, ∀ v, e.repr (g t) v = (if t = v then 1 else 0) +
      e.repr (g t - e t) v := fun t _ v => by
    conv_lhs => rw [← add_sub_cancel (e t) (g t)]
    rw [map_add, Finsupp.add_apply, e.repr_self, Finsupp.single_apply]
  have hout : ∀ t ∈ s, ∀ v ∉ s, e.repr (g t) v = 0 := fun t ht v hv => by
    rw [hcoord t ht, if_neg fun (htv : t = v) => hv (htv ▸ ht), zero_add]
    by_contra h
    exact hv (hsupp t ht v h).1
  have hPdet : P.det = 1 := by
    have hM : P.BlockTriangular fun v : s => r v := fun v t htv => by
      have htv' : r (t : ι) < r v := htv
      rw [hP, of_apply, hcoord t t.2, if_neg fun h => htv'.ne (congrArg r h), zero_add]
      by_contra h
      exact absurd (hsupp t t.2 v h).2 htv'.not_gt
    rw [hM.det]
    refine prod_eq_one fun a _ => ?_
    rw [show P.toSquareBlock (fun v : s => r v) a = 1 from ?_, det_one]
    ext v t
    rw [toSquareBlock_def, of_apply, hP, of_apply, hcoord t.1 t.1.2]
    have h0 : e.repr (g t.1.1 - e t.1.1) v.1.1 = 0 := by
      by_contra h
      exact absurd (hsupp t.1 t.1.2 v.1 h).2 (v.2.trans t.2.symm).not_lt
    rw [h0, add_zero, one_apply]
    exact if_congr ⟨fun hvt => Subtype.ext (Subtype.ext hvt.symm),
      fun hvt => congrArg (fun z => z.1.1) hvt.symm⟩ rfl rfl
  -- the pairing in coordinates
  have hΦ : ∀ y z, Φ y z = ∑ v, e.repr y v * w v * e.repr z v := fun y z => by
    conv_lhs => rw [← e.sum_repr y, ← e.sum_repr z]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, hdiag, smul_eq_mul,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    exact sum_congr rfl fun v _ => by ring
  have hΦg : ∀ y, ∀ u : s, Φ y (g u) = ((fun v : s => e.repr y v * w v) ᵥ* P) u := fun y u => by
    rw [hΦ]
    simp only [vecMul, dotProduct, hP, of_apply]
    refine ((sum_subset (subset_univ s) fun v _ hv => ?_).symm).trans (sum_coe_sort s _).symm
    rw [hout u u.2 v hv, mul_zero]
  -- the mixed matrix
  choose o ho hoe using fun (t u : s) => hbound _ (hgL t t.2) u u.2
  set G : Matrix s s O := Matrix.of fun t u => ⟨o t u, ho t u⟩
  choose ε hε using fun t : s => hw t t.2
  have hGK : G.map O.subtype = diagonal (fun t : s => (h ^ k t)⁻¹) * Pᵀ *
      diagonal (fun v : s => w v) * P * diagonal (fun u : s => (h ^ k' u)⁻¹) := by
    ext t u
    have e₁ := hoe t u
    rw [hΦg, map_smul] at e₁
    rw [mul_diagonal, mul_apply, map_apply, eq_mul_inv_iff_mul_eq₀ (pow_ne_zero _ hh)]
    refine (mul_comm (o t u) _).trans (e₁.symm.trans ?_)
    simp only [vecMul, dotProduct, mul_diagonal, diagonal_mul, transpose_apply, hP, of_apply,
      Finsupp.smul_apply, smul_eq_mul]
  have hdetG : IsUnit G.det := by
    have hK : (G.det : K) = ∏ t : s, ((ε t : O) : K) := by
      rw [show (G.det : K) = (G.map O.subtype).det from O.subtype.map_det G, hGK]
      simp only [det_mul, det_diagonal, det_transpose, hPdet, mul_one, ← prod_mul_distrib]
      have hpow : ∏ t : s, (h ^ k t * h ^ k' t) = ∏ _t : s, h ^ N := by
        simp only [← pow_add, prod_pow_eq_pow_sum]
        rw [sum_coe_sort s fun t => k t + k' t, hsum, sum_const, smul_eq_mul, card_univ,
          Fintype.card_coe, mul_comm]
      have hne : ∏ t : s, (h ^ k t * h ^ k' t) ≠ 0 :=
        prod_ne_zero_iff.2 fun t _ => mul_ne_zero (pow_ne_zero _ hh) (pow_ne_zero _ hh)
      refine mul_left_cancel₀ hne ?_
      rw [← prod_mul_distrib]
      conv_rhs => rw [hpow, ← prod_mul_distrib]
      exact prod_congr rfl fun t _ => by rw [hε t]; field_simp
    obtain ⟨v, hv⟩ : IsUnit (∏ t : s, (ε t : O)) :=
      ⟨∏ t : s, ε t, by rw [Units.coe_prod]⟩
    refine ⟨v, Subtype.ext ?_⟩
    rw [hv, hK]
    simp
  -- the coordinates
  choose oy hoy hye using fun u : s => hbound x hx u u.2
  let c₀ : s → O := (fun u => (⟨oy u, hoy u⟩ : O)) ᵥ* G⁻¹
  let c : ι → K := fun t => if ht : t ∈ s then c₀ ⟨t, ht⟩ else 0
  refine ⟨c, fun t => ?_, fun v hv => ?_⟩
  · simp only [c]
    split_ifs
    exacts [SetLike.coe_mem _, zero_mem _]
  set x' := ∑ t ∈ s, c t • (h ^ k t)⁻¹ • g t with hx'
  have hpair : ∀ u : s, Φ x' (g u) = Φ x (g u) := fun u => by
    have hc : (c₀ ᵥ* G) u = ⟨oy u, hoy u⟩ := by
      rw [show c₀ ᵥ* G = _ from vecMul_vecMul _ _ _, nonsing_inv_mul _ hdetG, vecMul_one]
    have hc' : ∑ t : s, ((c₀ t : O) : K) * o t u = oy u := by
      simpa [vecMul, dotProduct, G] using congrArg (Subtype.val : O → K) hc
    rw [hye, ← hc', Finset.mul_sum, hx', map_sum, LinearMap.sum_apply, ← sum_coe_sort]
    refine sum_congr rfl fun t _ => ?_
    simp only [map_smul, LinearMap.smul_apply, c, dif_pos t.2, smul_eq_mul, Subtype.coe_eta]
    have e₁ := hoe t u
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul] at e₁
    rw [e₁]
    ring
  have hzero : (fun v : s => e.repr (x' - x) v * w v) ᵥ* P = 0 := funext fun u => by
    rw [← hΦg, map_sub, LinearMap.sub_apply, hpair, sub_self]; rfl
  have hzero' : (fun v : s => e.repr (x' - x) v * w v) = 0 := by
    rw [← vecMul_one (fun v : s => e.repr (x' - x) v * w v),
      ← mul_nonsing_inv P (hPdet ▸ isUnit_one), ← vecMul_vecMul, hzero, zero_vecMul]
  have hz := congrFun hzero' ⟨v, hv⟩
  have hwv : w v ≠ 0 := fun h0 => by
    obtain ⟨u, hu⟩ := hw v hv
    rw [h0] at hu
    rcases mul_eq_zero.1 hu.symm with h1 | h1
    · exact pow_ne_zero _ hh h1
    · exact u.ne_zero (Subtype.ext h1)
  simpa [hwv, sub_eq_zero] using hz

end GilmerMasbaum
