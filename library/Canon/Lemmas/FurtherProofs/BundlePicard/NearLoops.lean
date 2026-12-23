/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.AlgebraicGeometry.AffineGrassmannian.Basic
import Canon.Lemmas.ClassicalLanglands.SquareRoot.Tangent
import Mathlib.RingTheory.FiniteType

/-!
# Families of loops near a loop without pole

A family of loops in an algebraic group, whose coordinates are polynomials in Laurent series, has no
pole near a parameter where it has none.

## Main results

* `AlgebraicGeometry.exists_pointsMap_eval_mem_range`.
-/

noncomputable section

open HopfAlgebra

attribute [local instance 1100] HahnSeries.powerSeriesAlgebra

namespace LaurentSeries

variable {R : Type*} [CommRing R] {κ : Type*}

/-- Values of a polynomial at series without pole have bounded poles. -/
theorem exists_le_orderTop_eval (p : MvPolynomial κ (LaurentSeries R)) :
    ∃ m : ℤ, ∀ y : κ → LaurentSeries R, (∀ k, 0 ≤ (y k).orderTop) →
      (m : WithTop ℤ) ≤ (MvPolynomial.eval y p).orderTop := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    refine ⟨c.order, fun y _ => ?_⟩
    rw [MvPolynomial.eval_C]
    by_cases h : c = 0
    · simp [h]
    · exact (HahnSeries.order_eq_orderTop_of_ne_zero h).le
  | add p q hp hq =>
    obtain ⟨m, hm⟩ := hp
    obtain ⟨n, hn⟩ := hq
    refine ⟨min m n, fun y hy => ?_⟩
    rw [map_add]
    exact (le_min ((WithTop.coe_le_coe.2 (min_le_left m n)).trans (hm y hy))
      ((WithTop.coe_le_coe.2 (min_le_right m n)).trans (hn y hy))).trans
        HahnSeries.min_orderTop_le_orderTop_add
  | mul_X p k hp =>
    obtain ⟨m, hm⟩ := hp
    refine ⟨m, fun y hy => ?_⟩
    rw [map_mul, MvPolynomial.eval_X]
    exact ((add_zero (m : WithTop ℤ)).ge.trans (add_le_add (hm y hy) (hy k))).trans
      HahnSeries.orderTop_add_le_mul

/-- Values of a polynomial near zero differ from that at zero by series without pole. -/
theorem exists_zero_le_orderTop_eval_sub (p : MvPolynomial κ (LaurentSeries R)) :
    ∃ n : ℤ, ∀ y : κ → LaurentSeries R, (∀ k, (n : WithTop ℤ) ≤ (y k).orderTop) →
      0 ≤ (MvPolynomial.eval y p - MvPolynomial.eval 0 p).orderTop := by
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨0, fun y _ => by simp⟩
  | add p q hp hq =>
    obtain ⟨m, hm⟩ := hp
    obtain ⟨n, hn⟩ := hq
    refine ⟨max m n, fun y hy => ?_⟩
    rw [map_add, map_add, add_sub_add_comm]
    exact (le_min (hm y fun k => (WithTop.coe_le_coe.2 (le_max_left m n)).trans (hy k))
      (hn y fun k => (WithTop.coe_le_coe.2 (le_max_right m n)).trans (hy k))).trans
        HahnSeries.min_orderTop_le_orderTop_add
  | mul_X p k hp =>
    obtain ⟨m, hm⟩ := exists_le_orderTop_eval p
    refine ⟨max 0 (-m), fun y hy => ?_⟩
    have h := add_le_add (hm y fun k => (WithTop.coe_le_coe.2 (le_max_left 0 (-m))).trans (hy k))
      ((WithTop.coe_le_coe.2 (le_max_right 0 (-m))).trans (hy k))
    rw [map_mul, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_X, Pi.zero_apply, mul_zero,
      sub_zero]
    rw [← WithTop.coe_add, add_neg_cancel] at h
    exact h.trans HahnSeries.orderTop_add_le_mul

/-- The series without pole are the power series. -/
theorem exists_ofPowerSeriesAlgHom_eq {k : Type*} [CommRing k] [Algebra k R] {f : LaurentSeries R}
    (hf : 0 ≤ f.orderTop) : f ∈ (ofPowerSeriesAlgHom k R).range := by
  refine ⟨PowerSeries.mk fun n => f.coeff n, HahnSeries.ext (funext fun m => ?_)⟩
  change (HahnSeries.ofPowerSeries ℤ R _).coeff m = _
  rw [PowerSeries.coeff_coe]
  split_ifs with h
  · exact (HahnSeries.coeff_eq_zero_of_lt_orderTop ((WithTop.coe_lt_coe.2 h).trans_le hf)).symm
  · rw [PowerSeries.coeff_mk, Int.natCast_natAbs, abs_of_nonneg (not_lt.1 h)]

end LaurentSeries

namespace AlgebraicGeometry

open LaurentSeries

variable {k H R : Type*} [CommRing k] [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R]

/-- A loop is an arc if the coordinates in a generating set have no pole. -/
theorem mem_range_toLoopGroup {g : LoopGroup k H R} {s : Set H} (hs : Algebra.adjoin k s = ⊤)
    (h : ∀ a ∈ s, g.toAlgHom a ∈ (ofPowerSeriesAlgHom k R).range) :
    g ∈ (ArcGroup.toLoopGroup k H R).range := by
  have hr (a : H) : g.toAlgHom a ∈ (ofPowerSeriesAlgHom k R).range :=
    (Algebra.adjoin_le (S := (ofPowerSeriesAlgHom k R).range.comap g.toAlgHom) h).trans' hs.ge
      Algebra.mem_top
  let j := AlgEquiv.ofInjective (ofPowerSeriesAlgHom k R)
    (HahnSeries.ofPowerSeries_injective (Γ := ℤ))
  refine ⟨Points.ofAlgHom k H (j.symm.toAlgHom.comp (g.toAlgHom.codRestrict _ hr)),
    Points.toAlgHom_injective (AlgHom.ext fun a => ?_)⟩
  exact congrArg Subtype.val (j.apply_symm_apply _)

/-- The value of a polynomial, as a map of algebras. -/
def evalAlgHom (k : Type*) [CommRing k] {L κ : Type*} [CommRing L] [Algebra k L] (y : κ → L) :
    MvPolynomial κ L →ₐ[k] L :=
  { MvPolynomial.eval y with commutes' := fun c => MvPolynomial.eval_C (algebraMap k L c) }

/-- **A family of loops near a loop without pole** has no pole. -/
theorem exists_pointsMap_eval_mem_range [Algebra.FiniteType k H] {κ : Type*}
    {p : Points k H (MvPolynomial κ (LaurentSeries R))}
    (hp : pointsMap k H (evalAlgHom k 0) p ∈ (ArcGroup.toLoopGroup k H R).range) :
    ∃ n : ℤ, ∀ y : κ → LaurentSeries R, (∀ i, (n : WithTop ℤ) ≤ (y i).orderTop) →
      pointsMap k H (evalAlgHom k y) p ∈ (ArcGroup.toLoopGroup k H R).range := by
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := k) (A := H)
  choose n hn using fun a => exists_zero_le_orderTop_eval_sub (p.toAlgHom a)
  obtain ⟨m, hm⟩ := (s.image n).exists_le
  refine ⟨m, fun y hy => mem_range_toLoopGroup hs fun a ha => ?_⟩
  obtain ⟨q, hq⟩ := hp
  have h0 : MvPolynomial.eval 0 (p.toAlgHom a) ∈ (ofPowerSeriesAlgHom k R).range :=
    ⟨q.toAlgHom a, congrArg (fun z => Points.toAlgHom z a) hq⟩
  have h1 := add_mem (exists_ofPowerSeriesAlgHom_eq (k := k) (hn a y fun i =>
    (WithTop.coe_le_coe.2 (hm _ (Finset.mem_image_of_mem n ha))).trans (hy i))) h0
  rwa [sub_add_cancel] at h1

end AlgebraicGeometry
