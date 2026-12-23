/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.CurveBridge.AffineOpen
import Canon.Lemmas.LanglandsStatement.RankOne.TopDeRhamCover
import Canon.Lemmas.FurtherProofs.BasicBundle.Disc
import Canon.Lemmas.FurtherProofs.BundlePicard.WordCharacter
import Canon.Lemmas.FurtherProofs.StackVerlinde.Bridge.ExistsExpansion

/-!
# The expansions at the points of an affine curve

The rational functions on a complex curve have expansions at all places but one.  They are dense,
and at each place there are a function with a simple pole, which is the inverse of the variable, and
one with a simple zero.

## Main results

* `StackVerlinde.Bridge.IsExpansion.mem_degreeGE_iff`: the orders of expansions.
* `StackVerlinde.Bridge.exists_isDenseFamily`: **the expansions at all places but one.**
-/

noncomputable section

open AlgebraicSet CurveField CurveField.Complex HopfAlgebra.CellDatum
open LaurentSeries (degreeGE degreeGE_anti mul_mem_degreeGE single_mem_degreeGE)

attribute [local instance 1100] HahnSeries.powerSeriesAlgebra

namespace StackVerlinde.Bridge

section

variable {K : Type*} [Field K] [Algebra ℂ K] [IsCurveField ℂ K] {x : Surface K} {π : K}
  {ε : K →+* LaurentSeries ℂ}

omit [IsCurveField ℂ K] in
/-- The order of the expansion of an element is its order at the place. -/
theorem IsExpansion.mem_degreeGE_iff (h : IsExpansion x π ε) (hπ : ord x.place π = 1) {f : K}
    (hf : f ≠ 0) {n : ℤ} : ε f ∈ degreeGE n ↔ n ≤ ord x.place f := by
  have hπ0 : π ≠ 0 := fun h => by simp [h] at hπ
  have hz (m : ℤ) : ε (π ^ m) ∈ degreeGE m := by
    rw [map_zpow₀, h.map_self, ← RatFunc.single_zpow]
    exact single_mem_degreeGE m 1
  have hle {g : K} (hg : g ≠ 0) : ε g ∈ degreeGE (ord x.place g) := by
    have h1 : g * π ^ (-ord x.place g) ∈ x.place.ring := mem_ring_of_ord_nonneg _ (by
      rw [ord_mul _ hg (zpow_ne_zero _ hπ0), ord_zpow, hπ]
      omega)
    have h2 := mul_mem_degreeGE (show ε (g * π ^ (-ord x.place g)) ∈ degreeGE 0 from
      fun n hn => h.coeff_eq_zero _ h1 n hn) (hz (ord x.place g))
    rwa [← map_mul, mul_assoc, ← zpow_add₀ hπ0, neg_add_cancel, zpow_zero, mul_one, zero_add] at h2
  refine ⟨fun h1 => not_lt.1 fun h2 => ?_, fun h1 => degreeGE_anti h1 (hle hf)⟩
  have h3 := mul_mem_degreeGE h1 (hle (inv_ne_zero hf))
  rw [← map_mul, mul_inv_cancel₀ hf, map_one, ord_inv] at h3
  have h4 := h3 0 (by omega)
  rw [HahnSeries.coeff_one, if_pos rfl] at h4
  exact one_ne_zero h4

omit [IsCurveField ℂ K] in
/-- Regular elements are those whose expansion has no pole. -/
theorem IsExpansion.mem_ring_iff (h : IsExpansion x π ε) (hπ : ord x.place π = 1) {f : K} :
    f ∈ x.place.ring ↔ ε f ∈ degreeGE 0 := by
  rcases eq_or_ne f 0 with rfl | hf
  · exact iff_of_true (zero_mem _) (by rw [map_zero]; exact zero_mem _)
  · rw [h.mem_degreeGE_iff hπ hf, CurveField.mem_ring_iff _ hf]

end

variable {K : Type} [Field K] [Algebra ℂ K] [IsCurveField ℂ K]

/-- **The expansions at all places but one.** -/
theorem exists_isDenseFamily (x : Surface K) :
    ∃ (ε : {y : Surface K // y ≠ x} → K →ₐ[ℂ] LaurentSeries ℂ), IsDenseFamily ε ∧
      (∀ y f n, f ≠ 0 → (ε y f ∈ degreeGE n ↔ n ≤ ord y.1.place f)) ∧
      ∀ y, ∃ p z, IsDualPair ε y p z ∧ ε y p = HahnSeries.single (-1) 1 := by
  classical
  obtain ⟨t, ht, -, htx⟩ := exists_pole_eq x.place
  have happ (S : Finset {y : Surface K // y ≠ x}) (a : {y : Surface K // y ≠ x} → K) (N : ℕ) :
      ∃ f : K, (∀ y ∈ S, f - a y = 0 ∨ (N : ℤ) ≤ ord y.1.place (f - a y)) ∧
        ∀ y ∉ S, f ∈ y.1.place.ring := by
    let j : {y : Surface K // y ≠ x} ↪ Place ℂ K := ⟨fun y => y.1.place, fun _ _ => Subtype.ext⟩
    obtain ⟨f, hf, hf'⟩ := exists_strong_approximation_ord ht (S.map j) (fun y hy => by
      obtain ⟨y, -, rfl⟩ := Finset.mem_map.1 hy
      exact htx _ y.2) (Function.extend j a 0) N
    refine ⟨f, fun y hy => ?_, fun y hy => hf' _ (htx _ y.2) fun h => hy ((Finset.mem_map' j).1 h)⟩
    have h := hf _ (Finset.mem_map_of_mem j hy)
    rwa [j.injective.extend_apply] at h
  have hp (y : {y : Surface K // y ≠ x}) : ∃ p : K, ord y.1.place p = -1 ∧
      ∀ y' ≠ y, p ∈ y'.1.place.ring := by
    obtain ⟨u, hu0, hu⟩ := exists_ord_eq_one y.1.place
    obtain ⟨p, hp, hp'⟩ := happ {y} (fun _ => u⁻¹) 0
    refine ⟨p, ?_, fun y' hy' => hp' _ (by simpa using hy')⟩
    have h1 : ord y.1.place u⁻¹ = -1 := by rw [ord_inv, hu]
    rcases eq_or_ne (p - u⁻¹) 0 with h | h
    · rw [sub_eq_zero.1 h, h1]
    · have h2 := (hp y (Finset.mem_singleton_self _)).resolve_left h
      have h3 := ord_add_eq_of_lt y.1.place (inv_ne_zero hu0) h (by omega)
      rw [add_sub_cancel] at h3
      exact h3.2.trans h1
  choose p hp hp' using hp
  have hπ (y) : ord y.1.place (p y)⁻¹ = 1 := by rw [ord_inv, hp, neg_neg]
  choose ε hε using fun y : {y : Surface K // y ≠ x} => exists_isExpansion y.1 (hπ y)
  let ε' (y : {y : Surface K // y ≠ x}) : K →ₐ[ℂ] LaurentSeries ℂ :=
    { ε y with
      commutes' := fun c => ((hε y).map_const c).trans (HahnSeries.ofPowerSeries_C c).symm }
  have hord (y f n) (hf : f ≠ 0) : ε' y f ∈ degreeGE n ↔ n ≤ ord y.1.place f :=
    (hε y).mem_degreeGE_iff (hπ y) hf
  have hzero {y f} {n : ℤ} (hf : f = 0 ∨ n ≤ ord y.1.place f) : ε' y f ∈ degreeGE n := by
    rcases eq_or_ne f 0 with rfl | h
    · rw [map_zero]
      exact zero_mem _
    · exact (hord y f n h).2 (hf.resolve_left h)
  have hring (y) (f : K) : ε' y f ∈ degreeGE 0 ↔ f ∈ y.1.place.ring :=
    ((hε y).mem_ring_iff (hπ y)).symm
  refine ⟨ε', ⟨fun a => ?_, fun S f n => ?_⟩, hord, fun y => ?_⟩
  · simp only [hring]
    exact (finite_setOf_notMem (k := ℂ) a).preimage
      (f := fun y : {y : Surface K // y ≠ x} => y.1.place) fun _ _ _ _ h => Subtype.ext h
  · choose a ha using fun y => LaurentSeries.exists_sub_mem_degreeGE (ε' y).toRingHom
      (fun r => ⟨algebraMap ℂ K r, (hε y).map_const r⟩) (fun m => ⟨(p y)⁻¹ ^ m, by
        have h : (ε' y).toRingHom ((p y)⁻¹ ^ m) = HahnSeries.single m 1 := by
          rw [map_zpow₀, RatFunc.single_zpow]
          exact congrArg (· ^ m) (hε y).map_self
        rw [h]
        exact ⟨HahnSeries.single_ne_zero one_ne_zero, HahnSeries.order_single one_ne_zero⟩⟩) (f y) n
    obtain ⟨b, hb, hb'⟩ := happ S a n.toNat
    refine ⟨b, fun y hy => ?_, fun y hy => (hring y b).2 (hb' y hy)⟩
    have h := add_mem (hzero ((hb y hy).imp_right (Int.self_le_toNat n).trans)) (ha y)
    rwa [map_sub, show (ε' y).toRingHom (a y) = ε' y (a y) from rfl, sub_add_sub_cancel] at h
  · obtain ⟨z, hz, hz'⟩ := happ {y} (fun y => (p y)⁻¹) 2
    have h1 : ε' y (p y)⁻¹ = HahnSeries.single 1 1 := (hε y).map_self
    have h2 : ε' y (p y) = HahnSeries.single (-1) 1 := by
      rw [← inv_inv (p y), map_inv₀, h1, HahnSeries.inv_single, inv_one]
    have h3 : ε' y (z - (p y)⁻¹) ∈ degreeGE 2 := hzero (hz y (Finset.mem_singleton_self _))
    rw [map_sub, h1] at h3
    refine ⟨p y, z, ⟨h2 ▸ single_mem_degreeGE _ _, ?_, ?_, fun y' h => ⟨(hring y' _).2 (hp' y y' h),
      (hring y' _).2 (hz' y' (by simpa using h))⟩⟩, h2⟩
    · have := add_mem (degreeGE_anti one_le_two h3) (single_mem_degreeGE (k := ℂ) 1 1)
      rwa [sub_add_cancel] at this
    · have := h3 1 one_lt_two
      rw [HahnSeries.coeff_sub, HahnSeries.coeff_single_same, sub_eq_zero] at this
      rw [h2]
      exact (HahnSeries.coeff_single_mul_add (r := (1 : ℂ)) (x := ε' y z) (a := 1) (b := -1)).trans
        ((one_mul _).trans this)

end StackVerlinde.Bridge
