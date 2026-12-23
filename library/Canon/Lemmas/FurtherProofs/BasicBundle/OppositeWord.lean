/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.Schubert.SplitLoop.Iwahori
import Canon.Lemmas.FurtherProofs.BasicBundle.DiscExpansion
import Canon.Lemmas.FurtherProofs.BasicBundle.GluedByWord
import Canon.Lemmas.FurtherProofs.BasicBundle.WordBaseChange

/-!
# Root loops with a simple pole near infinity

Let `a` be a function on a punctured curve with a simple pole at the puncture.  The bundles glued by
the root elements `x_i(b a)`, for invertible parameters `b`, are also glued by words in which only
the inverse of `b` enters.  So this family of bundles extends to the point where `b` is infinite.

## Main results

* `ClassicalLanglands.Picard.TwoChartCurve.Disc.exists_point_eq`: points of a group without pole.
* `HopfAlgebra.CellDatum.exists_opposite_word`: **the root loops near infinity.**
-/

noncomputable section

open HopfAlgebra TensorProduct
open AlgebraicGeometry (ArcGroup)
open ClassicalLanglands.Picard (TwoChartCurve)
open LaurentSeries

attribute [local instance 1100] HahnSeries.powerSeriesAlgebra

namespace ClassicalLanglands.Picard.TwoChartCurve.Disc

variable {C : TwoChartCurve ℂ} (E : C.Disc) {R : Type} [CommRing R] [Algebra ℂ R]

/-- Points of a group over the overlap whose expansion has no pole are points over the second
chart. -/
theorem exists_point_eq {H : Type} [CommRing H] [HopfAlgebra ℂ H] {g : Points ℂ H (R ⊗[ℂ] C.A)}
    (h : pointsMap ℂ H (expand E.exp R) g ∈ (ArcGroup.toLoopGroup ℂ H R).range) :
    ∃ δ : Points ℂ H (R ⊗[ℂ] C.A₁), pointsMap ℂ H ((C.res₁ R).restrictScalars ℂ) δ = g := by
  have hr (a : H) : g.toAlgHom a ∈ ((C.res₁ R).restrictScalars ℂ).range := by
    obtain ⟨δ, hδ⟩ := h
    obtain ⟨y, hy⟩ := E.exists_res₁_eq (z := g.toAlgHom a) fun n hn => by
      have h1 := congrArg (fun p => p.toAlgHom a) hδ
      simp only [ArcGroup.toLoopGroup, Points.toAlgHom_pointsMap, AlgHom.comp_apply] at h1
      rw [← h1]
      change (HahnSeries.ofPowerSeries ℤ R _).coeff n = 0
      rw [PowerSeries.coeff_coe, if_pos hn]
    exact ⟨y, hy⟩
  let j := AlgEquiv.ofInjective ((C.res₁ R).restrictScalars ℂ) (C.res₁_injective R)
  refine ⟨Points.ofAlgHom ℂ H (j.symm.toAlgHom.comp (g.toAlgHom.codRestrict _ hr)),
    Points.toAlgHom_injective (AlgHom.ext fun a => ?_)⟩
  exact congrArg Subtype.val (j.apply_symm_apply _)

end ClassicalLanglands.Picard.TwoChartCurve.Disc

namespace HopfAlgebra.CellDatum

variable {H ι X Y : Type} [CommRing H] [HopfAlgebra ℂ H] [AddCommGroup X] [AddCommGroup Y]
  (D : CellDatum ℂ H ι X Y)

/-- Coroots at units are natural. -/
theorem map_cotor {R S : Type*} [CommRing R] [Algebra ℂ R] [CommRing S] [Algebra ℂ S]
    (φ : R →ₐ[ℂ] S) (i : ι) (a : Rˣ) :
    pointsMap ℂ H φ (D.cotor i a) = D.cotor i (Units.map (φ : R →* S) a) := by
  rw [cotor, cotor, map_tor]
  congr 1
  ext x
  exact (Units.coe_map (φ : R →* S) _).symm.trans (congrArg Units.val (map_zpow _ _ _))

/-- A root element through the opposite root: for units `b` and `c` the root element at `b c` is the
product of one at `b⁻¹ g`, of a point without `b` and of factors without pole if `g` is near
`c⁻¹`. -/
theorem x_eq_opp_mul {R : Type*} [CommRing R] [Algebra ℂ R] (i : ι) (b c : Rˣ) (g : R) :
    D.x i ((b : R) * c) = D.x (D.opp i) (↑b⁻¹ * g) * D.cotor (D.opp i) (-c⁻¹) *
      (D.x (D.opp i) ((c : R) ^ 2 * (↑b⁻¹ * (↑c⁻¹ - g))) * D.cotor (D.opp i) b⁻¹ *
        D.w (D.opp i) * D.x (D.opp i) ((↑b⁻¹ : R) * (↑c⁻¹ : R))) := by
  have h := D.x_neg_eq (D.opp i) (b * c)
  have h1 := D.cotor_x (D.opp i) (-c⁻¹) ((c : R) ^ 2 * (↑b⁻¹ * (↑c⁻¹ - g)))
  have h2 : ((-c⁻¹ : Rˣ) : R) ^ 2 * ((c : R) ^ 2 * (↑b⁻¹ * (↑c⁻¹ - g))) = ↑b⁻¹ * (↑c⁻¹ - g) := by
    rw [← mul_assoc, ← mul_pow, Units.val_neg, neg_mul, Units.inv_mul, neg_one_sq, one_mul]
  have h3 : D.x (D.opp i) ((↑b⁻¹ : R) * (↑c⁻¹ : R)) =
      D.x (D.opp i) (↑b⁻¹ * g) * D.x (D.opp i) (↑b⁻¹ * (↑c⁻¹ - g)) := by
    rw [← x_add, ← mul_add, add_sub_cancel]
  rw [opp_opp, mul_inv, show -(b⁻¹ * c⁻¹) = -c⁻¹ * b⁻¹ by rw [neg_mul, mul_comm], cotor_mul,
    Units.val_mul, Units.val_mul] at h
  rw [h2, mul_inv_eq_iff_eq_mul] at h1
  rw [h]
  nth_rewrite 1 [h3]
  simp only [mul_assoc]
  rw [← mul_assoc (D.cotor _ (-c⁻¹)) (D.x _ _), h1]
  simp only [mul_assoc]

section

variable {R : Type} [CommRing R] [Algebra ℂ R]

/-- Power series with complex coefficients as power series over an algebra. -/
theorem mapCoeffAlgHom_ofPowerSeriesAlgHom (f : PowerSeries ℂ) :
    mapCoeffAlgHom (Algebra.ofId ℂ R) (ofPowerSeriesAlgHom ℂ ℂ f) =
      ofPowerSeriesAlgHom ℂ R (PowerSeries.map (algebraMap ℂ R) f) := by
  ext n
  rw [coeff_mapCoeffAlgHom]
  refine (congrArg (Algebra.ofId ℂ R) (PowerSeries.coeff_coe f n)).trans
    (Eq.trans ?_ (PowerSeries.coeff_coe _ n).symm)
  split_ifs <;> simp [Algebra.ofId_apply]

/-- Arcs with complex coefficients are arcs over each algebra. -/
theorem pointsMap_mapCoeffAlgHom_mem_range {γ : Points ℂ H (LaurentSeries ℂ)}
    (h : γ ∈ (ArcGroup.toLoopGroup ℂ H ℂ).range) :
    pointsMap ℂ H (mapCoeffAlgHom (Algebra.ofId ℂ R)) γ ∈ (ArcGroup.toLoopGroup ℂ H R).range := by
  obtain ⟨γ, rfl⟩ := h
  have h1 : (mapCoeffAlgHom (Algebra.ofId ℂ R)).comp (ofPowerSeriesAlgHom ℂ ℂ) =
      (ofPowerSeriesAlgHom ℂ R).comp (PowerSeries.mapAlgHom (Algebra.ofId ℂ R)) :=
    AlgHom.ext fun f => mapCoeffAlgHom_ofPowerSeriesAlgHom f
  refine ⟨pointsMap ℂ H (PowerSeries.mapAlgHom (Algebra.ofId ℂ R)) γ, ?_⟩
  rw [ArcGroup.toLoopGroup, ArcGroup.toLoopGroup, pointsMap_pointsMap, pointsMap_pointsMap, h1]

/-- Root elements at constant multiples of power series are arcs. -/
theorem x_mem_range (i : ι) (r : R) {f : LaurentSeries ℂ} (hf : f ∈ degreeGE 0) :
    D.x i (HahnSeries.C r * mapCoeffAlgHom (Algebra.ofId ℂ R) f) ∈
      (ArcGroup.toLoopGroup ℂ H R).range := by
  obtain ⟨f, rfl⟩ := mem_degreeGE_zero_iff.1 hf
  refine ⟨D.x i (PowerSeries.C r * PowerSeries.map (algebraMap ℂ R) f), ?_⟩
  rw [ArcGroup.toLoopGroup, map_x, map_mul, mapCoeffAlgHom_ofPowerSeriesAlgHom]
  exact congrArg (fun a => D.x i (a * _)) (HahnSeries.ofPowerSeries_C r)

/-- Coroots at constant units are arcs. -/
theorem cotor_mem_range (i : ι) (b : Rˣ) :
    D.cotor i (Units.map (HahnSeries.C : R →+* LaurentSeries R) b) ∈
      (ArcGroup.toLoopGroup ℂ H R).range := by
  refine ⟨D.cotor i (Units.map (PowerSeries.C : R →+* PowerSeries R) b), ?_⟩
  rw [ArcGroup.toLoopGroup, map_cotor]
  exact congrArg (D.cotor i) (Units.ext (HahnSeries.ofPowerSeries_C _))

/-- The quotient of a root element at a multiple of a series `c` with a simple pole by the root
element at `b⁻¹ g` and a loop near a coroot at `c⁻¹` is an arc. -/
theorem inv_mul_x_mem_range (i : ι) (b : Rˣ) {c : (LaurentSeries ℂ)ˣ} {g : LaurentSeries ℂ}
    (hc : (c : LaurentSeries ℂ) ∈ degreeGE (-1)) (hc' : (↑c⁻¹ : LaurentSeries ℂ) ∈ degreeGE 0)
    (hg : ↑c⁻¹ - g ∈ degreeGE 2) {γ : Points ℂ H (LaurentSeries ℂ)}
    (h : (D.cotor (D.opp i) (-c⁻¹))⁻¹ * γ ∈ (ArcGroup.toLoopGroup ℂ H ℂ).range) :
    (D.x (D.opp i) (HahnSeries.C (↑b⁻¹ : R) * mapCoeffAlgHom (Algebra.ofId ℂ R) g) *
      pointsMap ℂ H (mapCoeffAlgHom (Algebra.ofId ℂ R)) γ)⁻¹ *
        D.x i (HahnSeries.C (b : R) * mapCoeffAlgHom (Algebra.ofId ℂ R) c) ∈
          (ArcGroup.toLoopGroup ℂ H R).range := by
  set φ : LaurentSeries ℂ →ₐ[ℂ] LaurentSeries R := mapCoeffAlgHom (Algebra.ofId ℂ R)
  have h1 := D.x_eq_opp_mul i (Units.map (HahnSeries.C : R →+* LaurentSeries R) b)
    (Units.map (φ : LaurentSeries ℂ →* LaurentSeries R) c) (φ g)
  have h2 : D.cotor (D.opp i) (-(Units.map (φ : LaurentSeries ℂ →* LaurentSeries R) c)⁻¹) =
      pointsMap ℂ H φ (D.cotor (D.opp i) (-c⁻¹)) := by
    rw [map_cotor]
    congr 1
    ext
    simp
  rw [h2, ← map_inv, ← map_inv] at h1
  simp only [Units.coe_map, MonoidHom.coe_coe] at h1
  have h3 : ∀ x p q r : Points ℂ H (LaurentSeries R), (x * p)⁻¹ * (x * q * r) = (q⁻¹ * p)⁻¹ * r :=
    fun x p q r => by group
  rw [h1, h3, ← map_inv, ← map_mul]
  refine mul_mem (inv_mem (pointsMap_mapCoeffAlgHom_mem_range h))
    (mul_mem (mul_mem (mul_mem ?_ (D.cotor_mem_range _ _)) ⟨D.w _, D.map_w _ _⟩)
      (D.x_mem_range _ _ hc'))
  have h4 := mul_mem_degreeGE (pow_mem_degreeGE hc 2) hg
  rw [Nat.cast_ofNat, mul_neg, mul_one, neg_add_cancel] at h4
  convert D.x_mem_range (D.opp i) (↑b⁻¹ : R) h4 using 2
  rw [map_mul, map_sub, map_pow, mul_left_comm]

end

variable {C : TwoChartCurve ℂ} (E : C.Disc) [Algebra.FiniteType ℂ H] [Module.Finite ℤ X]

/-- **The root loops with a simple pole near infinity**: there are functions `a` and `g` and a word
`v` such that the root element at `b a`, and the word `v` after one at `b⁻¹ g`, glue one bundle for
all units `b`. -/
theorem exists_opposite_word (hD : Submodule.span ℤ (Set.range D.P.coroot) = ⊤) (i : ι) :
    ∃ (a g : C.A) (v : List (ι × C.A)),
      E.exp a - HahnSeries.single (-1) 1 ∈ degreeGE 0 ∧
      ∀ (R : Type) [CommRing R] [Algebra ℂ R] (b : Rˣ), ∃ δ : Points ℂ H (R ⊗[ℂ] C.A₁),
        D.x i ((b : R) ⊗ₜ[ℂ] a) = D.x (D.opp i) ((↑b⁻¹ : R) ⊗ₜ[ℂ] g) *
          D.word (v.map (Prod.map id fun a => (1 : R) ⊗ₜ[ℂ] a)) *
            pointsMap ℂ H ((C.res₁ R).restrictScalars ℂ) δ := by
  obtain ⟨a, ha⟩ := E.exists_sub_mem (HahnSeries.single (-1) 1) 0
  have h1 : (E.exp a).coeff (-1) = 1 := by
    have := ha (-1) (by norm_num)
    rwa [HahnSeries.coeff_sub, HahnSeries.coeff_single_same, sub_eq_zero] at this
  have hc : E.exp a ∈ degreeGE (-1) := fun n hn => by
    have := ha n (hn.trans (by norm_num))
    rwa [HahnSeries.coeff_sub, HahnSeries.coeff_single_of_ne hn.ne, sub_zero] at this
  have ha0 : E.exp a ≠ 0 := fun h => by simp [h] at h1
  let c : (LaurentSeries ℂ)ˣ := Units.mk0 _ ha0
  have hc' : (↑c⁻¹ : LaurentSeries ℂ) ∈ degreeGE 0 := fun n hn => by
    have h2 := HahnSeries.order_mul c.ne_zero c⁻¹.ne_zero
    have h3 : (c : LaurentSeries ℂ).order ≤ -1 :=
      HahnSeries.order_le_of_coeff_ne_zero (h1.trans_ne one_ne_zero)
    rw [Units.mul_inv, HahnSeries.order_one] at h2
    exact HahnSeries.coeff_eq_zero_of_lt_order (by omega)
  obtain ⟨g, hg⟩ := E.exists_sub_mem ↑c⁻¹ 2
  obtain ⟨γ, hγ, h⟩ := D.exists_approximation hD (S := PUnit) (fun _ => E.exp) (fun f n => by
    obtain ⟨a, ha⟩ := E.exists_sub_mem (f ⟨⟩) n
    exact ⟨a, fun _ => ha⟩) fun _ => (D.cotor (D.opp i) (-c⁻¹))⁻¹
  obtain ⟨v, rfl⟩ := D.exists_word_eq hγ
  refine ⟨a, g, v, ha, fun R _ _ b => ?_⟩
  obtain ⟨δ, hδ⟩ := E.exists_point_eq (g := (D.x (D.opp i) ((↑b⁻¹ : R) ⊗ₜ[ℂ] g) *
    D.word (v.map (Prod.map id fun a => (1 : R) ⊗ₜ[ℂ] a)))⁻¹ * D.x i ((b : R) ⊗ₜ[ℂ] a)) (by
      have h2 : pointsMap ℂ H (expand E.exp R)
          (D.word (v.map (Prod.map id fun a => (1 : R) ⊗ₜ[ℂ] a))) =
            pointsMap ℂ H (mapCoeffAlgHom (Algebra.ofId ℂ R)) (pointsMap ℂ H E.exp (D.word v)) := by
        rw [map_word, map_word, map_word, List.map_map, List.map_map]
        congr 1
        refine List.map_congr_left fun p _ => Prod.ext rfl ?_
        exact (expand_tmul E.exp 1 p.2).trans (by rw [map_one, one_mul]; rfl)
      rw [map_mul, map_inv, map_mul, map_x, map_x, expand_tmul, expand_tmul, h2]
      exact D.inv_mul_x_mem_range i b (c := c) hc hc' (by simpa using neg_mem hg) (h ⟨⟩))
  exact ⟨δ, by rw [hδ, mul_inv_cancel_left]⟩

end HopfAlgebra.CellDatum
