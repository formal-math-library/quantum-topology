/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.Places.AffineSet
import Canon.Lemmas.ClassicalLanglands.Picard.TwoChart.Exists
import Canon.Lemmas.FurtherProofs.BasicBundle.Words
import Canon.Lemmas.FurtherProofs.StackVerlinde.Bridge.Vacua

/-!
# The disc of a point of a curve

A rational point of a smooth projective curve over `ℂ` is the complement of the first chart of a
cover by two affine charts, since some rational function has its only pole there.  The expansions of
the functions on the overlap in powers of a uniformiser see which of them have no pole at the point,
and they are dense in the Laurent series.

## Main results

* `StackVerlinde.Bridge.exists_twoChartCover_puncture`: the cover.
* `StackVerlinde.Bridge.exists_disc`: the expansions.
* `StackVerlinde.Bridge.exists_twoChartCover_disc`: both.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry ClassicalLanglands ClassicalLanglands.Picard TopologicalSpace
open AlgebraicSet CurveField CurveField.Complex StatementNotions.SchemePoints

/-- A ring of Laurent series with series of all orders is dense. -/
theorem LaurentSeries.exists_sub_mem_degreeGE {k A : Type*} [Field k] [CommRing A]
    (φ : A →+* LaurentSeries k) (hC : ∀ r : k, ∃ c, φ c = HahnSeries.single 0 r)
    (h : ∀ m : ℤ, ∃ a, φ a ≠ 0 ∧ (φ a).order = m) (f : LaurentSeries k) (n : ℤ) :
    ∃ a, φ a - f ∈ degreeGE n := by
  suffices ∀ l : ℕ, ∃ a, φ a - f ∈ degreeGE (f.order + l) from
    (this (n - f.order).toNat).imp fun a ha => degreeGE_anti (by omega) ha
  intro l
  induction l with
  | zero =>
    refine ⟨0, fun m hm => ?_⟩
    rw [map_zero, zero_sub, HahnSeries.coeff_neg, HahnSeries.coeff_eq_zero_of_lt_order (by omega),
      neg_zero]
  | succ l ih =>
    obtain ⟨a, ha⟩ := ih
    obtain ⟨b, hb0, hb⟩ := h (f.order + l)
    have hb1 : (φ b).coeff (f.order + l) ≠ 0 := hb ▸ HahnSeries.coeff_order_eq_zero.not.2 hb0
    obtain ⟨c, hc⟩ := hC ((φ a - f).coeff (f.order + l) / (φ b).coeff (f.order + l))
    refine ⟨a - c * b, fun m hm => ?_⟩
    rw [map_sub, map_mul, hc, sub_right_comm, HahnSeries.single_zero_mul_eq_smul,
      HahnSeries.coeff_sub, HahnSeries.coeff_smul]
    rcases (show m ≤ f.order + l by push_cast at hm; omega).lt_or_eq with hm | rfl
    · have hbm : (φ b).coeff m = 0 := HahnSeries.coeff_eq_zero_of_lt_order (hb ▸ hm)
      rw [ha m hm, hbm, smul_zero, sub_zero]
    · rw [smul_eq_mul, div_mul_cancel₀ _ hb1, sub_self]

namespace StackVerlinde.Bridge

variable {X : Over (Spec (CommRingCat.of ℂ))} [IsSmoothProjectiveCurve X.hom]
  {x : Over.mk (𝟙 (Spec (CommRingCat.of ℂ))) ⟶ X}
  {t : X.left.presheaf.stalk (ratPointImage x)}

/-- A rational point is the complement of the first chart of a cover. -/
theorem exists_twoChartCover_puncture (x : Over.mk (𝟙 (Spec (CommRingCat.of ℂ))) ⟶ X) :
    ∃ C : TwoChartCover X.hom, C.U₀ = puncture x := by
  let p : closedPoints X.left := ⟨ratPointImage x, isClosed_singleton_ratPointImage x⟩
  obtain ⟨f, hfx, hf⟩ := exists_pole_only_at (ratPlace x)
  obtain ⟨C, hC⟩ := exists_twoChartCover X.hom
    (IsAffineSet.transcendental_of_notMem (K := RationalFunctions X) hfx)
  have hgen : genericPoint X.left ∈ C.U₀ := ((genericPoint_spec X.left).mem_open_set_iff C.U₀.2).2
    (by simpa using C.nonempty_inf.elim fun w => ⟨w.1, w.2.1⟩)
  refine ⟨C, Opens.ext (Set.ext fun y => ?_)⟩
  change y ∈ C.U₀ ↔ y ≠ p.1
  rcases CurveBridge.eq_genericPoint_or_isClosed X.hom y with rfl | hy
  · exact iff_of_true hgen fun h => hfx ((hC p).1 (h ▸ hgen))
  · exact ⟨fun h e => hfx ((hC p).1 (e ▸ h)), fun h => (hC ⟨y, hy⟩).2 (hf _ fun e => h
      (congrArg Subtype.val ((CurveBridge.placeEquiv X.hom).injective e)))⟩

/-- The order of the expansion is the order at the place. -/
theorem order_laurentExpansion (ht : IsUniformizerAt x t) {f : RationalFunctions X} (hf : f ≠ 0) :
    (ht.laurentExpansion f).order = ord (ratPlace x).place f := by
  have := SmoothOfRelativeDimension.smooth (n := 1) X.hom
  have := LocallyOfFiniteType.isLocallyNoetherian X.hom
  exact (ht.order_laurentExpansion hf).trans
    (CurveBridge.ord_toPlace X.hom ⟨_, isClosed_singleton_ratPointImage x⟩ f)

/-- The rational functions whose expansion has no pole are regular at the point. -/
theorem mem_ring_iff_laurentExpansion (ht : IsUniformizerAt x t) {f : RationalFunctions X} :
    f ∈ (ratPlace x).place.ring ↔ ht.laurentExpansion f ∈ LaurentSeries.degreeGE 0 := by
  refine ⟨fun h n hn => (isExpansion_laurentExpansion ht).coeff_eq_zero f h n hn, fun h => ?_⟩
  rcases eq_or_ne f 0 with rfl | hf
  · exact zero_mem _
  rw [mem_ring_iff _ hf, ← order_laurentExpansion ht hf]
  refine not_lt.1 fun hlt => ?_
  have := h _ hlt
  rw [HahnSeries.coeff_order_eq_zero] at this
  exact hf ((map_eq_zero ht.laurentExpansion).1 this)

/-- Restriction does not change the rational function. -/
theorem toRational_map {U V : X.left.Opens} [Nonempty U] [Nonempty V] (i : V ⟶ U)
    (s : Γ(X.left, U)) : toRational V (X.left.presheaf.map i.op s) = toRational U s :=
  TopCat.Presheaf.germ_res_apply _ _ _ _ _

/-- The uniformiser is a quotient of functions on an affine neighbourhood of the point. -/
theorem exists_section_eq_mul (ht : IsUniformizerAt x t) {U : X.left.Opens} [Nonempty U]
    (hU : IsAffineOpen U) (hx : ratPointImage x ∈ U) :
    ∃ (a b : Γ(X.left, U)) (u : (X.left.presheaf.stalk (ratPointImage x))ˣ),
      ht.laurentExpansion (toRational U b) = ht.laurentExpansionStalk u ∧
        ht.laurentExpansion (toRational U a) = ht.laurentExpansionStalk (u * t ^ 1) := by
  let _ := (X.left.presheaf.germ U _ hx).hom.toAlgebra
  have := hU.isLocalization_stalk ⟨_, hx⟩
  obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (hU.primeIdealOf ⟨_, hx⟩).asIdeal.primeCompl t
  obtain ⟨u, hu⟩ := IsLocalization.map_units (X.left.presheaf.stalk (ratPointImage x)) b
  have h (c : Γ(X.left, U)) : ht.laurentExpansion (toRational U c) =
      ht.laurentExpansionStalk (algebraMap _ (X.left.presheaf.stalk (ratPointImage x)) c) :=
    (congrArg ht.laurentExpansion (TopCat.Presheaf.germ_stalkSpecializes_apply X.left.presheaf hx
      (genericPoint_specializes _) c).symm).trans (ht.laurentExpansion_algebraMap _)
  exact ⟨a, b, u, by rw [h, hu], by rw [h, hu, pow_one, mul_comm, hab]⟩

attribute [local instance 1100] HahnSeries.powerSeriesAlgebra in
/-- **The disc of a rational point**: the expansions of the functions on the overlap. -/
theorem exists_disc (ht : IsUniformizerAt x t) {C : TwoChartCover X.hom} (hC : C.U₀ = puncture x) :
    ∃ E : C.toTwoChartCurve.Disc, ∀ a : Γ(X.left, C.U₀ ⊓ C.U₁),
      E.exp a = ht.laurentExpansion (@toRational X _ (C.U₀ ⊓ C.U₁) C.nonempty_inf a) := by
  have := C.nonempty_inf
  have : Nonempty C.U₀ := C.nonempty_inf.map fun x => ⟨x.1, x.2.1⟩
  have : Nonempty C.U₁ := C.nonempty_inf.map fun x => ⟨x.1, x.2.2⟩
  have hx₀ : ratPointImage x ∉ C.U₀ := fun h => by
    rw [hC] at h
    exact h rfl
  have hx₁ : ratPointImage x ∈ C.U₁ :=
    (Opens.mem_sup.1 (C.sup_eq_top.ge (Opens.mem_top (ratPointImage x)))).resolve_left hx₀
  let φ : Γ(X.left, C.U₀ ⊓ C.U₁) →+* LaurentSeries ℂ :=
    ht.laurentExpansion.comp (toRational (C.U₀ ⊓ C.U₁))
  obtain ⟨s, d, u, hdu, hsu⟩ := exists_section_eq_mul ht C.isAffineOpen₁ hx₁
  let r : Γ(X.left, C.U₁) →+* Γ(X.left, C.U₀ ⊓ C.U₁) :=
    (X.left.presheaf.map (homOfLE inf_le_right : C.U₀ ⊓ C.U₁ ⟶ C.U₁).op).hom
  have hr (c : Γ(X.left, C.U₁)) : φ (r c) = ht.laurentExpansion (toRational C.U₁ c) :=
    congrArg ht.laurentExpansion (toRational_map _ c)
  refine ⟨{
    exp := { φ with commutes' := fun c => ?_ }
    mem_range_iff := fun a => ⟨?_, fun h => ?_⟩
    exists_sub_mem := fun f n => LaurentSeries.exists_sub_mem_degreeGE φ (fun r => ?_)
      (fun m => ?_) f n
    exists_eq_X_mul := ⟨r s, r d, fun h => ?_, ?_⟩ }, fun a => rfl⟩
  · refine (congrArg ht.laurentExpansion (toRational_constHom (C.U₀ ⊓ C.U₁) c)).trans
      (((isExpansion_laurentExpansion ht).map_const c).trans (HahnSeries.ofPowerSeries_C c).symm)
  · rintro ⟨b, rfl⟩
    have h := toRational_mem (y := ratPlace x) (U := C.U₁) (by rwa [closedPoint_ratPlace]) b
    exact (mem_ring_iff_laurentExpansion ht).1 ((congrArg (· ∈ (ratPlace x).place.ring)
      (toRational_map (homOfLE inf_le_right : C.U₀ ⊓ C.U₁ ⟶ C.U₁) b)).mpr h)
  · obtain ⟨b, hb⟩ := exists_toRational_eq (U := C.U₁) (f := toRational (C.U₀ ⊓ C.U₁) a)
      fun y hy => by
        rcases eq_or_ne y (ratPlace x) with rfl | hne
        · exact (mem_ring_iff_laurentExpansion ht).2 h
        · exact toRational_mem (U := C.U₀ ⊓ C.U₁)
            ⟨hC ▸ (closedPoint_mem_puncture_iff x).2 hne, hy⟩ a
    exact ⟨b, toRational_injective (C.U₀ ⊓ C.U₁)
      ((toRational_map (homOfLE inf_le_right) b).trans hb)⟩
  · exact ⟨constHom _ r, (congrArg ht.laurentExpansion (toRational_constHom (C.U₀ ⊓ C.U₁) r)).trans
      ((isExpansion_laurentExpansion ht).map_const r)⟩
  · have hs0 : toRational C.U₁ s ≠ 0 := fun h => (ht.order_laurentExpansionStalk u 1).1 (by
      rw [← hsu, h]
      exact map_zero _)
    have hs : ord (ratPlace x).place (toRational C.U₁ s) = 1 := by
      rw [← order_laurentExpansion ht hs0, hsu, (ht.order_laurentExpansionStalk u 1).2,
        Nat.cast_one]
    let τ := toRational C.U₀ C.t
    let σ := toRational C.U₁ C.s
    have hτσ : τ * σ = 1 := by
      have h := congrArg (toRational (C.U₀ ⊓ C.U₁)) C.mul_eq_one
      rwa [map_mul, map_one, toRational_map, toRational_map] at h
    have hσ0 : σ ≠ 0 := right_ne_zero_of_mul_eq_one hτσ
    have hτ0 : τ ≠ 0 := left_ne_zero_of_mul_eq_one hτσ
    have hσ : 0 < ord (ratPlace x).place σ := by
      refine lt_of_le_of_ne ((mem_ring_iff _ hσ0).1 (toRational_mem (by rwa [closedPoint_ratPlace])
        C.s)) fun h => hx₀ ?_
      have := (CurveBridge.mem_basicOpen_iff_ord X.hom C.s ⟨_, isClosed_singleton_ratPointImage x⟩
        hx₁).2 ⟨hσ0, h.symm⟩
      rw [C.basicOpen_s] at this
      exact this.1
    have hτ : ord (ratPlace x).place τ = -ord (ratPlace x).place σ := by
      rw [eq_inv_of_mul_eq_one_left hτσ, ord_inv]
    have hj : 0 ≤ m + m.natAbs * ord (ratPlace x).place σ := by
      have := mul_le_mul_of_nonneg_left hσ (Int.natCast_nonneg m.natAbs)
      omega
    let a : Γ(X.left, C.U₀ ⊓ C.U₁) :=
      X.left.presheaf.map (homOfLE inf_le_right : C.U₀ ⊓ C.U₁ ⟶ C.U₁).op s ^
        (m + m.natAbs * ord (ratPlace x).place σ).toNat *
      X.left.presheaf.map (homOfLE inf_le_left : C.U₀ ⊓ C.U₁ ⟶ C.U₀).op C.t ^ m.natAbs
    have ha : toRational (C.U₀ ⊓ C.U₁) a =
        toRational C.U₁ s ^ (m + m.natAbs * ord (ratPlace x).place σ) * τ ^ (m.natAbs : ℤ) := by
      rw [map_mul, map_pow, map_pow, toRational_map, toRational_map, ← zpow_natCast,
        Int.toNat_of_nonneg hj, ← zpow_natCast]
    have ha0 : toRational (C.U₀ ⊓ C.U₁) a ≠ 0 := by
      rw [ha]
      exact mul_ne_zero (zpow_ne_zero _ hs0) (zpow_ne_zero _ hτ0)
    refine ⟨a, (map_ne_zero ht.laurentExpansion).2 ha0, (order_laurentExpansion ht ha0).trans ?_⟩
    rw [ha, ord_mul _ (zpow_ne_zero _ hs0) (zpow_ne_zero _ hτ0), ord_zpow, ord_zpow, hs, hτ]
    ring
  · exact (u.isUnit.map ht.laurentExpansionStalk).ne_zero
      (hdu.symm.trans ((hr d).symm.trans ((congrArg φ h).trans (map_zero φ))))
  · refine (hr s).trans (hsu.trans ?_)
    rw [map_mul, pow_one, ht.laurentExpansionStalk_self, ← hdu, ← hr, mul_comm]
    rfl

/-- **A rational point of a curve and its disc**: the point is the complement of the first chart of
a cover, and the functions on this chart have their expansions in powers of the uniformiser. -/
theorem exists_twoChartCover_disc (ht : IsUniformizerAt x t) :
    ∃ (C : TwoChartCover X.hom) (E : C.toTwoChartCurve.Disc) (h : C.U₀ = puncture x),
      ∀ s : Γ(X.left, puncture x),
        E.exp (C.toTwoChartCurve.i₀ (X.left.presheaf.map (eqToHom h).op s)) =
          ht.laurentExpansion (X.left.germToFunctionField _ s) := by
  obtain ⟨C, hC⟩ := exists_twoChartCover_puncture x
  obtain ⟨E, hE⟩ := exists_disc ht hC
  have := C.nonempty_inf
  have : Nonempty C.U₀ := C.nonempty_inf.map fun x => ⟨x.1, x.2.1⟩
  exact ⟨C, E, hC, fun s => (hE _).trans (congrArg ht.laurentExpansion
    ((toRational_map (homOfLE inf_le_left) _).trans (toRational_map (eqToHom hC) s)))⟩

end StackVerlinde.Bridge
