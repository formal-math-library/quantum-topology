/-
The rotated index as the sum of the indices at the multiples of the meridian class.
-/
import Canon.Lemmas.ComparisonTheorems.PeripheralEquation.Equation
import Canon.Lemmas.FurtherTheory.KnotResurgence.MeridianPeripheral
import Canon.Lemmas.KnotResurgence.SymplecticProperty
import Canon.Lemmas.ThreeDIndex.OneCusp

/-!
# The rotated index and the index at peripheral classes

Garoufalidis, Hodgson, Rubinstein and Segerman define the index of an ideal triangulation at a class
of the peripheral homology.  The rotated index of a one-cusped triangulation is the sum of the
indices at all multiples of the class of the meridian.

## Main results

* `FurtherNotions.RotatedIndex.isIndexSum_mul_turningNumber_iff`: the index at the
  multiples of an essential multicurve.
* `FurtherNotions.RotatedIndex.isRotatedIndex_iff_isPeripheralIndex`: the rotated index is the sum of
  the indices at the multiples of the meridian class.
-/

noncomputable section

open Finset Equiv HahnSeries SpineCalculus ComparisonTheorems.PeripheralEquation
  TuraevViro TuraevViro.GluedTetrahedra

namespace FurtherNotions.RotatedIndex

open ThreeDIndex

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

open Classical in
/-- The corner numbers of a multiple of an essential multicurve differ by balanced weights from
those of every essential multicurve of the multiple class. -/
theorem smul_turn_sub_mem_balanced (hT : T.IsTorusCusped)
    {γ₀ γ : T.NormalMulticurve} (hγ₀ : γ₀.IsEssential) (hγ : γ.IsEssential) {n : ℤ}
    (hx : γ.homologyClass = n • γ₀.homologyClass) :
    n • (γ₀.toCurves hT.1).turn - (γ.toCurves hT.1).turn ∈
      DartSurface.balanced (cuspDarts hT.1) := by
  set K := cuspDarts hT.1
  have hflat := hT.isFlat_cuspDarts
  let fl : T.NormalMulticurve → T.Wedge → ℤ := fun δ => K.flux (δ.toCurves hT.1).turn
  have hcyc : ∀ δ, K.IsCycle (fl δ) := fun δ => (δ.toCurves hT.1).isCycle_flux
  have hfl : ∀ δ s, fl δ s = T.sideFlux δ.cornerTurning s.1 (s.2.1 0) (s.2.1 1) :=
    fun δ s => flux_turn_toCurves hT.1 δ s
  let cy : T.NormalMulticurve → T.peripheralCycles := fun δ =>
    ⟨T.sideFlux δ.cornerTurning, δ.sideFlux_mem_peripheralCycles⟩
  have hb : K.IsBoundary (fl γ - n • fl γ₀) := by
    have e1 : QuotientAddGroup.mk' (T.peripheralBoundaries.addSubgroupOf _) (n • cy γ₀) =
        QuotientAddGroup.mk' _ (cy γ) := by
      rw [map_zsmul]
      exact hx.symm
    rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq,
      AddSubgroup.mem_addSubgroupOf, mem_peripheralBoundaries_iff hT.1
        (fun t a => (-(n • cy γ₀) + cy γ).2.1 t a)] at e1
    convert e1 using 1
    funext s
    simp only [hfl, cy, AddSubgroup.coe_add, AddSubgroup.coe_neg, AddSubgroup.coe_zsmul,
      Pi.add_apply, Pi.neg_apply, Pi.sub_apply, Pi.smul_apply]
    ring
  have hcl : ∀ δ : T.NormalMulticurve, δ.IsEssential →
      (QuotientAddGroup.mk (δ.toCurves hT.1).turn : _ ⧸ DartSurface.balanced K) =
        K.classTurning (fl δ) := fun δ hδ =>
    DartSurface.mk_turn_eq_classTurning hflat (hδ.isEssential_toCurves hT.1) (hcyc δ) (by
      rw [sub_self]; exact DartSurface.IsBoundary.zero)
  rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_sub, sub_eq_zero, hcl γ hγ,
    DartSurface.classTurning_congr hflat (hcyc γ) ((hcyc γ₀).smul n) hb,
    DartSurface.classTurning_smul hflat (hcyc γ₀), ← hcl γ₀ hγ₀, QuotientAddGroup.mk_zsmul]

open Classical in
/-- The summands at a multiple of an essential multicurve are those of any essential multicurve of
the multiple class, shifted. -/
theorem exists_indexSummand_mul_eq (hT : T.IsTorusCusped)
    {γ₀ γ : T.NormalMulticurve} (hγ₀ : γ₀.IsEssential) (hγ : γ.IsEssential) {n : ℤ}
    (hx : γ.homologyClass = n • γ₀.homologyClass) :
    ∃ K : T.Edge → ℤ, ∀ k, T.indexSummand (fun t j => n * γ₀.turningNumber t j) k =
      T.indexSummand γ.turningNumber (k + K) := by
  obtain ⟨u, κ, hw, hbal⟩ := smul_turn_sub_mem_balanced hT hγ₀ hγ hx
  have hcorner : ∀ t (π : Perm (Fin 4)), Perm.sign π = 1 → n * γ₀.cornerTurning t (π 0) (π 1) =
      γ.cornerTurning t (π 0) (π 1) + (T.vertexWeight u t (π 0) (π 1) + κ (t, π 0)) :=
      fun t π hπ => by
    have := hw (t, ⟨π, hπ⟩)
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, NormalMulticurve.turn_toCurves] at this
    change _ = u (T.vertexAt (Wedge.corner T (t, ⟨π, hπ⟩))) + κ (t, π 0) at this
    simp only [Wedge.corner] at this
    rw [vertexWeight, dif_pos (π.injective.ne (by decide : (0 : Fin 4) ≠ 1))]
    linarith
  refine ⟨fun e => ∑ v with CuspVertex.edge T v = e, u v, fun k => ?_⟩
  set K : T.Edge → ℤ := fun e => ∑ v with CuspVertex.edge T v = e, u v
  have hrow : ∀ t j, T.weightedRow k (fun t j => n * γ₀.turningNumber t j) t j =
      T.weightedRow (k + K) γ.turningNumber t j + ∑ a, κ (t, a) := fun t j => by
    have hc : n * γ₀.turningNumber t j = γ.turningNumber t j +
        (∑ x, K x * (T.edgeCount x t j : ℤ) + ∑ a, κ (t, a)) := by
      rw [← sum_cornerWeight_eq hT.1 u κ]
      simp only [NormalMulticurve.turningNumber, mul_sum]
      rw [← sum_add_distrib]
      exact sum_congr rfl fun π hπ => hcorner t π (mem_filter.1 hπ).2.1
    simp only [weightedRow, hc, Pi.add_apply, add_mul, sum_add_distrib]
    ring
  simp only [indexSummand, hrow, symmetricIndex_add, prod_mul_distrib, prod_negVarPow]
  rw [← mul_assoc, ← negVarPow_add]
  congr 2
  have hK : ∑ e, K e = ∑ v, u v := sum_fiberwise _ _ _
  rw [sum_neg_distrib, ← Fintype.sum_prod_type' (fun t a => κ (t, a))]
  simp only [Pi.add_apply, sum_add_distrib, hK, Prod.mk.eta]
  linarith

/-- **The index at a multiple of a curve is the index at the multiple of its class:** the index sum
at `n` times the turning numbers of an essential multicurve is the index at `n` times its peripheral
class. -/
theorem isIndexSum_mul_turningNumber_iff (hT : T.IsTorusCusped)
    {γ₀ : T.NormalMulticurve} (hγ₀ : γ₀.IsEssential) (n : ℤ) (I : LaurentSeries ℤ) :
    T.IsIndexSum (fun t j => n * γ₀.turningNumber t j) I ↔
      T.IsPeripheralIndex (n • γ₀.homologyClass) I := by
  refine ⟨fun hI => ⟨exists_essential_homologyClass hT.1 _, fun γ hγ hx => ?_⟩, fun hI => ?_⟩
  · obtain ⟨K, hK⟩ := exists_indexSummand_mul_eq hT hγ₀ hγ hx
    exact hI.of_shift (K := -K) fun k => by rw [hK, neg_add_cancel_right]
  · obtain ⟨⟨γ, hγ, hx⟩, hall⟩ := hI
    obtain ⟨K, hK⟩ := exists_indexSummand_mul_eq hT hγ₀ hγ hx
    exact (hall γ hγ hx).of_shift hK

variable {L : T.CuspLoop}

/-- The index at a multiple of the meridian `L`, of either sense, is the index at the multiple of
its peripheral class. -/
theorem isThreeDIndex_mul_cornerCount_iff (hT : T.IsOneCusped) (hL : L.IsPeripheralCurve) (e : ℤ)
    (I : LaurentSeries ℤ) :
    T.IsThreeDIndex (fun t j => e * L.cornerCount t j) I ↔
      T.IsPeripheralIndex (-e • loopClass L) I := by
  have hT' := FurtherTheory.KnotResurgence.isTorusCusped_of_isOneCusped hT
  obtain ⟨⟨x, γ, hγ⟩, -⟩ := id hL
  obtain ⟨C⟩ := hγ.nonempty_simpleCurve
  have h := isIndexSum_mul_turningNumber_iff hT'
    (isEssential_multicurve C hT'.1 hL.loopClass_ne_zero) (-e) I
  rw [homologyClass_multicurve] at h
  simp only [turningNumber_multicurve, neg_mul_neg] at h
  rw [hT.isThreeDIndex_iff_isIndexSum, h]

/-- **The rotated index is the sum of the indices at the multiples of the meridian class:** on a
one-cusped triangulation with a peripheral simple closed curve `L`, the meridian `μ`, the rotated
index is `∑ I(e μ)`, summed over the integers `e`, where `I(e μ)` is the index at the class `e μ` of
the peripheral homology. -/
theorem isRotatedIndex_iff_isPeripheralIndex (hT : T.IsOneCusped) (hL : L.IsPeripheralCurve)
    (I : LaurentSeries ℤ) :
    T.IsRotatedIndex L I ↔ ∃ s : SummableFamily ℤ ℤ ℤ,
      (∀ e, T.IsPeripheralIndex (e • loopClass L) (s e)) ∧ s.hsum = I := by
  simp only [IsRotatedIndex, hL, true_and, isThreeDIndex_mul_cornerCount_iff hT hL]
  constructor <;> rintro ⟨s, hs, rfl⟩ <;>
    refine ⟨SummableFamily.Equiv (Equiv.neg ℤ) s, fun e => ?_, SummableFamily.hsum_equiv _ _⟩
  · simpa using hs (-e)
  · simpa using hs (-e)

end FurtherNotions.RotatedIndex

end
