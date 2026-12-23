import Canon.Lemmas.ClassicalLanglands.CurveField.Approximation
import Canon.Lemmas.FurtherNotions.StableMap.SpecialPoints.BranchRings
import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing

/-!
# The places of a local domain with two branches

The places of the field of fractions of a local domain with two branches whose rings dominate it are
those that the branches cut out.

## Main results

* `FurtherNotions.StableMap.exists_place`: a branch cuts out a place.
* `FurtherNotions.StableMap.IsBranches.encard_le_and_mem_range`: there are at most two places, and they
  decide which quotients are elements.
-/

open AlgebraicSet IsLocalRing Function

noncomputable section

namespace FurtherNotions.StableMap

variable {k K R V : Type*} [Field k] [Field K] [Algebra k K] [CommRing R] [IsLocalRing R]
  [Algebra R K] [IsFractionRing R K] [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]

/-- An injective map of a local domain to a discrete valuation ring that keeps the maximal ideal
cuts out a place of the field of fractions. -/
theorem exists_place (hk : ∀ c : k, algebraMap k K c ∈ (algebraMap R K).range) {r : R →+* V}
    (hr : Injective r) (h : (maximalIdeal R).map r = maximalIdeal V) :
    ∃ v : Place k K, (∀ a, algebraMap R K a ∈ v.ring ∧
      (a ∈ maximalIdeal R → algebraMap R K a ∈ v.ring.nonunits)) ∧
      ∀ a s, s ≠ 0 → algebraMap R K a / algebraMap R K s ∈ v.ring.nonunits →
        ∃ b ∈ maximalIdeal V, r a = r s * b := by
  let L := FractionRing V
  have hrL : Injective ((algebraMap V L).comp r) := (IsFractionRing.injective V L).comp hr
  let e : K →+* L := IsFractionRing.lift hrL
  have he (a : R) : e (algebraMap R K a) = algebraMap V L (r a) :=
    IsFractionRing.lift_algebraMap hrL a
  let w := ((IsDiscreteValuationRing.maximalIdeal V).valuation L).comap e
  have hw (a : R) : w (algebraMap R K a) =
      (IsDiscreteValuationRing.maximalIdeal V).valuation L (algebraMap V L (r a)) := by
    rw [← he]
    rfl
  have hw1 (a : R) : w (algebraMap R K a) ≤ 1 := by
    rw [hw]
    exact IsDedekindDomain.HeightOneSpectrum.valuation_le_one _ _
  have hw2 (a : R) (ha : a ∈ maximalIdeal R) : w (algebraMap R K a) < 1 := by
    rw [hw, IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem]
    exact h.le (Ideal.mem_map_of_mem r ha)
  have : w.IsNontrivial := by
    obtain ⟨t, ht, ht0⟩ : ∃ t ∈ maximalIdeal R, t ≠ 0 := by
      by_contra! hm
      refine IsDiscreteValuationRing.not_a_field V ?_
      rw [← h, (Submodule.eq_bot_iff _).2 hm, Ideal.map_bot]
    exact ⟨algebraMap R K t, w.ne_zero_iff.2 fun h0 => ht0 (IsFractionRing.injective R K (by
      rw [h0, map_zero])), (hw2 t ht).ne⟩
  have hw3 (z : K) : z ∈ w.valuationSubring.nonunits ↔ w z < 1 :=
    (ValuationSubring.mem_nonunits_iff _).trans
      w.isEquiv_valuation_valuationSubring.lt_one_iff_lt_one.symm
  refine ⟨⟨w.valuationSubring, fun c => ?_, inferInstance⟩,
    fun a => ⟨hw1 a, fun ha => (hw3 _).2 (hw2 a ha)⟩, fun a s hs h => ?_⟩
  · obtain ⟨a, ha⟩ := hk c
    rw [← ha]
    exact hw1 a
  · have h1 := (hw3 _).1 h
    obtain ⟨b, hb⟩ := IsDiscreteValuationRing.exists_lift_of_le_one (A := V) (K := L) h1.le
    refine ⟨b, ?_, IsFractionRing.injective V L ?_⟩
    · change (IsDiscreteValuationRing.maximalIdeal V).valuation L (e _) < 1 at h1
      rwa [← hb, IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem] at h1
    · rw [map_mul, hb, ← he, ← he, ← map_mul, mul_div_cancel₀]
      exact fun h0 => hs (IsFractionRing.injective R K (by rw [h0, map_zero]))

/-- **The places of a local domain with two branches**: there are at most two, and a quotient with
the same value at all of them is an element. -/
theorem IsBranches.encard_le_and_mem_range {V : Fin 2 → Type*} [∀ i, CommRing (V i)]
    [∀ i, IsDomain (V i)] [∀ i, IsDiscreteValuationRing (V i)] {r : ∀ i, R →+* V i}
    (h : IsBranches r)
    (hr : ∀ i, Injective (r i)) (hk : ∀ c : k, algebraMap k K c ∈ (algebraMap R K).range)
    {P : Set (Place k K)} (hP : ∀ v, v ∈ P ↔ ∀ a, algebraMap R K a ∈ v.ring ∧
      (a ∈ maximalIdeal R → algebraMap R K a ∈ v.ring.nonunits)) :
    P.encard ≤ 2 ∧ ∀ (z : K) (c : k), (∀ v ∈ P, z - algebraMap k K c ∈ v.ring.nonunits) →
      z ∈ (algebraMap R K).range := by
  classical
  choose v hv hvr using fun i => exists_place (K := K) hk (hr i) (h.map_maximalIdeal i)
  have hmem {z : K} (hz : ∀ i, z ∈ (v i).ring.nonunits) : z ∈ (algebraMap R K).range := by
    obtain ⟨a, s, hs, rfl⟩ := IsFractionRing.div_surjective (A := R) z
    have hs0 : s ≠ 0 := nonZeroDivisors.ne_zero hs
    choose b hb hab using fun i => hvr i a s hs0 (hz i)
    obtain ⟨c, rfl⟩ := h.dvd (c := 0) hab fun i => by rw [map_zero, sub_zero]; exact hb i
    exact ⟨c, by rw [map_mul, mul_div_cancel_left₀ _ fun h0 =>
      hs0 (IsFractionRing.injective R K (h0.trans (map_zero _).symm))]⟩
  constructor
  · have hsub : P ⊆ {v 0, v 1} := fun x hx => by
      by_contra hne
      obtain ⟨z, hz0, hzx, hz⟩ := CurveField.exists_ord_neg_forall_ord_pos x {v 0, v 1} (by
        simpa using hne)
      have hz' (i) (hi : 0 < CurveField.ord (v i) z) : z ∈ (v i).ring.nonunits :=
        (ValuationSubring.mem_nonunits_iff_or _).2 <| Or.inr <|
          CurveField.notMem_ring_of_ord_neg _ (by rw [CurveField.ord_inv]; omega)
      obtain ⟨a, rfl⟩ := hmem (Fin.forall_fin_two.2
        ⟨hz' 0 (hz _ (by simp)), hz' 1 (hz _ (by simp))⟩)
      exact CurveField.notMem_ring_of_ord_neg x hzx ((hP x).1 hx a).1
    refine (Set.encard_le_encard hsub).trans ((Set.encard_insert_le _ _).trans_eq ?_)
    rw [Set.encard_singleton]
    norm_num
  · intro z c hz
    obtain ⟨c', hc'⟩ := hk c
    obtain ⟨a, ha⟩ := hmem fun i => hz (v i) ((hP _).2 (hv i))
    exact ⟨a + c', by rw [map_add, ha, hc', sub_add_cancel]⟩

end FurtherNotions.StableMap
