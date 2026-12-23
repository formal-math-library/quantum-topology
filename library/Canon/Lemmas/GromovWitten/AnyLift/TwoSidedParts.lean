/-
The covers of the resolved conifold with parts on the second axes, at weights with sum zero.
-/
import Canon.Lemmas.GromovWitten.AnyLift.GluedLegs
import Canon.Lemmas.GromovWitten.AnyLift.Orders
import Canon.Lemmas.GromovWitten.AnyLift.TwoSided
import Canon.Lemmas.TopologicalVertex.Gluing.EdgeRatio
import Canon.Lemmas.TopologicalVertex.Gluing.Logarithm

/-!
# Covers with parts on the second axes

At weights with sum zero the covers of the line, with parts on the second axes at its two ends, sum
to a sum over diagrams, as the factors of the covers are those of their legs.  If the weight of the
second axis is `1 / e`, the order of the sum in `1 / e` is the number of parts, and its leading
term contains the power sums at `q^(ν+ρ)`.

## Main definitions

* `GromovWitten.AnyLift.partFactor`: the factor of the parts on the second axis.
* `GromovWitten.AnyLift.diagramTerm`: the factor of a diagram.

## Main results

* `GromovWitten.AnyLift.sum_coverWeight_mul`: the sum over the diagrams.
* `GromovWitten.AnyLift.sum_coverWeight_mul_mem_orderLE`: its order and its leading term.
-/

noncomputable section

open Finset GraphSum SymmetricFunction TopologicalVertex TopologicalVertex.Continuation
  TopologicalVertex.HodgeSide
open Homfly.TorusKnot (legFactor legFactor_neg_one_sub legFactor_eq_zero_iff map_legFactor
  legFactor_zero_framing)
open GromovWitten.ToricTriangulation (diagramsOfCard)

namespace GromovWitten.AnyLift

variable {K : Type*} [Field K] [Algebra ℚ K] {w : Fin 3 → K}

/-- **The edge at weights with sum zero** is the product of the factors of its two legs. -/
theorem neg_edgeContribution_eq_legWeight (hw : ∀ i, w i ≠ 0) (hs : w 0 + w 1 + w 2 = 0)
    (hirr : ∀ r : ℚ, w 1 / w 0 ≠ r) {d : ℕ} (hd : 0 < d) :
    -edgeContribution (w 0) (w 1) (w 2) (-1) (-1) d =
      -(d : K)⁻¹ * (legWeight w 0 d * legWeight (-w) 0 d) := by
  have : CharZero K := charZero_of_injective_ringHom (algebraMap ℚ K).injective
  have hd0 : (d : K) ≠ 0 := Nat.cast_ne_zero.2 hd.ne'
  have h := neg_edgeContribution_eq hd (hw 0) hs (fun j hj => hirr (-(j : ℚ) / d) ?_) 0
  · simp only [zero_sub, neg_zero, mul_zero, zpow_zero, Int.cast_zero, zero_mul, one_mul] at h
    rw [h, legWeight, legWeight]
    simp only [Pi.neg_apply, zero_add]
    ring
  · have h0 := hw 0
    push_cast
    field_simp at hj ⊢
    linear_combination hj

/-- A product over the parts of a cycle type. -/
theorem prod_map_cycleParts {M : Type*} [CommMonoid M] (f : ℕ → M) (μ : ℕ →₀ ℕ) :
    ((cycleParts μ).map f).prod = μ.prod fun j k => f (j + 1) ^ k := by
  rw [cycleParts, Multiset.map_map, Finsupp.toMultiset_apply, Finsupp.sum, Finsupp.prod,
    ← Multiset.coe_mapAddMonoidHom, map_sum, Multiset.prod_sum]
  refine prod_congr rfl fun j _ => ?_
  simp [Multiset.map_nsmul, Multiset.prod_nsmul]

/-- The factor of the covers in terms of the factors of their legs. -/
theorem C_coverWeight (hw : ∀ i, w i ≠ 0) (h0 : w 0 = 1) (hs : w 0 + w 1 + w 2 = 0)
    (hirr : ∀ r : ℚ, w 1 / w 0 ≠ r) (μ : ℕ →₀ ℕ) :
    HahnSeries.C (coverWeight (w 1) (w 2) μ) =
      algebraMap ℚ (LaurentSeries K) ((-1 : ℚ) ^ partCount μ / cycleTypeCentralizer μ) *
        HahnSeries.C (legProduct w (coverFlags μ) * legProduct (-w) (coverFlags μ)) := by
  have hq : ∀ q : ℚ, algebraMap ℚ (LaurentSeries K) q = HahnSeries.C (algebraMap ℚ K q) := fun q =>
    RingHom.congr_fun (RingHom.ext_rat (algebraMap ℚ (LaurentSeries K))
      (HahnSeries.C.comp (algebraMap ℚ K))) q
  have hz : (-1 : ℚ) ^ partCount μ / cycleTypeCentralizer μ =
      μ.prod fun j k => (-((j + 1 : ℕ) : ℚ)⁻¹) ^ k * (k.factorial : ℚ)⁻¹ := by
    rw [partCount, cycleTypeCentralizer]
    simp only [Finsupp.sum, Finsupp.prod, Nat.cast_prod, ← prod_pow_eq_pow_sum]
    rw [← prod_div_distrib]
    refine prod_congr rfl fun j _ => ?_
    rw [neg_pow ((j + 1 : ℕ) : ℚ)⁻¹]
    push_cast
    rw [inv_pow]
    field_simp
  rw [hq, ← map_mul, coverFlags, legProduct, legProduct, Multiset.map_map, Multiset.map_map,
    prod_map_cycleParts, prod_map_cycleParts, ← Finsupp.prod_mul, hz, map_finsuppProd,
    ← Finsupp.prod_mul, coverWeight]
  refine congrArg _ (Finsupp.prod_congr fun j _ => ?_)
  have hE := neg_edgeContribution_eq_legWeight hw hs hirr j.succ_pos
  rw [h0] at hE
  rw [hE, invFactorial]
  simp only [Function.comp_apply, map_mul, map_pow, map_neg, map_inv₀, map_natCast, mul_pow]
  rw [neg_pow (legWeight w 0 (j + 1)), neg_pow (legWeight (-w) 0 (j + 1))]
  have : ((-1 : K) ^ μ j) * (-1) ^ μ j = 1 := by rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
  linear_combination -((-(((j + 1 : ℕ) : K)⁻¹)) ^ μ j * ((μ j).factorial : K)⁻¹ *
    legWeight w 0 (j + 1) ^ μ j * legWeight (-w) 0 (j + 1) ^ μ j) * this

/-- The factor of the parts on the second leg. -/
def partFactor (w : Fin 3 → K) (B : Multiset ℕ) : K :=
  (B.map fun b => -w 1 / legFactor (w 0 / w 1) b).prod

/-- The factor of the parts on the second leg in terms of the factors of the legs. -/
theorem partFactor_mul_legProduct (hw : ∀ i, w i ≠ 0) (hs : w 0 + w 1 + w 2 = 0)
    (hirr : ∀ r : ℚ, w 1 / w 0 ≠ r) (B : Multiset ℕ) :
    partFactor w B * legProduct w (B.map (Prod.mk 1)) = legSign B := by
  have : CharZero K := charZero_of_injective_ringHom (algebraMap ℚ K).injective
  have h0 := hw 0
  have h1 := hw 1
  rw [partFactor, legProduct, Multiset.map_map, ← Multiset.prod_map_mul, legSign]
  refine congrArg _ (Multiset.map_congr rfl fun b _ => ?_)
  have hne : legFactor (w 0 / w 1) b ≠ 0 := fun h => by
    obtain ⟨k, hk, h⟩ := (legFactor_eq_zero_iff _ _).1 h
    have hk0 : (k : K) ≠ 0 := Nat.cast_ne_zero.2 (by have := (mem_Ico.1 hk).1; omega)
    refine hirr (-(b : ℚ) / k) ?_
    push_cast
    field_simp at h ⊢
    linear_combination h
  have e : w (1 + 1) / w 1 = -1 - w 0 / w 1 := by
    rw [show w (1 + 1) = w 2 from rfl]
    field_simp
    linear_combination hs
  rw [Function.comp_apply, legWeight, e, legFactor_neg_one_sub]
  field_simp

/-- The term of one diagram. -/
def diagramTerm (K : Type*) [Field K] [Algebra ℚ K] (ν : YoungDiagram) : LaurentSeries K :=
  specializePowerSum (pointValues ⊥) (schur ℚ ν.transpose) *
    specializePowerSum (pointValues ⊥) (schur ℚ ν)

/-- **Two vertices glued along their first legs**, with the weights of the edges. -/
theorem sum_coverWeight_mul (hw : ∀ i, w i ≠ 0) (h0 : w 0 = 1) (hs : w 0 + w 1 + w 2 = 0)
    (hirr : ∀ r : ℚ, w 1 / w 0 ≠ r) (d : ℕ) {B B' : Multiset ℕ} (hB : ∀ b ∈ B, 0 < b)
    (hB' : ∀ b ∈ B', 0 < b) :
    ∑ μ ∈ cycleTypes d, HahnSeries.C (coverWeight (w 1) (w 2) μ) *
        (gatheringSum (vertexSeries w) (coverFlags μ + B.map (Prod.mk 1)) *
          gatheringSum (vertexSeries (-w))
            (coverFlags μ + B'.map (Prod.mk 1))) =
      HahnSeries.C (partFactor w B * partFactor (-w) B') * ((-1) ^ d * ∑ ν ∈ diagramsOfCard d,
        diagramTerm K ν *
          (markValue (w 0 / w 1) ν B * markValue (w 0 / w 1) ν.transpose B')) := by
  have hs' : (-w) 0 + (-w) 1 + (-w) 2 = 0 := by
    simp only [Pi.neg_apply]
    linear_combination -hs
  have h1 := partFactor_mul_legProduct hw hs hirr B
  have h2 := partFactor_mul_legProduct (w := -w) (fun i => neg_ne_zero.2 (hw i)) hs'
    (fun r => by simpa using hirr r) B'
  have hsign : ∀ B : Multiset ℕ, legSign (K := K) B ≠ 0 := fun B =>
    Multiset.prod_ne_zero fun h => by
      obtain ⟨b, -, hb⟩ := Multiset.mem_map.1 h
      exact pow_ne_zero _ (neg_ne_zero.2 one_ne_zero) hb
  have hne : (HahnSeries.C (legProduct w (B.map (Prod.mk 1)) *
      legProduct (-w) (B'.map (Prod.mk 1))) : LaurentSeries K) ≠ 0 :=
    (map_ne_zero (HahnSeries.C : K →+* LaurentSeries K)).2
      (mul_ne_zero (right_ne_zero_of_mul (h1.trans_ne (hsign B)))
        (right_ne_zero_of_mul (h2.trans_ne (hsign B'))))
  refine mul_left_cancel₀ hne (Eq.trans ?_ ((sum_hodgeAmplitude_mul hw hs hirr d hB hB').trans ?_))
  · have hadd : ∀ (w : Fin 3 → K) (A B : Multiset ℕ),
        hodgeAmplitude w (A.map (Prod.mk 0) + B.map (Prod.mk 1)) =
          HahnSeries.C (legProduct w (A.map (Prod.mk 0)) * legProduct w (B.map (Prod.mk 1))) *
            gatheringSum (vertexSeries w) (A.map (Prod.mk 0) + B.map (Prod.mk 1)) := fun w A B => by
      rw [hodgeAmplitude, gatheringSum, legProduct, Multiset.map_add, Multiset.prod_add]
      rfl
    rw [mul_sum]
    refine sum_congr rfl fun μ _ => ?_
    rw [C_coverWeight hw h0 hs hirr, hadd, hadd]
    simp only [map_mul, coverFlags]
    ring
  · rw [← h1, ← h2]
    simp only [map_mul, diagramTerm]
    ring

section Orders

variable {F : Type*} [Field F] [Algebra ℚ F] {w : Fin 3 → LaurentSeries F}

/-- The factor of a part has order `1`. -/
theorem C_partFactor_mem_orderLE {s : F} (h : w 0 / w 1 = HahnSeries.single 1 1)
    (h1 : w 1 = HahnSeries.single (-1) s) (B : Multiset ℕ) :
    (HahnSeries.C (partFactor w B) : LaurentSeries (LaurentSeries F)) ∈ orderLE (B.card : ℤ) ∧
      leading (B.card : ℤ) (HahnSeries.C (partFactor w B) : LaurentSeries (LaurentSeries F)) =
        HahnSeries.C ((-s) ^ B.card) := by
  have hc : ∀ b : ℕ, ∃ u : PowerSeries F, PowerSeries.constantCoeff u = 1 ∧
      -w 1 / legFactor (w 0 / w 1) b = HahnSeries.single (-1 : ℤ) (-s) * (u : LaurentSeries F) :=
    fun b => by
      have hl := map_legFactor (HahnSeries.ofPowerSeries ℤ F).toRatAlgHom PowerSeries.X b
      have hu := map_legFactor (PowerSeries.constantCoeff (R := F)).toRatAlgHom PowerSeries.X b
      simp only [RingHom.toRatAlgHom_apply, HahnSeries.ofPowerSeries_X,
        PowerSeries.constantCoeff_X, legFactor_zero_framing] at hl hu
      have hinv := PowerSeries.mul_inv_cancel _ (hu.trans_ne one_ne_zero)
      refine ⟨(legFactor PowerSeries.X b)⁻¹, by rw [PowerSeries.constantCoeff_inv, hu, inv_one], ?_⟩
      have e := congrArg (HahnSeries.ofPowerSeries ℤ F) hinv
      rw [map_mul, map_one, hl] at e
      rw [h, h1, ← HahnSeries.single_neg, div_eq_iff (left_ne_zero_of_mul (e.trans_ne one_ne_zero)),
        mul_assoc, mul_comm (HahnSeries.ofPowerSeries ℤ F _), e, mul_one]
  choose u hu hc using hc
  have hm : ∀ b, (HahnSeries.C (-w 1 / legFactor (w 0 / w 1) b) :
      LaurentSeries (LaurentSeries F)) ∈ orderLE 1 := fun b => C_mem_orderLE fun j hj => by
    rw [hc, HahnSeries.coeff_single_mul, PowerSeries.coeff_coe, if_pos (by omega), mul_zero]
  have hp := prod_mem_orderLE (s := B) fun b _ => hm b
  have hl : ∀ b, leading 1 (HahnSeries.C (-w 1 / legFactor (w 0 / w 1) b) :
      LaurentSeries (LaurentSeries F)) = HahnSeries.C (-s) := fun b => by
    rw [leading_C, hc, HahnSeries.coeff_single_mul, sub_self, PowerSeries.coeff_coe]
    simp [hu]
  have e1 : (B.map fun b => (HahnSeries.C (-w 1 / legFactor (w 0 / w 1) b) :
      LaurentSeries (LaurentSeries F))).prod = HahnSeries.C (partFactor w B) := by
    rw [partFactor, map_multiset_prod, Multiset.map_map]
    rfl
  have e2 : (B.map fun _ => (1 : ℤ)).sum = B.card := by simp
  simp only [hl, Multiset.map_const', Multiset.prod_replicate, ← map_pow] at hp
  rw [← Multiset.map_const', e1, e2] at hp
  exact hp

/-- The factor of the framed parts has order `0`. -/
theorem markValue_mem_orderLE (ν : YoungDiagram) {B : Multiset ℕ} (hB : ∀ b ∈ B, 0 < b) :
    markValue (HahnSeries.single (1 : ℤ) (1 : F) : LaurentSeries F) ν B ∈ orderLE 0 ∧
      leading 0 (markValue (HahnSeries.single (1 : ℤ) (1 : F) : LaurentSeries F) ν B) =
        (B.map fun b => pointValues (K := F) ν b).prod := by
  have h := exists_coeff_markValue_eq (K := F) (h := PowerSeries.X) PowerSeries.constantCoeff_X ν hB
  rw [PowerSeries.coe_X] at h
  choose g hg h using h
  refine ⟨mem_orderLE_zero_of_coeff fun i => ⟨_, h i⟩, ?_⟩
  ext i
  rw [coeff_leading_zero (h i), hg]

/-- The Schur functions at `q^ρ` are constants in `e`. -/
theorem specializePowerSum_eq_laurentMap (G : MvPolynomial ℕ ℚ) :
    specializePowerSum (pointValues (K := LaurentSeries F) ⊥) G =
      Homfly.TorusKnot.laurentMap HahnSeries.C (specializePowerSum (pointValues (K := F) ⊥) G) := by
  rw [← couplingExpansion_shiftedEval, ← couplingExpansion_shiftedEval,
    TopologicalVertex.laurentMap_couplingExpansion]

/-- The order of the summand of one diagram. -/
theorem diagramTerm_mul_mem_orderLE (ν : YoungDiagram) {B B' : Multiset ℕ} (hB : ∀ b ∈ B, 0 < b)
    (hB' : ∀ b ∈ B', 0 < b) :
    diagramTerm (LaurentSeries F) ν * (markValue (HahnSeries.single (1 : ℤ) (1 : F)) ν B *
        markValue (HahnSeries.single (1 : ℤ) (1 : F)) ν.transpose B') ∈ orderLE 0 ∧
      leading 0 (diagramTerm (LaurentSeries F) ν *
        (markValue (HahnSeries.single (1 : ℤ) (1 : F)) ν B *
          markValue (HahnSeries.single (1 : ℤ) (1 : F)) ν.transpose B')) =
        diagramTerm F ν * ((B.map fun b => pointValues (K := F) ν b).prod *
          (B'.map fun b => pointValues (K := F) ν.transpose b).prod) := by
  obtain ⟨a1, a2⟩ := markValue_mem_orderLE (F := F) ν hB
  obtain ⟨b1, b2⟩ := markValue_mem_orderLE (F := F) ν.transpose hB'
  rw [← a2, ← b2]
  generalize markValue (HahnSeries.single (1 : ℤ) (1 : F)) ν B = x at *
  generalize markValue (HahnSeries.single (1 : ℤ) (1 : F)) ν.transpose B' = y at *
  rw [show diagramTerm (LaurentSeries F) ν =
      Homfly.TorusKnot.laurentMap HahnSeries.C (diagramTerm F ν) by
    rw [diagramTerm, specializePowerSum_eq_laurentMap, specializePowerSum_eq_laurentMap,
      diagramTerm, map_mul]]
  have c := laurentMap_C_mem_orderLE (diagramTerm F ν)
  have h1 := mul_mem_orderLE c (mul_mem_orderLE a1 b1)
  have h2 := leading_mul c (mul_mem_orderLE a1 b1)
  have h3 := leading_mul a1 b1
  rw [add_zero] at h1 h2 h3
  rw [add_zero] at h1 h2
  exact ⟨h1, by rw [h2, h3, leading_laurentMap_C]⟩

omit [Algebra ℚ F] in
/-- Weights with sum zero near infinity. -/
theorem generic_of_eq_single (h0 : w 0 = 1) (h1 : w 1 = HahnSeries.single (-1) 1)
    (hs : w 0 + w 1 + w 2 = 0) : (∀ i, w i ≠ 0) ∧ ∀ r : ℚ, w 1 / w 0 ≠ r := by
  have hne : ∀ r : F, HahnSeries.single (-1 : ℤ) (1 : F) ≠ HahnSeries.C r := fun r h => by
    have := congrArg (fun y : LaurentSeries F => y.coeff (-1)) h
    simp at this
  refine ⟨fun i => ?_, fun r h => ?_⟩
  · fin_cases i
    · exact h0.trans_ne one_ne_zero
    · exact h1.trans_ne fun h => hne 0 (h.trans (map_zero _).symm)
    · intro h2
      change w 2 = 0 at h2
      rw [h0, h1, h2, add_zero] at hs
      exact hne (-1) ((eq_neg_of_add_eq_zero_right hs).trans
        (by rw [RingHom.map_neg, RingHom.map_one]))
  · rw [h0, h1, div_one] at h
    exact hne r (h.trans (map_ratCast _ r).symm)

/-- **Two vertices glued along their first legs near infinite weights**: with parts on the second
legs the sum has the order of their number, and its leading term is a sum over diagrams. -/
theorem sum_coverWeight_mul_mem_orderLE (h0 : w 0 = 1) (h1 : w 1 = HahnSeries.single (-1) 1)
    (hs : w 0 + w 1 + w 2 = 0) (d : ℕ) {B B' : Multiset ℕ} (hB : ∀ b ∈ B, 0 < b)
    (hB' : ∀ b ∈ B', 0 < b) {S : LaurentSeries (LaurentSeries F)}
    (hS : S = ∑ μ ∈ cycleTypes d, HahnSeries.C (coverWeight (w 1) (w 2) μ) *
      (gatheringSum (vertexSeries w) (coverFlags μ + B.map (Prod.mk 1)) *
        gatheringSum (vertexSeries (-w))
          (coverFlags μ + B'.map (Prod.mk 1)))) :
    S ∈ orderLE (B.card + B'.card : ℤ) ∧ leading (B.card + B'.card : ℤ) S =
      (-1) ^ (B.card + d) * ∑ ν ∈ diagramsOfCard d, diagramTerm F ν *
        ((B.map fun b => pointValues (K := F) ν b).prod *
          (B'.map fun b => pointValues (K := F) ν.transpose b).prod) := by
  obtain ⟨hw, hirr⟩ := generic_of_eq_single h0 h1 hs
  have he : w 0 / w 1 = HahnSeries.single 1 1 := by
    rw [h0, h1, one_div, HahnSeries.inv_single, inv_one, neg_neg]
  rw [hS, sum_coverWeight_mul hw h0 hs hirr d hB hB', map_mul, he]
  obtain ⟨p1, p2⟩ := C_partFactor_mem_orderLE he h1 B
  obtain ⟨q1, q2⟩ := C_partFactor_mem_orderLE (w := -w) (s := -1) (by simpa using he)
    (by simp [h1]) B'
  have hν := fun ν => diagramTerm_mul_mem_orderLE (F := F) ν hB hB'
  have hsum := (orderLE (F := F) 0).sum_mem (t := diagramsOfCard d) fun ν _ => (hν ν).1
  have hlsum := (map_sum (leading (F := F) 0) _ (diagramsOfCard d)).trans
    (sum_congr rfl fun ν _ => (hν ν).2)
  rw [← hlsum]
  generalize ∑ ν ∈ diagramsOfCard d, diagramTerm (LaurentSeries F) ν *
    (markValue (HahnSeries.single 1 1) ν B *
      markValue (HahnSeries.single 1 1) ν.transpose B') = T at *
  have hd : (-1 : LaurentSeries (LaurentSeries F)) ^ d =
      Homfly.TorusKnot.laurentMap HahnSeries.C ((-1) ^ d) := by
    rw [map_pow, map_neg, map_one]
  have hd0 := laurentMap_C_mem_orderLE ((-1) ^ d : LaurentSeries F)
  have k1 := mul_mem_orderLE (mul_mem_orderLE p1 q1) (mul_mem_orderLE hd0 hsum)
  have k2 := leading_mul (mul_mem_orderLE p1 q1) (mul_mem_orderLE hd0 hsum)
  have k3 := leading_mul hd0 hsum
  rw [add_zero, ← hd] at k1 k2 k3
  rw [add_zero] at k1 k2
  refine ⟨k1, ?_⟩
  rw [k2, k3, hd, leading_laurentMap_C, leading_mul p1 q1, p2, q2, neg_neg, one_pow, map_one,
    mul_one, map_pow, map_neg, map_one, pow_add, mul_assoc]

end Orders

end GromovWitten.AnyLift
