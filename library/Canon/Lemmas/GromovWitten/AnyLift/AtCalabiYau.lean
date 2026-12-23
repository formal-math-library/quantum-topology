/-
The order of the covers of the resolved conifold with marked points, at weights with sum zero.
-/
import Canon.Lemmas.GromovWitten.AnyLift.Exchange
import Canon.Lemmas.GromovWitten.AnyLift.LeadingMarks
import Canon.Lemmas.GromovWitten.AnyLift.PointCoefficients
import Canon.Lemmas.GromovWitten.AnyLift.StableGatherings
import Canon.Lemmas.GromovWitten.AnyLift.TwoSidedParts

/-!
# Covers with marked points near infinite weights with sum zero

The torus that fixes the volume form of the resolved conifold has the weights `1`, `1 / e` and
`-1 - 1 / e` at the first fixed point.  Over the Laurent series in `e` a marked point with `ψ^k`
raises the order of the sum over the covers in `1 / e` by `k + 2`, and in the leading term it does
not matter at which of the two fixed points it lies.

## Main results

* `GromovWitten.AnyLift.twoSidedSum_mem_orderLE`: the order.
* `GromovWitten.AnyLift.twoSidedSum_sub_mem_orderLE`: the change of the fixed points.
-/

noncomputable section

open Finset GraphSum SplitProduct SymmetricFunction TopologicalVertex TopologicalVertex.HodgeSide
open GromovWitten.ToricTriangulation (diagramsOfCard)
open TopologicalVertex.Continuation (pointValues)

namespace GromovWitten.AnyLift

variable {K : Type*} [Field K] [Algebra ℚ K]

/-- Without parts on the second axis all vertices are stable. -/
theorem stableSeries_eq_markedSeries (w : Fin 3 → K) {M : Multiset ((Fin 3 × ℕ) ⊕ ℕ)}
    (h : ∀ p, Sum.inl p ∈ M → p.1 = 0) : stableSeries w M = markedSeries w M := by
  rw [stableSeries, sub_eq_self, unstableSeries]
  split_ifs with h2
  swap
  · rfl
  obtain rfl | hM := eq_or_ne M 0
  · simp
  have hL : M.filterMap Sum.getLeft? = 0 := Multiset.eq_zero_of_forall_notMem fun p hp => by
    obtain ⟨x, hx, hp⟩ := (Multiset.mem_filterMap _ _).1 hp
    obtain rfl := Sum.getLeft?_eq_some_iff.1 hp
    obtain ⟨i, m⟩ := p
    obtain rfl := h _ hx
    exact h2.2 m hx
  have hcard := card_filterMap_add_card_filterMap M
  rw [hL, Multiset.card_zero, zero_add] at hcard
  have hc : (markedSeries w M).coeff (M.card - 2) = 0 := by
    have h0 := coeff_genusSeries (fun g =>
      markedVertex g w (M.filterMap Sum.getLeft?) (M.filterMap Sum.getRight?)) 0
    rw [markedSeries_eq_genusSeries w hM, HahnSeries.coeff_single_mul, one_mul, sub_self]
    rw [Nat.cast_zero, mul_zero] at h0
    rw [h0, hL]
    have hv := markedVertex_map 0 w (fun j : Fin 0 => j.elim0) (M.filterMap Sum.getRight?)
    rw [Finset.univ_eq_empty, Finset.empty_val, Multiset.map_zero] at hv
    have hr : M.filterMap Sum.getRight? ≠ 0 := fun hr => by
      rw [hr, Multiset.card_zero] at hcard
      exact hM (Multiset.card_eq_zero.1 hcard.symm)
    rw [hv, markedNumber, if_neg hr, if_neg (by simp), sum_eq_zero fun e _ => ?_, mul_zero,
      mul_zero]
    rw [hodgeNumber_prod_dualHodgePolynomial_eq_zero _ _ _ ?_, mul_zero]
    simp
    omega
  rw [hc, HahnSeries.single_eq_zero]

/-- The amplitude with all flags on the first axis as a sum over gatherings into stable
vertices. -/
theorem markedAmplitude_eq_gatheringSum (w : Fin 3 → K) (μ : ℕ →₀ ℕ) (k : Multiset ℕ) :
    markedAmplitude w (coverFlags μ) k =
      gatheringSum (stableSeries w) ((coverFlags μ).map Sum.inl + k.map Sum.inr) := by
  rw [markedAmplitude, gatheringSum, gatheringSum]
  refine setPartitionSum_congr_weight _ fun M hM =>
    (stableSeries_eq_markedSeries w fun p hp => ?_).symm
  obtain ⟨j, hj⟩ := hM _ hp
  have hp' := Multiset.mem_toList.1 (hj ▸ List.getElem_mem j.2 : Sum.inl p ∈ Multiset.toList _)
  rw [Multiset.mem_add] at hp'
  rcases hp' with hp' | hp'
  · obtain ⟨q, hq, h⟩ := Multiset.mem_map.1 hp'
    obtain rfl := Sum.inl_injective h
    obtain ⟨m, -, rfl⟩ := Multiset.mem_map.1 hq
    rfl
  · obtain ⟨q, -, h⟩ := Multiset.mem_map.1 hp'
    cases h

/-- The two-sided sum at weights with sum zero. -/
theorem twoSidedSum_eq {w : Fin 3 → K} (h0 : w 0 = 1) (hs : w 0 + w 1 + w 2 = 0) (d : ℕ)
    (k k' : Multiset ℕ) : twoSidedSum (w 1) (w 2) d k k' =
      ∑ μ ∈ cycleTypes d, HahnSeries.C (coverWeight (w 1) (w 2) μ) *
        markedAmplitude w (coverFlags μ) k * markedAmplitude (-w) (coverFlags μ) k' := by
  have e1 : ![1, w 1, w 2] = w := by
    funext i
    fin_cases i <;> simp [h0]
  have e2 : ![-1, w 2 + 1, w 1 + 1] = -w := by
    funext i
    fin_cases i
    · simp [h0]
    · change w 2 + 1 = -w 1
      linear_combination hs - h0
    · change w 1 + 1 = -w 2
      linear_combination hs - h0
  refine sum_congr rfl fun μ _ => ?_
  rw [coverFlags, markedAmplitude_exchange (-1), e1, e2, mul_assoc]

section Leading

variable {F : Type*} [Field F] [Algebra ℚ F] {w : Fin 3 → LaurentSeries F}

/-- **From all vertices to the stable ones** at one end, in a sum whose leading term is a product
over the parts. -/
theorem sum_gatheringSum_stableSeries {c : F} (h1 : w 1 = HahnSeries.single (-1) c) (hc : c ≠ 0)
    (h2 : ∀ j < -1, (w 0 * w 2).coeff j = 0) {I J : Type*} {s : Finset I} {N : Finset J}
    {H : I → LaurentSeries (LaurentSeries F)} {L : I → Multiset (Fin 3 × ℕ)}
    (hL : ∀ i ∈ s, ∀ p ∈ L i, p.1 = 0) {t : J → LaurentSeries F} {v : J → ℕ → LaurentSeries F}
    {n : ℤ} {T : Multiset ℕ → LaurentSeries (LaurentSeries F)}
    (hT : ∀ B, T B = ∑ i ∈ s, H i * gatheringSum (vertexSeries w) (L i + B.map (Prod.mk 1)))
    (h : ∀ B : Multiset ℕ, (∀ b ∈ B, 0 < b) → T B ∈ orderLE (n + B.card) ∧
      leading (n + B.card) (T B) = ∑ j ∈ N, t j * (B.map (v j)).prod) {B : Multiset ℕ}
    (hB : ∀ b ∈ B, 0 < b) {S : LaurentSeries (LaurentSeries F)}
    (hS : S = ∑ i ∈ s, H i *
      gatheringSum (stableSeries w) ((L i).map Sum.inl + B.map fun b => Sum.inl (1, b))) :
    S ∈ orderLE (n + B.card) ∧ leading (n + B.card) S =
      ∑ j ∈ N, t j * (B.map fun b : ℕ => HahnSeries.single (-1) (c / b) + v j b).prod := by
  have hS' : S = splitMul (gatheringSum fun S => -unstableSeries w (S.map fun b => Sum.inl (1, b)))
      T B := by
    rw [hS, splitMul_comm, funext hT, splitMul_finsetSum_left]
    refine sum_congr rfl fun i hi => ?_
    rw [gatheringSum_stableSeries w (hL i hi), splitMul_const_mul_left, splitMul_comm]
  have hB' : ∀ S ≤ B, ∀ b ∈ S, 0 < b := fun S hS b hb => hB b (Multiset.mem_of_le hS hb)
  rw [hS']
  exact leading_splitMul_prod (u := fun b : ℕ => HahnSeries.single (-1) (c / b))
    (fun S hS => (gatheringSum_unstableSeries h1 hc h2 (hB' S hS)).1)
    (fun S hS => (gatheringSum_unstableSeries h1 hc h2 (hB' S hS)).2)
    (fun S hS => (h S (hB' S hS)).1) fun S hS => (h S (hB' S hS)).2

/-- **From parts to marked points** at one end of the covers. -/
theorem sum_coverFlags_marks (hw : ∀ i, w i ≠ 0) {ε : F} (hε : ε ≠ 0) (h0 : w 0 = HahnSeries.C ε)
    (h1 : w 1 = HahnSeries.single (-1) ε) (h2 : ∀ j < -1, (w 0 * w 2).coeff j = 0) (d : ℕ)
    {H : (ℕ →₀ ℕ) → LaurentSeries (LaurentSeries F)} {J : Type*} {N : Finset J}
    {t : J → LaurentSeries F} {v : J → ℕ → LaurentSeries F} {γ : J → ℕ → F}
    (hv0 : ∀ j (b : ℕ), ∀ i < 1, (HahnSeries.single (-1) (ε / b) + v j b).coeff i = 0)
    (hv : ∀ j (b m : ℕ), (HahnSeries.single (-1) (ε / b) + v j b).coeff (m + 1) =
      (b : F) ^ (m + 1) * γ j m) {n : ℤ}
    (h : ∀ B : Multiset ℕ, (∀ b ∈ B, 0 < b) →
      ∑ μ ∈ cycleTypes d, H μ * gatheringSum (vertexSeries w) (coverFlags μ + B.map (Prod.mk 1)) ∈
        orderLE (n + B.card) ∧
      leading (n + B.card) (∑ μ ∈ cycleTypes d, H μ *
        gatheringSum (vertexSeries w) (coverFlags μ + B.map (Prod.mk 1))) =
          ∑ j ∈ N, t j * (B.map (v j)).prod) (k : Multiset ℕ) :
    ∑ μ ∈ cycleTypes d, H μ * markedAmplitude w (coverFlags μ) k ∈
        orderLE (n + ((k.map (· + 2)).sum : ℕ)) ∧
      leading (n + ((k.map (· + 2)).sum : ℕ))
        (∑ μ ∈ cycleTypes d, H μ * markedAmplitude w (coverFlags μ) k) =
          ∑ j ∈ N, t j *
            (k.map fun m : ℕ => HahnSeries.single (m + 1 : ℤ) (ε ^ (m + 1) * γ j m)).prod := by
  simp only [markedAmplitude_eq_gatheringSum]
  refine sum_gatheringSum_marks hw h0 h1 (fun μ _ p hp => ?_) (d := d) (fun μ hμ m hp => ?_)
    (hT := fun _ => rfl) hv0 hv (fun B hB => ?_) k
  · obtain ⟨q, hq, h⟩ := Multiset.mem_map.1 hp
    obtain rfl := Sum.inl_injective h
    obtain ⟨m, hm, rfl⟩ := Multiset.mem_map.1 hq
    exact pos_of_mem_cycleParts hm
  · obtain ⟨q, hq, h⟩ := Multiset.mem_map.1 hp
    obtain ⟨m', hm, rfl⟩ := Multiset.mem_map.1 hq
    obtain rfl : m' = m := congrArg Prod.snd (Sum.inl_injective h)
    obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.1 hm
    have hj := Finsupp.le_weight_of_ne_zero' partWeight
      (Finsupp.mem_support_iff.1 ((Finsupp.mem_toMultiset μ j).1 hj))
    rwa [mem_cycleTypes.1 hμ] at hj
  · exact sum_gatheringSum_stableSeries h1 hε h2 (fun μ _ p hp => by
      obtain ⟨m, -, rfl⟩ := Multiset.mem_map.1 hp
      rfl) (fun _ => rfl) h hB rfl

/-- **The two-sided sum near infinite weights with sum zero**: its order, and its leading term, in
which the marked points at the two ends enter in the same way. -/
theorem twoSidedSum_mem_orderLE_and_leading (d : ℕ) (k k' : Multiset ℕ) :
    twoSidedSum (HahnSeries.single (-1) (1 : F)) (-1 - HahnSeries.single (-1) 1) d k k' ∈
        orderLE (((k.map (· + 2)).sum : ℕ) + ((k'.map (· + 2)).sum : ℕ) : ℤ) ∧
      leading (((k.map (· + 2)).sum : ℕ) + ((k'.map (· + 2)).sum : ℕ) : ℤ)
        (twoSidedSum (HahnSeries.single (-1) (1 : F)) (-1 - HahnSeries.single (-1) 1) d k k') =
        ∑ ν ∈ diagramsOfCard d, (-1) ^ d * diagramTerm F ν * ((k + k').map fun m : ℕ =>
          HahnSeries.single (m + 1 : ℤ) (-pointCoeff F ν (m + 2))).prod := by
  set w : Fin 3 → LaurentSeries F :=
    ![1, HahnSeries.single (-1) 1, -1 - HahnSeries.single (-1) 1] with hwdef
  have h0 : w 0 = 1 := rfl
  have h1 : w 1 = HahnSeries.single (-1) 1 := rfl
  have hs : w 0 + w 1 + w 2 = 0 := by simp [hwdef]
  have h2 : ∀ j < -1, (w 0 * w 2).coeff j = 0 := fun j hj => by
    have e : w 0 * w 2 = -HahnSeries.single 0 1 - HahnSeries.single (-1) 1 := one_mul _
    rw [e, HahnSeries.coeff_sub, HahnSeries.coeff_neg, HahnSeries.coeff_single_of_ne (by omega),
      HahnSeries.coeff_single_of_ne (by omega), neg_zero, sub_zero]
  obtain ⟨hw, -⟩ := generic_of_eq_single h0 h1 hs
  have hone : ∀ ν (b : ℕ), HahnSeries.single (-1) (1 / (b : F)) + -pointValues (K := F) ν b =
      -(pointValues (K := F) ν b - HahnSeries.single (-1) (b : F)⁻¹) := fun ν b => by
    rw [one_div]
    ring
  have htwo : ∀ ν (b : ℕ), HahnSeries.single (-1) (-1 / (b : F)) + pointValues (K := F) ν b =
      pointValues (K := F) ν b - HahnSeries.single (-1) (b : F)⁻¹ := fun ν b => by
    rw [neg_div, one_div, HahnSeries.single_neg]
    ring
  -- marked points at the first end
  have hA := fun (B' : Multiset ℕ) (hB' : ∀ b ∈ B', 0 < b) => sum_coverFlags_marks hw one_ne_zero
    (by rw [h0, map_one]) h1 h2 d (n := B'.card)
    (H := fun μ => HahnSeries.C (coverWeight (w 1) (w 2) μ) *
      gatheringSum (vertexSeries (-w)) (coverFlags μ + B'.map (Prod.mk 1))) (N := diagramsOfCard d)
    (t := fun ν => (-1) ^ d * diagramTerm F ν *
      (B'.map fun b => pointValues (K := F) ν.transpose b).prod)
    (v := fun ν b => -pointValues (K := F) ν b) (γ := fun ν m => -pointCoeff F ν (m + 2))
    (fun ν b i hi => by
      rw [hone, HahnSeries.coeff_neg, pointValues, coeff_pointSum_sub_eq_zero ν _ hi, neg_zero])
    (fun ν b m => by rw [hone, HahnSeries.coeff_neg, pointValues, coeff_pointSum_sub, mul_neg])
    (fun B hB => by
      have h := sum_coverWeight_mul_mem_orderLE h0 h1 hs d hB hB' rfl
      rw [add_comm (B.card : ℤ), sum_congr rfl fun μ _ => show _ =
        HahnSeries.C (coverWeight (w 1) (w 2) μ) *
          gatheringSum (vertexSeries (-w)) (coverFlags μ + B'.map (Prod.mk 1)) *
            gatheringSum (vertexSeries w) (coverFlags μ + B.map (Prod.mk 1)) by ring] at h
      refine ⟨h.1, h.2.trans ?_⟩
      rw [mul_sum]
      refine sum_congr rfl fun ν _ => ?_
      rw [show (B.map fun b => -pointValues (K := F) ν b) =
        (B.map fun b => pointValues (K := F) ν b).map Neg.neg by rw [Multiset.map_map]; rfl,
        Multiset.prod_map_neg, Multiset.card_map, pow_add]
      ring) k
  have hB := sum_coverFlags_marks (w := -w) (fun i => neg_ne_zero.2 (hw i))
    (neg_ne_zero.2 (one_ne_zero (α := F))) (by rw [Pi.neg_apply, h0, map_neg, map_one])
    (by rw [Pi.neg_apply, h1, HahnSeries.single_neg]) (by simpa using h2) d
    (n := ((k.map (· + 2)).sum : ℕ))
    (H := fun μ => HahnSeries.C (coverWeight (w 1) (w 2) μ) * markedAmplitude w (coverFlags μ) k)
    (N := diagramsOfCard d) (t := fun ν => (-1) ^ d * diagramTerm F ν * (k.map fun m : ℕ =>
      HahnSeries.single (m + 1 : ℤ) (-pointCoeff F ν (m + 2))).prod)
    (v := fun ν b => pointValues (K := F) ν.transpose b)
    (γ := fun ν m => pointCoeff F ν.transpose (m + 2))
    (fun ν b i hi => by rw [htwo, pointValues, coeff_pointSum_sub_eq_zero _ _ hi])
    (fun ν b m => by rw [htwo, pointValues, coeff_pointSum_sub])
    (fun B' hB' => by
      have h := hA B' hB'
      rw [add_comm (B'.card : ℤ), sum_congr rfl fun μ _ => show _ =
        HahnSeries.C (coverWeight (w 1) (w 2) μ) * markedAmplitude w (coverFlags μ) k *
          gatheringSum (vertexSeries (-w)) (coverFlags μ + B'.map (Prod.mk 1)) by ring] at h
      simp only [one_pow, one_mul] at h
      exact ⟨h.1, h.2.trans (sum_congr rfl fun ν _ => by ring)⟩) k'
  have e : twoSidedSum (HahnSeries.single (-1) (1 : F)) (-1 - HahnSeries.single (-1) 1) d k k' =
      _ := twoSidedSum_eq h0 hs d k k'
  rw [e]
  refine ⟨hB.1, hB.2.trans (sum_congr rfl fun ν _ => ?_)⟩
  rw [Multiset.map_add, Multiset.prod_add, ← mul_assoc]
  refine congrArg _ (congrArg _ (Multiset.map_congr rfl fun m _ => congrArg _ ?_))
  have hsq : ((-1 : F) ^ m) * (-1) ^ m = 1 := by rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
  rw [pointCoeff_transpose]
  linear_combination (-pointCoeff F ν (m + 2)) * hsq

/-- **The order of the two-sided sum** near infinite weights with sum zero. -/
theorem twoSidedSum_mem_orderLE (d : ℕ) (k k' : Multiset ℕ) :
    twoSidedSum (HahnSeries.single (-1) (1 : F)) (-1 - HahnSeries.single (-1) 1) d k k' ∈
      orderLE (k.sum + 2 * k.card + k'.sum + 2 * k'.card) := by
  have h := (twoSidedSum_mem_orderLE_and_leading (F := F) d k k').1
  simp only [Multiset.sum_map_add, Multiset.map_id', Multiset.map_const', Multiset.sum_replicate,
    smul_eq_mul] at h
  convert! h using 2
  push_cast
  ring

/-- **Marked points may change the end** of the two-sided sum near infinite weights with sum zero,
up to lower order. -/
theorem twoSidedSum_sub_mem_orderLE (d : ℕ) {k k' l l' : Multiset ℕ} (h : k + k' = l + l') :
    twoSidedSum (HahnSeries.single (-1) (1 : F)) (-1 - HahnSeries.single (-1) 1) d k k' -
      twoSidedSum (HahnSeries.single (-1) (1 : F)) (-1 - HahnSeries.single (-1) 1) d l l' ∈
        orderLE (k.sum + 2 * k.card + k'.sum + 2 * k'.card - 1) := by
  have h1 := twoSidedSum_mem_orderLE_and_leading (F := F) d k k'
  have h2 := twoSidedSum_mem_orderLE_and_leading (F := F) d l l'
  have hn := congrArg (fun M : Multiset ℕ => (((M.map (· + 2)).sum : ℕ) : ℤ)) h
  simp only [Multiset.map_add, Multiset.sum_add, Nat.cast_add] at hn
  rw [← hn, ← h] at h2
  have h := mem_orderLE_sub_one (AddSubgroup.sub_mem _ h1.1 h2.1)
    (by rw [map_sub, h1.2, h2.2, sub_self])
  simp only [Multiset.sum_map_add, Multiset.map_id', Multiset.map_const', Multiset.sum_replicate,
    smul_eq_mul] at h
  convert! h using 2
  push_cast
  ring

end Leading

end GromovWitten.AnyLift
