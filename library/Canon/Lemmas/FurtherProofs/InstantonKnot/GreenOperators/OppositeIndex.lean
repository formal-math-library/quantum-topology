/-
Complex signs for the opposite complex structures, if the index is not zero.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.OppositeStructures
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.TurnedPairs

/-!
# Opposite complex structures and the index

Complex linear operators with the complex index `m` have the sign `(-1) ^ m` for the opposite
complex structures.

## Main definition

* `FurtherProofs.InstantonKnot.pairConj`: the conjugation of pairs of numbers.

## Main results

* `FurtherProofs.InstantonKnot.IsOperatorClass.isMultiple_complexSigns_neg_of_index`: **the signs
  for the opposite complex structures**.
* `FurtherProofs.InstantonKnot.IsPathRatio.neg_of_index`: the ratio for them.
-/

open MeasureTheory FurtherProofs.PropertyP
open private neg_comp_neg from
  Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.OppositeStructures

noncomputable section

namespace FurtherProofs.InstantonKnot

section Index

/-- The complex conjugation of finitely many pairs of numbers. -/
def pairConj (n : ℕ) : (Fin n → ℝ) →L[ℝ] Fin n → ℝ :=
  .pi fun i => (-1 : ℝ) ^ (i : ℕ) • .proj i

theorem pairConj_apply {n : ℕ} (y : Fin n → ℝ) (i : Fin n) :
    pairConj n y i = (-1) ^ (i : ℕ) * y i := rfl

theorem pairConj_pairConj {n : ℕ} (y : Fin n → ℝ) : pairConj n (pairConj n y) = y :=
  funext fun i => by
    rw [pairConj_apply, pairConj_apply, ← mul_assoc, ← mul_pow]
    simp

private theorem isInvertible_pairConj (n : ℕ) : (pairConj n).IsInvertible :=
  ⟨.equivOfInverse (pairConj n) (pairConj n) pairConj_pairConj pairConj_pairConj, rfl⟩

/-- The conjugation is antilinear. -/
theorem pairConj_pairI {n : ℕ} (hn : Even n) (y : Fin n → ℝ) :
    pairConj n (pairI n y) = -pairI n (pairConj n y) := by
  funext i
  obtain ⟨k, rfl⟩ := hn
  have hi := i.2
  rw [Pi.neg_apply, pairConj_apply, pairI_apply, pairI_apply]
  rcases Nat.even_or_odd (i : ℕ) with h | h
  · have h1 : (i : ℕ) + 1 < k + k := by
      obtain ⟨j, hj⟩ := h
      omega
    rw [if_pos h, if_pos h, dif_pos h1, dif_pos h1, pairConj_apply, h.neg_one_pow, pow_succ,
      h.neg_one_pow]
    ring
  · have h1 : Even ((i : ℕ) - 1) := by
      obtain ⟨j, hj⟩ := h
      exact ⟨j, by omega⟩
    rw [if_neg (Nat.not_even_iff_odd.2 h), if_neg (Nat.not_even_iff_odd.2 h), pairConj_apply,
      h.neg_one_pow, h1.neg_one_pow]
    ring

private theorem det_pairConj (k : ℕ) : LinearMap.det (pairConj (k + k)).toLinearMap = (-1) ^ k := by
  have h1 : (pairConj (k + k)).toLinearMap =
      Matrix.toLin' (Matrix.diagonal fun i : Fin (k + k) => (-1 : ℝ) ^ (i : ℕ)) := by
    refine LinearMap.ext fun y => funext fun i => ?_
    rw [Matrix.toLin'_apply, Matrix.mulVec_diagonal]
    rfl
  rw [h1, LinearMap.det_toLin', Matrix.det_diagonal, Finset.prod_pow_eq_pow_sum,
    Fin.sum_univ_eq_sum_range (fun i => i), Finset.sum_range_id]
  obtain rfl | k := k
  · simp
  · have h2 : (k + 1 + (k + 1)) * (k + 1 + (k + 1) - 1) / 2 = (2 * k + 1) * (k + 1) :=
      Nat.div_eq_of_eq_mul_left two_pos (by
        rw [show k + 1 + (k + 1) - 1 = 2 * k + 1 by omega]
        ring)
    rw [h2, pow_mul, Odd.neg_one_pow ⟨k, rfl⟩]

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

private theorem relSign_id_pairConj (k : ℕ) : relSign (.id ℝ (E × (Fin (k + k) → ℝ)))
    ((ContinuousLinearMap.id ℝ E).prodMap (pairConj (k + k))) = (-1) ^ k := by
  have h1 : .id ℝ (E × (Fin (k + k) → ℝ)) =
    (ContinuousLinearMap.id ℝ E).prodMap (.id ℝ (Fin (k + k) → ℝ)) := rfl
  have h2 := isInvertible_id E
  rw [h1, relSign_prodMap h2 h2 (by rw [sub_self]; exact zero_mem _) (isInvertible_id _)
    (isInvertible_pairConj _) (mem_approximable_of_finiteDimensional _ (.inl inferInstance)),
    relSign_self, one_mul, relSign_id_eq (isInvertible_pairConj _), det_pairConj]
  rcases Nat.even_or_odd k with h | h <;> simp [h.neg_one_pow]

private theorem prodMap_pairConj_sub_mem (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) : (ContinuousLinearMap.id ℝ E).prodMap (pairConj n) - .id ℝ _ ∈ approximable _ _ := by
  have h1 := prodMap_mem_approximable (zero_mem (approximable E E))
    (mem_approximable_of_finiteDimensional (pairConj n - .id ℝ _) (.inl inferInstance))
  convert h1 using 1
  exact ContinuousLinearMap.ext fun x => Prod.ext (sub_self x.1) rfl

/-- Conjugate borders leave the operator and change the sign by `(-1) ^ (k + l)`. -/
theorem sign_pairConj {k l : ℕ} {S S' : E × (Fin (k + k) → ℝ) →L[ℝ] F × (Fin (l + l) → ℝ)}
    (hS : S.IsInvertible) (h : S' = (ContinuousLinearMap.id ℝ F).prodMap (pairConj (l + l)) ∘L S ∘L
      (ContinuousLinearMap.id ℝ E).prodMap (pairConj (k + k))) :
    S'.IsInvertible ∧ corner S' = corner S ∧ sign S S' = (-1) ^ (k + l) := by
  obtain ⟨A, hA⟩ : ∃ A, A = (ContinuousLinearMap.id ℝ F).prodMap (pairConj (l + l)) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = (ContinuousLinearMap.id ℝ E).prodMap (pairConj (k + k)) := ⟨_, rfl⟩
  have iA : A.IsInvertible := hA ▸ (isInvertible_id F).prodMap (isInvertible_pairConj _)
  have iB : B.IsInvertible := hB ▸ (isInvertible_id E).prodMap (isInvertible_pairConj _)
  have mA : A - .id ℝ _ ∈ approximable _ _ := hA ▸ prodMap_pairConj_sub_mem F _
  have mB : B - .id ℝ _ ∈ approximable _ _ := hB ▸ prodMap_pairConj_sub_mem E _
  rw [← hA, ← hB] at h
  have i₁ : (S ∘L B).IsInvertible := hS.comp iB
  have i₂ : S'.IsInvertible := h ▸ iA.comp i₁
  have m₁ : S ∘L B - S ∈ approximable _ _ := by
    have h1 := comp_mem_approximable S mB
    rwa [ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_id] at h1
  have m₂ : S' - S ∘L B ∈ approximable _ _ := by
    have h1 := mem_approximable_comp mA (S ∘L B)
    rwa [ContinuousLinearMap.sub_comp, ContinuousLinearMap.id_comp, ← h] at h1
  refine ⟨i₂, ?_, ?_⟩
  · have h1 (x : E) : B (x, 0) = (x, 0) := by
      rw [hB]
      exact Prod.ext rfl (map_zero (pairConj _))
    refine ContinuousLinearMap.ext fun x => ?_
    change (S' (x, 0)).1 = (S (x, 0)).1
    rw [h, hA]
    change (S (B (x, 0))).1 = _
    rw [h1]
  · rw [sign_eq_relSign hS i₂ (by simpa using add_mem m₂ m₁),
      ← relSign_mul_relSign hS i₁ i₂ m₁ m₂]
    have h1 := relSign_comp_left hS (.id ℝ _) B
    have h2 := relSign_comp_right (isInvertible_id _) iA mA i₁
    rw [ContinuousLinearMap.comp_id] at h1
    rw [ContinuousLinearMap.id_comp] at h2
    rw [h1, h, h2, hA, hB, relSign_id_pairConj, relSign_id_pairConj, pow_add]

variable [CompleteSpace E] [CompleteSpace F] {𝒟 : Set (E →L[ℝ] F)} {T : E →L[ℝ] F}

/-- **The complex signs for the opposite complex structures**, for operators with the index
`2 m`. -/
theorem IsOperatorClass.isMultiple_complexSigns_neg_of_index {J : E →L[ℝ] E} {J' : F →L[ℝ] F}
    (h : IsOperatorClass (hull 𝒟)) (hJ : J ∘L J = -.id ℝ E) (hJ' : J' ∘L J' = -.id ℝ F)
    (hc : ∀ T ∈ hull 𝒟, IsAlmostComplex J J' T) (hT : T ∈ hull 𝒟) {m : ℤ}
    (hm : T.toLinearMap.index = 2 * m) :
    IsMultiple m.negOnePow (hull 𝒟) (complexSigns J J') (complexSigns (-J) (-J')) := by
  obtain ⟨p, q, P, ⟨k, rfl⟩, ⟨l, rfl⟩, ⟨T₁, ⟨T₀, hT₀, h1⟩, h2⟩, i, hPJ⟩ :=
    h.exists_complexLinear hJ hJ' hc
  have hP : corner P ∈ hull 𝒟 := ⟨T₀, hT₀, by simpa using add_mem h2 h1⟩
  have hn : ∀ T ∈ hull 𝒟, IsAlmostComplex (-J) (-J') T := fun T hT => by
    have h3 : T ∘L (-J) - (-J') ∘L T = -(T ∘L J - J' ∘L T) := by
      rw [ContinuousLinearMap.comp_neg, ContinuousLinearMap.neg_comp, neg_sub_neg, neg_sub]
    rw [IsAlmostComplex, h3]
    exact neg_mem (hc T hT)
  have h3 := h.orients_complexSigns (neg_comp_neg hJ) (neg_comp_neg hJ') hn
  obtain ⟨c, -, h4⟩ := (h.orients_complexSigns hJ hJ' hc).exists_isMultiple h3 h
  -- the conjugate borders
  obtain ⟨S, hS⟩ : ∃ S, S = (ContinuousLinearMap.id ℝ F).prodMap (pairConj (l + l)) ∘L P ∘L
    (ContinuousLinearMap.id ℝ E).prodMap (pairConj (k + k)) := ⟨_, rfl⟩
  obtain ⟨iS, hSP, h5⟩ := sign_pairConj i hS
  have h6 : S ∘L (-J).prodMap (pairI (k + k)) = (-J').prodMap (pairI (l + l)) ∘L S := by
    refine ContinuousLinearMap.ext fun x => ?_
    have h7 (y : E × (Fin (k + k) → ℝ)) :
        S y = ((P (y.1, pairConj _ y.2)).1, pairConj _ (P (y.1, pairConj _ y.2)).2) := by
      rw [hS]
      rfl
    have h8 : P (-J x.1, -pairI _ (pairConj _ x.2)) =
        -(J' (P (x.1, pairConj _ x.2)).1, pairI _ (P (x.1, pairConj _ x.2)).2) :=
      (map_neg P (J x.1, pairI _ (pairConj _ x.2))).trans
        (congrArg Neg.neg (DFunLike.congr_fun hPJ (x.1, pairConj _ x.2)))
    change S (-J x.1, pairI _ x.2) = (-J' (S x).1, pairI _ (S x).2)
    rw [h7, h7, pairConj_pairI ⟨k, rfl⟩, h8]
    refine Prod.ext rfl ?_
    change pairConj _ (-pairI _ _) = _
    rw [map_neg, pairConj_pairI ⟨l, rfl⟩, neg_neg]
  have h7 := h3.mul_eq_sign hP (hSP ▸ hP) i iS
  rw [h5, complexSigns_eq_one (neg_comp_neg hJ) (neg_comp_neg hJ') ⟨k, rfl⟩ ⟨l, rfl⟩ h6 iS,
    mul_one, h4 P hP i, complexSigns_eq_one hJ hJ' ⟨k, rfl⟩ ⟨l, rfl⟩ hPJ i, mul_one] at h7
  have h8 := (h.isFredholm_index hP i hT).2
  rw [hm] at h8
  have h9 : (m.negOnePow : ℤ) = (-1) ^ (k + l) := by
    rcases Nat.even_or_odd (k + l) with h | h
    · rw [h.neg_one_pow, Int.negOnePow_even m (by grind), Units.val_one]
    · rw [h.neg_one_pow, Int.negOnePow_odd m (by grind), Units.val_neg, Units.val_one]
  exact h9 ▸ h7 ▸ h4

end Index

/-- **The ratio for the opposite complex structure**, for operators with the index `2 m`. -/
theorem IsPathRatio.neg_of_index {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {σ : ℝ} {R : PathOperator H} {J C : H →L[ℝ] H}
    {p q : unitInterval → H →L[ℝ] H} {τ : BorderFunction (SquarePaths H) (SquarePaths H)} {c : ℤ}
    (h : IsPathRatio σ R J C p q τ c)
    (hJ : IsComplexFor R J C) (hp : conjugateTerm J C (p 1) = p 1)
    (hq : conjugateTerm J C (q 1) = q 1) {S : PathOperator H} (hS : S ∈ greenHull σ R (p 0) (q 0))
    {m : ℤ} (hm : S.toLinearMap.index = 2 * m) :
    IsPathRatio σ R (-J) (-C) p q τ (m.negOnePow * c) := by
  obtain ⟨D, ς, hς, h0, h1⟩ := h
  have h2 := hς.isOperatorClass 1
  obtain ⟨k, l, U, hU, -⟩ := h2.exists_isInvertible
  have h3 := h2.isMultiple_complexSigns_neg_of_index (J := onUnknowns R J C)
    (J' := J.compLpL 2 volume) (ContinuousLinearMap.ext hJ.onUnknowns_onUnknowns)
      (ContinuousLinearMap.ext hJ.apply_apply)
        (fun T hT => IsComplexFor.isAlmostComplex hJ h2 hp hq hT) hU
          ((hς.index_eq hU hS).trans hm)
  have h4 (L : H →L[ℝ] H) : (-L).compLpL 2 volume =
      -(L.compLpL 2 volume : PathOperator H) := ContinuousLinearMap.ext (neg_compLpL L)
  have h5 : onUnknowns R (-J) (-C) = -onUnknowns R J C := by
    rw [onUnknowns, onUnknowns, h4, h4, ContinuousLinearMap.neg_comp, neg_add]
  refine ⟨D, ς, hς, h0, fun k l S hS i => ?_⟩
  have h6 : (m.negOnePow : ℤ) * m.negOnePow = 1 := by
    rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  rw [h1 S hS i, h4, h5, h3 S hS i]
  linear_combination -(c * complexSigns (onUnknowns R J C) (J.compLpL 2 volume) S) * h6

end FurtherProofs.InstantonKnot
