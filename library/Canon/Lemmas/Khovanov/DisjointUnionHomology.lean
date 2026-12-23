/-
The total Khovanov homology of a disjoint union of codes.
-/
import Canon.Khovanov.Homology
import Canon.Lemmas.Homology.MatrixKunneth
import Canon.Lemmas.Khovanov.DisjointUnion
import Canon.Lemmas.Khovanov.Incidence
import Mathlib.Tactic.LinearCombination

/-!
# The homology of a disjoint union of codes

The signs of the edges of the cube of a disjoint union differ from the Koszul signs of the tensor
product of the cubes of the parts by a sign at every state: the number of pairs of crossings with
the 1-smoothing whose order is not that of their parts.  With this change of basis the Künneth
formula applies.

## Main results

* `Diagram.PD.Decomposition.finrank_homology_differential`: over a field the total dimension of
  Khovanov homology of a disjoint union is the product of those of the parts.
-/

namespace Diagram

namespace PD

namespace Decomposition

open KhovanovB Finset Matrix

variable {n : ℕ} {D : PD} {Dc : Fin n → PD} (E : D.Decomposition Dc)

/-- The part of a crossing. -/
noncomputable def part (c : D.Crossing) : Fin n := ((Equiv.ofBijective _ E.bijective).symm c).1

/-- The part of a crossing of a part. -/
theorem part_crossing (i : Fin n) (q : (Dc i).Crossing) : E.part (E.crossing i q) = i := by
  have h : (Equiv.ofBijective _ E.bijective).symm (E.crossing i q) = ⟨i, q⟩ :=
    (Equiv.symm_apply_eq _).2 rfl
  exact congrArg Sigma.fst h

/-- The sign of a state: the parity of the pairs of crossings with the 1-smoothing that are
ordered against the order of their parts. -/
noncomputable def stateSign (s : D.State) : ℤ :=
  (-1) ^ (univ.filter fun kl : D.Crossing × D.Crossing =>
    kl.1 < kl.2 ∧ s kl.1 = true ∧ s kl.2 = true ∧ E.part kl.2 < E.part kl.1).card

/-- The sign of a state squares to one. -/
theorem stateSign_mul_self (s : D.State) : E.stateSign s * E.stateSign s = 1 := by
  rw [stateSign, ← mul_pow, neg_one_mul, neg_neg, one_pow]

/-- The crossings of earlier parts with the 1-smoothing are counted part by part. -/
theorem card_part_lt (s : D.State) (i : Fin n) :
    (univ.filter fun k => E.part k < i ∧ s k = true).card =
      ∑ j ∈ Finset.Iio i, (univ.filter fun r => s (E.crossing j r) = true).card := by
  rw [← Finset.card_sigma]
  refine (Finset.card_bij (fun z _ => E.crossing z.1 z.2) (fun z hz => ?_)
    (fun z _ z' _ h => E.bijective.1 h) fun k hk => ?_).symm
  · simp only [mem_sigma, Finset.mem_Iio, mem_filter, mem_univ, true_and] at hz
    simp [E.part_crossing, hz.1, hz.2]
  · obtain ⟨⟨j, r⟩, rfl⟩ := E.bijective.2 k
    simp only [mem_filter, mem_univ, true_and, E.part_crossing] at hk
    exact ⟨⟨j, r⟩, by simp [hk.1, hk.2], rfl⟩

/-- The crossings of a part with the 1-smoothing before one of them. -/
theorem card_part_eq (s : D.State) (i : Fin n) (q : (Dc i).Crossing) :
    (univ.filter fun k => k < E.crossing i q ∧ E.part k = i ∧ s k = true).card =
      (univ.filter fun r => r < q ∧ s (E.crossing i r) = true).card := by
  refine (Finset.card_bij (fun r _ => E.crossing i r) (fun r hr => ?_)
    (fun r _ r' _ h => (E.strictMono i).injective h) fun k hk => ?_).symm
  · simp only [mem_filter, mem_univ, true_and] at hr ⊢
    exact ⟨E.strictMono i hr.1, E.part_crossing i r, hr.2⟩
  · obtain ⟨⟨j, r⟩, rfl⟩ := E.bijective.2 k
    simp only [mem_filter, mem_univ, true_and, E.part_crossing] at hk
    obtain ⟨h1, rfl, h3⟩ := hk
    exact ⟨r, by simp [(E.strictMono j).lt_iff_lt.1 h1, h3], rfl⟩

/-- **The signs of the edges.**  Changed by the signs of the states at its two ends, the sign of an
edge in a part is its sign in the part times the parities of the heights of the earlier parts. -/
theorem edgeSign_mul_stateSign (s : D.State) (i : Fin n) (q : (Dc i).Crossing)
    (hs : s (E.crossing i q) = false) :
    KhovanovB.edgeSign s (E.crossing i q) * (E.stateSign s *
        E.stateSign (Function.update s (E.crossing i q) true)) =
      (∏ j ∈ Finset.Iio i, (-1) ^ (univ.filter fun r => s (E.crossing j r) = true).card) *
        KhovanovB.edgeSign (fun r => s (E.crossing i r)) q := by
  set c := E.crossing i q with hc
  have hpc : E.part c = i := E.part_crossing i q
  set P := univ.filter fun kl : D.Crossing × D.Crossing =>
    kl.1 < kl.2 ∧ s kl.1 = true ∧ s kl.2 = true ∧ E.part kl.2 < E.part kl.1 with hP
  set A := univ.filter fun k => k < c ∧ s k = true ∧ i < E.part k with hA
  set B := univ.filter fun l => c < l ∧ s l = true ∧ E.part l < i with hB
  set L := univ.filter fun k => k < c ∧ s k = true ∧ E.part k < i with hL
  set I := univ.filter fun k => k < c ∧ E.part k = i ∧ s k = true with hI
  -- the pairs after the change
  have hP' : (univ.filter fun kl : D.Crossing × D.Crossing => kl.1 < kl.2 ∧
      Function.update s c true kl.1 = true ∧ Function.update s c true kl.2 = true ∧
        E.part kl.2 < E.part kl.1).card = P.card + A.card + B.card := by
    have h : (univ.filter fun kl : D.Crossing × D.Crossing => kl.1 < kl.2 ∧
        Function.update s c true kl.1 = true ∧ Function.update s c true kl.2 = true ∧
          E.part kl.2 < E.part kl.1) =
        (P ∪ A.image fun k => (k, c)) ∪ B.image fun l => (c, l) := by
      ext ⟨k, l⟩
      simp only [hP, hA, hB, mem_union, mem_image, mem_filter, mem_univ, true_and,
        Prod.mk.injEq, Function.update_apply]
      by_cases hk : k = c <;> by_cases hl : l = c
      · simp [hk, hl, hs, hpc]
      · simp [hk, hl, hs, hpc, Ne.symm hl]
      · simp [hk, hl, hs, hpc, Ne.symm hk]
      · simp [hk, hl, Ne.symm hk, Ne.symm hl]
    rw [h, card_union_of_disjoint, card_union_of_disjoint,
      card_image_of_injective _ (fun a b h => (Prod.mk.injEq _ _ _ _ ▸ h).1),
      card_image_of_injective _ (fun a b h => (Prod.mk.injEq _ _ _ _ ▸ h).2)]
    · rw [disjoint_left]
      intro kl h1 h2
      obtain ⟨k, -, rfl⟩ := mem_image.1 h2
      simp [hP, hs] at h1
    · rw [disjoint_left]
      intro kl h1 h2
      obtain ⟨l, -, rfl⟩ := mem_image.1 h2
      rcases mem_union.1 h1 with h1 | h1
      · simp [hP, hs] at h1
      · obtain ⟨k, hk, hkl⟩ := mem_image.1 h1
        rw [Prod.mk.injEq] at hkl
        simp [hA, hkl.1] at hk
  -- the crossings before the edge, and those of the earlier parts
  have hbefore : (univ.filter fun k => k < c ∧ s k = true).card = L.card + I.card + A.card := by
    simp only [hL, hI, hA, card_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rcases lt_trichotomy (E.part k) i with h | h | h
    · simp [h, h.ne, h.not_gt]
    · simp [h]
    · simp [h, h.ne', h.not_gt]
  have hearlier : (univ.filter fun k => E.part k < i ∧ s k = true).card = L.card + B.card := by
    simp only [hL, hB, card_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rcases lt_trichotomy k c with h | rfl | h
    · simp [h, h.not_gt, and_comm]
    · simp [hs]
    · simp [h, h.not_gt, and_comm]
  have h1 := E.card_part_eq s i q
  have h2 := E.card_part_lt s i
  rw [← hc, ← hI] at h1
  rw [KhovanovB.edgeSign, KhovanovB.edgeSign, stateSign, stateSign, hP', ← hP, ← h1,
    Finset.prod_pow_eq_pow_sum, ← h2, hearlier, hbefore]
  simp only [pow_add]
  have hsq : ∀ N : ℕ, ((-1 : ℤ) ^ N) * (-1) ^ N = 1 := fun N => by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  linear_combination ((-1 : ℤ) ^ L.card * (-1) ^ I.card * (-1) ^ B.card) *
    (((-1 : ℤ) ^ A.card * (-1) ^ A.card) * hsq P.card + hsq A.card)

include E in
/-- **The Künneth formula for a disjoint union.**  Over a field the total dimension of the
Khovanov homology of a disjoint union of planar codes is the product of those of the parts. -/
theorem finrank_homology_differential (K : Type*) [Field K] (hDc : ∀ i, (Dc i).IsPlanar) :
    Module.finrank K (LinearMap.ker (differential K D) ⧸
        (LinearMap.range (differential K D)).submoduleOf (LinearMap.ker (differential K D))) =
      ∏ i, Module.finrank K (LinearMap.ker (differential K (Dc i)) ⧸
        (LinearMap.range (differential K (Dc i))).submoduleOf
          (LinearMap.ker (differential K (Dc i)))) := by
  classical
  let A : ∀ i, Matrix (EnhancedState (Dc i)) (EnhancedState (Dc i)) K := fun i =>
    Matrix.of fun x y => ((∑ q, KhovanovB.edgeSign x.state q *
      edgeIncidence mulCoeff comulCoeff (Dc i) q x y : ℤ) : K)
  let σ : ∀ i, EnhancedState (Dc i) → K := fun i x =>
    (-1) ^ (univ.filter fun r => x.state r = true).card
  let M : Matrix (∀ i, EnhancedState (Dc i)) (∀ i, EnhancedState (Dc i)) K :=
    Matrix.of fun x y => ∑ i, (∏ j ∈ Finset.Iio i, σ j (x j)) *
      if (∀ j, j ≠ i → x j = y j) then A i (x i) (y i) else 0
  have hA : ∀ i, A i * A i = 0 := fun i => Matrix.ext fun x z => by
    have h := congrArg (Int.cast : ℤ → K) (incidence_comp_self (hDc i) x z)
    push_cast at h
    rw [Matrix.mul_apply, Matrix.zero_apply]
    exact h
  have hσA : ∀ i x y, A i x y ≠ 0 → σ i y = -σ i x := by
    intro i x y h
    obtain ⟨q, hq⟩ : ∃ q, edgeIncidence mulCoeff comulCoeff (Dc i) q x y ≠ 0 :=
      not_forall.1 fun h0 => h (by simp [A, h0])
    obtain ⟨h1, h2, -, -⟩ := of_not_not fun hn => hq (if_neg hn)
    have hins : (univ.filter fun r => y.state r = true) =
        insert q (univ.filter fun r => x.state r = true) := by
      ext r
      by_cases hr : r = q <;> simp [h2, hr]
    show ((-1 : K)) ^ _ = -(-1) ^ _
    rw [hins, card_insert_of_notMem (by simp [h1]), pow_succ, mul_neg_one]
  obtain ⟨hMM, hM⟩ := MatrixKunneth.finrank_homology_pi A σ hA
    (fun i x => by rw [← mul_pow, neg_one_mul, neg_neg, one_pow]) hσA M fun _ _ => rfl
  let U : Matrix (EnhancedState D) (EnhancedState D) K :=
    diagonal fun x => (E.stateSign x.state : K)
  have hUU : U * U = 1 := by
    rw [diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg _ (funext fun x => by rw [← Int.cast_mul, E.stateSign_mul_self, Int.cast_one])
  -- the matrix of the differential, after the change of signs, is the product matrix
  have hconj : differential K D =
      (U * M.submatrix E.enhancedEquiv E.enhancedEquiv * U).vecMulLinear := by
    refine congrArg Matrix.vecMulLinear (Matrix.ext fun x y => ?_)
    rw [mul_diagonal, diagonal_mul, submatrix_apply, Matrix.of_apply]
    simp only [M, A, Matrix.of_apply]
    rw [← (Equiv.ofBijective _ E.bijective).sum_comp, Fintype.sum_sigma, Int.cast_sum,
      Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    show _ = _ * (_ * if ∀ j, j ≠ i → E.parts x j = E.parts y j then _ else (0 : K)) * _
    simp only [Equiv.ofBijective_apply, E.edgeIncidence_eq,
      show ∀ z, E.enhancedEquiv z = E.parts z from fun _ => rfl]
    by_cases hj : ∀ j, j ≠ i → E.parts x j = E.parts y j
    · simp only [if_pos hj]
      push_cast
      simp only [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun q _ => ?_
      by_cases hz : edgeIncidence mulCoeff comulCoeff (Dc i) q (E.parts x i) (E.parts y i) = 0
      · simp [hz]
      · obtain ⟨h1, h2, -, -⟩ : x.state (E.crossing i q) = false ∧
            y.state = Function.update x.state (E.crossing i q) true ∧ _ ∧ _ :=
          of_not_not fun hn => hz (by
            have h := E.edgeIncidence_eq mulCoeff comulCoeff i q x y
            rw [if_pos hj] at h
            rw [← h]
            exact if_neg hn)
        have h := congrArg (Int.cast : ℤ → K) (E.edgeSign_mul_stateSign x.state i q h1)
        rw [← h2] at h
        push_cast at h
        have hu : ((E.stateSign x.state : K) * E.stateSign x.state) *
            ((E.stateSign y.state : K) * E.stateSign y.state) = 1 := by
          rw [← Int.cast_mul, ← Int.cast_mul, E.stateSign_mul_self, E.stateSign_mul_self]
          simp
        show _ = _ * ((∏ j ∈ Finset.Iio i,
          (-1 : K) ^ (univ.filter fun r => x.state (E.crossing j r) = true).card) *
            ((KhovanovB.edgeSign (fun r => x.state (E.crossing i r)) q : K) * _)) * _
        linear_combination ((edgeIncidence mulCoeff comulCoeff (Dc i) q (E.parts x i)
          (E.parts y i) : K) * (E.stateSign x.state * E.stateSign y.state)) * h -
          ((KhovanovB.edgeSign x.state (E.crossing i q) : K) * edgeIncidence mulCoeff comulCoeff
            (Dc i) q (E.parts x i) (E.parts y i)) * hu
    · simp [hj]
  obtain ⟨h, i, p, k, hi, hp, hip, hk⟩ := MatrixKunneth.exists_contraction
    (M.submatrix E.enhancedEquiv E.enhancedEquiv) (by rw [submatrix_mul_equiv, hMM]; simp)
  set M' := M.submatrix E.enhancedEquiv E.enhancedEquiv with hM'
  have key : ∀ {α β : Type} [Fintype α] (X : Matrix α (EnhancedState D) K)
      (Y : Matrix (EnhancedState D) β K), X * U * (U * Y) = X * Y := fun X Y => by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc U, hUU, Matrix.one_mul]
  rw [hconj, MatrixKunneth.finrank_homology_of_contraction (U * M' * U) (i * U) (U * p)
    (U * k * U)]
  · refine Eq.trans ?_ hM
    rw [← MatrixKunneth.finrank_homology_submatrix E.enhancedEquiv M hMM, ← hM',
      MatrixKunneth.finrank_homology_of_contraction M' i p k hi hp hip hk]
  · rw [Matrix.mul_assoc U M', key, ← Matrix.mul_assoc, hi, Matrix.zero_mul]
  · rw [key, Matrix.mul_assoc, hp, Matrix.mul_zero]
  · rw [key, hip]
  · have e1 : U * M' * U * (U * k * U) = U * (M' * k) * U := by
      rw [Matrix.mul_assoc U k, key]; simp only [Matrix.mul_assoc]
    have e2 : U * k * U * (U * M' * U) = U * (k * M') * U := by
      rw [Matrix.mul_assoc U M', key]; simp only [Matrix.mul_assoc]
    have e3 : U * p * (i * U) = U * (p * i) * U := by simp only [Matrix.mul_assoc]
    rw [e1, e2, e3, hk]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hUU]

end Decomposition

end PD

end Diagram
