/-
The redshirts of a consequent gauge fixing are two paired families.
-/
import Canon.Lemmas.FurtherTheorems.BVBFVGluing.GluedCombination
import Canon.Lemmas.FurtherTheorems.BVBFVGluing.JoinedCard
import Canon.Lemmas.FurtherTheorems.BVBFVGluing.Redshirts
import Canon.Lemmas.FurtherTheorems.BVBFVGluing.SeamLines

/-!
# The redshirts of a consequent gauge fixing

The redshirts of a consequent gauge fixing are paired by the differential of the seam, orthogonal to
the residual fields of the glued manifold and as many as its rank.

## Main definitions

* `FurtherTheorems.BVBFVGluing.redshirtFst`, `FurtherTheorems.BVBFVGluing.redshirtSnd`: their coordinates.

## Main results

* `FurtherTheorems.BVBFVGluing.isPairedFamily_redshirts`

This file contains lemmas and auxiliary definitions only.
-/

open scoped Classical
open Module BVBFV FieldTheoryResults.BVBFV QuantisationTheory.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherTheorems.BVBFVGluing

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} {G : BoundaryGluing P₁ P₂ P}
  {g₁ : GaugeFixing P₁} {g₂ : GaugeFixing P₂} {g : GaugeFixing P} (c₁ : ResidualBases g₁)
  (c₂ : ResidualBases g₂) (c : ResidualBases g) (k : ConsequentGaugeFixing G g₁ g₂)

instance : Fintype k.Redshirt :=
  k.fintypeRedshirt

/-- The coordinates of the redshirts of the first piece, with a sign. -/
def redshirtFst (j : k.Redshirt) : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res → ℝ :=
  ((-1 : ℝ) ^ (n + k.deg j + 1)) • pairCoordinateA c₁ c₂ (k.redshirtA j) 0

/-- The coordinates of the redshirts of the second piece. -/
def redshirtSnd (j : k.Redshirt) : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res → ℝ :=
  pairCoordinateB c₁ c₂ 0 (k.redshirtB j)

variable {k} in
/-- The redshirts have degrees up to the dimension of the seam. -/
theorem deg_redshirt_le (j : k.Redshirt) : k.deg j ≤ n := by
  by_contra h
  have h1 := (k.dual j j).1 rfl
  rw [seamProduct_eq, G.classSeamPairing_eq_zero (by omega)] at h1
  exact zero_ne_one h1

/-- The degrees of the redshirts of the first piece. -/
theorem redshirtFst_eq_zero (j : k.Redshirt) (r : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res)
    (h : joinedDegree c₁ c₂ r ≠ k.deg j) : redshirtFst c₁ c₂ k j r = 0 := by
  rw [redshirtFst, Pi.smul_apply, pairCoordinateA_eq_zero c₁ c₂ _ _ h, smul_zero]

/-- The degrees of the redshirts of the second piece. -/
theorem redshirtSnd_eq_zero (j : k.Redshirt) (r : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res)
    (h : joinedDegree c₁ c₂ r ≠ k.deg j + 1) : redshirtSnd c₁ c₂ k j r = 0 :=
  pairCoordinateB_eq_zero c₁ c₂ _ _ (by
    have := deg_redshirt_le j
    have : joinedDegree c₁ c₂ r < n + 2 := by obtain ⟨i, -⟩ | ⟨i, -⟩ := r <;> exact i.isLt
    omega)

/-- The products of pairs of classes in coordinates. -/
theorem sum_pairCoordinate_mul {p q : ℕ} (a₁ : P₁.cohomologyA p) (a₂ : P₂.cohomologyA p)
    (b₁ : P₁.cohomologyB q) (b₂ : P₂.cohomologyB q) :
    ∑ r, pairCoordinateA c₁ c₂ a₁ a₂ r * pairCoordinateB c₁ c₂ b₁ b₂ r =
      classPairing P₁ p q b₁ a₁ + classPairing P₂ p q b₂ a₂ := by
  rw [Fintype.sum_sum_type, classPairing_eq_sum c₁, classPairing_eq_sum c₂]
  rfl

/-- The differential of the seam between coordinates of the two pieces. -/
theorem chiDifferential_inl_inr (r : c₁.gaugeData.Res) (s : c₂.gaugeData.Res) :
    chiDifferential G c₁ c₂ (Sum.inl r) (Sum.inr s) =
      (-1) ^ (n + c₁.gaugeData.deg r + 1) * QuantisationTheory.BVBFV.seamProduct G c₁ c₂ s r := by
  by_cases h : c₂.gaugeData.deg s = c₁.gaugeData.deg r + 1
  · exact if_pos h
  · refine (if_neg h).trans (mul_eq_zero_of_right _ ?_).symm
    have := s.1.isLt
    rw [seamProduct_eq_classSeamPairing, G.classSeamPairing_eq_zero fun e => h ?_]
    · rfl
    · change (s.1 : ℕ) = (r.1 : ℕ) + 1
      omega

/-- The differential of the seam pairs classes on the seam. -/
theorem sum_mul_chiDifferential_mul {p q : ℕ} (a : P₁.cohomologyA p) (b : P₂.cohomologyB q) :
    ∑ r, ∑ s, pairCoordinateA c₁ c₂ a 0 r * chiDifferential G c₁ c₂ r s *
      pairCoordinateB c₁ c₂ 0 b s = (-1) ^ (n + p + 1) * G.classSeamPairing p q b a := by
  have hA : ∀ r, pairCoordinateA c₁ c₂ a 0 (Sum.inr r) = 0 := fun r => map_zero _
  have hB : ∀ r, pairCoordinateB c₁ c₂ 0 b (Sum.inl r) = 0 := fun r => by
    show classPairing P₁ _ _ 0 _ = 0
    rw [map_zero, LinearMap.zero_apply]
  simp only [Fintype.sum_sum_type, hA, hB, mul_zero, zero_mul, Finset.sum_const_zero, zero_add,
    add_zero]
  rw [classSeamPairing_eq_sum G c₁ c₂, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  show coordinateA c₁ a r * _ * coordinateB c₂ b s = _
  by_cases hr : c₁.gaugeData.deg r = p
  · rw [chiDifferential_inl_inr, hr]
    ring
  · rw [coordinateA_eq_zero c₁ a hr]
    ring

/-- **The differential of the seam pairs the redshirts.** -/
theorem sum_redshirtFst_mul_redshirtSnd (i j : k.Redshirt) :
    ∑ r, ∑ s, redshirtFst c₁ c₂ k i r * chiDifferential G c₁ c₂ r s * redshirtSnd c₁ c₂ k j s =
      if i = j then 1 else 0 := by
  have h := sum_mul_chiDifferential_mul (G := G) c₁ c₂ (k.redshirtA i) (k.redshirtB j)
  simp only [redshirtFst, redshirtSnd, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
    at h ⊢
  rw [h, ← mul_assoc, ← pow_add, Even.neg_one_pow ⟨_, rfl⟩, one_mul, ← seamProduct_eq G g₁ g₂]
  by_cases hij : i = j
  · subst hij
    rw [(k.dual i i).1 rfl, if_pos rfl]
  · rw [(k.dual j i).2 (Ne.symm hij), if_neg hij]

/-- **There are as many redshirts as the rank of the differential of the seam.** -/
theorem rank_chiDifferential :
    (Matrix.of (chiDifferential G c₁ c₂)).rank = Fintype.card k.Redshirt := by
  refine le_antisymm ?_ ?_
  · let L : Matrix (c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) k.Redshirt ℝ := Matrix.of fun r j =>
      Sum.elim (fun r => (-1) ^ (n + c₁.gaugeData.deg r + 1) *
        G.classSeamPairing r.1 _ (k.redshirtB j) (c₁.basisA r.1 r.2)) (fun _ => 0) r
    let R : Matrix k.Redshirt (c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) ℝ := Matrix.of fun j s =>
      Sum.elim (fun _ => 0) (fun s =>
        G.classSeamPairing _ _ (c₂.basisB s.1 s.2) (k.redshirtA j)) s
    have h : Matrix.of (chiDifferential G c₁ c₂) = L * R := by
      ext r s
      rw [Matrix.mul_apply]
      obtain r | r := r <;> obtain s | s := s
      · exact (Finset.sum_eq_zero fun j _ => mul_zero _).symm
      · refine (chiDifferential_inl_inr c₁ c₂ r s).trans ?_
        rw [seamProduct_eq_classSeamPairing, ← seamProduct_eq G g₁ g₂,
          k.complete, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [seamProduct_eq, seamProduct_eq]
        show _ = ((-1) ^ (n + c₁.gaugeData.deg r + 1) *
          G.classSeamPairing r.1 _ (k.redshirtB j) (c₁.basisA r.1 r.2)) *
            G.classSeamPairing _ _ (c₂.basisB s.1 s.2) (k.redshirtA j)
        ring
      · exact (Finset.sum_eq_zero fun j _ => mul_zero _).symm
      · exact (Finset.sum_eq_zero fun j _ => zero_mul _).symm
    rw [h]
    exact (Matrix.rank_mul_le_left L R).trans (Matrix.rank_le_card_width L)
  · have h : Matrix.of (redshirtFst c₁ c₂ k) * Matrix.of (chiDifferential G c₁ c₂) *
        (Matrix.of (redshirtSnd c₁ c₂ k)).transpose = 1 := by
      ext i j
      rw [Matrix.mul_apply, Matrix.one_apply, ← sum_redshirtFst_mul_redshirtSnd c₁ c₂ k i j,
        Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Matrix.mul_apply, Finset.sum_mul]
      rfl
    rw [← Matrix.rank_one (R := ℝ) (n := k.Redshirt), ← h]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

/-- **The redshirts are two paired families** that complement the residual fields of the glued
manifold. -/
theorem isPairedFamily_redshirts :
    IsPairedFamily (joinedDegree c₁ c₂) (chiDifferential G c₁ c₂)
      (identificationRow c₁ c₂ c k.toPieces) k.deg (redshirtFst c₁ c₂ k) (redshirtSnd c₁ c₂ k) where
  fst_eq_zero := redshirtFst_eq_zero c₁ c₂ k
  snd_eq_zero := redshirtSnd_eq_zero c₁ c₂ k
  dual := sum_redshirtFst_mul_redshirtSnd c₁ c₂ k
  isotropic i j := by
    simp only [redshirtFst, redshirtSnd, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum,
      sum_pairCoordinate_mul, map_zero, LinearMap.zero_apply, add_zero, mul_zero]
  fst_orthogonal t j := by
    have h := k.orthogonalB j _ (c.basisB t.1 t.2)
    rw [wedgeIntegral_rep] at h
    simp only [identificationRow_false, redshirtFst, Pi.smul_apply, smul_eq_mul,
      mul_comm (pairCoordinateB _ _ _ _ _), mul_assoc, ← Finset.mul_sum, sum_pairCoordinate_mul,
      map_zero, add_zero]
    exact mul_eq_zero_of_right _ h
  snd_orthogonal t j := by
    have h := k.orthogonalA j _ (c.basisA t.1 t.2)
    rw [wedgeIntegral_rep] at h
    simp only [identificationRow_true, redshirtSnd, sum_pairCoordinate_mul, map_zero,
      LinearMap.zero_apply, zero_add]
    exact h
  card := by rw [← rank_chiDifferential c₁ c₂ k, card_joined_eq G c₁ c₂ c]

end FurtherTheorems.BVBFVGluing
