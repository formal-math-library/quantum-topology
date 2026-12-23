/-
The contraction of the lines of two families of residual fields that a seam pairs.
-/
import Canon.Lemmas.FurtherTheorems.BVBFVGluing.SeamLines
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.JoinedAverage
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.SeamAction
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Reduced.Kernel

/-!
# The contraction of the lines of a seam

For two families of residual fields of the pieces that the seam pairs, the form of the seam on
their lines is a signed matching.  The contraction with its inverse is made of the products of the
two families.

## Main results

* `FurtherTheorems.BVBFVGluing.seamMatrix_false_true`: the form of the seam in coordinates.
* `FurtherTheorems.BVBFVGluing.lineTensor_pairedLine`: the contraction.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Classical
open BVBFV FieldTheoryResults.BVBFV QuantisationTheory.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherTheorems.BVBFVGluing

variable {n : ℕ} {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P)
  {gf₁ : GaugeFixing P₁} {gf₂ : GaugeFixing P₂} (c₁ : ResidualBases gf₁) (c₂ : ResidualBases gf₂)
  {ι : Type}

/-- The form of the seam on a `B`-coordinate and an `A`-coordinate. -/
theorem seamMatrix_false_true (i j : ι) (r s : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) :
    seamMatrix G c₁ c₂ (false, i, r) (true, j, s) =
      if i = j then actionSign n (joinedDegree c₁ c₂ s) * chiDifferential G c₁ c₂ s r else 0 := by
  simp only [seamMatrix, BoundaryGluing.seamBilin_apply]
  refine if_congr Iff.rfl ?_ rfl
  rcases r with r | r <;> rcases s with s | s
  case inr.inl =>
    rw [seamLinear_pairVector_eq_zero G c₁ c₂ (true, Sum.inl s) _ fun _ _ h => by simp at h,
      seamLinear_pairVector G c₁ c₂ r s, mul_zero, add_zero]
    rfl
  all_goals
    rw [seamLinear_pairVector_eq_zero G c₁ c₂ _ _ fun _ _ h => by simp at h,
      seamLinear_pairVector_eq_zero G c₁ c₂ _ _ fun _ _ h => by simp at h]
    simp [chiDifferential]

variable {J : Type} [Fintype J] {p : J → ℕ}
  {u v : J → c₁.gaugeData.Res ⊕ c₂.gaugeData.Res → ℝ}

/-- The sign of the form of the seam on a line and its partner. -/
def lineSign (n : ℕ) (p : J → ℕ) : Bool × ι × J → ℝ
  | (false, _, j) => actionSign n (p j)
  | (true, _, j) => (-1) ^ (p j + 1) * actionSign n (p j)

omit [Fintype J] in
theorem lineSign_mul_self (l : Bool × ι × J) : lineSign n p l * lineSign n p l = 1 := by
  obtain ⟨_ | _, i, j⟩ := l
  · exact actionSign_mul_self _ _
  · simp only [lineSign]
    rw [mul_mul_mul_comm, actionSign_mul_self, mul_one, ← pow_add, Even.neg_one_pow ⟨_, rfl⟩]

variable [Fintype ι]

omit [Fintype J] in
/-- **The form of the seam matches the lines in pairs.** -/
theorem seamMatrix_pairedLine (hu : ∀ j r, joinedDegree c₁ c₂ r ≠ p j → u j r = 0)
    (hv : ∀ j r, joinedDegree c₁ c₂ r ≠ p j + 1 → v j r = 0)
    (hdual : ∀ i j, ∑ r, ∑ s, u i r * chiDifferential G c₁ c₂ r s * v j s = if i = j then 1 else 0)
    (l l' : Bool × ι × J) :
    ∑ y, ∑ y', pairedLine u v l y * pairedLine u v l' y' * seamMatrix G c₁ c₂ y y' =
      if l' = (!l.1, l.2) then lineSign n p l else 0 := by
  have hsame : ∀ (k : Bool) (i i' : ι) (a b : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res → ℝ),
      ∑ y, ∑ y', componentVector k i a y * componentVector k i' b y' * seamMatrix G c₁ c₂ y y' =
        0 := fun k i i' a b => Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun y' _ => by
    by_cases h : y.1 = y'.1
    · rw [GluedState.seamMatrix_eq_zero_of_kind G c₁ c₂ h, mul_zero]
    · by_cases hy : y.1 = k
      · rw [componentVector_apply k i', if_neg fun h' => h (hy.trans h'.1.symm), mul_zero,
          zero_mul]
      · rw [componentVector_apply k i, if_neg fun h' => hy h'.1, zero_mul, zero_mul]
  have hval : ∀ (i i' : ι) (j j' : J), ∑ y, ∑ y', componentVector false i (v j) y *
      componentVector true i' (u j') y' * seamMatrix G c₁ c₂ y y' =
        if i = i' ∧ j = j' then actionSign n (p j) else 0 := fun i i' j j' => by
    simp only [mul_assoc, ← Finset.mul_sum, sum_componentVector_mul, seamMatrix_false_true]
    by_cases hi : i = i'
    · subst hi
      simp only [if_true, true_and, Finset.mul_sum]
      rw [show (if j = j' then actionSign n (p j) else 0) =
        actionSign n (p j') * if j' = j then 1 else 0 by
          by_cases hj : j = j' <;> simp [hj, eq_comm], ← hdual, Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      by_cases hs : joinedDegree c₁ c₂ s = p j'
      · rw [hs]; ring
      · rw [hu j' s hs]; ring
    · simp [hi]
  have hdeg : ∀ (k : Bool) (i : ι) {q : ℕ} {a : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res → ℝ},
      (∀ r, joinedDegree c₁ c₂ r ≠ q → a r = 0) → ∀ y, componentVector k i a y ≠ 0 →
        coordinateDegree (joinedDegree c₁ c₂) y = if k then 1 - (q : ℤ) else (q : ℤ) - 2 :=
    fun k i q a ha y hy => by_contra fun h => hy (componentVector_eq_zero_of_degree k i ha y h)
  have hval' : ∀ (i i' : ι) (j j' : J), ∑ y, ∑ y', componentVector true i (u j) y *
      componentVector false i' (v j') y' * seamMatrix G c₁ c₂ y y' =
        if i = i' ∧ j = j' then (-1) ^ (p j + 1) * actionSign n (p j) else 0 := fun i i' j j' => by
    have hswap : ∑ y, ∑ y', componentVector true i (u j) y * componentVector false i' (v j') y' *
        seamMatrix G c₁ c₂ y y' = koszulSign ℝ (1 - (p j : ℤ)) ((p j' : ℤ) + 1 - 2) *
          ∑ y, ∑ y', componentVector false i' (v j') y * componentVector true i (u j) y' *
            seamMatrix G c₁ c₂ y y' := by
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y' _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hy : componentVector true i (u j) y = 0
      · simp [hy]
      by_cases hy' : componentVector false i' (v j') y' = 0
      · simp [hy']
      rw [seamMatrix_symm G c₁ c₂ y y',
        show coordinateDegree (Sum.elim c₁.gaugeData.deg c₂.gaugeData.deg) y = 1 - (p j : ℤ) from
          hdeg true i (hu j) y hy,
        show coordinateDegree (Sum.elim c₁.gaugeData.deg c₂.gaugeData.deg) y' =
          (p j' : ℤ) + 1 - 2 by simpa using hdeg false i' (hv j') y' hy']
      ring
    rw [hswap, hval]
    by_cases h : i = i' ∧ j = j'
    · obtain ⟨rfl, rfl⟩ := h
      rw [if_pos ⟨rfl, rfl⟩, if_pos ⟨rfl, rfl⟩]
      refine congrArg (· * _) ?_
      rw [koszulSign, ← Int.cast_negOnePow_natCast, Int.cast_inj, Units.val_inj,
        Int.negOnePow_eq_iff]
      obtain ⟨k, hk⟩ := Int.even_mul_succ_self (p j : ℤ)
      refine ⟨(p j : ℤ) - k - 1, ?_⟩
      push_cast
      linear_combination -hk
    · rw [if_neg h, if_neg fun e => h ⟨e.1.symm, e.2.symm⟩, mul_zero]
  rcases l with ⟨_ | _, i, j⟩ <;> rcases l' with ⟨_ | _, i', j'⟩
  · exact (hsame false i i' _ _).trans (if_neg (by simp)).symm
  · refine (hval i i' j j').trans (if_congr ?_ rfl rfl)
    simp [eq_comm]
  · refine (hval' i i' j j').trans (if_congr ?_ rfl rfl)
    simp [eq_comm]
  · exact (hsame true i i' _ _).trans (if_neg (by simp)).symm

/-- The lines, numbered. -/
def lineEquiv (ι J : Type) [Fintype ι] [Fintype J] :
    Fin (Fintype.card (Bool × ι × J)) ≃ Bool × ι × J :=
  (Fintype.equivFin _).symm

/-- The form of the seam on the lines. -/
def pairedForm (ι : Type) [Fintype ι] (n : ℕ) (p : J → ℕ) :
    Matrix (Fin (Fintype.card (Bool × ι × J))) (Fin (Fintype.card (Bool × ι × J))) ℝ :=
  Matrix.of fun r s => if lineEquiv ι J s = (!(lineEquiv ι J r).1, (lineEquiv ι J r).2) then
    lineSign n p (lineEquiv ι J r) else 0

/-- The form on the lines times its transpose up to signs is the identity. -/
theorem pairedForm_mul (n : ℕ) (p : J → ℕ) :
    pairedForm ι n p * Matrix.of (fun r s =>
      if lineEquiv ι J s = (!(lineEquiv ι J r).1, (lineEquiv ι J r).2) then
        lineSign n p (lineEquiv ι J s) else 0) = 1 := by
  ext r t
  simp only [Matrix.mul_apply, pairedForm, Matrix.of_apply]
  rw [Finset.sum_eq_single ((lineEquiv ι J).symm (!(lineEquiv ι J r).1, (lineEquiv ι J r).2))
    (fun s _ hs => by rw [if_neg fun e => hs (by rw [← e, Equiv.symm_apply_apply]), zero_mul])
    fun h => absurd (Finset.mem_univ _) h, Matrix.one_apply]
  simp only [Equiv.apply_symm_apply, if_true, Bool.not_not, Prod.mk.eta]
  by_cases h : r = t
  · subst h
    simp [lineSign_mul_self]
  · rw [if_neg h, if_neg fun e => h ((lineEquiv ι J).injective e.symm), mul_zero]

/-- **The contraction of the lines of a seam** is made of the products of the two families. -/
theorem lineTensor_pairedLine (y z : Bool × ι × (c₁.gaugeData.Res ⊕ c₂.gaugeData.Res)) :
    lineTensor c₁ c₂ (fun r => pairedLine u v (lineEquiv ι J r)) (pairedForm ι n p) y z =
      ∑ l : Bool × ι × J, lineSign n p (!l.1, l.2) * pairedLine u v l y *
        pairedLine u v (!l.1, l.2) z := by
  rw [lineTensor, Matrix.inv_eq_right_inv (pairedForm_mul n p)]
  refine Fintype.sum_equiv (lineEquiv ι J) _ _ fun r => ?_
  rw [Finset.sum_eq_single ((lineEquiv ι J).symm (!(lineEquiv ι J r).1, (lineEquiv ι J r).2))
    (fun s _ hs => by
      rw [Matrix.of_apply, if_neg fun e => hs (by rw [← e, Equiv.symm_apply_apply]), zero_mul,
        zero_mul])
    fun h => absurd (Finset.mem_univ _) h]
  simp

end FurtherTheorems.BVBFVGluing
