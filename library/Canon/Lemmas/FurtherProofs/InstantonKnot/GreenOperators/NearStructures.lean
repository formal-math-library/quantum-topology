/-
Turns between complex structures over a line which are not opposite.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.Commuting

/-!
# Turns between complex structures

Let two complex structures `J` and `J'` of the values commute with the inverse of a Green operator
`R` up to bounded terms.  If their distance is less than two, then the path of operators
`1 - z (1 + J' J) / 2` turns `J` to `J'`.

## Main definitions

* `FurtherProofs.InstantonKnot.AreNear j j'`: complex structures whose distance is less than two.
* `FurtherProofs.InstantonKnot.AreNear.turn`: the turns from one to the other.

## Main results

* `FurtherProofs.InstantonKnot.CommutesUpTo.isTurn_oneSub`: Neumann series give turns.
* `FurtherProofs.InstantonKnot.AreNear.isTurnPath`: **the path of turns.**
* `FurtherProofs.InstantonKnot.AreNear.exists_isTurnPath`: paths of turns over a third structure.
-/

open scoped Topology BoundedContinuousFunction
open Set Filter MeasureTheory
open FloerAnalysis (fibreMul)

noncomputable section

set_option maxSynthPendingDepth 3

namespace FurtherProofs.InstantonKnot

section Algebra

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]

/-- The elements `j` and `j'` are complex structures, and their distance is less than two. -/
structure AreNear (j j' : A) : Prop where
  mul_self : j * j = -1
  mul_self' : j' * j' = -1
  norm_le : ‖j'‖ ≤ 1
  norm_sub_lt : ‖j - j'‖ < 2

variable {j j' : A}

theorem AreNear.norm_lt (h : AreNear j j') (z : unitInterval) :
    ‖(z / 2 : ℝ) • (1 + j' * j)‖ < 1 := by
  have h1 : 1 + j' * j = j' * (j - j') := by
    rw [mul_sub, h.mul_self', sub_neg_eq_add, add_comm]
  rw [h1, norm_smul, Real.norm_of_nonneg (by linarith [z.2.1])]
  have h2 : ‖j' * (j - j')‖ ≤ ‖j - j'‖ :=
    (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) h.norm_le)
  nlinarith [z.2.1, z.2.2, norm_nonneg (j - j'), h.norm_sub_lt, norm_nonneg (j' * (j - j'))]

variable [CompleteSpace A]

/-- The turns from `j` to `j'`. -/
def AreNear.turn (h : AreNear j j') (z : unitInterval) : Aˣ :=
  Units.oneSub ((z / 2 : ℝ) • (1 + j' * j)) (h.norm_lt z)

theorem AreNear.val_turn (h : AreNear j j') (z : unitInterval) :
    (h.turn z).1 = 1 - (z / 2 : ℝ) • (1 + j' * j) := rfl

theorem AreNear.turn_one_mul (h : AreNear j j') : (h.turn 1).1 * j = j' * (h.turn 1).1 := by
  rw [h.val_turn, sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, add_mul,
    mul_add, one_mul, mul_one, mul_assoc, h.mul_self, ← mul_assoc, h.mul_self']
  simp only [Icc.coe_one, mul_neg_one, neg_one_mul]
  module

theorem AreNear.commute_turn (h : AreNear j j') {v : A} (hv : Commute v j) (hv' : Commute v j')
    (z : unitInterval) : Commute v (h.turn z).1 :=
  (Commute.one_right v).sub_right
    (((Commute.one_right v).add_right (hv'.mul_right hv)).smul_right _)

/-- The terms of the turns from `j` to `j'`, for complex structures with the terms `c` and `c'`. -/
def nearTerm (j c j' c' : A) (z : unitInterval) : A := (-(z / 2) : ℝ) • (j' * c + c' * j)

end Algebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {R : PathOperator H}
  {b c : ℝ →ᵇ H →L[ℝ] H} {σ : ℝ}

/-- Limits of operators which commute up to terms. -/
theorem commutesUpTo_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] {b' c' : ι → ℝ →ᵇ H →L[ℝ] H}
    (h : ∀ i, CommutesUpTo R (b' i) (c' i)) (hb : Tendsto b' l (𝓝 b)) (hc : Tendsto c' l (𝓝 c)) :
    CommutesUpTo R b c := fun f => by
  have h1 {b' : ι → ℝ →ᵇ H →L[ℝ] H} {b : ℝ →ᵇ H →L[ℝ] H} (hb : Tendsto b' l (𝓝 b))
      (f : SquarePaths H) :
      Tendsto (fun i => fibreMul volume 2 (b' i) f) l (𝓝 (fibreMul volume 2 b f)) :=
    ((by fun_prop : Continuous fun b : ℝ →ᵇ H →L[ℝ] H => fibreMul volume 2 b f).tendsto b).comp hb
  have h2 := (R.continuous.tendsto _).comp ((h1 hb f).add (h1 hc (R f)))
  first
    | refine tendsto_nhds_unique h2 ?_
      exact (h1 hb (R f)).congr fun i => (h i f).symm
    | refine tendsto_nhds_unique ?_ h2
      exact (h1 hb (R f)).congr fun i => h i f

/-- The terms of powers. -/
private theorem exists_pow_term (h : CommutesUpTo R b c) {r : ℝ} (hr : 0 < r) (hb : ‖b‖ ≤ r)
    (n : ℕ) :
    ‖b ^ n‖ ≤ r ^ n ∧ ∃ t, CommutesUpTo R (b ^ n) t ∧ ‖t‖ ≤ n * r ^ n * (‖c‖ / r) := by
  induction n with
  | zero =>
    refine ⟨?_, 0, by simpa using CommutesUpTo.one, by simp⟩
    rw [pow_zero, pow_zero]
    exact (BoundedContinuousFunction.norm_le zero_le_one).2 fun _ => ContinuousLinearMap.norm_id_le
  | succ n ih =>
    obtain ⟨h0, t, h1, h2⟩ := ih
    refine ⟨?_, b * t + c * b ^ n, pow_succ' b n ▸ h.mul h1, ?_⟩
    · rw [pow_succ', pow_succ']
      exact (norm_mul_le _ _).trans (mul_le_mul hb h0 (norm_nonneg _) hr.le)
    have h3 : ‖b * t‖ ≤ r * (n * r ^ n * (‖c‖ / r)) :=
      (norm_mul_le _ _).trans (mul_le_mul hb h2 (norm_nonneg _) hr.le)
    have h4 : ‖c * b ^ n‖ ≤ ‖c‖ * r ^ n :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left h0 (norm_nonneg _))
    refine (norm_add_le _ _).trans ((add_le_add h3 h4).trans_eq ?_)
    push_cast
    field_simp
    ring

theorem IsTurn.commutesUpTo {U : (ℝ →ᵇ H →L[ℝ] H)ˣ} {B : ℝ →ᵇ H →L[ℝ] H} (h : IsTurn R U B) :
    CommutesUpTo R U.1 B := fun f => by
  rw [h.comm]

private theorem commutesUpTo_mul {U U' : (ℝ →ᵇ H →L[ℝ] H)ˣ} {B B' : ℝ →ᵇ H →L[ℝ] H}
    (h : IsTurn R U B) (h' : IsTurn R U' B') :
    CommutesUpTo R (U * U').1 (U.1 * B' + B * U'.1) := by
  rw [Units.val_mul]
  exact h.commutesUpTo.mul h'.commutesUpTo

private theorem exists_commutesUpTo_inv {U U' : (ℝ →ᵇ H →L[ℝ] H)ˣ} {B B' : ℝ →ᵇ H →L[ℝ] H}
    (h : IsTurn R U B) (h' : IsTurn R U' B') : ∃ C, CommutesUpTo R (U * U')⁻¹.1 C := by
  rw [mul_inv_rev]
  exact ⟨_, commutesUpTo_mul h'.inv h.inv⟩

/-- **Products** of paths of turns. -/
theorem IsTurnPath.mul {u₀ u₁ u₀' u₁' : unitInterval → (H →L[ℝ] H)ˣ}
    {c₀ c₁ c₀' c₁' : unitInterval → H →L[ℝ] H} {U U' : unitInterval → (ℝ →ᵇ H →L[ℝ] H)ˣ}
    {B B' : unitInterval → ℝ →ᵇ H →L[ℝ] H}
    (h : IsTurnPath σ R (fun z => (U z).1) B (fun z => ((u₀ z).1, c₀ z))
      fun z => ((u₁ z).1, c₁ z))
    (h' : IsTurnPath σ R (fun z => (U' z).1) B' (fun z => ((u₀' z).1, c₀' z))
      fun z => ((u₁' z).1, c₁' z)) (hR : IsInverse R) :
    IsTurnPath σ R (fun z => (U z * U' z).1) (fun z => (U z).1 * B' z + B z * (U' z).1)
      (fun z => ((u₀ z * u₀' z).1, (u₀ z).1 * c₀' z + c₀ z * (u₀' z).1))
      fun z => ((u₁ z * u₁' z).1, (u₁ z).1 * c₁' z + c₁ z * (u₁' z).1) where
  isTurn z := by
    obtain ⟨C, hC⟩ := exists_commutesUpTo_inv (h.isTurn z) (h'.isTurn z)
    exact (commutesUpTo_mul (h.isTurn z) (h'.isTurn z)).isTurn hC hR
  continuous := h.continuous.mul h'.continuous
  continuous_term := (h.continuous.mul h'.continuous_term).add
    (h.continuous_term.mul h'.continuous)
  apply_zero := by
    have h1 : (U 0).1 = 1 := h.apply_zero
    have h2 : (U' 0).1 = 1 := h'.apply_zero
    have h3 : (U 0 * U' 0).1 = 1 := by rw [Units.val_mul, h1, h2, one_mul]
    exact h3
  term_zero := by
    first
      | rw [h.term_zero, h'.term_zero, mul_zero, zero_mul, add_zero]
      | have h1 : B 0 = 0 := DFunLike.ext _ _ fun t => h.term_zero t
        have h2 : B' 0 = 0 := DFunLike.ext _ _ fun t => h'.term_zero t
        have h3 : (U 0).1 * B' 0 + B 0 * (U' 0).1 = 0 := by
          rw [h1, h2, mul_zero, zero_mul, add_zero]
        exact fun t => DFunLike.congr_fun h3 t
  tendsto_atBot z := by
    have h1 := h.tendsto_atBot z
    have h2 := h'.tendsto_atBot z
    exact Tendsto.prodMk_nhds (h1.fst_nhds.mul h2.fst_nhds)
      ((h1.fst_nhds.mul h2.snd_nhds).add (h1.snd_nhds.mul h2.fst_nhds))
  tendsto_atTop z := by
    have h1 := h.tendsto_atTop z
    have h2 := h'.tendsto_atTop z
    exact Tendsto.prodMk_nhds (h1.fst_nhds.mul h2.fst_nhds)
      ((h1.fst_nhds.mul h2.snd_nhds).add (h1.snd_nhds.mul h2.fst_nhds))

variable [CompleteSpace H]

/-- **Neumann series** of operators which commute up to terms. -/
theorem CommutesUpTo.isTurn_oneSub (h : CommutesUpTo R b c) (hb : ‖b‖ < 1) (hR : IsInverse R) :
    IsTurn R (Units.oneSub b hb) (-c) := by
  obtain ⟨r, hr, hr1⟩ := exists_between (max_lt hb zero_lt_one)
  obtain ⟨hbr, hr0⟩ := max_lt_iff.1 hr
  choose h0 t h1 h2 using exists_pow_term h hr0 hbr.le
  have h3 : Summable t := by
    refine Summable.of_norm_bounded ?_ h2
    refine Summable.mul_right _ ?_
    simpa using summable_pow_mul_geometric_of_norm_lt_one (r := r) 1 (by
      rwa [Real.norm_of_nonneg hr0.le])
  have h4 (s : Finset ℕ) : CommutesUpTo R (∑ n ∈ s, b ^ n) (∑ n ∈ s, t n) := by
    induction s using Finset.induction_on with
    | empty => simpa using CommutesUpTo.one.smul (R := R) 0
    | insert n s hn ih =>
      rw [Finset.sum_insert hn, Finset.sum_insert hn]
      exact (h1 n).add ih
  have h5 : CommutesUpTo R (Units.oneSub b hb).1 (-c) := by
    have h6 := CommutesUpTo.one.add (h.smul (-1))
    rwa [zero_add, neg_one_smul, neg_one_smul, ← sub_eq_add_neg] at h6
  exact h5.isTurn (commutesUpTo_of_tendsto h4 (summable_geometric_of_norm_lt_one hb).hasSum
    h3.hasSum) hR

/-- **Complex structures which are not opposite** are turned to each other. -/
theorem AreNear.isTurnPath {J C : ℝ →ᵇ H →L[ℝ] H} {J₀ C₀ j₀ j₁ c₀ c₁ : H →L[ℝ] H}
    (h : AreNear J (.const ℝ J₀)) (h₀ : AreNear j₀ J₀) (h₁ : AreNear j₁ J₀)
    (hJ : CommutesUpTo R J C) (hJ₀ : CommutesUpTo R (.const ℝ J₀) (.const ℝ C₀)) (hR : IsInverse R)
    (hj₀ : Tendsto (fun t => J (σ * t)) atBot (𝓝 j₀))
    (hj₁ : Tendsto (fun t => J (σ * t)) atTop (𝓝 j₁))
    (hc₀ : Tendsto (fun t => C (σ * t)) atBot (𝓝 c₀))
    (hc₁ : Tendsto (fun t => C (σ * t)) atTop (𝓝 c₁)) :
    IsTurnPath σ R (fun z => (h.turn z).1) (nearTerm J C (.const ℝ J₀) (.const ℝ C₀))
      (fun z => ((h₀.turn z).1, nearTerm j₀ c₀ J₀ C₀ z))
      fun z => ((h₁.turn z).1, nearTerm j₁ c₁ J₀ C₀ z) where
  isTurn z := by
    have h1 := (CommutesUpTo.one.add (hJ₀.mul hJ)).smul (z / 2 : ℝ)
    have h2 := h1.isTurn_oneSub (h.norm_lt z) hR
    rwa [zero_add, ← neg_smul] at h2
  continuous :=
    continuous_const.sub ((continuous_subtype_val.div_const 2).smul continuous_const)
  continuous_term := ((continuous_subtype_val.div_const 2).neg).smul continuous_const
  apply_zero := by
    have h1 : (h.turn 0).1 = 1 := by simp [AreNear.val_turn]
    first
      | exact h1
      | exact fun t => DFunLike.congr_fun h1 t
  term_zero := by simp [nearTerm]
  tendsto_atBot z := by
    refine Tendsto.prodMk_nhds ?_ ?_
    · exact tendsto_const_nhds.sub
        ((tendsto_const_nhds.add (tendsto_const_nhds.mul hj₀)).const_smul _)
    · exact ((tendsto_const_nhds.mul hc₀).add (tendsto_const_nhds.mul hj₀)).const_smul _
  tendsto_atTop z := by
    refine Tendsto.prodMk_nhds ?_ ?_
    · exact tendsto_const_nhds.sub
        ((tendsto_const_nhds.add (tendsto_const_nhds.mul hj₁)).const_smul _)
    · exact ((tendsto_const_nhds.mul hc₁).add (tendsto_const_nhds.mul hj₁)).const_smul _

/-- The same for constant complex structures. -/
theorem AreNear.isTurnPath_const {J C J₀ C₀ : H →L[ℝ] H} (h : AreNear J J₀)
    (hJ : CommutesUpTo R (.const ℝ J) (.const ℝ C))
    (hJ₀ : CommutesUpTo R (.const ℝ J₀) (.const ℝ C₀)) (hR : IsInverse R) :
    IsTurnPath σ R (fun z => (constTurn (h.turn z)).1) (fun z => .const ℝ (nearTerm J C J₀ C₀ z))
      (fun z => ((h.turn z).1, nearTerm J C J₀ C₀ z))
      fun z => ((h.turn z).1, nearTerm J C J₀ C₀ z) := by
  have h1 {x y : H →L[ℝ] H} (h : x * y = -1) :
      BoundedContinuousFunction.const ℝ x * .const ℝ y = -1 := by
    ext t v
    exact DFunLike.congr_fun h v
  have h2 : AreNear (BoundedContinuousFunction.const ℝ J) (.const ℝ J₀) :=
    ⟨h1 h.mul_self, h1 h.mul_self', (BoundedContinuousFunction.norm_const_le _).trans h.norm_le,
      (BoundedContinuousFunction.norm_const_le (J - J₀)).trans_lt h.norm_sub_lt⟩
  exact h2.isTurnPath h h hJ hJ₀ hR tendsto_const_nhds tendsto_const_nhds tendsto_const_nhds
    tendsto_const_nhds

/-- **Complex structures** which are joined by a third one are turned to each other.  The turns
commute with operators which commute with all three. -/
theorem AreNear.exists_isTurnPath {J C J₁ C₁ J₀ C₀ : H →L[ℝ] H} (h : AreNear J J₁)
    (h' : AreNear J₁ J₀) (hJ : CommutesUpTo R (.const ℝ J) (.const ℝ C))
    (hJ₁ : CommutesUpTo R (.const ℝ J₁) (.const ℝ C₁))
    (hJ₀ : CommutesUpTo R (.const ℝ J₀) (.const ℝ C₀)) (hR : IsInverse R) :
    ∃ (u : unitInterval → (H →L[ℝ] H)ˣ) (c : unitInterval → H →L[ℝ] H),
      IsTurnPath σ R (fun z => (constTurn (u z)).1) (fun z => .const ℝ (c z))
        (fun z => ((u z).1, c z)) (fun z => ((u z).1, c z)) ∧
      (u 1).1 * J = J₀ * (u 1).1 ∧
      ∀ v, Commute v J → Commute v J₁ → Commute v J₀ → ∀ z, Commute v (u z).1 := by
  have h1 := (h'.isTurnPath_const (σ := σ) hJ₁ hJ₀ hR).mul (h.isTurnPath_const hJ hJ₁ hR) hR
  refine ⟨fun z => h'.turn z * h.turn z, fun z => (h'.turn z).1 * nearTerm J C J₁ C₁ z +
    nearTerm J₁ C₁ J₀ C₀ z * (h.turn z).1, h1, ?_, fun v h2 h3 h4 z =>
    (h'.commute_turn h3 h4 z).mul_right (h.commute_turn h2 h3 z)⟩
  rw [Units.val_mul, mul_assoc, h.turn_one_mul, ← mul_assoc, h'.turn_one_mul, mul_assoc]

end FurtherProofs.InstantonKnot
