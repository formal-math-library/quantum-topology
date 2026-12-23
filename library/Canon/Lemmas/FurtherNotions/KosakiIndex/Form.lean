/-
The quadratic forms of bounded operators.
-/
import Canon.Lemmas.VonNeumann.DirectedSup
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# The quadratic forms of bounded operators

For a positive operator `x` and a vector `η` the number `⟪η, x η⟫` is additive and homogeneous in
`x`, and it preserves the suprema of directed sets of operators.

## Main results

* `FurtherNotions.kosakiIndex.rowForm b x ζ`: the number `∑ ⟪bᵢ⋆ ζ, x (bᵢ⋆ ζ)⟫`.
* `FurtherNotions.kosakiIndex.vectorWeight η x`: the number `⟪η, x η⟫`.
* `FurtherNotions.kosakiIndex.ofReal_rowForm_eq_iSup`: suprema of directed sets.
-/

open scoped InnerProductSpace ENNReal NNReal
open Filter Topology VonNeumannAlgebra

noncomputable section

namespace FurtherNotions.kosakiIndex

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {ι : Type*} [Fintype ι]

/-- The number `∑ ⟪bᵢ⋆ ζ, x (bᵢ⋆ ζ)⟫`. -/
def rowForm (b : ι → H →L[ℂ] H) (x : H →L[ℂ] H) (ζ : H) : ℝ :=
  ∑ i, x.reApplyInnerSelf (star (b i) ζ)

/-- The form of a positive operator is nonnegative. -/
theorem rowForm_nonneg (b : ι → H →L[ℂ] H) {x : H →L[ℂ] H} (hx : 0 ≤ x) (ζ : H) :
    0 ≤ rowForm b x ζ :=
  Finset.sum_nonneg fun _ _ => ((ContinuousLinearMap.nonneg_iff_isPositive _).1 hx).2 _

/-- The form of `s⋆ s` is a sum of squared norms. -/
theorem rowForm_star_mul_self (b : ι → H →L[ℂ] H) (s : H →L[ℂ] H) (ζ : H) :
    rowForm b (star s * s) ζ = ∑ i, ‖s (star (b i) ζ)‖ ^ 2 :=
  Finset.sum_congr rfl fun i _ => by
    rw [ContinuousLinearMap.reApplyInnerSelf_apply, mul_apply_eq_comp,
      ContinuousLinearMap.star_eq_adjoint s, ContinuousLinearMap.adjoint_inner_left,
      inner_self_eq_norm_sq]

/-- The number of a row is additive in the operator. -/
theorem rowForm_add (b : ι → H →L[ℂ] H) (x y : H →L[ℂ] H) (ζ : H) :
    rowForm b (x + y) ζ = rowForm b x ζ + rowForm b y ζ := by
  simp [rowForm, ContinuousLinearMap.reApplyInnerSelf_apply, inner_add_left,
    Finset.sum_add_distrib]

/-- The number of a row is real homogeneous in the operator. -/
theorem rowForm_smul (b : ι → H →L[ℂ] H) (r : ℝ) (x : H →L[ℂ] H) (ζ : H) :
    rowForm b ((r : ℂ) • x) ζ = r * rowForm b x ζ := by
  rw [rowForm, rowForm, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [ContinuousLinearMap.reApplyInnerSelf_apply, smul_apply, inner_smul_left,
      Complex.conj_ofReal]
    exact Complex.re_ofReal_mul _ _

/-- The number of a row is monotone in the operator. -/
theorem rowForm_mono (b : ι → H →L[ℂ] H) {x y : H →L[ℂ] H} (h : x ≤ y) (ζ : H) :
    rowForm b x ζ ≤ rowForm b y ζ := by
  have := rowForm_nonneg b (sub_nonneg.2 h) ζ
  have h2 := rowForm_add b (y - x) x ζ
  rw [sub_add_cancel] at h2
  linarith

/-- The number of a row is continuous in the vector. -/
theorem continuous_rowForm (b : ι → H →L[ℂ] H) (x : H →L[ℂ] H) : Continuous (rowForm b x) :=
  continuous_finsetSum _ fun i _ => x.reApplyInnerSelf_continuous.comp (star (b i)).continuous

/-- The number of a row as an additive function of positive operators. -/
theorem ofReal_rowForm_add (b : ι → H →L[ℂ] H) {x y : H →L[ℂ] H} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ζ : H) : ENNReal.ofReal (rowForm b (x + y) ζ) =
      ENNReal.ofReal (rowForm b x ζ) + ENNReal.ofReal (rowForm b y ζ) := by
  rw [rowForm_add, ENNReal.ofReal_add (rowForm_nonneg b hx ζ) (rowForm_nonneg b hy ζ)]

/-- The number of a row as a homogeneous function of operators. -/
theorem ofReal_rowForm_smul (b : ι → H →L[ℂ] H) (r : ℝ≥0) (x : H →L[ℂ] H) (ζ : H) :
    ENNReal.ofReal (rowForm b ((r : ℂ) • x) ζ) = r * ENNReal.ofReal (rowForm b x ζ) := by
  rw [show (r : ℂ) • x = ((r : ℝ) : ℂ) • x from rfl, rowForm_smul,
    ENNReal.ofReal_mul r.coe_nonneg, ENNReal.ofReal_coe_nnreal]

/-- The number of a row preserves the suprema of directed sets of operators. -/
theorem ofReal_rowForm_eq_iSup (b : ι → H →L[ℂ] H) {s : Set (H →L[ℂ] H)} (hne : s.Nonempty)
    (hdir : DirectedOn (· ≤ ·) s) {x : H →L[ℂ] H} (hx : IsLUB s x) (ζ : H) :
    ENNReal.ofReal (rowForm b x ζ) = ⨆ y ∈ s, ENNReal.ofReal (rowForm b y ζ) := by
  refine le_antisymm ?_ (iSup₂_le fun y hy => ENNReal.ofReal_le_ofReal
    (rowForm_mono _ (hx.1 hy) _))
  have : Nonempty s := hne.to_subtype
  have : IsDirected s (· ≤ ·) := directedOn_iff_isDirectedOrder.1 hdir
  have hlim : Tendsto (fun y : s => ENNReal.ofReal (rowForm b y ζ)) atTop
      (𝓝 (ENNReal.ofReal (rowForm b x ζ))) :=
    (ENNReal.continuous_ofReal.tendsto _).comp <| tendsto_finsetSum _ fun i _ =>
      (Complex.continuous_re.tendsto _).comp
        ((tendsto_apply_of_isLUB hne hdir hx _).inner tendsto_const_nhds)
  exact le_of_tendsto' hlim fun y => le_iSup₂_of_le (y : H →L[ℂ] H) y.2 le_rfl

/-- The form of `∑ i, b i * x * star (b i)` is the number of the row `b`. -/
theorem reApplyInnerSelf_sum_mul_mul_star (b : ι → H →L[ℂ] H) (x : H →L[ℂ] H) (ζ : H) :
    (∑ i, b i * x * star (b i)).reApplyInnerSelf ζ = rowForm b x ζ := by
  rw [ContinuousLinearMap.reApplyInnerSelf_apply, sum_apply, sum_inner, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ContinuousLinearMap.reApplyInnerSelf_apply, mul_apply_eq_comp, mul_apply_eq_comp,
    ← ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.star_eq_adjoint]

omit [CompleteSpace H] in
/-- The inequality of Cauchy and Schwarz for extended norms. -/
theorem enorm_inner_le (x y : H) : ‖⟪x, y⟫_ℂ‖ₑ ≤ ‖x‖ₑ * ‖y‖ₑ := by
  simp only [enorm_eq_nnnorm]
  exact_mod_cast nnnorm_inner_le_nnnorm x y

/-- The functional `x ↦ ⟪η, x η⟫` on positive operators. -/
def vectorWeight (η : H) (x : H →L[ℂ] H) : ℝ≥0∞ := ENNReal.ofReal (x.reApplyInnerSelf η)

/-- The functional of a vector is the number of a row of length one. -/
theorem vectorWeight_eq (η : H) (x : H →L[ℂ] H) :
    vectorWeight η x = ENNReal.ofReal (rowForm (fun _ : Unit => 1) x η) := by
  simp [vectorWeight, rowForm]

/-- The functional of a vector at `x⋆ x`. -/
theorem vectorWeight_star_mul_self (η : H) (x : H →L[ℂ] H) :
    vectorWeight η (star x * x) = ‖x η‖ₑ ^ 2 := by
  rw [vectorWeight, ContinuousLinearMap.reApplyInnerSelf_apply, mul_apply_eq_comp,
    ContinuousLinearMap.star_eq_adjoint x, ContinuousLinearMap.adjoint_inner_left,
    inner_self_eq_norm_sq, ← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]

/-- The functional of a vector at `1`. -/
theorem vectorWeight_one (η : H) : vectorWeight η 1 = ‖η‖ₑ ^ 2 := by
  simpa using vectorWeight_star_mul_self η 1

/-- The functional of a vector is additive on positive operators. -/
theorem vectorWeight_add {x y : H →L[ℂ] H} (hx : 0 ≤ x) (hy : 0 ≤ y) (η : H) :
    vectorWeight η (x + y) = vectorWeight η x + vectorWeight η y := by
  simp only [vectorWeight_eq, ofReal_rowForm_add _ hx hy]

/-- The functional of a vector is homogeneous. -/
theorem vectorWeight_smul (r : ℝ≥0) (x : H →L[ℂ] H) (η : H) :
    vectorWeight η ((r : ℂ) • x) = r * vectorWeight η x := by
  simp only [vectorWeight_eq, ofReal_rowForm_smul]

/-- The functional of a vector preserves the suprema of directed sets. -/
theorem vectorWeight_eq_iSup {s : Set (H →L[ℂ] H)} (hne : s.Nonempty)
    (hdir : DirectedOn (· ≤ ·) s) {x : H →L[ℂ] H} (hx : IsLUB s x) (η : H) :
    vectorWeight η x = ⨆ y ∈ s, vectorWeight η y := by
  simp only [vectorWeight_eq, ofReal_rowForm_eq_iSup _ hne hdir hx]

omit [CompleteSpace H] in
/-- The functional of a multiple of a vector. -/
theorem vectorWeight_smul_left (c : ℂ) (η : H) (x : H →L[ℂ] H) :
    vectorWeight (c • η) x = ‖c‖ₑ ^ 2 * vectorWeight η x := by
  rw [vectorWeight, ContinuousLinearMap.reApplyInnerSelf_smul, ENNReal.ofReal_mul (sq_nonneg _),
    ENNReal.ofReal_pow (norm_nonneg c), ofReal_norm]
  rfl

omit [CompleteSpace H] in
/-- The parallelogram law for the form of a positive operator. -/
theorem vectorWeight_add_add_vectorWeight_sub {x : H →L[ℂ] H} (hx : 0 ≤ x) (ξ η : H) :
    vectorWeight (ξ + η) x + vectorWeight (ξ - η) x =
      2 * vectorWeight ξ x + 2 * vectorWeight η x := by
  have h : ∀ ζ, 0 ≤ x.reApplyInnerSelf ζ := ((ContinuousLinearMap.nonneg_iff_isPositive _).1 hx).2
  simp only [vectorWeight]
  rw [← ENNReal.ofReal_add (h _) (h _), ← mul_add, ← ENNReal.ofReal_add (h _) (h _),
    ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two]
  refine congrArg ENNReal.ofReal ?_
  simp only [ContinuousLinearMap.reApplyInnerSelf_apply, map_add, map_sub, inner_add_left,
    inner_add_right, inner_sub_left, inner_sub_right]
  ring

omit [InnerProductSpace ℂ H] [CompleteSpace H] in
/-- The multiple by `r` in `[0, ∞]` of a lower semicontinuous function. -/
theorem _root_.LowerSemicontinuous.ennreal_const_mul {q : H → ℝ≥0∞} (hq : LowerSemicontinuous q)
    (r : ℝ≥0∞) : LowerSemicontinuous fun ξ => r * q ξ := by
  have hlsc : ∀ s : ℝ≥0∞, s ≠ ⊤ → LowerSemicontinuous fun ξ => s * q ξ := fun s hs =>
    (ENNReal.continuous_const_mul hs).comp_lowerSemicontinuous hq fun _ _ h => mul_le_mul_right h s
  by_cases hr : r = ⊤
  · have h : (fun ξ => r * q ξ) = fun ξ => ⨆ n : ℕ, (n : ℝ≥0∞) * q ξ := by
      funext ξ
      rw [hr, ← ENNReal.iSup_natCast, ENNReal.iSup_mul]
    rw [h]
    exact lowerSemicontinuous_iSup fun n => hlsc n (ENNReal.natCast_ne_top n)
  · exact hlsc r hr

omit [CompleteSpace H] in
/-- The form of a bounded operator is continuous. -/
theorem continuous_vectorWeight (x : H →L[ℂ] H) : Continuous fun ξ => vectorWeight ξ x :=
  ENNReal.continuous_ofReal.comp x.reApplyInnerSelf_continuous

/-- The form of `a⋆ x a` is that of `x` at `a ξ`. -/
theorem vectorWeight_conj (a x : H →L[ℂ] H) (ξ : H) :
    vectorWeight ξ (star a * x * a) = vectorWeight (a ξ) x := by
  rw [vectorWeight, vectorWeight, ContinuousLinearMap.reApplyInnerSelf_apply,
    ContinuousLinearMap.reApplyInnerSelf_apply, mul_apply_eq_comp, mul_apply_eq_comp,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]

/-- A positive operator with the form zero is zero. -/
theorem eq_zero_of_vectorWeight {x : H →L[ℂ] H} (hx : 0 ≤ x) (h : ∀ ξ, vectorWeight ξ x = 0) :
    x = 0 := by
  refine le_antisymm ?_ hx
  rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_def', zero_sub]
  refine ⟨(IsSelfAdjoint.of_nonneg hx).neg, fun ζ => ?_⟩
  have h1 := ENNReal.ofReal_eq_zero.1 (h ζ)
  rw [ContinuousLinearMap.reApplyInnerSelf_apply] at h1 ⊢
  rw [neg_apply, inner_neg_left, map_neg]
  exact neg_nonneg.2 h1

/-- Positive operators are ordered as their forms. -/
theorem le_of_forall_vectorWeight_le {x y : H →L[ℂ] H} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : ∀ ξ, vectorWeight ξ x ≤ vectorWeight ξ y) : x ≤ y := by
  rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_def']
  refine ⟨(IsSelfAdjoint.of_nonneg hy).sub (.of_nonneg hx), fun ξ => ?_⟩
  have h1 := (ENNReal.ofReal_le_ofReal_iff
    (((ContinuousLinearMap.nonneg_iff_isPositive _).1 hy).2 ξ)).1 (h ξ)
  rw [ContinuousLinearMap.reApplyInnerSelf_apply] at h1 ⊢
  rw [ContinuousLinearMap.reApplyInnerSelf_apply] at h1
  rw [sub_apply, inner_sub_left, map_sub]
  exact sub_nonneg.2 h1

end FurtherNotions.kosakiIndex

end
