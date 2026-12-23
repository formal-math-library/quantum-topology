/-
Operators which exchange two copies of the functions on a wide strip.
-/
import Canon.Lemmas.FloerAnalysis.SquareStrip.StripExchange
import Canon.Lemmas.FurtherProofs.InstantonKnot.GreenOperators.ExchangedStrips

/-!
# Exchanged functions on a wide strip as operators

Two copies of the functions on a wide strip are exchanged behind the edges. On paths of square
integrable functions on an interval `[α, β]` this is a complex structure, which commutes with the
inverse of the Cauchy-Riemann equation up to a term.

## Main definitions

* `FloerAnalysis.IsStripExchange.turnTerm`: the part that is not exchanged.
* `FloerAnalysis.IsStripExchange.mixTerm`: the part that is exchanged.

## Main results

* `FloerAnalysis.IsStripExchange.isExchange`: **a complex structure on both copies.**
* `FloerAnalysis.IsStripExchange.isPlanePath_fst`, `FloerAnalysis.IsStripExchange.isPlanePath_snd`:
  its values are exchanged functions.
* `FloerAnalysis.IsStripExchange.exists_hasCommutator_turnTerm`,
  `FloerAnalysis.IsStripExchange.exists_hasCommutator_mixTerm`: the commutators.
-/

open Complex MeasureTheory Set
open ContinuousLinearMap (adjoint)
open FurtherProofs.InstantonKnot
open scoped BoundedContinuousFunction ComplexConjugate ContDiff Matrix RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FloerAnalysis

variable {d : ℕ} {K : ℝ} {p : Fin d → Bool → ℝ} {B : Bool → Matrix (Fin d) (Fin d) ℝ} {υ : ℂ}
  {c s : ℝ → ℝ} {α β : ℝ}

/-- The adjoint of a real matrix. -/
theorem adjoint_realMatrix (B : Matrix (Fin d) (Fin d) ℝ) :
    adjoint (realMatrix B) = realMatrix Bᵀ :=
  ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun v w => by
    rw [inner_realMatrix, Matrix.transpose_transpose]).symm

/-- Functions of the place whose values are smooth, with bounded derivatives. -/
private theorem exists_hasCommutator (hαβ : α < β)
    {w : ℝ →ᵇ EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d)} (hw : ContDiff ℝ ∞ w)
    (hK : ∀ x, ‖deriv w x‖ ≤ K) (hI : ∀ x v, w x (I • v) = I • w x v)
    (hα : ∀ v, conjVector d v = v → conjVector d (w α v) = w α v)
    (hβ : ∀ v, conjVector d v = v → conjVector d (w β v) = w β v) :
    ∃ X : IntervalFunctions d α β →L[ℝ] IntervalFunctions d α β,
      HasCommutator (timeGreen (intervalInverse α β)) (timeGreen (intervalInverse α β))
        (fibreMul (volume.restrict (Icc α β)) 2 w) X := by
  let w' : ℝ →ᵇ EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d) :=
    .ofNormedAddCommGroup (fun x => -(I • deriv w x))
      ((hw.continuous_deriv (by simp)).const_smul I).neg K fun x => by
        rw [norm_neg, norm_smul, norm_I, one_mul]
        exact hK x
  refine ⟨_, hasCommutator_intervalInverse (w' := w') hαβ (fun x => ?_) hI hα hβ⟩
  refine ((hw.differentiable (by simp) x).hasDerivAt).congr_deriv ?_
  change _ = I • -(I • deriv w x)
  rw [smul_neg, smul_smul, I_mul_I, neg_one_smul, neg_neg]

namespace IsStripExchange

variable (h : IsStripExchange K p B υ c s)

section Norms

include h

private theorem norm_smul_unit_le (r : ℝ) :
    ‖(r * υ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℂ (Fin d))‖ ≤ |r| := by
  have h1 := congrArg norm h.sq_eq
  rw [norm_pow, norm_neg, norm_one] at h1
  rw [norm_smul, norm_mul, (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h1, norm_real,
    mul_one]
  exact mul_le_of_le_one_right (abs_nonneg r) ContinuousLinearMap.norm_id_le

private theorem norm_smul_realMatrix_le (r : ℝ) (i : Bool) : ‖r • realMatrix (B i)‖ ≤ |r| := by
  rw [norm_smul]
  exact mul_le_of_le_one_right (abs_nonneg r) (ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    fun v => by rw [norm_realMatrix (h.mem_orthogonalGroup i), one_mul])

private theorem abs_cos_le (x : ℝ) : |c x| ≤ 1 :=
  (sq_le_one_iff_abs_le_one _).1 (by nlinarith [h.sq_add_sq x, sq_nonneg (s x)])

private theorem abs_sin_le (x : ℝ) : |s x| ≤ 1 :=
  (sq_le_one_iff_abs_le_one _).1 (by nlinarith [h.sq_add_sq x, sq_nonneg (c x)])

private theorem abs_deriv_le (x : ℝ) : |deriv c x| ≤ K ∧ |deriv s x| ≤ K := by
  have h1 := (((h.contDiff_cos.differentiable (by simp) x).hasDerivAt.pow 2).add
    ((h.contDiff_sin.differentiable (by simp) x).hasDerivAt.pow 2)).unique
      ((hasDerivAt_const x (1 : ℝ)).congr_of_eventuallyEq (.of_forall h.sq_add_sq))
  have h2 : s x * deriv s x + c x * deriv c x = 0 := by
    norm_num at h1
    linarith
  have h3 : deriv c x = -s x * (c x * deriv s x - s x * deriv c x) := by
    linear_combination c x * h2 - deriv c x * h.sq_add_sq x
  have h4 : deriv s x = c x * (c x * deriv s x - s x * deriv c x) := by
    linear_combination s x * h2 - deriv s x * h.sq_add_sq x
  constructor
  · rw [h3, abs_mul, abs_neg]
    exact (mul_le_of_le_one_left (abs_nonneg _) (h.abs_sin_le x)).trans (h.abs_le x)
  · rw [h4, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (h.abs_cos_le x)).trans (h.abs_le x)

end Norms

/-- At each place, multiplication by the unit `υ` with the factor `s`. -/
def turnField : ℝ →ᵇ EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d) :=
  .ofNormedAddCommGroup (fun x => (s x * υ) • .id ℝ _)
    (by have := h.contDiff_sin.continuous; fun_prop) 1
      fun x => by exact (h.norm_smul_unit_le (s x)).trans (h.abs_sin_le x)

/-- At each place, the matrix `B` with the factor `c`. -/
def mixField : ℝ →ᵇ EuclideanSpace ℂ (Fin d) →L[ℝ] EuclideanSpace ℂ (Fin d) :=
  .ofNormedAddCommGroup (fun x => c x • realMatrix (B (decide (1 / 2 < x))))
    (contDiff_side h.contDiff_cos (fun x hx => h.cos_eq_zero hx)
      fun i => realMatrix (B i)).continuous 1
        fun x => by exact (h.norm_smul_realMatrix_le (c x) _).trans (h.abs_cos_le x)

/-- Functions on the interval `[α, β]`, multiplied by the unit `υ` with the factor `s`. -/
def turnTerm (α β : ℝ) : IntervalFunctions d α β →L[ℝ] IntervalFunctions d α β :=
  fibreMul (volume.restrict (Icc α β)) 2 h.turnField

/-- Functions on the interval `[α, β]`, mixed by the matrices `B` with the factor `c`. -/
def mixTerm (α β : ℝ) : IntervalFunctions d α β →L[ℝ] IntervalFunctions d α β :=
  fibreMul (volume.restrict (Icc α β)) 2 h.mixField

/-- **A complex structure on both copies.** -/
theorem isExchange : IsExchange (h.turnTerm α β) (-h.turnTerm α β) (h.mixTerm α β) := by
  have h1 : -h.turnTerm α β = fibreMul (volume.restrict (Icc α β)) 2 (-h.turnField) :=
    (map_neg (fibreMul (volume.restrict (Icc α β)) 2) h.turnField).symm
  rw [h1]
  refine .fibreMul fun x => ?_
  have h2 : (c x ^ 2 + s x ^ 2 : ℂ) = 1 := by exact_mod_cast h.sq_add_sq x
  have h3 (i v) : realMatrix (B i)ᵀ (realMatrix (B i) v) = v := by
    rw [← realMatrix_mul, (Matrix.mem_orthogonalGroup_iff' (Fin d) ℝ).1 (h.mem_orthogonalGroup i),
      realMatrix_one]
  have h4 (i v) : realMatrix (B i) (realMatrix (B i)ᵀ v) = v := by
    rw [← realMatrix_mul, (Matrix.mem_orthogonalGroup_iff (Fin d) ℝ).1 (h.mem_orthogonalGroup i),
      realMatrix_one]
  have h5 : conj υ = -υ := by
    have h5 : (υ - I) * (υ + I) = 0 := by linear_combination h.sq_eq - I_sq
    obtain h5 | h5 := mul_eq_zero.1 h5
    · rw [sub_eq_zero.1 h5, conj_I]
    · rw [eq_neg_of_add_eq_zero_left h5, map_neg, conj_I]
  have h6 : adjoint (h.mixField x) = c x • realMatrix (B (decide (1 / 2 < x)))ᵀ := by
    rw [← adjoint_realMatrix]
    exact (map_smulₛₗ _ _ _).trans (by rw [conj_trivial])
  have h7 : adjoint (h.turnField x) = -h.turnField x := by
    refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun v w => ?_).symm
    change ⟪-((s x * υ) • v), w⟫ = ⟪v, (s x * υ) • w⟫
    simp only [PiLp.inner_apply, Complex.inner, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul,
      map_neg, map_mul, conj_ofReal, h5]
    refine Finset.sum_congr rfl fun i _ => congrArg re ?_
    ring
  refine ⟨?_, ?_, ?_, h7, ?_⟩
  · rw [h6]
    ext1 v
    change (s x * υ) • (s x * υ) • v = c x • realMatrix _ (c x • realMatrix _ v) - v
    rw [map_smul, h3]
    match_scalars
    simp only [coe_algebraMap]
    linear_combination (s x : ℂ) ^ 2 * h.sq_eq - h2
  · rw [h6]
    ext1 v
    change -((s x * υ) • -((s x * υ) • v)) = c x • realMatrix _ (c x • realMatrix _ v) - v
    rw [map_smul, h4]
    match_scalars
    simp only [coe_algebraMap]
    linear_combination (s x : ℂ) ^ 2 * h.sq_eq - h2
  · ext1 v
    change c x • realMatrix _ ((s x * υ) • v) = - -((s x * υ) • c x • realMatrix _ v)
    rw [realMatrix_smul, neg_neg, smul_comm]
  · change adjoint (-h.turnField x) = - -h.turnField x
    rw [map_neg, h7]

/-- The adjoint of the part that is exchanged. -/
theorem adjoint_mixTerm : adjoint (h.mixTerm α β) = h.transpose.mixTerm α β := by
  refine ((ContinuousLinearMap.eq_adjoint_iff _ _).2 fun f g => ?_).symm
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_fibreMul h.transpose.mixField f, coeFn_fibreMul h.mixField g] with x h1 h2
  refine (congrArg (⟪·, g x⟫) h1).trans (.trans ?_ (congrArg (⟪f x, ·⟫) h2.symm))
  change ⟪c x • realMatrix (B _)ᵀ (f x), g x⟫ = ⟪f x, c x • realMatrix (B _) (g x)⟫
  rw [real_inner_smul_left, real_inner_smul_right, inner_realMatrix, Matrix.transpose_transpose]

/-- The commutator of the part that is not exchanged. -/
theorem exists_hasCommutator_turnTerm (hαβ : α < β) (hα : s α = 0) (hβ : s β = 0) :
    ∃ X : IntervalFunctions d α β →L[ℝ] IntervalFunctions d α β,
      HasCommutator (timeGreen (intervalInverse α β)) (timeGreen (intervalInverse α β))
        (h.turnTerm α β) X := by
  have h1 (x : ℝ) : HasDerivAt h.turnField ((deriv s x * υ) • .id ℝ _) x :=
    ((h.contDiff_sin.differentiable (by simp) x).hasDerivAt.ofReal_comp.mul_const υ).smul_const _
  refine exists_hasCommutator (K := K) hαβ ?_ (fun x => ?_) (fun x v => ?_) (fun v _ => ?_)
    fun v _ => ?_
  · exact ((ofRealCLM.contDiff.comp h.contDiff_sin).mul contDiff_const).smul contDiff_const
  · rw [(h1 x).deriv]
    exact (h.norm_smul_unit_le (deriv s x)).trans (h.abs_deriv_le x).2
  · exact smul_comm (s x * υ) I v
  · change conjVector d ((s α * υ) • v) = (s α * υ) • v
    rw [hα, ofReal_zero, zero_mul, zero_smul, map_zero]
  · change conjVector d ((s β * υ) • v) = (s β * υ) • v
    rw [hβ, ofReal_zero, zero_mul, zero_smul, map_zero]

/-- The commutator of the part that is exchanged. -/
theorem exists_hasCommutator_mixTerm (hαβ : α < β) :
    ∃ X : IntervalFunctions d α β →L[ℝ] IntervalFunctions d α β,
      HasCommutator (timeGreen (intervalInverse α β)) (timeGreen (intervalInverse α β))
        (h.mixTerm α β) X := by
  have h1 (x : ℝ) : HasDerivAt h.mixField (deriv c x • realMatrix (B (decide (1 / 2 < x)))) x :=
    hasDerivAt_side h.contDiff_cos (fun x hx => h.cos_eq_zero hx) (fun i => realMatrix (B i)) x
  have h2 (x : ℝ) (v) (hv : conjVector d v = v) :
      conjVector d (h.mixField x v) = h.mixField x v := by
    change conjVector d (c x • realMatrix _ v) = c x • realMatrix _ v
    rw [map_smul, conjVector_realMatrix, hv]
  refine exists_hasCommutator (K := K) hαβ (contDiff_side h.contDiff_cos
    (fun x hx => h.cos_eq_zero hx) fun i => realMatrix (B i)) (fun x => ?_) (fun x v => ?_) (h2 α)
    (h2 β)
  · rw [(h1 x).deriv]
    exact (h.norm_smul_realMatrix_le (deriv c x) _).trans (h.abs_deriv_le x).1
  · change c x • realMatrix _ (I • v) = I • c x • realMatrix _ v
    rw [realMatrix_smul, smul_comm]

variable {a a' : ℂ → EuclideanSpace ℂ (Fin d)} {x x' : SquarePaths (IntervalFunctions d α β)}

/-- **Exchanged functions**: the first copy. -/
theorem isPlanePath_fst (hx : IsPlanePath a x) (hx' : IsPlanePath a' x') :
    IsPlanePath (exchangeStrip B υ c s a a') ((h.turnTerm α β).compLpL 2 volume x -
      (adjoint (h.mixTerm α β)).compLpL 2 volume x') := by
  rw [adjoint_mixTerm]
  filter_upwards [hx, hx', (h.turnTerm α β).coeFn_compLpL x,
    (h.transpose.mixTerm α β).coeFn_compLpL x', Lp.coeFn_sub ((h.turnTerm α β).compLpL 2 volume x)
      ((h.transpose.mixTerm α β).compLpL 2 volume x')] with t h1 h2 h3 h4 h5
  rw [h5, Pi.sub_apply, h3, h4]
  filter_upwards [h1, h2, coeFn_fibreMul h.turnField (x t), coeFn_fibreMul h.transpose.mixField
    (x' t), Lp.coeFn_sub (h.turnTerm α β (x t)) (h.transpose.mixTerm α β (x' t))]
    with y e1 e2 e3 e4 e5
  refine e5.trans ((congrArg₂ (· - ·) e3 e4).trans ?_)
  rw [e1, e2]
  rfl

/-- **Exchanged functions**: the second copy. -/
theorem isPlanePath_snd (hx : IsPlanePath a x) (hx' : IsPlanePath a' x') :
    IsPlanePath (fun z => -exchangeStrip (fun i => (B i)ᵀ) υ c s a' a z)
      ((h.mixTerm α β).compLpL 2 volume x + (-h.turnTerm α β).compLpL 2 volume x') := by
  have h1 := (h.transpose.isPlanePath_fst hx' hx).smul (-1)
  rw [← h.adjoint_mixTerm, ContinuousLinearMap.adjoint_adjoint] at h1
  rwa [neg_one_smul, neg_one_smul, neg_sub, sub_eq_add_neg, ← neg_compLpL] at h1

end IsStripExchange

end FloerAnalysis
