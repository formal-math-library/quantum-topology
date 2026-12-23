/-
Interior bounds on the covariant derivatives of the curvature by the maximum principle.
-/
import Canon.Lemmas.Gauge.CurvatureEstimates.System
import Canon.Lemmas.Riemannian.MaximumPrinciple

/-!
# Interior bounds on the covariant derivatives of the curvature

If the curvature of a solution of the system is bounded on a ball, so are its covariant
derivatives of every order inside, with constants uniform in the family.  The proof is Bernstein's:
the maximum principle for `φ |D^(k+1) F|² + Λ |D^k F|²` with a cut-off function `φ`.

## Main results

* `Gauge.CurvatureEstimates.lap_nonpos_of_isLocalMax`: the maximum principle.
* `Gauge.CurvatureEstimates.IsSystem.exists_covNormSq_succ_le`: one more derivative on the half
  ball, at the price `R⁻²`.
* `Gauge.CurvatureEstimates.IsSystem.exists_covNormSq_le`: all derivatives at the centre of a
  ball on which the curvature is bounded.
-/

open scoped ContDiff RealInnerProductSpace
open Set Metric

noncomputable section

namespace Gauge.CurvatureEstimates

variable {n : ℕ} {ι : Type*} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The second partial derivatives are the values of the second derivative. -/
theorem pd_pd_eq {U : Set (Space n)} (hU : IsOpen U) {f : Space n → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) {x : Space n} (hx : x ∈ U) (i l : Fin n) :
    pd l (pd i f) x = fderiv ℝ (fderiv ℝ f) x (basisVec l) (basisVec i) := by
  have h1 : DifferentiableAt ℝ (fderiv ℝ f) x :=
    ((hf.fderiv_of_isOpen (m := ∞) hU (by simp)).contDiffAt (hU.mem_nhds hx)).differentiableAt
      (by simp)
  show fderiv ℝ (fun y => fderiv ℝ f y (basisVec i)) x (basisVec l) = _
  rw [fderiv_clm_apply h1 (differentiableAt_const _)]
  simp

/-- The maximum principle: `G^il ∂_l ∂_i f ≤ 0` at a local maximum. -/
theorem lap_nonpos_of_isLocalMax {U : Set (Space n)} (hU : IsOpen U) {f : Space n → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) {x : Space n} (hx : x ∈ U) (hmax : IsLocalMax f x)
    {G : Fin n → Fin n → Space n → ℝ} (hsymm : ∀ i l, G i l x = G l i x)
    (hpos : ∀ ξ : Fin n → ℝ, 0 ≤ ∑ i, ∑ l, G i l x * ξ i * ξ l) : lap G f x ≤ 0 := by
  have hA : (Matrix.of fun i l => G i l x).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.IsHermitian.ext fun i l => by simpa using (hsymm i l).symm) fun ξ => ?_
    refine le_of_le_of_eq (hpos ξ) ?_
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, star_trivial, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring
  have hn : ContDiffOn ℝ ∞ (fun y => -f y) U := hf.neg
  have h2 : ContDiffAt ℝ 2 (fun y => -f y) x :=
    (hn.contDiffAt (hU.mem_nhds hx)).of_le (WithTop.coe_le_coe.2 le_top)
  have := IsLocalMin.sum_mul_fderiv_fderiv_nonneg h2 hmax.neg hA (fun i => basisVec i)
  have e : ∀ i l, fderiv ℝ (fderiv ℝ fun y => -f y) x (basisVec i) (basisVec l) =
      -pd l (pd i f) x := by
    intro i l
    rw [← pd_pd_eq hU hn hx l i]
    have h1 : EqOn (pd l fun y => -f y) (fun y => -pd l f y) U := fun y _ => pd_neg f l y
    rw [pd_congr hU h1 hx, pd_neg, pd_pd_comm hU hf hx]
  simp only [Matrix.of_apply, e, mul_neg, Finset.sum_neg_distrib, neg_nonneg] at this
  exact this

/-- The cut-off function `((R² - |y - x₀|²) / R)²` of a ball. -/
def cutoff (x₀ : Space n) (R : ℝ) (y : Space n) : ℝ :=
  ((R ^ 2 - ‖y - x₀‖ ^ 2) / R) ^ 2

/-- The cut-off function is smooth. -/
theorem contDiff_cutoff (x₀ : Space n) (R : ℝ) : ContDiff ℝ ∞ (cutoff x₀ R) :=
  (((contDiff_const.sub ((contDiff_id.sub contDiff_const).norm_sq ℝ)).div_const R)).pow 2

/-- The bounds on the cut-off function and its first two derivatives on the ball. -/
theorem cutoff_bounds {x₀ : Space n} {R : ℝ} (hR : 0 < R) (hR1 : R ≤ 1) {y : Space n}
    (hy : y ∈ closedBall x₀ R) :
    ∃ η, 0 ≤ η ∧ η ≤ 1 ∧ cutoff x₀ R y = η ^ 2 ∧
      (∀ i, |pd i (cutoff x₀ R) y| ≤ 4 * η) ∧ ∀ i l, |pd l (pd i (cutoff x₀ R)) y| ≤ 12 := by
  set e : Space n → ℝ := fun z => (R ^ 2 - ‖z - x₀‖ ^ 2) / R with he
  have hy' : ‖y - x₀‖ ≤ R := by rwa [mem_closedBall, dist_eq_norm] at hy
  have hd : ∀ i z, pd i e z = -(2 * (z - x₀) i) / R := by
    intro i z
    have h1 : HasFDerivAt (fun z => ‖z - x₀‖ ^ 2) _ z :=
      ((hasFDerivAt_id z).sub_const x₀).norm_sq
    have h2 : HasFDerivAt e _ z := ((h1.const_sub (R ^ 2)).mul_const R⁻¹).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z => div_eq_mul_inv _ _)
    rw [pd, h2.fderiv]
    simp [EuclideanSpace.inner_single_right, div_eq_inv_mul, two_mul]
    ring
  have hdiff : Differentiable ℝ e := fun z =>
    (((((hasFDerivAt_id z).sub_const x₀).norm_sq).const_sub (R ^ 2)).mul_const
      R⁻¹).differentiableAt.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z => div_eq_mul_inv _ _)
  have hco : ∀ i, Differentiable ℝ fun z : Space n => -(2 * (z - x₀) i) / R := fun i => by
    have : Differentiable ℝ fun z : Space n => (z - x₀) i :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).differentiable.comp (differentiable_id.sub_const x₀)
    exact fun z => ((this z).const_mul (-2 / R)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun w => by ring)
  have hd2 : ∀ i l, pd l (fun z : Space n => -(2 * (z - x₀) i) / R) y =
      -(2 * (basisVec l : Space n) i) / R := by
    intro i l
    have h1 : HasFDerivAt (fun z : Space n => (z - x₀) i) (EuclideanSpace.proj (𝕜 := ℝ) i) y :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const x₀)
    have h2 : HasFDerivAt (fun z : Space n => -(2 * (z - x₀) i) / R)
        ((-2 / R) • EuclideanSpace.proj (𝕜 := ℝ) i) y :=
      (h1.const_mul (-2 / R)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => by ring)
    rw [pd, h2.fderiv]
    simp [div_eq_inv_mul]
  have he0 : 0 ≤ e y := div_nonneg (by nlinarith [norm_nonneg (y - x₀)]) hR.le
  have heR : e y ≤ R := by
    rw [he, div_le_iff₀ hR]
    nlinarith [norm_nonneg (y - x₀)]
  have hcoord : ∀ i, |(y - x₀) i| ≤ R := fun i =>
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (y - x₀) i).trans hy'
  have hde : ∀ i, |pd i e y| ≤ 2 := fun i => by
    rw [hd, abs_div, abs_neg, abs_mul, abs_two, abs_of_pos hR, div_le_iff₀ hR]
    linarith [hcoord i]
  have hbas : ∀ i l : Fin n, |(basisVec l : Space n) i| ≤ 1 := fun i l => by
    rw [PiLp.single_apply]; split_ifs <;> simp
  have hee : ∀ i z, pd i (fun z => e z ^ 2) z = 2 * (e z * pd i e z) := fun i z => by
    simp only [pow_two]
    rw [pd_mul (hdiff z) (hdiff z)]
    ring
  refine ⟨e y, he0, heR.trans hR1, rfl, fun i => ?_, fun i l => ?_⟩
  · show |pd i (fun z => e z ^ 2) y| ≤ _
    rw [hee, abs_mul, abs_two, abs_mul, abs_of_nonneg he0]
    nlinarith [mul_le_mul_of_nonneg_left (hde i) he0]
  · have h1 : pd i (fun z => e z ^ 2) = fun z => 2 * (e z * (-(2 * (z - x₀) i) / R)) :=
      funext fun z => by rw [hee, hd]
    show |pd l (pd i fun z => e z ^ 2) y| ≤ _
    rw [h1, pd_mul (differentiableAt_const _) ((hdiff y).fun_mul (hco i y)),
      pd_mul (hdiff y) (hco i y), pd_const, hd2, zero_mul, zero_add, abs_mul, abs_two]
    refine le_trans (mul_le_mul_of_nonneg_left (abs_add_le _ _) zero_le_two) ?_
    rw [← hd i y, abs_mul, abs_mul, abs_of_nonneg he0, abs_div, abs_neg, abs_mul, abs_two,
      abs_of_pos hR]
    have h3 : e y * (2 * |(basisVec l : Space n) i| / R) ≤ R * (2 / R) := by
      gcongr
      linarith [hbas i l]
    rw [mul_div_cancel₀ _ hR.ne'] at h3
    linarith [mul_le_mul (hde l) (hde i) (abs_nonneg _) zero_le_two]

/-- The Leibniz rule for `G^il ∂_l ∂_i`. -/
theorem lap_mul {U : Set (Space n)} (hU : IsOpen U) {f g : Space n → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) {x : Space n} (hx : x ∈ U)
    (G : Fin n → Fin n → Space n → ℝ) :
    lap G (fun y => f y * g y) x = f x * lap G g x + g x * lap G f x +
      ∑ i, ∑ l, G i l x * (pd l f x * pd i g x + pd i f x * pd l g x) := by
  have hd : ∀ {φ : Space n → ℝ}, ContDiffOn ℝ ∞ φ U → ∀ {y}, y ∈ U → DifferentiableAt ℝ φ y :=
    fun hφ _ hy => differentiableAt_of_contDiffOn hU hφ hy
  simp only [lap, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
  have h1 : EqOn (pd i fun y => f y * g y) (fun y => pd i f y * g y + f y * pd i g y) U :=
    fun y hy => pd_mul (hd hf hy) (hd hg hy) i
  rw [pd_congr hU h1 hx, pd_add
    ((hd (contDiffOn_pd hU hf i) hx).fun_mul (hd hg hx))
    ((hd hf hx).fun_mul (hd (contDiffOn_pd hU hg i) hx)),
    pd_mul (hd (contDiffOn_pd hU hf i) hx) (hd hg hx),
    pd_mul (hd hf hx) (hd (contDiffOn_pd hU hg i) hx)]
  ring

/-- The additivity of `G^il ∂_l ∂_i`. -/
theorem lap_add {U : Set (Space n)} (hU : IsOpen U) {f g : Space n → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U) {x : Space n} (hx : x ∈ U)
    (G : Fin n → Fin n → Space n → ℝ) :
    lap G (fun y => f y + g y) x = lap G f x + lap G g x := by
  simp only [lap, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
  have h1 : EqOn (pd i fun y => f y + g y) (fun y => pd i f y + pd i g y) U := fun y hy =>
    pd_add (differentiableAt_of_contDiffOn hU hf hy) (differentiableAt_of_contDiffOn hU hg hy) i
  rw [pd_congr hU h1 hx, pd_add (differentiableAt_of_contDiffOn hU (contDiffOn_pd hU hf i) hx)
    (differentiableAt_of_contDiffOn hU (contDiffOn_pd hU hg i) hx), mul_add]

/-- `G^il ∂_l ∂_i` of a multiple. -/
theorem lap_const_mul {U : Set (Space n)} (hU : IsOpen U) {f : Space n → ℝ}
    (hf : ContDiffOn ℝ ∞ f U) {x : Space n} (hx : x ∈ U) (r : ℝ)
    (G : Fin n → Fin n → Space n → ℝ) : lap G (fun y => r * f y) x = r * lap G f x := by
  rw [lap_mul hU contDiffOn_const hf hx G]
  simp [lap, funext (pd_const (n := n) _ r)]

/-- The gradient of the squared norm of a tensor is controlled by the tensor of the next order. -/
theorem abs_pd_covNormSq_le {β : InvariantBracket V} {a : Fin n → Space n → V}
    {U : Set (Space n)} (hU : IsOpen U) (ha : ∀ i, ContDiffOn ℝ ∞ (a i) U) (k : ℕ) {x : Space n}
    (hx : x ∈ U) (l : Fin n) :
    |pd l (covNormSq β a k) x| ≤
      2 * Fintype.card (Fin (k + 2) → Fin n) * (√(covNormSq β a (k + 1) x) *
        √(covNormSq β a k x)) := by
  have hd : ∀ I, DifferentiableAt ℝ (covTensor β a k I) x := fun I =>
    differentiableAt_of_contDiffOn hU (contDiffOn_covTensor hU ha k I) hx
  have h : pd l (covNormSq β a k) x =
      ∑ I, 2 * ⟪covD β a l (covTensor β a k I) x, covTensor β a k I x⟫ := by
    have e : covNormSq β a k = fun y => ∑ I, ⟪covTensor β a k I y, covTensor β a k I y⟫ := by
      funext y; simp [covNormSq]
    rw [e, pd_sum _ fun I _ => (hd I).inner ℝ (hd I)]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [pd_inner (β := β) (a := a) (hd I) (hd I), real_inner_comm (covTensor β a k I x)]
    ring
  rw [h]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum (g := fun _ => 2 * (√(covNormSq β a (k + 1) x) *
    √(covNormSq β a k x))) fun I _ => ?_).trans_eq (by simp; ring)
  rw [abs_mul, abs_two]
  refine mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans ?_) zero_le_two
  refine mul_le_mul ?_ (norm_covTensor_le k I x) (norm_nonneg _) (Real.sqrt_nonneg _)
  rw [← covTensor_cons]
  exact norm_covTensor_le _ _ x

/-- Absorption of a linear term into a square. -/
theorem absorb_linear {μ C s s' T : ℝ} (hμ : 0 < μ) (hC : 0 ≤ C) (hs : 0 ≤ s) (hs' : 0 ≤ s')
    (hsT : s ≤ T) :
    C * (s' + s + 1) * s ≤ μ * s' ^ 2 + ((C * T) ^ 2 / (4 * μ) + C * T * (T + 1)) := by
  have h1 : C * (s' + s + 1) * s ≤ C * (s' + T + 1) * T := by
    have : 0 ≤ T := hs.trans hsT
    gcongr
  have h2 : C * T * s' ≤ μ * s' ^ 2 + (C * T) ^ 2 / (4 * μ) := by
    have := sq_nonneg (2 * μ * s' - C * T)
    rw [← sub_nonneg]
    have e : μ * s' ^ 2 + (C * T) ^ 2 / (4 * μ) - C * T * s' =
        (2 * μ * s' - C * T) ^ 2 / (4 * μ) := by field_simp; ring
    rw [e]
    positivity
  linear_combination h1 + h2

/-- Absorption of the mixed terms of Bernstein's computation into the good term. -/
theorem absorb_mixed {μ C P Q η s s' X T₂ T₃ : ℝ} (hμ : 0 < μ) (hC : 0 ≤ C)
    (hP : 0 ≤ P) (hη : 0 ≤ η) (hη1 : η ≤ 1) (hs : 0 ≤ s) (hs' : 0 ≤ s')
    (h₁ : η ^ 2 * (2 * μ * s' ^ 2 - C * (s' + s + 1) * s) ≤ X) (h₂ : |T₂| ≤ P * s ^ 2)
    (h₃ : |T₃| ≤ Q * (η * s' * s)) :
    -((C + Q) ^ 2 / (8 * μ) + 2 * C + P) * (s ^ 2 + 1) ≤ X + T₂ + T₃ := by
  have q1 : C * (η ^ 2 * s' * s) ≤ C * (η * s' * s) := by
    gcongr
    nlinarith
  have q2 : C * (η ^ 2 * (s ^ 2 + s)) ≤ C * (2 * (s ^ 2 + 1)) := by
    refine mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (by positivity)
      (pow_le_one₀ hη hη1)).trans ?_) hC
    nlinarith [sq_nonneg (s - 1)]
  have q3 : (C + Q) * (η * s' * s) ≤
      2 * μ * (η * s') ^ 2 + (C + Q) ^ 2 / (8 * μ) * s ^ 2 := by
    rw [← sub_nonneg]
    have e : 2 * μ * (η * s') ^ 2 + (C + Q) ^ 2 / (8 * μ) * s ^ 2 - (C + Q) * (η * s' * s) =
        (4 * μ * (η * s') - (C + Q) * s) ^ 2 / (8 * μ) := by field_simp; ring
    rw [e]
    positivity
  have q4 : 0 ≤ (C + Q) ^ 2 / (8 * μ) + P := by positivity
  nlinarith [(abs_le.1 h₂).1, (abs_le.1 h₃).1]

namespace IsSystem

variable {β : InvariantBracket V} {U : Set (Space n)} {G : ι → Fin n → Fin n → Space n → ℝ}
  {b : ι → Fin n → Fin n → Fin n → Space n → ℝ} {a : ι → Fin n → Space n → V} {μ : ℝ}
  (hs : IsSystem β U G b a μ) [FiniteDimensional ℝ V]
include hs

omit [FiniteDimensional ℝ V] in
/-- A common bound on the second order coefficients. -/
theorem exists_bound_G : ∃ C, 0 ≤ C ∧ ∀ c i l, ∀ x ∈ U, |G c i l x| ≤ C := by
  choose C hC0 hC using fun i l => (hs.unifG i l).exists_bound
  refine ⟨∑ i, ∑ l, C i l, Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun l _ => hC0 i l,
    fun c i l x hx => (hC i l c x hx).trans ?_⟩
  refine (Finset.single_le_sum (f := fun l => C i l) (fun l _ => hC0 i l) (Finset.mem_univ l)).trans
    ?_
  exact Finset.single_le_sum (f := fun i => ∑ l, C i l)
    (fun i _ => Finset.sum_nonneg fun l _ => hC0 i l) (Finset.mem_univ i)

omit [FiniteDimensional ℝ V] in
/-- The second order coefficients are positive semidefinite. -/
theorem quadratic_nonneg (c : ι) {x : Space n} (hx : x ∈ U) (ξ : Fin n → ℝ) :
    0 ≤ ∑ i, ∑ l, G c i l x * ξ i * ξ l :=
  (mul_nonneg hs.pos.le (Finset.sum_nonneg fun i _ => sq_nonneg _)).trans (hs.elliptic c x hx ξ)

/-- The differential inequality for the squared norm of the tensor of order `k`. -/
theorem exists_lap_covNormSq_ge (k : ℕ) (M : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ c, ∀ x ∈ U, (∀ j < k, covNormSq β (a c) j x ≤ M) →
      (k = 0 → covNormSq β (a c) 0 x ≤ M) →
      2 * μ * covNormSq β (a c) (k + 1) x -
          C * (√(covNormSq β (a c) (k + 1) x) + √(covNormSq β (a c) k x) + 1) *
            √(covNormSq β (a c) k x) ≤
        lap (G c) (covNormSq β (a c) k) x := by
  choose C hC0 hC using fun I => (hs.top_covLap k I).exists_bound M
  refine ⟨2 * ∑ I, C I, mul_nonneg zero_le_two (Finset.sum_nonneg fun I _ => hC0 I),
    fun c x hx hb h0 => ?_⟩
  rw [lap_covNormSq hs.isOpen (hs.smooth c) k hx, Finset.sum_add_distrib, sub_eq_add_neg]
  refine add_le_add ?_ ?_
  · rw [← sum_norm_covD_sq, Finset.mul_sum]
    refine Finset.sum_le_sum fun I _ => ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (mul_sum_norm_sq_le (H := fun i l => G c i l x) (hs.elliptic c x hx) _) zero_le_two
  · simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun I _ => ?_
    have h := (norm_inner_le_norm (𝕜 := ℝ) (covLap β (G c) (a c) (covTensor β (a c) k I) x)
      (covTensor β (a c) k I x)).trans (mul_le_mul (hC I c x hx hb h0) (norm_covTensor_le k I x)
        (norm_nonneg _) (mul_nonneg (hC0 I) (by positivity)))
    rw [Real.norm_eq_abs, abs_le] at h
    linarith [h.1]

/-- **Bernstein's estimate.**  Bounds on the tensors of order at most `k` on a ball of radius
`R ≤ 1` bound the one of order `k + 1` on the half ball by a multiple of `R⁻²`. -/
theorem exists_covNormSq_succ_le (k : ℕ) (M : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ c x₀ R, 0 < R → R ≤ 1 → closedBall x₀ R ⊆ U →
      (∀ j ≤ k, ∀ x ∈ closedBall x₀ R, covNormSq β (a c) j x ≤ M) →
      ∀ x ∈ closedBall x₀ (R / 2), covNormSq β (a c) (k + 1) x ≤ C / R ^ 2 := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := hs.exists_lap_covNormSq_ge k M
  obtain ⟨C₂, hC₂0, hC₂⟩ := hs.exists_lap_covNormSq_ge (k + 1) M
  obtain ⟨Cg, hCg0, hCg⟩ := hs.exists_bound_G
  set N : ℝ := (Fintype.card (Fin (k + 1 + 2) → Fin n) : ℝ)
  have hμ := hs.pos
  set E : ℝ := (C₂ + 16 * N * Cg * n ^ 2) ^ 2 / (8 * μ) + 2 * C₂ + 12 * Cg * n ^ 2 with hE
  set A : ℝ := (C₁ * √M) ^ 2 / (4 * μ) + C₁ * √M * (√M + 1) with hA
  have hE0 : 0 ≤ E := by positivity
  set Λ : ℝ := (E + 1) / μ with hΛ
  set B : ℝ := E + Λ * A with hB
  refine ⟨2 * (B + Λ * max M 0), by positivity, fun c x₀ R hR hR1 hsub hM x hx => ?_⟩
  have hU := hs.isOpen
  set S := covNormSq β (a c) k
  set S' := covNormSq β (a c) (k + 1)
  have hS : ContDiffOn ℝ ∞ S U := contDiffOn_covNormSq hU (hs.smooth c) k
  have hS' : ContDiffOn ℝ ∞ S' U := contDiffOn_covNormSq hU (hs.smooth c) (k + 1)
  set w : Space n → ℝ := fun y => cutoff x₀ R y * S' y + Λ * S y with hw
  have hφS : ContDiffOn ℝ ∞ (fun y => cutoff x₀ R y * S' y) U :=
    (contDiff_cutoff x₀ R).contDiffOn.mul hS'
  have hΛS : ContDiffOn ℝ ∞ (fun y => Λ * S y) U := contDiffOn_const.mul hS
  have hwc : ContDiffOn ℝ ∞ w U := hφS.add hΛS
  obtain ⟨y, hy, hymax⟩ := (isCompact_closedBall x₀ R).exists_isMaxOn
    ⟨x₀, mem_closedBall_self hR.le⟩ (hwc.continuousOn.mono hsub)
  have hyU := hsub hy
  obtain ⟨η, hη0, hη1, hηeq, hη', hη''⟩ := cutoff_bounds hR hR1 hy
  have hSy : S y ≤ max M 0 := (hM k le_rfl y hy).trans (le_max_left _ _)
  -- the bound at the maximum
  have hwy : w y ≤ B + Λ * max M 0 := by
    rcases eq_or_lt_of_le (mem_closedBall.1 hy) with hbd | hin
    · have : cutoff x₀ R y = 0 := by rw [cutoff, ← dist_eq_norm, hbd]; ring
      simp only [hw, this, zero_mul, zero_add]
      exact (mul_le_mul_of_nonneg_left hSy (by positivity)).trans
        (le_add_of_nonneg_left (by positivity))
    · suffices S' y ≤ B by
        refine add_le_add ?_ (mul_le_mul_of_nonneg_left hSy (by positivity))
        rw [hηeq]
        exact (mul_le_of_le_one_left (covNormSq_nonneg _ _) (pow_le_one₀ hη0 hη1)).trans this
      have hmax : IsLocalMax w y :=
        hymax.isLocalMax (Filter.mem_of_superset (isOpen_ball.mem_nhds (mem_ball.2 hin))
          ball_subset_closedBall)
      have hle := lap_nonpos_of_isLocalMax hU hwc hyU hmax
        (fun i l => hs.symm c i l y hyU) (hs.quadratic_nonneg c hyU)
      set s := √(S y)
      set s₁ := √(S' y)
      set s₂ := √(covNormSq β (a c) (k + 1 + 1) y)
      have hs₁ : s₁ ^ 2 = S' y := Real.sq_sqrt (covNormSq_nonneg _ _)
      have hs₂ : s₂ ^ 2 = covNormSq β (a c) (k + 1 + 1) y := Real.sq_sqrt (covNormSq_nonneg _ _)
      have hsM : s ≤ √M := Real.sqrt_le_sqrt (hM k le_rfl y hy)
      have h0 : 0 ≤ s := Real.sqrt_nonneg _
      have h1 : 0 ≤ s₁ := Real.sqrt_nonneg _
      have h2 : 0 ≤ s₂ := Real.sqrt_nonneg _
      -- the order `k`
      have hl : μ * S' y - A ≤ lap (G c) S y := by
        refine le_trans ?_ (hC₁ c y hyU (fun j hj => hM j hj.le y hy)
          (fun hk => hM 0 (hk ▸ le_rfl) y hy))
        show _ ≤ 2 * μ * S' y - C₁ * (s₁ + s + 1) * s
        rw [← hs₁, hA]
        linarith [absorb_linear hμ hC₁0 h0 h1 hsM]
      -- the order `k + 1` with the cut-off
      have hl' : -E * (S' y + 1) ≤ lap (G c) (fun z => cutoff x₀ R z * S' z) y := by
        rw [lap_mul hU (contDiff_cutoff x₀ R).contDiffOn hS' hyU, hηeq]
        have t1 : η ^ 2 * (2 * μ * s₂ ^ 2 - C₂ * (s₂ + s₁ + 1) * s₁) ≤
            η ^ 2 * lap (G c) S' y := by
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg η)
          rw [hs₂]
          exact hC₂ c y hyU (fun j hj => hM j (Nat.lt_succ_iff.1 hj) y hy) (by simp)
        have t2 : |S' y * lap (G c) (cutoff x₀ R) y| ≤ 12 * Cg * n ^ 2 * s₁ ^ 2 := by
          rw [abs_mul, abs_of_nonneg (covNormSq_nonneg _ _), hs₁, mul_comm _ (S' y)]
          refine mul_le_mul_of_nonneg_left ?_ (covNormSq_nonneg _ _)
          refine (Finset.abs_sum_le_sum_abs _ _).trans
            ((Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _).trans ?_)
          refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum (g := fun _ => Cg * 12)
            fun l _ => ?_).trans_eq (by simp; ring)
          rw [abs_mul]
          exact mul_le_mul (hCg c i l y hyU) (hη'' i l) (abs_nonneg _) hCg0
        have t3 : |∑ i, ∑ l, G c i l y * (pd l (cutoff x₀ R) y * pd i S' y +
            pd i (cutoff x₀ R) y * pd l S' y)| ≤ 16 * N * Cg * n ^ 2 * (η * s₂ * s₁) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans
            ((Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _).trans ?_)
          refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum
            (g := fun _ => Cg * (2 * (4 * η * (2 * N * (s₂ * s₁))))) fun l _ => ?_).trans_eq
            (by simp; ring)
          have hp : ∀ p q : Fin n, |pd p (cutoff x₀ R) y * pd q S' y| ≤
              4 * η * (2 * N * (s₂ * s₁)) := fun p q => by
            rw [abs_mul]
            exact mul_le_mul (hη' p) (abs_pd_covNormSq_le hU (hs.smooth c) (k + 1) hyU q)
              (abs_nonneg _) (by positivity)
          rw [abs_mul]
          exact mul_le_mul (hCg c i l y hyU)
            ((abs_add_le _ _).trans (by linarith [hp l i, hp i l])) (abs_nonneg _) hCg0
        rw [← hs₁, hE]
        rw [← hs₁] at t2
        exact absorb_mixed hμ hC₂0 (by positivity) hη0 hη1 h1 h2 t1 t2 t3
      rw [hw, lap_add hU hφS hΛS hyU, lap_const_mul hU hS hyU] at hle
      have hΛμ : Λ * μ = E + 1 := by rw [hΛ]; field_simp
      have h3 : Λ * (μ * S' y - A) ≤ Λ * lap (G c) S y :=
        mul_le_mul_of_nonneg_left hl (by positivity)
      rw [hB]
      linear_combination hle + hl' + h3 - S' y * hΛμ
  -- from the maximum to the half ball
  have hxR : x ∈ closedBall x₀ R := closedBall_subset_closedBall (by linarith) hx
  have hxw : w x ≤ B + Λ * max M 0 := (hymax hxR).trans hwy
  have hcut : R ^ 2 / 2 ≤ cutoff x₀ R x := by
    rw [cutoff, div_pow, le_div_iff₀ (by positivity)]
    have hx' : ‖x - x₀‖ ≤ R / 2 := by rwa [mem_closedBall, dist_eq_norm] at hx
    nlinarith [norm_nonneg (x - x₀), mul_le_mul hx' hx' (norm_nonneg _) (by positivity)]
  rw [le_div_iff₀ (by positivity)]
  have hmain : cutoff x₀ R x * S' x ≤ B + Λ * max M 0 := by
    have : 0 ≤ Λ * S x := mul_nonneg (by positivity) (covNormSq_nonneg _ _)
    linarith [show cutoff x₀ R x * S' x + Λ * S x = w x from rfl]
  nlinarith [mul_le_mul_of_nonneg_right hcut (covNormSq_nonneg (β := β) (a := a c) (k + 1) x)]

/-- A bound on the curvature on a ball bounds the covariant derivatives of every order at its
centre. -/
theorem exists_covNormSq_le (k : ℕ) {r : ℝ} (hr : 0 < r) (M : ℝ) :
    ∃ C, ∀ c x₀, closedBall x₀ r ⊆ U → (∀ x ∈ closedBall x₀ r, covNormSq β (a c) 0 x ≤ M) →
      ∀ j ≤ k, covNormSq β (a c) j x₀ ≤ C := by
  induction k generalizing r with
  | zero =>
    exact ⟨M, fun c x₀ _ hM j hj => by
      rw [Nat.le_zero.1 hj]; exact hM _ (mem_closedBall_self hr.le)⟩
  | succ k ih =>
    set R := min r 1 / 2
    have hm : 0 < min r 1 := lt_min hr one_pos
    obtain ⟨C, hC⟩ := ih (half_pos (half_pos hm))
    obtain ⟨C', hC0', hC'⟩ := hs.exists_covNormSq_succ_le k C
    refine ⟨max C (C' / R ^ 2), fun c x₀ hsub hM j hj => ?_⟩
    have hR2 : R ≤ r := (half_le_self hm.le).trans (min_le_left _ _)
    have hball : ∀ x ∈ closedBall x₀ R, closedBall x (R / 2) ⊆ closedBall x₀ r := fun x hx =>
      closedBall_subset_closedBall' (by
        have := mem_closedBall.1 hx
        have : min r 1 ≤ r := min_le_left _ _
        linarith [show R = min r 1 / 2 from rfl])
    have hlow : ∀ j ≤ k, ∀ x ∈ closedBall x₀ R, covNormSq β (a c) j x ≤ C := fun j hj x hx =>
      hC c x ((hball x hx).trans hsub) (fun z hz => hM z (hball x hx hz)) j hj
    rcases Nat.le_succ_iff.1 hj with hj | rfl
    · exact (hlow j hj x₀ (mem_closedBall_self (half_pos hm).le)).trans (le_max_left _ _)
    · exact (hC' c x₀ R (half_pos hm) (by linarith [min_le_right r 1, show R = min r 1 / 2 from rfl])
        ((closedBall_subset_closedBall hR2).trans hsub) hlow x₀
        (mem_closedBall_self (by positivity))).trans (le_max_right _ _)

end IsSystem

end Gauge.CurvatureEstimates
