import Canon.Lemmas.Hyperbolic.MoebiusAction
import Canon.Lemmas.Links2.FlatForm.HalfSpaceChart
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Geometry.Manifold.MFDeriv.Basic

/-!
# The action of `SL(2, ℂ)` on the tangent vectors of hyperbolic 3-space
-/

open scoped Manifold MatrixGroups

noncomputable section

namespace Published2.FlatForm

section Orthogonal

variable {ι E V : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup E] [Module ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] {k : ℕ}

/-- The sum of the squared norms of the values of a multilinear map on the tuples of vectors of a
family does not change when the family is transformed by an orthogonal matrix. -/
theorem sum_norm_sq_orthogonal (φ : MultilinearMap ℝ (fun _ : Fin k => E) V) (e : ι → E)
    {O : Matrix ι ι ℝ} (hO : O * O.transpose = 1) :
    ∑ f : Fin k → ι, ‖φ fun i => ∑ j, O j (f i) • e j‖ ^ 2 =
      ∑ f : Fin k → ι, ‖φ fun i => e (f i)‖ ^ 2 := by
  have h1 : ∀ f : Fin k → ι, ‖φ fun i => ∑ j, O j (f i) • e j‖ ^ 2 = ∑ h : Fin k → ι,
      ∑ h' : Fin k → ι, (∏ i, O (h i) (f i) * O (h' i) (f i)) *
        inner ℝ (φ fun i => e (h i)) (φ fun i => e (h' i)) := fun f => by
    rw [MultilinearMap.map_sum, ← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun h' _ => ?_
    rw [φ.map_smul_univ, φ.map_smul_univ, real_inner_smul_left, real_inner_smul_right, ← mul_assoc,
      Finset.prod_mul_distrib]
  have h2 : ∀ h h' : Fin k → ι, ∑ f : Fin k → ι, ∏ i, O (h i) (f i) * O (h' i) (f i) =
      if h = h' then 1 else 0 := fun h h' => by
    have h3 := Finset.prod_univ_sum (fun _ : Fin k => (Finset.univ : Finset ι))
      fun i j => O (h i) j * O (h' i) j
    rw [Fintype.piFinset_univ] at h3
    have h4 : ∀ i, ∑ j, O (h i) j * O (h' i) j = if h i = h' i then 1 else 0 := fun i => by
      have := congrFun (congrFun hO (h i)) (h' i)
      rwa [Matrix.mul_apply, Matrix.one_apply] at this
    rw [← h3]
    simp only [h4]
    split_ifs with h5
    · simp [h5]
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 h5
      exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
  simp only [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, h2, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    if_true, real_inner_self_eq_norm_sq]

end Orthogonal

open Hyperbolic Topology Filter

attribute [local instance] halfSpaceChart

/-- The action of a matrix in the coordinates `(z, t)`. -/
def actionCoords (g : SL(2, ℂ)) (q : ℂ × ℝ) : ℂ × ℝ :=
  let d : ℝ := Complex.normSq (g 1 0 * q.1 + g 1 1) + Complex.normSq (g 1 0) * q.2 ^ 2
  (((g 0 0 * q.1 + g 0 1) * (starRingEnd ℂ) (g 1 0 * q.1 + g 1 1) +
    g 0 0 * (starRingEnd ℂ) (g 1 0) * (q.2 : ℂ) ^ 2) / (d : ℂ), q.2 / d)

theorem actionCoords_coords (g : SL(2, ℂ)) (x : UpperHalfSpace) :
    actionCoords g x.coords = (g • x).coords :=
  rfl

theorem differentiableAt_actionCoords (g : SL(2, ℂ)) (x : UpperHalfSpace) :
    DifferentiableAt ℝ (actionCoords g) x.coords := by
  let d : ℂ × ℝ → ℝ := fun q =>
    Complex.normSq (g 1 0 * q.1 + g 1 1) + Complex.normSq (g 1 0) * q.2 ^ 2
  have h1 : d x.coords ≠ 0 := (UpperHalfSpace.denom_pos g x).ne'
  have h2 : DifferentiableAt ℝ d x.coords := by
    simp only [d, Complex.normSq_apply]
    fun_prop
  have h3 : DifferentiableAt ℝ (fun q : ℂ × ℝ => (g 0 0 * q.1 + g 0 1) *
      (starRingEnd ℂ) (g 1 0 * q.1 + g 1 1) + g 0 0 * (starRingEnd ℂ) (g 1 0) * (q.2 : ℂ) ^ 2)
      x.coords := by
    fun_prop
  have h4 : DifferentiableAt ℝ (fun q => (d q : ℂ)) x.coords :=
    Complex.ofRealCLM.differentiableAt.comp _ h2
  have h5 := (h3.fun_mul (h4.fun_inv (Complex.ofReal_ne_zero.2 h1))).prodMk
    (differentiableAt_snd.fun_mul (h2.fun_inv h1))
  simp only [← div_eq_mul_inv] at h5
  exact h5

/-- The squared Euclidean length in the coordinates `(z, t)`. -/
def lengthSq (v : ℂ × ℝ) : ℝ := Complex.normSq v.1 + v.2 ^ 2

theorem lengthSq_smul (s : ℝ) (v : ℂ × ℝ) : lengthSq (s • v) = s ^ 2 * lengthSq v := by
  simp only [lengthSq, Prod.smul_fst, Prod.smul_snd, Complex.real_smul, map_mul,
    Complex.normSq_ofReal, smul_eq_mul]
  ring

theorem lengthSq_coords_sub (g : SL(2, ℂ)) (x y : UpperHalfSpace) :
    lengthSq ((g • y).coords - (g • x).coords) =
      (g • y).t * (g • x).t / (y.t * x.t) * lengthSq (y.coords - x.coords) := by
  have h := congrArg Real.cosh (dist_smul g y x)
  rw [UpperHalfSpace.cosh_dist, UpperHalfSpace.cosh_dist, add_right_inj] at h
  have h1 := (g • y).t_pos
  have h2 := (g • x).t_pos
  have h3 := y.t_pos
  have h4 := x.t_pos
  rw [div_eq_div_iff (by positivity) (by positivity)] at h
  change Complex.normSq ((g • y).z - (g • x).z) + ((g • y).t - (g • x).t) ^ 2 =
    _ * (Complex.normSq (y.z - x.z) + (y.t - x.t) ^ 2)
  rw [div_mul_eq_mul_div, eq_div_iff (by positivity)]
  linarith

/-- The action in the coordinates is conformal, and the factor is the quotient of the heights. -/
theorem lengthSq_fderiv_actionCoords (g : SL(2, ℂ)) (x : UpperHalfSpace) (v : ℂ × ℝ) :
    lengthSq (fderiv ℝ (actionCoords g) x.coords v) = ((g • x).t / x.t) ^ 2 * lengthSq v := by
  have hx := x.t_pos
  have h1 := ((differentiableAt_actionCoords g x).hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero
  have hE : Continuous lengthSq := by
    unfold lengthSq
    fun_prop
  have h2 := (hE.tendsto _).comp h1
  have h0 : Continuous fun s : ℝ => x.coords + s • v := by fun_prop
  have h00 : x.coords + (0 : ℝ) • v = x.coords := by rw [zero_smul, add_zero]
  have h3 : Tendsto (fun s : ℝ => (actionCoords g (x.coords + s • v)).2 * (g • x).t /
      ((x.coords + s • v).2 * x.t) * lengthSq v) (𝓝[≠] 0)
      (𝓝 (((g • x).t / x.t) ^ 2 * lengthSq v)) := by
    have h5 : ContinuousAt (fun s : ℝ => actionCoords g (x.coords + s • v)) 0 :=
      ContinuousAt.comp (g := actionCoords g)
        (by rw [h00]; exact (differentiableAt_actionCoords g x).continuousAt) h0.continuousAt
    have h6 : ContinuousAt (fun s : ℝ => (actionCoords g (x.coords + s • v)).2 * (g • x).t /
        ((x.coords + s • v).2 * x.t) * lengthSq v) 0 := by
      refine ((h5.snd.mul continuousAt_const).div (h0.continuousAt.snd.mul continuousAt_const)
        ?_).mul continuousAt_const
      change (x.coords + (0 : ℝ) • v).2 * x.t ≠ 0
      rw [h00]
      exact (mul_pos hx hx).ne'
    have h7 := h6.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    rw [h00, actionCoords_coords] at h7
    convert h7 using 2
    simp only [UpperHalfSpace.coords_snd]
    ring
  refine tendsto_nhds_unique h2 (h3.congr' ?_)
  have h8 : 0 < (x.coords + (0 : ℝ) • v).2 := by rwa [h00]
  have h4 : ∀ᶠ s : ℝ in 𝓝[≠] 0, 0 < (x.coords + s • v).2 :=
    nhdsWithin_le_nhds (h0.snd.continuousAt.eventually (lt_mem_nhds h8))
  filter_upwards [h4, self_mem_nhdsWithin] with s hs hs0
  obtain ⟨y, hy⟩ : ∃ y : UpperHalfSpace, y.coords = x.coords + s • v :=
    ⟨UpperHalfSpace.mk _ _ hs, rfl⟩
  have h5 : y.coords - x.coords = s • v := by rw [hy, add_sub_cancel_left]
  have h6 : s ≠ 0 := hs0
  rw [Function.comp_apply, ← hy, actionCoords_coords, actionCoords_coords, lengthSq_smul,
    lengthSq_coords_sub, h5, lengthSq_smul]
  simp only [UpperHalfSpace.coords_snd]
  field_simp

/-- The derivative of the action is that of the action in the coordinates. -/
theorem hasMFDerivAt_smul (g : SL(2, ℂ)) (x : UpperHalfSpace) :
    HasMFDerivAt 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) (g • · : UpperHalfSpace → UpperHalfSpace) x
      (fderiv ℝ (actionCoords g) x.coords) := by
  refine ⟨(isometry_smul UpperHalfSpace g).continuous.continuousAt,
    ((differentiableAt_actionCoords g x).hasFDerivAt.congr_of_eventuallyEq ?_).hasFDerivWithinAt⟩
  filter_upwards [UpperHalfSpace.isOpenEmbedding_coords.isOpen_range.mem_nhds ⟨x, rfl⟩]
  rintro _ ⟨y, rfl⟩
  exact congrArg (fun z : UpperHalfSpace => (g • z).coords)
    ((extChartAt 𝓘(ℝ, ℂ × ℝ) x).left_inv (by
      rw [extChartAt_source]
      exact Set.mem_univ y))

/-- The derivative of the action of a product. -/
theorem fderiv_actionCoords_mul (g h : SL(2, ℂ)) (x : UpperHalfSpace) :
    fderiv ℝ (actionCoords (g * h)) x.coords =
      fderiv ℝ (actionCoords g) (h • x).coords ∘L fderiv ℝ (actionCoords h) x.coords := by
  have h1 : ((g * h) • · : UpperHalfSpace → UpperHalfSpace) = (g • ·) ∘ (h • ·) :=
    funext fun y => mul_smul g h y
  exact hasMFDerivAt_unique (h1 ▸ hasMFDerivAt_smul (g * h) x)
    ((hasMFDerivAt_smul g (h • x)).comp x (hasMFDerivAt_smul h x))

/-- The three unit vectors in the coordinates `(z, t)`. -/
abbrev unitVector : Fin 3 → ℂ × ℝ := ![((1 : ℂ), (0 : ℝ)), (Complex.I, 0), (0, 1)]

/-- A conformal linear map is given by an orthogonal matrix. -/
theorem exists_orthogonal {D : ℂ × ℝ →L[ℝ] ℂ × ℝ} {c : ℝ} (hc : c ≠ 0)
    (hD : ∀ v, lengthSq (D v) = c ^ 2 * lengthSq v) : ∃ O : Matrix (Fin 3) (Fin 3) ℝ,
      O * O.transpose = 1 ∧ ∀ j, D (unitVector j) = ∑ i, O i j • c • unitVector i := by
  let p : ℂ × ℝ → Fin 3 → ℝ := fun v => ![v.1.re, v.1.im, v.2]
  have h1 : ∀ v w, p v ⬝ᵥ p w = (lengthSq (v + w) - lengthSq v - lengthSq w) / 2 := fun v w => by
    simp only [p, lengthSq, Complex.normSq_apply, dotProduct, Fin.sum_univ_three, Prod.fst_add,
      Prod.snd_add, Complex.add_re, Complex.add_im]
    simp
    ring
  have h2 : ∀ v w, p (D v) ⬝ᵥ p (D w) = c ^ 2 * (p v ⬝ᵥ p w) := fun v w => by
    rw [h1, h1, ← map_add, hD, hD, hD]
    ring
  refine ⟨.of fun i j => p (D (unitVector j)) i / c, mul_eq_one_comm.1 ?_, fun j => ?_⟩
  · ext i j
    have h3 := h2 (unitVector i) (unitVector j)
    rw [Matrix.mul_apply]
    change ∑ k, p (D (unitVector i)) k / c * (p (D (unitVector j)) k / c) = _
    simp only [div_mul_div_comm, ← Finset.sum_div]
    rw [← dotProduct, h3, sq, mul_div_cancel_left₀ _ (mul_ne_zero hc hc)]
    fin_cases i <;> fin_cases j <;> simp [p]
  · simp only [Matrix.of_apply, smul_smul, div_mul_cancel₀ _ hc, Fin.sum_univ_three]
    refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp [p]

end Published2.FlatForm
