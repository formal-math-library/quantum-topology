/-
Coordinates of the symmetric matrices in which the double cover by the projective plane is a square.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.FurtherProofs.SkeinTriangle.Cone
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Coordinates of the symmetric matrices near the branch set

The projective plane consists of the pairs of points of the sphere, up to their order, and complex
conjugation is the antipodal map of both points.  Let `m + w` be one point and `m - w` the antipode
of the other one.  Then the conjugate pair has the same `m` and the opposite `w`, so `m` and the
square of `w` are coordinates of the symmetric matrices near those of rank one.

## Main definitions

* `FurtherProofs.SkeinTriangle.ConeModel.model`: the matrix to a scale `l` and the numbers `m` and
  `β`.
* `FurtherProofs.SkeinTriangle.ConeModel.lift`: the point of the double cover to `l`, `m` and `w`.

## Main results

* `FurtherProofs.SkeinTriangle.ConeModel.coneMap_lift`: in these coordinates the double cover is
  the square.
* `FurtherProofs.SkeinTriangle.ConeModel.isLocalDiffeomorphAt_frame_model`,
  `FurtherProofs.SkeinTriangle.ConeModel.isLocalDiffeomorphAt_lift`: they are smooth coordinates.
* `FurtherProofs.SkeinTriangle.ConeModel.frame_model_mem_cone_iff`: the matrices of rank one.
-/

open scoped Manifold ContDiff ComplexConjugate
open Kirby (ProjectivePlane toR4)
open Kirby.ProjectivePlane
open FurtherProofs.InstantonKnot.Circuit

noncomputable section

namespace FurtherProofs.SkeinTriangle

/-- Smooth maps between manifolds of the same dimension are local diffeomorphisms where no vector
is in the kernel of the derivative. -/
theorem isLocalDiffeomorphAt_of_forall_eq_zero {E F H K M N : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [TopologicalSpace H] [TopologicalSpace K] {I : ModelWithCorners ℝ E H}
    [I.Boundaryless] {J : ModelWithCorners ℝ F K} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [TopologicalSpace N] [ChartedSpace K N] [IsManifold J ∞ N]
    (hd : Module.finrank ℝ E = Module.finrank ℝ F) {f : M → N} (hf : ContMDiff I J ∞ f) {x : M}
    (h : ∀ v : TangentSpace I x, mfderiv I J f x v = 0 → v = 0) : IsLocalDiffeomorphAt I J ∞ f x :=
  have hi := (injective_iff_map_eq_zero (mfderiv I J f x)).2 h
  Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) BoundarylessManifold.isInteriorPoint
    (.of_forall hf) ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (mfderiv I J f x).toLinearMap) hd).1 hi⟩

/-- The line of a vector depends smoothly on the vector. -/
theorem contMDiff_mk {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {z : E → Fin 3 → ℂ}
    (h0 : ∀ x, z x ≠ 0) (hz : ∀ i, ContDiff ℝ ∞ fun x => z x i) :
    ContMDiff 𝓘(ℝ, E) (𝓡 4) ∞ fun x => mk ⟨z x, h0 x⟩ := fun x => by
  obtain ⟨k, hk⟩ := Function.ne_iff.1 (h0 x)
  have h1 (i) : ContDiffAt ℝ ∞ (fun x => z x i / z x k) x := by
    simp only [div_eq_mul_inv]
    exact (hz i).contDiffAt.mul ((hz k).contDiffAt.inv hk)
  refine ((contMDiff_chartInv k).contMDiffAt.comp x (toR4.contDiff.contDiffAt.comp x
    ((h1 (k.succAbove 0)).prodMk (h1 (k.succAbove 1)))).contMDiffAt).congr_of_eventuallyEq ?_
  filter_upwards [(hz k).continuous.continuousAt.eventually_ne hk] with y hy
  exact (chartInv_chartFun (mk_mem_affine.2 hy)).symm

namespace ConeModel

/-- Coordinates of the symmetric matrices, up to multiples of the identity. -/
def frame : (ℂ × ℂ × ℝ) ≃L[ℝ] ℂ × EuclideanSpace ℝ (Fin 3) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun q => (⟨q.2.2, 2 * √3 * q.1.re⟩, !₂[2 * q.1.im, 2 * q.2.1.im, 2 * q.2.1.re])
      invFun := fun A => (⟨A.1.im / (2 * √3), A.2 0 / 2⟩, ⟨A.2 2 / 2, A.2 1 / 2⟩, A.1.re)
      map_add' := fun q q' => by
        refine Prod.ext (Complex.ext ?_ ?_) (PiLp.ext fun i => ?_)
        · simp
        · simp [mul_add]
        · fin_cases i <;> simp [mul_add]
      map_smul' := fun c q => by
        refine Prod.ext (Complex.ext ?_ ?_) (PiLp.ext fun i => ?_)
        · simp
        · simp [mul_left_comm]
        · fin_cases i <;> simp [mul_left_comm]
      left_inv := fun q => by
        refine Prod.ext (Complex.ext ?_ ?_) (Prod.ext (Complex.ext ?_ ?_) ?_) <;> simp
      right_inv := fun A => by
        refine Prod.ext (Complex.ext ?_ ?_) (PiLp.ext fun i => ?_)
        · simp
        · simp
          field_simp
        · fin_cases i <;> simp <;> field_simp }

/-- The matrix to the scale `l` and the numbers `m` and `β`. -/
def model (x : ℝ × ℂ × ℂ) : ℂ × ℂ × ℝ :=
  x.1 • (x.2.1 ^ 2 - x.2.2, x.2.1 * (1 - Complex.normSq x.2.1) + conj x.2.1 * x.2.2,
    (1 - Complex.normSq x.2.1) ^ 2 - 2 * Complex.normSq x.2.1 - 2 * (conj x.2.1 ^ 2 * x.2.2).re +
      Complex.normSq x.2.2)

/-- The vector to the numbers `m` and `w`.  It is real where `w` is zero. -/
def point (m w : ℂ) : Fin 3 → ℂ :=
  ![1 - (m + w) * conj (m - w), m + w + conj (m - w), Complex.I * (conj (m - w) - (m + w))]

/-- The matrices of these vectors: the number `β` is the square of `w`. -/
theorem smul_vectorMap_point (l : ℝ) (m w : ℂ) :
    l • vectorMap (point m w) = frame (model (l, m, w ^ 2)) := by
  simp only [vectorMap, ← Complex.normSq_eq_norm_sq]
  refine Prod.ext (Complex.ext ?_ ?_) (PiLp.ext fun i => ?_)
  · simp [point, Fin.sum_univ_three, coe_root, frame, model, Complex.normSq_apply, sq]
    ring
  · simp [point, Fin.sum_univ_three, coe_root, frame, model, Complex.normSq_apply, sq]
    ring
  · fin_cases i <;> simp [point, frame, model, Complex.normSq_apply, sq] <;> ring

/-- The other numbers with the same matrix: the two points of the sphere are exchanged. -/
def opposite (x : ℝ × ℂ × ℂ) : ℝ × ℂ × ℂ :=
  (x.1 * Complex.normSq (x.2.1 ^ 2 - x.2.2), -conj x.2.1 / (conj x.2.1 ^ 2 - conj x.2.2),
    conj x.2.2 / (conj x.2.1 ^ 2 - conj x.2.2) ^ 2)

/-- Opposite numbers give the same matrix. -/
theorem model_opposite {x : ℝ × ℂ × ℂ} (hx : conj x.2.1 ^ 2 - conj x.2.2 ≠ 0) :
    model (opposite x) = model x := by
  obtain ⟨l, m, β⟩ := x
  have hx' : m ^ 2 - β ≠ 0 := fun h => hx (by rw [← map_pow, ← map_sub, h, map_zero])
  refine Prod.ext ?_ (Prod.ext ?_ (Complex.ofReal_injective ?_)) <;>
    simp only [opposite, model, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Complex.real_smul,
      Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_pow,
      Complex.ofReal_one, Complex.ofReal_ofNat, Complex.re_eq_add_conj, ← Complex.mul_conj] <;>
    simp only [map_sub, map_pow, map_neg, map_mul, map_div₀, Complex.conj_conj] <;> field_simp <;>
    ring

theorem continuousAt_opposite {x : ℝ × ℂ × ℂ} (hx : conj x.2.1 ^ 2 - conj x.2.2 ≠ 0) :
    ContinuousAt opposite x := by
  unfold opposite
  have h1 : Continuous fun z : ℂ => conj z := Complex.continuous_conj
  have h2 : Continuous fun z : ℂ => Complex.normSq z := Complex.continuous_normSq
  fun_prop (disch := simpa using hx)

/-- A matrix of rank one determines its numbers up to this change. -/
theorem eq_or_eq_opposite {x x' : ℝ × ℂ × ℂ} (hx : 0 < x.1) (hx' : 0 < x'.1) (h0 : x.2.2 = 0)
    (h0' : x'.2.2 = 0) (h : model x = model x') : x' = x ∨ x.2.1 ≠ 0 ∧ x' = opposite x := by
  obtain ⟨⟨l, m, β⟩, l', m', β'⟩ := x, x'
  obtain ⟨hl, hl'⟩ : 0 < l ∧ 0 < l' := ⟨hx, hx'⟩
  obtain ⟨rfl, rfl⟩ : β = 0 ∧ β' = 0 := ⟨h0, h0'⟩
  have h1 := congrArg (fun A : ℂ × ℂ × ℝ => A.1) h
  have h2 := congrArg (fun A : ℂ × ℂ × ℝ => A.2.1) h
  have h3 := congrArg (fun A : ℂ × ℂ × ℝ => A.2.2) h
  simp [model] at h1 h2 h3
  by_cases hm : m = 0
  · have hm' : m' = 0 := by simpa [hm, hl'.ne'] using h1.symm
    rw [hm, hm', map_zero] at h3
    rw [hm, hm']
    exact .inl (congrArg (·, _) (by linear_combination -h3))
  obtain ⟨r, rfl, rfl⟩ : ∃ r : ℝ, l = l' * r ^ 2 ∧ m' = r * m := by
    have h4 : √(l / l') ^ 2 = l / l' := Real.sq_sqrt (by positivity)
    have h5 : m' ^ 2 = (√(l / l') * m) ^ 2 := by
      rw [mul_pow, ← Complex.ofReal_pow, h4, Complex.ofReal_div, div_mul_eq_mul_div, h1,
        mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 hl'.ne')]
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h5 with h6 | h6
    · exact ⟨√(l / l'), by rw [h4, mul_div_cancel₀ _ hl'.ne'], h6⟩
    · exact ⟨-√(l / l'), by rw [neg_sq, h4, mul_div_cancel₀ _ hl'.ne'],
        by rw [h6, Complex.ofReal_neg, neg_mul]⟩
  have hr : r ≠ 0 := by
    rintro rfl
    simp at hl
  have h4 : (r - 1) * (r * Complex.normSq m + 1) = 0 := by
    refine Complex.ofReal_injective (mul_left_cancel₀ (a := l' * r * m) (by simp [*, hl'.ne']) ?_)
    rw [map_mul, Complex.normSq_ofReal] at h2
    push_cast at h2 ⊢
    linear_combination h2
  rcases mul_eq_zero.1 h4 with h5 | h5
  · left
    rw [sub_eq_zero.1 h5]
    simp
  · refine .inr ⟨hm, ?_⟩
    have hm' : conj m ≠ 0 := (map_ne_zero _).2 hm
    simp only [opposite, sub_zero, map_zero, zero_div]
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · change l' = l' * r ^ 2 * Complex.normSq (m ^ 2)
      rw [map_pow]
      linear_combination -l' * (r * Complex.normSq m - 1) * h5
    · change r * m = -conj m / conj m ^ 2
      have h6 := congrArg Complex.ofReal h5
      push_cast at h6
      rw [← Complex.mul_conj] at h6
      field_simp
      linear_combination h6

theorem contDiff_model : ContDiff ℝ ∞ model := by
  have h1 : ContDiff ℝ ∞ fun z : ℂ => Complex.normSq z := by
    simp_rw [Complex.normSq_apply]
    exact (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
      (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)
  have h2 : ContDiff ℝ ∞ fun z : ℂ => conj z := Complex.conjCLE.contDiff
  have h3 : ContDiff ℝ ∞ fun z : ℂ => z.re := Complex.reCLM.contDiff
  have h4 : ContDiff ℝ ∞ fun z : ℂ => z.im := Complex.imCLM.contDiff
  have h5 : ContDiff ℝ ∞ fun x : ℝ => (x : ℂ) := Complex.ofRealCLM.contDiff
  unfold model
  fun_prop

private theorem ofReal_model (l : ℝ) (m β : ℂ) : ((model (l, m, β)).2.2 : ℂ) =
    l * ((1 - m * conj m) ^ 2 - 2 * (m * conj m) - (conj m ^ 2 * β + m ^ 2 * conj β) +
      β * conj β) := by
  simp only [model, Prod.smul_snd, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_add,
    Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_one, Complex.ofReal_ofNat,
    Complex.re_eq_add_conj, ← Complex.mul_conj, map_mul, map_pow, Complex.conj_conj]
  ring

private theorem one_add_mul_conj_ne_zero (m : ℂ) : 1 + m * conj m ≠ 0 := by
  rw [Complex.mul_conj, ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.ofReal_ne_zero]
  exact (add_pos_of_pos_of_nonneg one_pos (Complex.normSq_nonneg m)).ne'

private theorem hasDerivAt_add_mul (a b : ℂ) : HasDerivAt (fun t : ℝ => a + t * b) b 0 := by
  simpa using (((hasDerivAt_id (0 : ℝ)).ofReal_comp).mul_const b).const_add a

/-- The derivative of the model at the matrices of rank one is injective. -/
theorem eq_zero_of_fderiv_model {l : ℝ} (hl : l ≠ 0) {m : ℂ} {v : ℝ × ℂ × ℂ}
    (h : fderiv ℝ model (l, m, 0) v = 0) : v = 0 := by
  obtain ⟨r, μ, γ⟩ := v
  have h1 : HasDerivAt (fun t : ℝ => model ((l, m, 0) + t • (r, μ, γ))) 0 0 := by
    rw [← h]
    exact ((contDiff_model.differentiable (by simp)) (l, m, 0)).hasFDerivAt.hasLineDerivAt _
  have hc (L : ℂ × ℂ × ℝ →L[ℝ] ℂ) {g : ℝ → ℂ} {d : ℂ} (hg : HasDerivAt g d 0)
      (e : ∀ t : ℝ, L (model ((l, m, 0) + t • (r, μ, γ))) = g t) : d = 0 := by
    have h2 := L.hasFDerivAt.comp_hasDerivAt 0 h1
    rw [map_zero] at h2
    exact (hg.congr_of_eventuallyEq (.of_forall e)).unique h2
  have hl' := hasDerivAt_add_mul l r
  have hm := hasDerivAt_add_mul m μ
  have hm' := hasDerivAt_add_mul (conj m) (conj μ)
  have hβ := hasDerivAt_add_mul 0 γ
  have hβ' := hasDerivAt_add_mul 0 (conj γ)
  have e1 := hc (.fst ℝ ℂ _) (hl'.fun_mul ((hm.fun_pow 2).fun_sub hβ)) fun t => by
    simp [model]
  have e2 := hc ((ContinuousLinearMap.fst ℝ ℂ _).comp (.snd ℝ ℂ _))
    (hl'.fun_mul ((hm.fun_mul ((hm.fun_mul hm').const_sub 1)).fun_add (hm'.fun_mul hβ)))
    fun t => by
      simp [model, ← Complex.mul_conj]
      ring
  have e3 := hc (Complex.ofRealCLM.comp ((ContinuousLinearMap.snd ℝ ℂ _).comp (.snd ℝ ℂ _)))
    (hl'.fun_mul (((((hm.fun_mul hm').const_sub 1).fun_pow 2).fun_sub
      ((hm.fun_mul hm').const_mul 2)).fun_sub (((hm'.fun_pow 2).fun_mul hβ).fun_add
        ((hm.fun_pow 2).fun_mul hβ')) |>.fun_add (hβ.fun_mul hβ')))
    fun t => (ofReal_model _ _ _).trans (by simp)
  simp at e1 e2 e3
  have hl₀ : (l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hl
  have ht := one_add_mul_conj_ne_zero m
  have e4 : (r : ℂ) * m + l * (μ - m ^ 2 * conj μ) = 0 := by
    linear_combination conj m * e1 + e2
  have e4' : (r : ℂ) * conj m + l * (conj μ - conj m ^ 2 * μ) = 0 := by
    simpa using congrArg conj e4
  have e1' : (r : ℂ) * conj m ^ 2 + l * (2 * conj m * conj μ - conj γ) = 0 := by
    simpa [map_ofNat] using congrArg conj e1
  have hr : (r : ℂ) = 0 := by
    refine (mul_eq_zero.1 (?_ : (r : ℂ) * (1 + m * conj m) ^ 3 = 0)).resolve_right
      (pow_ne_zero _ ht)
    linear_combination (1 - m * conj m) * (e3 - conj m ^ 2 * e1 - m ^ 2 * e1') +
      4 * (conj m * e4 + m * e4')
  have hμ : μ = 0 := by
    refine (mul_eq_zero.1 (?_ : (l * (1 + m * conj m)) * μ = 0)).resolve_left (mul_ne_zero hl₀ ht)
    linear_combination e4 - m / 4 * (e3 - conj m ^ 2 * e1 - m ^ 2 * e1') +
      (m * (1 - 4 * (m * conj m) - (m * conj m) ^ 2) / 4 - m) * hr
  have hγ : γ = 0 := by
    rw [hr, hμ] at e1
    simpa [hl] using e1
  rw [Complex.ofReal_eq_zero.1 hr, hμ, hγ]
  rfl

/-- At the matrices of rank one the model is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_frame_model {l : ℝ} (hl : l ≠ 0) (m : ℂ) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ × ℂ) 𝓘(ℝ, ℂ × EuclideanSpace ℝ (Fin 3)) ∞
      (fun x => frame (model x)) (l, m, 0) := by
  have h1 : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ × ℝ) ∞ model (l, m, 0) := by
    refine isLocalDiffeomorphAt_of_forall_eq_zero (by simp) contDiff_model.contMDiff fun v hv => ?_
    rw [mfderiv_eq_fderiv] at hv
    exact eq_zero_of_fderiv_model hl hv
  exact h1.comp _ _ (frame.toDiffeomorph.isLocalDiffeomorph _)

theorem point_ne_zero (m w : ℂ) : point m w ≠ 0 := fun h => by
  have h0 : 1 - (m + w) * conj (m - w) = 0 := congrFun h 0
  have h1 : m + w + conj (m - w) = 0 := congrFun h 1
  have h2 : Complex.I * (conj (m - w) - (m + w)) = 0 := congrFun h 2
  have h3 : m + w = 0 := by linear_combination h1 / 2 + Complex.I / 2 * h2 -
    (conj (m - w) - (m + w)) / 2 * Complex.I_mul_I
  rw [h3, zero_mul, sub_zero] at h0
  exact one_ne_zero h0

/-- The point of the double cover to the scale `l` and the numbers `m` and `w`. -/
def lift (x : ℝ × ℂ × ℂ) : ℝ × ProjectivePlane :=
  (x.1 * ∑ j, ‖point x.2.1 x.2.2 j‖ ^ 2, mk ⟨point x.2.1 x.2.2, point_ne_zero _ _⟩)

theorem lift_fst_pos {l : ℝ} (hl : 0 < l) (m w : ℂ) : 0 < (lift (l, m, w)).1 :=
  mul_pos hl (sum_norm_sq_pos (point_ne_zero m w))

/-- In these coordinates the double cover is the square. -/
theorem coneMap_lift (l : ℝ) (m w : ℂ) :
    coneMap (lift (l, m, w)) = frame (model (l, m, w ^ 2)) := by
  rw [← smul_vectorMap_point, ← coneMap_mk (point_ne_zero m w)]
  exact mul_smul l (∑ j, ‖point m w j‖ ^ 2) _

/-- Conjugate points have opposite numbers `w`. -/
theorem conjugate_lift (l : ℝ) (m w : ℂ) :
    conjugate (lift (l, m, w)).2 = (lift (l, m, -w)).2 := by
  refine (conjugate_mk _).trans (congrArg mk (Subtype.ext (funext fun i => ?_)))
  change conj (point m w i) = point m (-w) i
  fin_cases i <;> simp [point] <;> ring

theorem conjugate_lift_eq_iff {l : ℝ} {m w : ℂ} :
    conjugate (lift (l, m, w)).2 = (lift (l, m, w)).2 ↔ w = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [conjugate_lift, h, neg_zero]⟩
  rw [conjugate_lift] at h
  obtain ⟨a, ha⟩ := mk_eq_mk_iff.1 h
  have h0 : a * (1 - (m + w) * conj (m - w)) = 1 - (m + -w) * conj (m - -w) := congrFun ha 0
  have h1 : a * (m + w + conj (m - w)) = m + -w + conj (m - -w) := congrFun ha 1
  have h2 : a * (Complex.I * (conj (m - w) - (m + w))) =
    Complex.I * (conj (m - -w) - (m + -w)) := congrFun ha 2
  have h3 : a * conj (m - w) - a * (m + w) = conj (m - -w) - (m + -w) :=
    mul_left_cancel₀ Complex.I_ne_zero (by linear_combination h2)
  have h4 : (a - 1) * (1 + (m - w) * conj (m - w)) = 0 := by
    simp only [map_sub, map_neg] at h0 h1 h3 ⊢
    linear_combination h0 + (conj m - conj w) / 2 * (h1 - h3) + (m - w) / 2 * (h1 + h3)
  rw [sub_eq_zero.1 ((mul_eq_zero.1 h4).resolve_right (one_add_mul_conj_ne_zero _))] at h1 h3
  simp only [map_sub, map_neg] at h1 h3
  linear_combination (h1 - h3) / 4

private theorem mul_pairing_lift (l : ℝ) (m w : ℂ) (i j : Fin 3) :
    (lift (l, m, w)).1 * pairing (lift (l, m, w)).2 (i, j) =
      l * (point m w i * conj (point m w j)) := by
  have h1 := sum_mul_conj_ne_zero ⟨point m w, point_ne_zero m w⟩
  have h2 : ((∑ k, ‖point m w k‖ ^ 2 : ℝ) : ℂ) = ∑ k, point m w k * conj (point m w k) := by
    simp [Complex.mul_conj']
  change ((l * ∑ k, ‖point m w k‖ ^ 2 : ℝ) : ℂ) * (point m w i * conj (point m w j) /
    ∑ k, point m w k * conj (point m w k)) = _
  rw [Complex.ofReal_mul, h2, mul_assoc, mul_div_cancel₀ _ h1]

theorem contMDiff_lift : ContMDiff 𝓘(ℝ, ℝ × ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 4)) ∞ lift := by
  have h1 (i : Fin 3) : ContDiff ℝ ∞ fun x : ℝ × ℂ × ℂ => point x.2.1 x.2.2 i := by
    have h2 : ContDiff ℝ ∞ fun z : ℂ => conj z := Complex.conjCLE.contDiff
    fin_cases i <;> simp only [point] <;> simp <;> fun_prop
  have h3 : ContDiff ℝ ∞ fun x : ℝ × ℂ × ℂ => x.1 * ∑ j, ‖point x.2.1 x.2.2 j‖ ^ 2 :=
    contDiff_fst.mul (ContDiff.sum fun i _ => (h1 i).norm_sq ℝ)
  exact h3.contMDiff.prodMk (contMDiff_mk _ h1)

/-- At the real points only imaginary vectors are in the kernel of the derivative of the double
cover. -/
theorem eq_zero_of_hasDerivAt_coneMap_lift {l : ℝ} (hl : l ≠ 0) {m : ℂ} {v : ℝ × ℂ × ℂ}
    (h : HasDerivAt (fun t : ℝ => coneMap (lift ((l, m, 0) + t • v))) 0 0) :
    v.1 = 0 ∧ v.2.1 = 0 := by
  have h1 : HasDerivAt (fun t : ℝ => l + t * v.1) v.1 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.1).const_add l
  have h2 := h1.prodMk
    ((hasDerivAt_add_mul m v.2.1).prodMk ((hasDerivAt_add_mul 0 v.2.2).fun_pow 2))
  have h3 := frame.hasFDerivAt.comp_hasDerivAt 0
    ((contDiff_model.differentiable (by simp) (l, m, 0)).hasFDerivAt.comp_hasDerivAt_of_eq 0 h2
      (by simp))
  have h4 := eq_zero_of_fderiv_model hl (frame.map_eq_zero_iff.1 (h3.unique
    (h.congr_of_eventuallyEq (.of_forall fun t => (coneMap_lift _ _ _).symm))))
  exact ⟨congrArg (fun x : ℝ × ℂ × ℂ => x.1) h4, congrArg (fun x : ℝ × ℂ × ℂ => x.2.1) h4⟩

/-- At the real points these are smooth coordinates of the double cover. -/
theorem isLocalDiffeomorphAt_lift {l : ℝ} (hl : l ≠ 0) (m : ℂ) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 4)) ∞ lift (l, m, 0) := by
  refine isLocalDiffeomorphAt_of_forall_eq_zero (by simp) contMDiff_lift
    fun (v : ℝ × ℂ × ℂ) hv => ?_
  have key {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {g : ℝ × ProjectivePlane → G}
      (hg : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 4)) 𝓘(ℝ, G) ∞ g) :
      HasDerivAt (fun t : ℝ => g (lift ((l, m, 0) + t • v))) 0 0 := by
    have h1 := ((hg.mdifferentiable (by simp) _).hasMFDerivAt.comp (l, m, 0)
      (contMDiff_lift.mdifferentiable (by simp) _).hasMFDerivAt).hasFDerivAt.hasLineDerivAt v
    exact h1.congr_deriv ((congrArg (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 4)) 𝓘(ℝ, G) g (lift (l, m, 0)))
      hv).trans (map_zero _))
  obtain ⟨r, μ, γ⟩ := v
  obtain ⟨rfl, rfl⟩ : r = 0 ∧ μ = 0 := eq_zero_of_hasDerivAt_coneMap_lift hl (key contMDiff_coneMap)
  have h1 (i j : Fin 3) : HasDerivAt (fun t : ℝ =>
      (l * (point m (0 + t * γ) i * conj (point m (0 + t * γ) j)) : ℂ)) 0 0 := by
    refine (key (contMDiff_fst.smul ((contMDiff_pairing i j).comp
      contMDiff_snd))).congr_of_eventuallyEq (.of_forall fun t => ?_)
    simpa using (mul_pairing_lift l m (0 + t * γ) i j).symm
  have h2 := ((((h1 1 2).fun_sub (h1 2 1)).const_mul m).fun_sub
    ((h1 2 0).fun_sub (h1 0 2))).fun_sub (((h1 0 1).fun_sub (h1 1 0)).const_mul Complex.I)
  have h3 := hasDerivAt_add_mul 0 γ
  have h4 := ((((h3.fun_mul (hasDerivAt_add_mul 0 (conj γ))).const_add
    (1 + m * conj m)).fun_mul h3).const_mul (4 * Complex.I * l)).unique
      (h2.congr_of_eventuallyEq (.of_forall fun t => by
        simp [point]
        ring))
  simp [one_add_mul_conj_ne_zero, hl] at h4
  rw [h4]
  rfl

/-- The matrices of rank one in the model. -/
theorem frame_model_mem_cone_iff {l : ℝ} (hl : 0 < l) {m β : ℂ} :
    frame (model (l, m, β)) ∈ cone ↔ β = 0 := by
  obtain ⟨w, rfl⟩ := IsAlgClosed.exists_pow_nat_eq β two_pos
  rw [← coneMap_lift, coneMap_mem_cone_iff (lift_fst_pos hl m w), conjugate_lift_eq_iff,
    sq_eq_zero_iff]

/-- All matrices of rank one are in the model. -/
theorem exists_frame_model_eq {A : ℂ × EuclideanSpace ℝ (Fin 3)} (hA : A ∈ cone) :
    ∃ (l : ℝ) (m : ℂ), 0 < l ∧ frame (model (l, m, 0)) = A := by
  obtain ⟨v, hv, h0, rfl⟩ : ∃ v : EuclideanSpace ℝ (Fin 3), v ≠ 0 ∧ 0 ≤ v 0 ∧
      A = (∑ k, (v k : ℂ) ^ 2 * root k, WithLp.toLp 2 fun k => v (k + 1) * v (k + 2)) := by
    obtain ⟨v, hv, rfl⟩ := hA
    rcases le_total 0 (v 0) with h | h
    · exact ⟨v, hv, h, rfl⟩
    · exact ⟨-v, neg_ne_zero.2 hv, neg_nonneg.2 h, by simp⟩
  have h1 : 0 < ‖v‖ + v 0 := add_pos_of_pos_of_nonneg (norm_pos_iff.2 hv) h0
  have h2 : v 1 ^ 2 + v 2 ^ 2 = (‖v‖ - v 0) * (‖v‖ + v 0) := by
    have := EuclideanSpace.real_norm_sq_eq v
    rw [Fin.sum_univ_three] at this
    linear_combination -this
  obtain ⟨r, m, hr, h3⟩ : ∃ (r : ℝ) (m : ℂ), 0 < r ∧ ∀ k, r * point m 0 k = v k := by
    refine ⟨(‖v‖ + v 0) / 2, ⟨v 1 / (‖v‖ + v 0), v 2 / (‖v‖ + v 0)⟩, by positivity, fun k => ?_⟩
    refine Complex.ext ?_ ?_ <;> fin_cases k <;> simp [point]
    · field_simp
      linear_combination -h2
    · field_simp
      ring
    · field_simp
      ring
    · exact .inr (by ring)
  have h4 (i j) : r ^ 2 * (point m 0 i * conj (point m 0 j)).re = v i * v j := by
    have h5 : (r * point m 0 i * conj (r * point m 0 j)).re = (v i * conj (v j : ℂ)).re := by
      rw [h3, h3]
    simp at h5 ⊢
    linear_combination h5
  refine ⟨r ^ 2, m, by positivity, ?_⟩
  have h5 := smul_vectorMap_point (r ^ 2) m 0
  rw [zero_pow two_ne_zero] at h5
  rw [← h5]
  refine Prod.ext ?_ (PiLp.ext fun k => h4 _ _)
  simp only [vectorMap, Prod.smul_fst, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Complex.ofReal_pow (v k), sq (v k), ← h4, Complex.mul_conj', ← Complex.ofReal_pow,
    Complex.ofReal_re, Complex.ofReal_mul, mul_assoc, Complex.real_smul]

end ConeModel

end FurtherProofs.SkeinTriangle
