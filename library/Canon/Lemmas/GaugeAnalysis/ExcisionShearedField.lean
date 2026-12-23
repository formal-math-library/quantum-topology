/-
An almost complex structure that continues the field and is no product near the core.
-/
import Canon.Lemmas.GaugeAnalysis.ExcisionProductTop

/-!
# A sheared structure

On the standard cobordism of two three-tori let `P` be the field along the plane that is
`|u|⁴ / (1 + s²)` times the direction of time, with `s = 2 x y` at `u = x + i y`; it is smooth on
the neck and vanishes at the origin.  The shear `v ↦ v + da(v) P` carries the product structure and
its metric to a structure that still sends time to the upward field and still multiplies the plane
by `i`, but does not preserve the tori over the rays.  So, next to the circle times the sphere, it
continues the field of the data and is no product structure.

## Main results

* `GaugeAnalysis.ExcisionProductTop.isCarriedAlong_shearedField`, `not_isNearCore_shearedField`.
* `GaugeAnalysis.ExcisionProductTop.exists_isCarriedAlong_not_isProductField`: on an actual standard
  cobordism for actual data.
-/

noncomputable section

namespace GaugeAnalysis.ExcisionProductTop

open scoped Manifold ContDiff Matrix Topology
open Set Filter InstantonWeb InstantonWeb.FlatModel
open FarTopology.Excision FarTopology.Excision.TorusModel FarTopology.Excision.TorusFields
open FarTopology.Excision.TorusExcision.StandardCobordism.IsProductField
open GaugeAnalysis.ProductField
open GaugeAnalysis.ExcisionDataExample (sphereExample upData pairUp circleField)
open GaugeAnalysis.ExcisionCylinderDatum (timedField)

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ finrank_real_complex_fact'
attribute [local instance] isManifold_pair_one isManifold_pair
  ExcisionDataExample.isManifold_pair_sphere_one ExcisionDataExample.isManifold_pair_sphere

/-- The shear by the vector `(p, q, 0, 0)` along the third coordinate. -/
def shearMatrix (p q : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0, p, 0; 0, 1, q, 0; 0, 0, 1, 0; 0, 0, 0, 1]

/-- The opposite shear is the inverse. -/
theorem shearMatrix_mul_neg (p q : ℝ) : shearMatrix p q * shearMatrix (-p) (-q) = 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [shearMatrix, Matrix.mul_apply, Fin.sum_univ_four]

/-- A shear has determinant one. -/
theorem det_shearMatrix (p q : ℝ) : (shearMatrix p q).det = 1 := by
  simp [shearMatrix, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]

/-- The first component of the field along the plane in a chart. -/
def shiftFst : ChartIndex → Coord 4 → ℝ
  | .inl _, x => shrink (x 0) (x 1)
  | .inr _, x => x 0 * (x 0 ^ 2 + x 1 ^ 2) / (2 * (1 + (2 * x 0 * x 1) ^ 2))

/-- The second component of the field along the plane in a chart. -/
def shiftSnd : ChartIndex → Coord 4 → ℝ
  | .inl _, _ => 0
  | .inr _, x => -(x 1 * (x 0 ^ 2 + x 1 ^ 2) / (2 * (1 + (2 * x 0 * x 1) ^ 2)))

/-- The shear in a chart. -/
def shear (i : ChartIndex) (x : Coord 4) : Matrix (Fin 4) (Fin 4) ℝ :=
  shearMatrix (shiftFst i x) (shiftSnd i x)

/-- The opposite shear in a chart. -/
def unshear (i : ChartIndex) (x : Coord 4) : Matrix (Fin 4) (Fin 4) ℝ :=
  shearMatrix (-shiftFst i x) (-shiftSnd i x)

/-- The two are inverse. -/
theorem shear_mul_unshear (i : ChartIndex) (x : Coord 4) : shear i x * unshear i x = 1 :=
  shearMatrix_mul_neg _ _

/-- The two are inverse. -/
theorem unshear_mul_shear (i : ChartIndex) (x : Coord 4) : unshear i x * shear i x = 1 :=
  mul_eq_one_comm.1 (shear_mul_unshear i x)

/-- The shears are smooth. -/
theorem contDiff_shift (i : ChartIndex) :
    ContDiff ℝ ∞ (shiftFst i) ∧ ContDiff ℝ ∞ (shiftSnd i) := by
  rcases i with k | c
  · refine ⟨?_, contDiff_const⟩
    have hc : ContDiff ℝ ∞ fun x : Coord 4 => Real.cos (x 1) :=
      Real.contDiff_cos.comp (by fun_prop)
    show ContDiff ℝ ∞ fun x : Coord 4 => shrink (x 0) (x 1)
    unfold shrink
    fun_prop
  · have hd : ∀ x : Coord 4, 2 * (1 + (2 * x 0 * x 1) ^ 2) ≠ 0 := fun x =>
      mul_ne_zero two_ne_zero (add_pos_of_pos_of_nonneg one_pos (sq_nonneg _)).ne'
    exact ⟨ContDiff.div (by fun_prop) (by fun_prop) hd,
      (ContDiff.div (by fun_prop) (by fun_prop) hd).neg⟩

/-- The entries of both shears are smooth. -/
theorem contDiff_shear (i : ChartIndex) (a b : Fin 4) :
    ContDiff ℝ ∞ (fun x => shear i x a b) ∧ ContDiff ℝ ∞ (fun x => unshear i x a b) := by
  obtain ⟨hp, hq⟩ := contDiff_shift i
  fin_cases a <;> fin_cases b <;> simp [shear, unshear, shearMatrix, contDiff_const] <;>
    first
      | exact ⟨hp, hp.neg⟩
      | exact ⟨hq, hq.neg⟩

/-- The passage between the pieces carries the field along the plane into itself. -/
theorem overlap_shear (k : Fin 2 × Coord 4) (c : Coord 4) (z : Coord 4) :
    jacobian overlap z * shear (.inr c) z = shear (.inl k) (overlap z) * jacobian overlap z := by
  have e1 : overlap z 1 = 2 * Real.arctan (2 * z 0 * z 1) := rfl
  have e0 : overlap z 0 = z 0 ^ 2 - z 1 ^ 2 := rfl
  have hd : (0 : ℝ) < 1 + (2 * z 0 * z 1) ^ 2 := by positivity
  have hcos : Real.cos (2 * Real.arctan (2 * z 0 * z 1)) =
      2 / (1 + (2 * z 0 * z 1) ^ 2) - 1 := by
    rw [Real.cos_two_mul, Real.cos_sq_arctan]
    ring
  simp only [shear, shiftFst, shiftSnd, shrink, e0, e1, hcos, jacobian_overlap]
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [shearMatrix, Matrix.mul_apply, Fin.sum_univ_four] <;> field_simp <;> ring

/-- The shear of the first piece depends on the height angle only up to whole turns. -/
theorem shear_congr (k l : Fin 2 × Coord 4) {x y : Coord 4} (h0 : x 0 = y 0)
    (h1 : Circle.exp (x 1) = Circle.exp (y 1)) : shear (.inl k) x = shear (.inl l) y := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h1
  simp only [shear, shiftFst, shiftSnd, shrink, h0, hm, Real.cos_add_int_mul_two_pi]

variable (S : torusExample.StandardCobordism)

/-- Changes of charts carry the shears into each other. -/
theorem lift_shear (i j : ChartIndex) (U : Set (Coord 4)) (ψ : Coord 4 → Coord 4)
    (hl : (atlas S).IsLift i j U ψ) {r : Coord 4} (hr : r ∈ U) :
    jacobian ψ r * shear i r = shear j (ψ r) * jacobian ψ r ∧
      jacobian ψ r * unshear i r = unshear j (ψ r) * jacobian ψ r := by
  suffices h : jacobian ψ r * shear i r = shear j (ψ r) * jacobian ψ r by
    refine ⟨h, ?_⟩
    calc jacobian ψ r * unshear i r
        = unshear j (ψ r) * shear j (ψ r) * jacobian ψ r * unshear i r := by
          rw [unshear_mul_shear, Matrix.one_mul]
      _ = unshear j (ψ r) * (shear j (ψ r) * jacobian ψ r) * unshear i r := by
          simp only [Matrix.mul_assoc]
      _ = unshear j (ψ r) * jacobian ψ r * (shear i r * unshear i r) := by
          rw [← h]
          simp only [Matrix.mul_assoc]
      _ = unshear j (ψ r) * jacobian ψ r := by rw [shear_mul_unshear, Matrix.mul_one]
  obtain ⟨hU, hsub, hmaps, hψ, hc⟩ := hl
  rcases i with ⟨k, c⟩ | c <;> rcases j with ⟨l, d⟩ | d
  · have e : ∀ q ∈ U, bodyParam l (ψ q) = bodyParam k q := fun q hq =>
      S.injOn_body ((bodyParam_mem_iff l _).2 (hmaps hq).2)
        ((bodyParam_mem_iff k q).2 (hsub hq).2) (hc q hq)
    rw [jacobian_eq_one hU hr hψ.continuousOn fun q hq => (exp_eq_of_bodyParam_eq (e q hq)).2,
      Matrix.one_mul, Matrix.mul_one]
    exact shear_congr _ _ (congrArg Prod.fst (e r hr)).symm
      ((exp_eq_of_bodyParam_eq (e r hr)).2 1).symm
  · have e : ∀ q ∈ U, q 0 = ψ q 0 ^ 2 - ψ q 1 ^ 2 ∧
        ∀ m, Circle.exp (q m) = Circle.exp (overlap (ψ q) m) := fun q hq =>
      exp_eq_of_body_eq_neck S (hsub hq).2 (hc q hq).symm
    have hM : jacobian overlap (ψ r) * jacobian ψ r = 1 := by
      rw [← jacobian_comp (contDiff_overlap.differentiable (by simp) _)
        ((hψ.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hr))]
      exact jacobian_eq_one hU hr (contDiff_overlap.continuous.comp_continuousOn hψ.continuousOn)
        fun q hq m => ((e q hq).2 m).symm
    rw [shear_congr (k, c) (k, c) ((e r hr).1 : r 0 = overlap (ψ r) 0) ((e r hr).2 1)]
    set M := jacobian overlap (ψ r)
    set N := jacobian ψ r
    calc N * shear (.inl (k, c)) (overlap (ψ r))
        = N * (shear (.inl (k, c)) (overlap (ψ r)) * M) * N := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, hM, Matrix.mul_one]
      _ = (N * M) * shear (.inr d) (ψ r) * N := by
          rw [← overlap_shear (k, c) d, ← Matrix.mul_assoc]
      _ = shear (.inr d) (ψ r) * N := by rw [mul_eq_one_comm.1 hM, Matrix.one_mul]
  · have e : ∀ q ∈ U, ψ q 0 = q 0 ^ 2 - q 1 ^ 2 ∧
        ∀ m, Circle.exp (ψ q m) = Circle.exp (overlap q m) := fun q hq =>
      exp_eq_of_body_eq_neck S (hmaps hq).2 (hc q hq)
    have hj : jacobian ψ r = jacobian overlap r := by
      ext a b
      simp [jacobian, fderiv_eq_of_exp_eq hU hr hψ.continuousOn
        contDiff_overlap.continuous.continuousOn fun q hq => (e q hq).2]
    rw [hj, shear_congr (l, d) (l, d) ((e r hr).1 : ψ r 0 = overlap r 0) ((e r hr).2 1)]
    exact overlap_shear (l, d) c r
  · have e : ∀ q ∈ U, neckParam (ψ q) = neckParam q := fun q hq => S.injective_neck (hc q hq)
    have h0 : ψ r 0 = r 0 := by simpa [neckParam] using congrArg (fun p => p.2.re) (e r hr)
    have h1 : ψ r 1 = r 1 := by simpa [neckParam] using congrArg (fun p => p.2.im) (e r hr)
    simp [jacobian_eq_one hU hr hψ.continuousOn fun q hq =>
      exp_eq_of_neckParam_eq (e q hq), shear, shiftFst, shiftSnd, h0, h1]

/-- The sheared metric. -/
def shearedMetric : BifoldMetric (atlas S) where
  gram (i : ChartIndex) x :=
    (unshear i x)ᵀ * gramMatrix (weight i x) (ProductField.speed i x) * unshear i x
  contDiffOn_gram (i : ChartIndex) μ ν := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact ContDiffOn.sum fun b _ => (ContDiffOn.sum fun a _ =>
      (contDiff_shear i a μ).2.contDiffOn.mul ((metric S).contDiffOn_gram i a b)).mul
        (contDiff_shear i b ν).2.contDiffOn
  posDef_gram (i : ChartIndex) x hx := by
    have hinj : Function.Injective (unshear i x).mulVec :=
      (Matrix.mulVec_injective_iff_isUnit).2
        (IsUnit.of_mul_eq_one _ (unshear_mul_shear i x))
    exact ((metric S).posDef_gram i x hx).conjTranspose_mul_mul_same hinj
  gram_lift i j U ψ hl r hr := by
    obtain ⟨-, hu⟩ := lift_shear S i j U ψ hl hr
    have hg := (lift_matrices S i j U ψ hl hr).1
    set M := jacobian ψ r
    set G := gramMatrix (weight j (ψ r)) (ProductField.speed j (ψ r))
    calc Mᵀ * ((unshear j (ψ r))ᵀ * G * unshear j (ψ r)) * M
        = (unshear j (ψ r) * M)ᵀ * G * (unshear j (ψ r) * M) := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = (unshear i r)ᵀ * (Mᵀ * G * M) * unshear i r := by
          rw [← hu]
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = _ := by rw [hg]

/-- The sheared structure. -/
def shearedField : ComplexField (shearedMetric S) where
  toFun (i : ChartIndex) x := shear i x * structureMatrix (ProductField.speed i x) * unshear i x
  contDiffOn_toFun (i : ChartIndex) μ ν := by
    simp only [Matrix.mul_apply]
    exact ContDiffOn.sum fun b _ => (ContDiffOn.sum fun a _ =>
      (contDiff_shear i μ a).1.contDiffOn.mul ((complexField S).contDiffOn_toFun i a b)).mul
        (contDiff_shear i b ν).2.contDiffOn
  square (i : ChartIndex) x _ := by
    set L := shear i x
    set J := structureMatrix (ProductField.speed i x)
    calc L * J * unshear i x * (L * J * unshear i x)
        = L * (J * (unshear i x * L) * J) * unshear i x := by simp only [Matrix.mul_assoc]
      _ = -1 := by
        rw [unshear_mul_shear, Matrix.mul_one, structureMatrix_sq (speed_pos i x).ne',
          Matrix.mul_neg, Matrix.mul_one, Matrix.neg_mul, shear_mul_unshear]
  orthogonal (i : ChartIndex) x _ := by
    set L := shear i x
    set L' := unshear i x
    set J := structureMatrix (ProductField.speed i x)
    set G := gramMatrix (weight i x) (ProductField.speed i x)
    show (L * J * L')ᵀ * (L'ᵀ * G * L') * (L * J * L') = L'ᵀ * G * L'
    calc (L * J * L')ᵀ * (L'ᵀ * G * L') * (L * J * L')
        = L'ᵀ * (Jᵀ * ((L' * L)ᵀ * G * (L' * L)) * J) * L' := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = L'ᵀ * G * L' := by
          rw [unshear_mul_shear, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one,
            structureMatrix_orthogonal (speed_pos i x).ne']
  positive (i : ChartIndex) x _ v u := by
    set L := shear i x
    set J := structureMatrix (ProductField.speed i x)
    have key : Matrix.of ![unshear i x *ᵥ v, J *ᵥ (unshear i x *ᵥ v), unshear i x *ᵥ u,
        J *ᵥ (unshear i x *ᵥ u)] * Lᵀ =
        Matrix.of ![v, (L * J * unshear i x) *ᵥ v, u, (L * J * unshear i x) *ᵥ u] := by
      funext r
      refine (Matrix.mul_apply_eq_vecMul _ _ r).trans ?_
      rw [Matrix.vecMul_transpose]
      show L *ᵥ (![unshear i x *ᵥ v, J *ᵥ (unshear i x *ᵥ v), unshear i x *ᵥ u,
        J *ᵥ (unshear i x *ᵥ u)] r) =
          ![v, (L * J * unshear i x) *ᵥ v, u, (L * J * unshear i x) *ᵥ u] r
      fin_cases r <;> simp [Matrix.mulVec_mulVec, L, shear_mul_unshear, Matrix.mul_assoc]
    rw [← key, Matrix.det_mul, Matrix.det_transpose, show L.det = 1 from det_shearMatrix _ _,
      mul_one]
    exact structureMatrix_positive (speed_pos i x) _ _
  comm_lift i j U ψ hl r hr := by
    obtain ⟨hs, hu⟩ := lift_shear S i j U ψ hl hr
    have hJ := (lift_matrices S i j U ψ hl hr).2
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hs, Matrix.mul_assoc (shear j (ψ r)), hJ,
      ← Matrix.mul_assoc, Matrix.mul_assoc _ (jacobian ψ r), hu, ← Matrix.mul_assoc]

/-- **The sheared structure continues the vertical field.** -/
theorem isCarriedAlong_shearedField :
    IsCarriedAlong S.body torusExample.tori (shearedField S) pairUp := by
  intro i z hz jx x hx t hT hK he v hv
  obtain ⟨c, hc₀, h⟩ := isCarriedAlong_complexField S i z hz jx x hx t hT hK he v hv
  refine ⟨c, hc₀, Eq.trans ?_ h⟩
  obtain ⟨k, d⟩ := jx
  set y : Coord 4 := WithLp.toLp 2 ![t, x 2, x 0, x 1] with hy
  have e : bodyParam k y = (t, copy k (cover x)) :=
    Prod.ext (by simp [bodyParam, hy]) (congrArg (fun w => copy k (cover w)) (by
      ext m
      fin_cases m <;> simp [hy]))
  have hm : bodyParam k y ∈ (univ : Set ℝ) ×ˢ torusExample.toriᶜ := e ▸ mk_mem_prod trivial hT
  have hy' : y ∈ chartDomain (.inl (k, y)) :=
    ⟨Metric.mem_ball_self one_pos, (bodyParam_mem_iff k y).1 hm⟩
  obtain ⟨U, ψ, hU, hzU, hsub, hψz, hmaps, hψ, hc⟩ :=
    (atlas S).exists_lift i (.inl (k, y)) z hz y hy' (he.trans (congrArg S.body e).symm)
  have hl : (atlas S).IsLift i (.inl (k, y)) U ψ := ⟨hU, hsub, hmaps, hψ, hc⟩
  have hD := mfderiv_chart_lift S i _ hl hzU
  rw [hψz] at hD
  have hb := S.isLocalDiffeomorphOn_body ⟨_, hm⟩
  have ht : fderiv ℝ ψ z v = EuclideanSpace.single 0 1 := by
    refine ((isLocalDiffeomorphAt_chartMap S (.inl (k, y)) y hy').mfderivToContinuousLinearEquiv
      (by simp)).injective ?_
    refine ((hD v).symm.trans hv).trans (Eq.symm ?_)
    show mfderiv (𝓡 4) (𝓡 4) (S.body ∘ bodyParam k) y _ = _
    rw [mfderiv_comp y (hb.mdifferentiableAt (by simp))
      ((contMDiff_bodyParam k y).mdifferentiableAt (by simp))]
    show mfderiv _ _ S.body (bodyParam k y) (mfderiv (𝓡 4) _ (bodyParam k) y _) = _
    rw [mfderiv_bodyParam, e]
    refine congrArg _ (Prod.ext (by simp) ?_)
    rw [show slicePart (EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) = 0 by
      ext m
      fin_cases m <;> simp]
    exact map_zero _
  refine (hD _).trans (Eq.trans ?_ (hD _).symm)
  rw [fderiv_structure (shearedField S) hl hzU, fderiv_structure (complexField S) hl hzU, ht, hψz]
  refine congrArg _ (congrArg (WithLp.toLp 2) (funext fun a => ?_))
  simp only [shearedField, complexField, shear, unshear, shiftSnd]
  fin_cases a <;>
    simp [shearMatrix, structureMatrix, Matrix.mul_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_four]

/-- **The sheared structure does not preserve the tori over the rays**: over the point `1` of the
plane it takes a direction of the torus out of it. -/
theorem not_isNearCore_shearedField : ¬ IsNearCore S.neck (shearedField S) := by
  rintro ⟨ε, hε, t, _, -, H⟩
  set y : Coord 4 := EuclideanSpace.single 0 1 with hy
  have hy' : y ∈ chartDomain (.inr y) :=
    ⟨Metric.mem_ball_self one_pos, show |2 * y 0 * y 1| < 1 by simp [hy]⟩
  have hd : ∀ w : Coord 4, mfderiv 𝓘(ℝ, Coord 4) (𝓡 4) ((atlas S).chart (.inr y)) y w =
      mfderiv (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℂ)) (𝓡 4) S.neck (neckParam y)
        (mfderiv (𝓡 4) (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℂ)) neckParam y w) := fun w => by
    show mfderiv (𝓡 4) (𝓡 4) (S.neck ∘ neckParam) y w = _
    rw [mfderiv_comp y ((S.isLocalDiffeomorph_neck _).mdifferentiableAt (by simp))
      ((contMDiff_neckParam y).mdifferentiableAt (by simp))]
    rfl
  set v : Coord 4 := EuclideanSpace.single 2 1 with hv
  have hw := (H (.inr y) y hy' (neckParam y).1 (neckParam y).2
    (by rw [show (neckParam y).2 = planePart y from rfl, im_sq_planePart]; simpa [hy] using hε)
    rfl v).1 (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp (y 2) (v 2),
      mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp (y 3) (v 3)) (by
    refine (hd v).trans (congrArg _ ?_)
    rw [mfderiv_neckParam]
    exact Prod.ext rfl (Complex.ext (by simp [hv]) (by simp [hv])))
  have h2 := congrArg Prod.snd (((S.isLocalDiffeomorph_neck _).mfderivToContinuousLinearEquiv
    (by simp)).injective ((hd _).symm.trans hw))
  rw [mfderiv_neckParam] at h2
  have h3 := congrArg Complex.im h2
  simp [shearedField, shear, unshear, shiftFst, shiftSnd, shearMatrix, structureMatrix,
    ProductField.speed, hy, hv, dotProduct] at h3

/-- **Continuing the field does not give a product structure**: on an actual standard cobordism a
structure continues the field of actual data and is no product structure for them. -/
theorem exists_isCarriedAlong_not_isProductField :
    ∃ (S : sphereExample.StandardCobordism) (A : BifoldAtlas 4 (𝓡 4) S.W S.surface)
      (g : BifoldMetric A) (J : ComplexField g),
      IsCarriedAlong S.body sphereExample.tori J upData.field ∧
        ¬ S.IsProductField J upData := by
  obtain ⟨W, _, _, _, _, body, neck, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ :=
    exists_standardPieces torusExample
  let S₁ : torusExample.StandardCobordism := ⟨W, body, neck, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩
  obtain ⟨P, _, _, _, _, ⟨e⟩⟩ := exists_diffeomorph_euclidean
    (I := 𝓘(ℝ, ℝ).prod (𝓡 3)) (Homeomorph.refl _) (fun _ => rfl)
    (m := 4) (by simp) (ℝ × SphereCircle.Y)
  exact ⟨sphereCobordism S₁ e, _, _, _, (isCarriedAlong_sphere_iff S₁ e (shearedField S₁) _ _).2
    ⟨isCarriedAlong_shearedField S₁,
      isCarriedAlong_timedField e SphereCircle.isOriented_sphereAtlas circleField⟩,
    fun h => not_isNearCore_shearedField S₁ ((isNearCore_union _ _ _).1 h.2)⟩

end GaugeAnalysis.ExcisionProductTop

end
