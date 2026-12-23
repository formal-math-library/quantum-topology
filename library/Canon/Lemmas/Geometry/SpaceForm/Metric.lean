/-
The metrics of the three model spaces of constant curvature in their charts.
-/
import Canon.Geometry.SpaceForm.Basic
import Canon.Lemmas.Riemannian.ConstantCurvature
import Canon.Lemmas.Riemannian.LocalModels

/-!
# The metrics of the model spaces in their charts

The metric that real projective space inherits from the unit sphere and the restriction of the
Lorentz form to the upper sheet of the hyperboloid are, in the affine charts of projective space
and in the central projection of the sheet, the metric `Riemannian.centralMetric κ` of constant
curvature `κ = 1` and `κ = -1`. This gives their symmetry, their positivity and their smoothness.

## Main results

* `SpaceForm.ellipticMetric_eq`, `SpaceForm.hyperbolicMetric_eq`: the two metrics at a point are
  the central metric at the image of the point in the preferred chart.
* `SpaceForm.ellipticMetric_eq_pullbackForm`: the metric inherited from the sphere does not
  depend on the local lift to the sphere.
* `SpaceForm.isLocalMetric_elliptic`, `SpaceForm.isLocalMetric_hyperbolic`,
  `SpaceForm.isLocalMetric_euclidean`: the central metrics of curvature `1`, `-1` and `0` are
  compatible with the atlases of projective space, of the sheet and of Euclidean space.
-/

open scoped Manifold ContDiff RealInnerProductSpace Topology
open FinRealProjectiveSpace Riemannian Riemannian.LocalModels

noncomputable section

namespace SpaceForm

variable {n : ℕ}

/-! ### Metrics on a manifold with one chart -/

/-- On a manifold whose atlas has one chart, a smooth field of symmetric positive definite forms
on the target of the chart is a metric in coordinates. -/
theorem isLocalMetric_of_forall_eq {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace X] [ChartedSpace E X] (e₀ : OpenPartialHomeomorph X E)
    (h : ∀ e ∈ atlas E X, e = e₀) {g : E → E →L[ℝ] E →L[ℝ] ℝ} (hc : ContDiffOn ℝ ∞ g e₀.target)
    (hs : ∀ y ∈ e₀.target, ∀ u v, g y u v = g y v u)
    (hp : ∀ y ∈ e₀.target, ∀ u, u ≠ 0 → 0 < g y u u) :
    IsLocalMetric fun _ : OpenPartialHomeomorph X E => g where
  contDiffOn e he := by
    rw [h e he]
    exact hc
  symm e he := by
    rw [h e he]
    exact hs
  pos e he := by
    rw [h e he]
    exact hp
  compat e he e' he' x hx _ u v := by
    rw [h e he] at hx ⊢
    rw [h e' he']
    have hy : e₀ x ∈ e₀.target := e₀.map_source hx
    have hid : fderiv ℝ (e₀ ∘ e₀.symm) (e₀ x) = ContinuousLinearMap.id ℝ E := by
      have : (e₀ ∘ e₀.symm) =ᶠ[𝓝 (e₀ x)] id := by
        filter_upwards [e₀.open_target.mem_nhds hy] with z hz
        exact e₀.right_inv hz
      rw [this.fderiv_eq]
      exact fderiv_id
    rw [hid]
    rfl

/-! ### Pull-backs in the preferred chart -/

/-- The pull-back of a bilinear form under a differentiable map, computed with the derivative of
the map read in the preferred chart at the point. -/
theorem pullbackForm_eq {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    {B : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] ℝ}
    {f : M → EuclideanSpace ℝ (Fin (n + 1))} {p : M}
    (hf : MDifferentiableAt (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) f p) :
    pullbackForm B f p =
      B.bilinearComp
        (fderiv ℝ (f ∘ (chartAt (EuclideanSpace ℝ (Fin n)) p).symm)
          (chartAt (EuclideanSpace ℝ (Fin n)) p p))
        (fderiv ℝ (f ∘ (chartAt (EuclideanSpace ℝ (Fin n)) p).symm)
          (chartAt (EuclideanSpace ℝ (Fin n)) p p)) :=
  congrArg (fun A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) =>
    B.bilinearComp A A) (mfderiv_eq_fderiv_comp_symm hf)

/-! ### The vectors with a zero coordinate -/

/-- The linear map `y ↦ (y₀, …, 0, …, yₙ₋₁)` that inserts the coordinate `0` in place `j`. -/
def insertZero (j : Fin (n + 1)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y => WithLp.toLp 2 (Fin.insertNth (α := fun _ => ℝ) j 0 (WithLp.ofLp y))
      map_add' := fun y z => by
        ext a
        rcases Fin.eq_self_or_eq_succAbove j a with rfl | ⟨i, rfl⟩ <;> simp
      map_smul' := fun c y => by
        ext a
        rcases Fin.eq_self_or_eq_succAbove j a with rfl | ⟨i, rfl⟩ <;> simp }

/-- The `j`-th coordinate of `(y₀, …, 0, …, yₙ₋₁)` is `0`. -/
@[simp] theorem insertZero_apply_same (j : Fin (n + 1)) (y : EuclideanSpace ℝ (Fin n)) :
    insertZero j y j = 0 :=
  Fin.insertNth_apply_same (α := fun _ => ℝ) j 0 (WithLp.ofLp y)

/-- The other coordinates of `(y₀, …, 0, …, yₙ₋₁)` are those of `y`. -/
@[simp] theorem insertZero_apply_succAbove (j : Fin (n + 1)) (y : EuclideanSpace ℝ (Fin n))
    (i : Fin n) : insertZero j y (j.succAbove i) = y i :=
  Fin.insertNth_apply_succAbove (α := fun _ => ℝ) j 0 (WithLp.ofLp y) i

/-- The vector `(y₀, …, 1, …, yₙ₋₁)` is the sum of the `j`-th basis vector and of
`(y₀, …, 0, …, yₙ₋₁)`. -/
theorem affineLift_eq_single_add (j : Fin (n + 1)) (y : EuclideanSpace ℝ (Fin n)) :
    affineLift j y = EuclideanSpace.single j (1 : ℝ) + insertZero j y := by
  ext a
  rcases Fin.eq_self_or_eq_succAbove j a with rfl | ⟨i, rfl⟩
  · simp
  · simp [Fin.succAbove_ne j i]

/-- Inserting a zero coordinate preserves the inner product. -/
theorem inner_insertZero (j : Fin (n + 1)) (u v : EuclideanSpace ℝ (Fin n)) :
    ⟪insertZero j u, insertZero j v⟫ = ⟪u, v⟫ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_succAbove _ j]
  simp

/-- The vectors `(y₀, …, 0, …, yₙ₋₁)` are orthogonal to the `j`-th basis vector. -/
theorem inner_insertZero_single (j : Fin (n + 1)) (u : EuclideanSpace ℝ (Fin n)) :
    ⟪insertZero j u, EuclideanSpace.single j (1 : ℝ)⟫ = 0 := by
  rw [EuclideanSpace.inner_single_right]
  simp

/-- The norm of `(y₀, …, 1, …, yₙ₋₁)` is `√(1 + ‖y‖²)`. -/
theorem norm_affineLift (j : Fin (n + 1)) (y : EuclideanSpace ℝ (Fin n)) :
    ‖affineLift j y‖ = √(1 + ‖y‖ ^ 2) := by
  have h : ‖affineLift j y‖ ^ 2 = 1 + ‖y‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, affineLift_eq_single_add, inner_add_left, inner_add_right,
      inner_add_right, inner_insertZero, inner_insertZero_single,
      real_inner_comm (insertZero j y), inner_insertZero_single, real_inner_self_eq_norm_sq]
    simp
  rw [← h, Real.sqrt_sq (norm_nonneg _)]

/-- The unit vector on the line of `(y₀, …, 1, …, yₙ₋₁)` is the central parametrisation of the
sphere. -/
theorem norm_inv_smul_affineLift (j : Fin (n + 1)) (y : EuclideanSpace ℝ (Fin n)) :
    ‖affineLift j y‖⁻¹ • affineLift j y =
      centralParam 1 (EuclideanSpace.single j (1 : ℝ)) (insertZero j) y := by
  rw [norm_affineLift, centralParam, one_mul, affineLift_eq_single_add]

/-- The pull-back of the inner product of `ℝⁿ⁺¹` under the central parametrisation of the sphere
is the central metric of curvature `1`. -/
theorem inner_fderiv_centralParam (j : Fin (n + 1)) (y u v : EuclideanSpace ℝ (Fin n)) :
    ⟪fderiv ℝ (centralParam 1 (EuclideanSpace.single j (1 : ℝ)) (insertZero j)) y u,
      fderiv ℝ (centralParam 1 (EuclideanSpace.single j (1 : ℝ)) (insertZero j)) y v⟫ =
      centralMetric 1 y u v :=
  pullback_centralParam (κ := 1) (innerSL ℝ) _ _ (inner_insertZero j) (inner_insertZero_single j)
    (fun u => (real_inner_comm _ _).trans (inner_insertZero_single j u))
    (by rw [innerSL_apply_apply, real_inner_self_eq_norm_sq]; simp) (by norm_num)
    (by positivity) u v

/-- The central parametrisation of the sphere is differentiable. -/
theorem differentiableAt_sphereParam (j : Fin (n + 1)) (y : EuclideanSpace ℝ (Fin n)) :
    DifferentiableAt ℝ (centralParam 1 (EuclideanSpace.single j (1 : ℝ)) (insertZero j)) y :=
  (hasFDerivAt_centralParam _ _ (by positivity)).differentiableAt

/-! ### The local lifts of projective space to the sphere -/

/-- On the line of a vector `v` with `vⱼ ≠ 0`, the vector with `j`-th coordinate `1`. -/
theorem affineLift_affineCoord_mk (j : Fin (n + 1)) (v : EuclideanSpace ℝ (Fin (n + 1)))
    (hv : v ≠ 0) (hj : v j ≠ 0) :
    affineLift j (affineCoord j (Projectivization.mk ℝ v hv : FinRealProjectiveSpace n)) =
      (v j)⁻¹ • v := by
  ext a
  rcases Fin.eq_self_or_eq_succAbove j a with rfl | ⟨i, rfl⟩
  · simp [inv_mul_cancel₀ hj]
  · simp [affineCoord_mk, div_eq_inv_mul]

/-- The local lift to the sphere of the line of a vector `v` with `vⱼ > 0` is `v / ‖v‖`. -/
theorem sphereLift_mk_of_pos {j : Fin (n + 1)} {v : EuclideanSpace ℝ (Fin (n + 1))} (hv : v ≠ 0)
    (hj : 0 < v j) :
    sphereLift j (Projectivization.mk ℝ v hv : FinRealProjectiveSpace n) = ‖v‖⁻¹ • v := by
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  refine (congrArg (fun w : EuclideanSpace ℝ (Fin (n + 1)) => ‖w‖⁻¹ • w)
    (affineLift_affineCoord_mk j v hv hj.ne')).trans ?_
  rw [norm_smul, norm_inv, Real.norm_of_nonneg hj.le, smul_smul]
  congr 1
  field_simp

/-- The local lift to the sphere of the line of a vector `v` with `vⱼ < 0` is `-v / ‖v‖`. -/
theorem sphereLift_mk_of_neg {j : Fin (n + 1)} {v : EuclideanSpace ℝ (Fin (n + 1))} (hv : v ≠ 0)
    (hj : v j < 0) :
    sphereLift j (Projectivization.mk ℝ v hv : FinRealProjectiveSpace n) = -(‖v‖⁻¹ • v) := by
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  refine (congrArg (fun w : EuclideanSpace ℝ (Fin (n + 1)) => ‖w‖⁻¹ • w)
    (affineLift_affineCoord_mk j v hv hj.ne)).trans ?_
  rw [norm_smul, norm_inv, Real.norm_of_nonpos hj.le, smul_smul, ← neg_smul]
  congr 1
  have hj' : v j ≠ 0 := hj.ne
  field_simp

/-- Read in the affine chart `i`, two local lifts to the sphere differ by a sign that is
constant around each point. -/
theorem exists_sphereLift_affineInv_eventuallyEq (i k : Fin (n + 1))
    {y : EuclideanSpace ℝ (Fin n)} (hy : affineLift i y k ≠ 0) :
    ∃ s : ℝ, s * s = 1 ∧ (fun y' => sphereLift k (affineInv i y')) =ᶠ[𝓝 y]
      fun y' => s • centralParam 1 (EuclideanSpace.single i (1 : ℝ)) (insertZero i) y' := by
  have hc : Continuous fun y' : EuclideanSpace ℝ (Fin n) => affineLift i y' k :=
    (contDiff_affineLift_apply i k).continuous
  rcases hy.lt_or_gt with h | h
  · refine ⟨-1, by norm_num, ?_⟩
    filter_upwards [(isOpen_lt hc continuous_const).mem_nhds h] with y' hy'
    rw [← norm_inv_smul_affineLift, neg_one_smul]
    exact sphereLift_mk_of_neg (affineLift_ne_zero i y') hy'
  · refine ⟨1, by norm_num, ?_⟩
    filter_upwards [(isOpen_lt continuous_const hc).mem_nhds h] with y' hy'
    rw [← norm_inv_smul_affineLift, one_smul]
    exact sphereLift_mk_of_pos (affineLift_ne_zero i y') hy'

/-- The derivative of a local lift to the sphere, read in the affine chart `i`, is up to a sign
the derivative of the central parametrisation of the sphere. -/
theorem exists_fderiv_sphereLift_affineInv (i k : Fin (n + 1)) {y : EuclideanSpace ℝ (Fin n)}
    (hy : affineLift i y k ≠ 0) :
    ∃ s : ℝ, s * s = 1 ∧ fderiv ℝ (fun y' => sphereLift k (affineInv i y')) y =
      s • fderiv ℝ (centralParam 1 (EuclideanSpace.single i (1 : ℝ)) (insertZero i)) y := by
  obtain ⟨s, hs, h⟩ := exists_sphereLift_affineInv_eventuallyEq i k hy
  refine ⟨s, hs, ?_⟩
  rw [h.fderiv_eq]
  exact fderiv_const_smul (differentiableAt_sphereParam i y) s

/-- The central metric of curvature `1` is compatible with the affine charts of projective
space. -/
theorem isLocalMetric_elliptic :
    IsLocalMetric fun _ : OpenPartialHomeomorph (FinRealProjectiveSpace n)
      (EuclideanSpace ℝ (Fin n)) => centralMetric (1 : ℝ) where
  contDiffOn _ _ y _ :=
    (contDiffAt_centralMetric (by positivity : (1 : ℝ) + 1 * ‖y‖ ^ 2 ≠ 0)).contDiffWithinAt
  symm _ _ y _ u v := centralMetric_symm 1 y u v
  pos _ _ y _ u hu := centralMetric_pos (by positivity) hu
  compat := by
    rintro _ ⟨i, rfl⟩ _ ⟨k, rfl⟩ x hx hx' u v
    set y : EuclideanSpace ℝ (Fin n) := affineCoord i x with hy
    have hxy : affineInv i y = x := affineInv_affineCoord i hx
    have hk : affineLift i y k ≠ 0 := by
      rw [← hxy] at hx'
      exact hx'
    have hτ : DifferentiableAt ℝ (affineCoord k ∘ affineInv (n := n) i) y := by
      have ho : IsOpen {z : EuclideanSpace ℝ (Fin n) | affineLift i z k ≠ 0} :=
        isOpen_ne_fun (contDiff_affineLift_apply i k).continuous continuous_const
      exact ((contDiffOn_affineCoord_comp_affineInv i k).contDiffAt
        (ho.mem_nhds hk)).differentiableAt (by simp)
    obtain ⟨s, hs, hd⟩ := exists_fderiv_sphereLift_affineInv i k hk
    have hcomp : (fun y' => sphereLift k (affineInv i y')) =
        centralParam 1 (EuclideanSpace.single k (1 : ℝ)) (insertZero k) ∘
          (affineCoord k ∘ affineInv (n := n) i) := by
      funext y'
      exact norm_inv_smul_affineLift k _
    rw [hcomp, fderiv_comp y (differentiableAt_sphereParam k _) hτ] at hd
    have hd' : ∀ w, fderiv ℝ (centralParam 1 (EuclideanSpace.single k (1 : ℝ)) (insertZero k))
        ((affineCoord k ∘ affineInv (n := n) i) y)
          (fderiv ℝ (affineCoord k ∘ affineInv (n := n) i) y w) =
        s • fderiv ℝ (centralParam 1 (EuclideanSpace.single i (1 : ℝ)) (insertZero i)) y w :=
      fun w => DFunLike.congr_fun hd w
    have hky : affineCoord k x = (affineCoord k ∘ affineInv (n := n) i) y := by
      rw [Function.comp_apply, hxy]
    have e1 := inner_fderiv_centralParam k ((affineCoord k ∘ affineInv (n := n) i) y)
      (fderiv ℝ (affineCoord k ∘ affineInv (n := n) i) y u)
      (fderiv ℝ (affineCoord k ∘ affineInv (n := n) i) y v)
    rw [hd' u, hd' v, inner_smul_left, inner_smul_right, RCLike.conj_to_real, ← mul_assoc, hs,
      one_mul, inner_fderiv_centralParam i, ← hky] at e1
    exact e1

/-- A local lift of projective space to the sphere is differentiable on its domain. -/
theorem mdifferentiableAt_sphereLift {j : Fin (n + 1)} {p : FinRealProjectiveSpace n}
    (hp : p ∈ affineDomain n j) :
    MDifferentiableAt (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) (sphereLift j) p := by
  have h1 : sphereLift j =
      centralParam 1 (EuclideanSpace.single j (1 : ℝ)) (insertZero j) ∘ affineChart j := by
    funext q
    exact norm_inv_smul_affineLift j _
  have h2 : ContMDiffAt (𝓡 n) (𝓡 n) ∞ (affineChart (n := n) j) p :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (Set.mem_range_self j)) hp
  rw [h1]
  exact (differentiableAt_sphereParam j _).mdifferentiableAt.comp p
    (h2.mdifferentiableAt (by simp))

/-- The pull-back of the inner product of `ℝⁿ⁺¹` under a local lift of projective space to the
sphere is, in the preferred chart at the point, the central metric of curvature `1`. -/
theorem pullbackForm_sphereLift {j : Fin (n + 1)} {p : FinRealProjectiveSpace n}
    (hp : p ∈ affineDomain n j) :
    pullbackForm (innerSL ℝ) (sphereLift j) p =
      centralMetric 1 (chartAt (EuclideanSpace ℝ (Fin n)) p p) := by
  have hpk : p ∈ affineDomain n (chartIndex p) := Classical.choose_spec (exists_mem_affineDomain p)
  have hxy : affineInv (chartIndex p) (affineCoord (chartIndex p) p) = p :=
    affineInv_affineCoord (chartIndex p) hpk
  have hk : affineLift (chartIndex p) (affineCoord (chartIndex p) p) j ≠ 0 := by
    rw [← hxy] at hp
    exact hp
  obtain ⟨s, hs, hd⟩ := exists_fderiv_sphereLift_affineInv (chartIndex p) j hk
  rw [pullbackForm_eq (mdifferentiableAt_sphereLift hp)]
  ext u v
  have e1 : ∀ w, fderiv ℝ (sphereLift j ∘ (chartAt (EuclideanSpace ℝ (Fin n)) p).symm)
      (chartAt (EuclideanSpace ℝ (Fin n)) p p) w =
      s • fderiv ℝ (centralParam 1 (EuclideanSpace.single (chartIndex p) (1 : ℝ))
        (insertZero (chartIndex p))) (affineCoord (chartIndex p) p) w :=
    fun w => DFunLike.congr_fun hd w
  have e2 := inner_fderiv_centralParam (chartIndex p) (affineCoord (chartIndex p) p) u v
  rw [ContinuousLinearMap.bilinearComp_apply, innerSL_apply_apply, e1 u, e1 v, inner_smul_left,
    inner_smul_right, RCLike.conj_to_real, ← mul_assoc, hs, one_mul, e2]
  rfl

/-- The metric that projective space inherits from the sphere is computed with any local lift to
the sphere. -/
theorem ellipticMetric_eq_pullbackForm {j : Fin (n + 1)} {p : FinRealProjectiveSpace n}
    (hp : p ∈ affineDomain n j) :
    ellipticMetric p = pullbackForm (innerSL ℝ) (sphereLift j) p :=
  (pullbackForm_sphereLift (Classical.choose_spec (exists_mem_affineDomain p))).trans
    (pullbackForm_sphereLift hp).symm

/-- The metric that projective space inherits from the sphere is, in the preferred chart at a
point, the central metric of curvature `1`. -/
theorem ellipticMetric_eq (p : FinRealProjectiveSpace n) :
    ellipticMetric p = centralMetric 1 (chartAt (EuclideanSpace ℝ (Fin n)) p p) :=
  pullbackForm_sphereLift (Classical.choose_spec (exists_mem_affineDomain p))

/-- The metric that projective space inherits from the sphere is symmetric. -/
theorem ellipticMetric_symm (p : FinRealProjectiveSpace n) (u v : EuclideanSpace ℝ (Fin n)) :
    ellipticMetric p u v = ellipticMetric p v u := by
  rw [ellipticMetric_eq]
  exact centralMetric_symm 1 _ u v

/-- The metric that projective space inherits from the sphere is positive definite. -/
theorem ellipticMetric_pos (p : FinRealProjectiveSpace n) {u : EuclideanSpace ℝ (Fin n)}
    (hu : u ≠ 0) : 0 < ellipticMetric p u u := by
  rw [ellipticMetric_eq]
  exact centralMetric_pos (by positivity) hu

/-! ### The upper sheet of the hyperboloid -/

/-- The parametrisation of the upper sheet is the central parametrisation of the quadric of the
Lorentz form. -/
theorem sheetParam_eq_centralParam :
    sheetParam (n := n) =
      centralParam (-1) (EuclideanSpace.single (Fin.last n) (1 : ℝ)) (insertZero (Fin.last n)) := by
  funext y
  rw [sheetParam, centralParam, affineLift_eq_single_add, neg_one_mul, ← sub_eq_add_neg]

/-- The Lorentz form on the vectors whose last coordinate is `0` is the inner product. -/
theorem lorentzForm_insertZero (u v : EuclideanSpace ℝ (Fin n)) :
    lorentzForm n (insertZero (Fin.last n) u) (insertZero (Fin.last n) v) = ⟪u, v⟫ := by
  rw [lorentzForm_eq_inner_sub, inner_insertZero]
  simp

/-- The pull-back of the Lorentz form under the parametrisation of the upper sheet is the central
metric of curvature `-1`. -/
theorem lorentzForm_fderiv_sheetParam {y : EuclideanSpace ℝ (Fin n)} (hy : ‖y‖ < 1)
    (u v : EuclideanSpace ℝ (Fin n)) :
    lorentzForm n (fderiv ℝ sheetParam y u) (fderiv ℝ sheetParam y v) =
      centralMetric (-1) y u v := by
  rw [sheetParam_eq_centralParam]
  refine pullback_centralParam (lorentzForm n) _ _ lorentzForm_insertZero ?_ ?_ ?_ (by norm_num)
    (by nlinarith [norm_nonneg y]) u v
  · intro u
    rw [lorentzForm_eq_inner_sub, inner_insertZero_single]
    simp
  · intro u
    rw [lorentzForm_eq_inner_sub, real_inner_comm, inner_insertZero_single]
    simp
  · rw [lorentzForm_eq_inner_sub]
    simp
    norm_num

/-- The parametrisation of the upper sheet is differentiable on the open unit ball. -/
theorem differentiableAt_sheetParam {y : EuclideanSpace ℝ (Fin n)} (hy : ‖y‖ < 1) :
    DifferentiableAt ℝ (sheetParam (n := n)) y := by
  rw [sheetParam_eq_centralParam]
  exact (hasFDerivAt_centralParam _ _ (by nlinarith [norm_nonneg y])).differentiableAt

/-- The inclusion of the upper sheet in `ℝⁿ⁺¹` is differentiable. -/
theorem mdifferentiableAt_val (p : upperSheet n) :
    MDifferentiableAt (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))
      (Subtype.val : upperSheet n → EuclideanSpace ℝ (Fin (n + 1))) p := by
  have h1 : (Subtype.val : upperSheet n → EuclideanSpace ℝ (Fin (n + 1))) =
      sheetParam ∘ centralChart n := by
    funext q
    exact (sheetParam_centralProj q.2).symm
  have h2 : ContMDiffAt (𝓡 n) (𝓡 n) ∞ (centralChart n) p :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p)
      (mem_chart_source (EuclideanSpace ℝ (Fin n)) p)
  rw [h1]
  exact (differentiableAt_sheetParam (norm_centralProj_lt p.2)).mdifferentiableAt.comp p
    (h2.mdifferentiableAt (by simp))

/-- The restriction of the Lorentz form to the upper sheet is, in the central projection, the
central metric of curvature `-1`. -/
theorem hyperbolicMetric_eq (p : upperSheet n) :
    hyperbolicMetric p = centralMetric (-1) (centralChart n p) := by
  have hy : ‖centralChart n p‖ < 1 := norm_centralProj_lt p.2
  have h : (Subtype.val ∘ (centralChart n).symm) =ᶠ[𝓝 (centralChart n p)] sheetParam := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hy)] with z hz
    exact centralChart_symm_apply (mem_ball_zero_iff.1 hz)
  have hd : fderiv ℝ (Subtype.val ∘ (chartAt (EuclideanSpace ℝ (Fin n)) p).symm)
      (chartAt (EuclideanSpace ℝ (Fin n)) p p) = fderiv ℝ sheetParam (centralChart n p) :=
    h.fderiv_eq
  rw [hyperbolicMetric, pullbackForm_eq (mdifferentiableAt_val p), hd]
  ext u v
  exact lorentzForm_fderiv_sheetParam hy u v

/-- The restriction of the Lorentz form to the upper sheet is symmetric. -/
theorem hyperbolicMetric_symm (p : upperSheet n) (u v : EuclideanSpace ℝ (Fin n)) :
    hyperbolicMetric p u v = hyperbolicMetric p v u := by
  rw [hyperbolicMetric_eq]
  exact centralMetric_symm (-1) _ u v

/-- The restriction of the Lorentz form to the upper sheet is positive definite. -/
theorem hyperbolicMetric_pos (p : upperSheet n) {u : EuclideanSpace ℝ (Fin n)} (hu : u ≠ 0) :
    0 < hyperbolicMetric p u u := by
  rw [hyperbolicMetric_eq]
  refine centralMetric_pos ?_ hu
  have h : ‖centralChart n p‖ < 1 := norm_centralProj_lt p.2
  nlinarith [norm_nonneg (centralChart n p)]

/-- The central metric of curvature `-1` is a metric in coordinates on the upper sheet of the
hyperboloid, for its atlas made of the central projection. -/
theorem isLocalMetric_hyperbolic :
    IsLocalMetric fun _ : OpenPartialHomeomorph (upperSheet n) (EuclideanSpace ℝ (Fin n)) =>
      centralMetric (-1 : ℝ) := by
  have hb : ∀ y ∈ (centralChart n).target, (0 : ℝ) < 1 + -1 * ‖y‖ ^ 2 := by
    intro y hy
    have : ‖y‖ < 1 := mem_ball_zero_iff.1 hy
    nlinarith [norm_nonneg y]
  refine isLocalMetric_of_forall_eq (centralChart n)
    (fun e he => (centralChart n).singletonChartedSpace_mem_atlas_eq rfl e he) ?_ ?_ ?_
  · exact fun y hy => (contDiffAt_centralMetric (hb y hy).ne').contDiffWithinAt
  · exact fun y _ u v => centralMetric_symm (-1) y u v
  · exact fun y hy u hu => centralMetric_pos (hb y hy) hu

/-! ### Euclidean space -/

/-- The central metric of curvature `0` is the inner product. -/
theorem centralMetric_zero (y : EuclideanSpace ℝ (Fin n)) :
    centralMetric 0 y = (innerSL ℝ : EuclideanSpace ℝ (Fin n) →L[ℝ] _) := by
  ext u v
  rw [centralMetric_apply]
  simp
  rfl

/-- The inner product is a metric in coordinates on Euclidean space. -/
theorem isLocalMetric_euclidean :
    IsLocalMetric fun _ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin n)) => centralMetric (0 : ℝ) := by
  refine isLocalMetric_of_forall_eq (OpenPartialHomeomorph.refl _)
    (fun e he => (chartedSpaceSelf_atlas).1 he) ?_ ?_ ?_
  · exact fun y _ => (contDiffAt_centralMetric (by simp)).contDiffWithinAt
  · exact fun y _ u v => centralMetric_symm 0 y u v
  · exact fun y _ u hu => centralMetric_pos (by simp) hu

/-! ### Smoothness of the three metrics -/

/-- The metric that projective space inherits from the sphere depends smoothly on the point. -/
theorem contMDiff_ellipticMetric (n : ℕ) :
    ContMDiff (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) ∞
      (fun p : FinRealProjectiveSpace n =>
        Bundle.TotalSpace.mk' (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
          (E := fun p : FinRealProjectiveSpace n =>
            TangentSpace (𝓡 n) p →L[ℝ] TangentSpace (𝓡 n) p →L[ℝ] ℝ) p (ellipticMetric p)) :=
  (metric (isLocalMetric_elliptic (n := n))).contMDiff.congr fun p =>
    congrArg (Bundle.TotalSpace.mk' _ p) (ellipticMetric_eq p)

/-- The restriction of the Lorentz form to the upper sheet depends smoothly on the point. -/
theorem contMDiff_hyperbolicMetric (n : ℕ) :
    ContMDiff (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) ∞
      (fun p : upperSheet n =>
        Bundle.TotalSpace.mk' (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
          (E := fun p : upperSheet n =>
            TangentSpace (𝓡 n) p →L[ℝ] TangentSpace (𝓡 n) p →L[ℝ] ℝ) p (hyperbolicMetric p)) :=
  (metric (isLocalMetric_hyperbolic (n := n))).contMDiff.congr fun p =>
    congrArg (Bundle.TotalSpace.mk' _ p) (hyperbolicMetric_eq p)

/-- The inner product of Euclidean space, as a field of forms on the tangent spaces, is
smooth. -/
theorem contMDiff_innerSL (n : ℕ) :
    ContMDiff (𝓡 n)
      ((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) ∞
      (fun p : EuclideanSpace ℝ (Fin n) =>
        Bundle.TotalSpace.mk' (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
          (E := fun p : EuclideanSpace ℝ (Fin n) =>
            TangentSpace (𝓡 n) p →L[ℝ] TangentSpace (𝓡 n) p →L[ℝ] ℝ) p
          (innerSL ℝ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) :=
  (metric (isLocalMetric_euclidean (n := n))).contMDiff.congr fun p =>
    congrArg (Bundle.TotalSpace.mk' _ p) (centralMetric_zero _).symm

/-! ### The three metrics in the charts of the atlases -/

open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

/-- In every affine chart of projective space the metric inherited from the sphere is the central
metric of curvature `1`. -/
theorem chartMetric_ellipticMetric
    {e : OpenPartialHomeomorph (FinRealProjectiveSpace n) (EuclideanSpace ℝ (Fin n))}
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) (FinRealProjectiveSpace n))
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ e.target) :
    chartMetric (fun p : FinRealProjectiveSpace n => ellipticMetric p) e y = centralMetric 1 y := by
  have h : (fun p : FinRealProjectiveSpace n => ellipticMetric p) =
      (metric (isLocalMetric_elliptic (n := n))).inner := funext ellipticMetric_eq
  rw [h]
  exact isLocalMetric_elliptic.chartMetric_metric he hy

/-- In the central projection the restriction of the Lorentz form to the upper sheet is the
central metric of curvature `-1`. -/
theorem chartMetric_hyperbolicMetric {y : EuclideanSpace ℝ (Fin n)} (hy : ‖y‖ < 1) :
    chartMetric (fun p : upperSheet n => hyperbolicMetric p) (centralChart n) y =
      centralMetric (-1) y := by
  have h : (fun p : upperSheet n => hyperbolicMetric p) =
      (metric (isLocalMetric_hyperbolic (n := n))).inner := funext hyperbolicMetric_eq
  rw [h]
  exact isLocalMetric_hyperbolic.chartMetric_metric
    (chart_mem_atlas (EuclideanSpace ℝ (Fin n)) (⟨sheetParam 0, sheetParam_mem (by simp)⟩ :
      upperSheet n)) (mem_ball_zero_iff.2 hy)

/-- The sectional curvatures of projective space with the metric inherited from the sphere are
equal to `1`, in every affine chart. -/
theorem sectionalCurvature_ellipticMetric
    {e : OpenPartialHomeomorph (FinRealProjectiveSpace n) (EuclideanSpace ℝ (Fin n))}
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) (FinRealProjectiveSpace n))
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ e.target) {u v : EuclideanSpace ℝ (Fin n)}
    (huv : LinearIndependent ℝ ![u, v]) :
    sectionalCurvature (chartMetric (fun p : FinRealProjectiveSpace n => ellipticMetric p) e)
      y u v = 1 := by
  have h : (fun p : FinRealProjectiveSpace n => ellipticMetric p) =
      (metric (isLocalMetric_elliptic (n := n))).inner := funext ellipticMetric_eq
  rw [h, isLocalMetric_elliptic.sectionalCurvature_chartMetric he hy]
  exact sectionalCurvature_centralMetric (by positivity) huv

/-- The sectional curvatures of the upper sheet of the hyperboloid with the restriction of the
Lorentz form are equal to `-1`, in every chart of its atlas. -/
theorem sectionalCurvature_hyperbolicMetric
    {e : OpenPartialHomeomorph (upperSheet n) (EuclideanSpace ℝ (Fin n))}
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) (upperSheet n))
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ e.target) {u v : EuclideanSpace ℝ (Fin n)}
    (huv : LinearIndependent ℝ ![u, v]) :
    sectionalCurvature (chartMetric (fun p : upperSheet n => hyperbolicMetric p) e) y u v = -1 := by
  have h : (fun p : upperSheet n => hyperbolicMetric p) =
      (metric (isLocalMetric_hyperbolic (n := n))).inner := funext hyperbolicMetric_eq
  rw [h, isLocalMetric_hyperbolic.sectionalCurvature_chartMetric he hy]
  have he' : e = centralChart n := (centralChart n).singletonChartedSpace_mem_atlas_eq rfl e he
  rw [he'] at hy
  have hy' : ‖y‖ < 1 := mem_ball_zero_iff.1 hy
  exact sectionalCurvature_centralMetric (by nlinarith [norm_nonneg y]) huv

/-- The sectional curvatures of Euclidean space are equal to `0`. -/
theorem sectionalCurvature_innerSL
    {e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n))}
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ e.target) {u v : EuclideanSpace ℝ (Fin n)}
    (huv : LinearIndependent ℝ ![u, v]) :
    sectionalCurvature (chartMetric (fun _ : EuclideanSpace ℝ (Fin n) =>
      (innerSL ℝ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) e)
      y u v = 0 := by
  have h : (fun _ : EuclideanSpace ℝ (Fin n) =>
      (innerSL ℝ : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) =
      (metric (isLocalMetric_euclidean (n := n))).inner :=
    funext fun p => (centralMetric_zero _).symm
  rw [h, isLocalMetric_euclidean.sectionalCurvature_chartMetric he hy]
  exact sectionalCurvature_centralMetric (by simp) huv

end SpaceForm

end
