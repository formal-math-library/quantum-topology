/-
The complex projective plane as a smooth oriented 4-manifold.
-/
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Lemmas.Manifold.Orientation.Sign
import Canon.Manifold.Orientation.Euclidean
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.RingTheory.Complex
import Mathlib.RingTheory.Norm.Transitivity

/-!
# The complex projective plane

The lines through the origin of `ℂ³` form a compact Hausdorff space with three affine charts.
Read in `ℝ⁴ = ℂ²`, with the coordinates `(Re z, Im z, Re w, Im w)`, the changes of coordinates are
holomorphic, so the plane is a smooth 4-manifold and the standard orientation of `ℝ⁴` in the
preferred charts is an orientation, the complex one.

* `Kirby.toR4`: the identification `ℂ² = ℝ⁴`.
* `Kirby.ProjectivePlane`: the plane, with its topology and charts.
* `Kirby.ProjectivePlane.chartInv`: the affine chart `i`, read from `ℝ⁴`.
* `Kirby.ProjectivePlane.orientation`: the complex orientation.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Function Module

noncomputable section

namespace Kirby

/-- The identification `(z, w) ↦ (Re z, Im z, Re w, Im w)` of `ℂ²` with `ℝ⁴`. -/
def toR4 : (ℂ × ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun q => !₂[q.1.re, q.1.im, q.2.re, q.2.im]
      invFun := fun p => (⟨p 0, p 1⟩, ⟨p 2, p 3⟩)
      map_add' := fun q q' => by ext i; fin_cases i <;> simp
      map_smul' := fun c q => by ext i; fin_cases i <;> simp
      left_inv := fun q => rfl
      right_inv := fun p => by ext i; fin_cases i <;> simp }

/-- The inverse of the identification in coordinates. -/
theorem toR4_symm_apply (p : EuclideanSpace ℝ (Fin 4)) :
    toR4.symm p = (⟨p 0, p 1⟩, ⟨p 2, p 3⟩) :=
  rfl

/-- The identification in coordinates. -/
theorem toR4_apply (q : ℂ × ℂ) : toR4 q = !₂[q.1.re, q.1.im, q.2.re, q.2.im] :=
  rfl

/-- The identification keeps the Euclidean norm. -/
theorem norm_toR4_sq (q : ℂ × ℂ) : ‖toR4 q‖ ^ 2 = ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 := by
  rw [toR4_apply, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four, Complex.sq_norm,
    Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  simp
  ring

/-- A complex-linear endomorphism has nonnegative real determinant. -/
theorem det_restrictScalars_nonneg {V : Type*} [AddCommGroup V] [Module ℂ V]
    [Module ℝ V] [IsScalarTower ℝ ℂ V] (f : V →ₗ[ℂ] V) :
    0 ≤ LinearMap.det (f.restrictScalars ℝ) := by
  rw [LinearMap.det_restrictScalars, Algebra.norm_complex_apply]
  exact Complex.normSq_nonneg _

/-- The complex projective plane: the lines through the origin of `ℂ³`. -/
def ProjectivePlane : Type :=
  Projectivization ℂ (Fin 3 → ℂ)

namespace ProjectivePlane

/-- The point with given homogeneous coordinates. -/
def mk (v : { v : Fin 3 → ℂ // v ≠ 0 }) : ProjectivePlane :=
  Projectivization.mk ℂ v.1 v.2

/-- Every point has homogeneous coordinates. -/
theorem surjective_mk : Surjective mk := fun p =>
  Projectivization.ind (P := fun p => ∃ v, mk v = p) (fun v hv => ⟨⟨v, hv⟩, rfl⟩) p

/-- Proportional coordinates give the same point. -/
theorem mk_eq_mk_iff {v w : { v : Fin 3 → ℂ // v ≠ 0 }} :
    mk v = mk w ↔ ∃ a : ℂ, a • w.1 = v.1 :=
  Projectivization.mk_eq_mk_iff' ℂ v.1 w.1 v.2 w.2

instance : TopologicalSpace ProjectivePlane :=
  TopologicalSpace.coinduced mk inferInstance

/-- The map of homogeneous coordinates is continuous. -/
theorem continuous_mk : Continuous mk :=
  continuous_coinduced_rng

/-- The ratio `vₖ / vᵢ` of two homogeneous coordinates; `0` where `vᵢ = 0`. -/
def coord (i k : Fin 3) (p : ProjectivePlane) : ℂ :=
  Projectivization.lift (fun v : { v : Fin 3 → ℂ // v ≠ 0 } => v.1 k / v.1 i)
    (fun a b t h => by
      have ht : t ≠ 0 := fun ht => a.2 (by rw [h, ht, zero_smul])
      simp only [h, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ ht]) p

/-- The ratio in homogeneous coordinates. -/
theorem coord_mk (i k : Fin 3) (v : { v : Fin 3 → ℂ // v ≠ 0 }) :
    coord i k (mk v) = v.1 k / v.1 i :=
  rfl

/-- The domain of the affine chart `i`: the points with `vᵢ ≠ 0`. -/
def affine (i : Fin 3) : Set ProjectivePlane :=
  {p | coord i i p ≠ 0}

/-- The domain of a chart in homogeneous coordinates. -/
theorem mk_mem_affine {i : Fin 3} {v : { v : Fin 3 → ℂ // v ≠ 0 }} :
    mk v ∈ affine i ↔ v.1 i ≠ 0 := by
  show v.1 i / v.1 i ≠ 0 ↔ _
  simp

/-- The domain of a chart is open. -/
theorem isOpen_affine (i : Fin 3) : IsOpen (affine i) := by
  refine isOpen_coinduced.2 ?_
  have e : mk ⁻¹' affine i = {v : { v : Fin 3 → ℂ // v ≠ 0 } | v.1 i ≠ 0} := by
    ext v
    exact mk_mem_affine
  rw [e]
  exact isOpen_ne_fun ((continuous_apply i).comp continuous_subtype_val) continuous_const

/-- Every point is in one of the three charts. -/
theorem exists_mem_affine (p : ProjectivePlane) : ∃ i, p ∈ affine i := by
  obtain ⟨v, rfl⟩ := surjective_mk p
  by_contra h
  push Not at h
  exact v.2 (funext fun i => not_not.1 fun hi => h i (mk_mem_affine.2 hi))

/-- A ratio of coordinates is continuous on the domain of its chart. -/
theorem continuousOn_coord (i k : Fin 3) : ContinuousOn (coord i k) (affine i) := by
  rw [continuousOn_open_iff (isOpen_affine i)]
  intro t ht
  refine isOpen_coinduced.2 ?_
  have hc : ∀ j, Continuous fun v : { v : Fin 3 → ℂ // v ≠ 0 } => v.1 j := fun j =>
    (continuous_apply j).comp continuous_subtype_val
  have hd : ContinuousOn (fun v : { v : Fin 3 → ℂ // v ≠ 0 } => v.1 k / v.1 i)
      (mk ⁻¹' affine i) :=
    (hc k).continuousOn.div (hc i).continuousOn fun v hv => mk_mem_affine.1 hv
  exact hd.isOpen_inter_preimage ((isOpen_affine i).preimage continuous_mk) ht

/-- The affine vector with `1` in the place `i`. -/
def vec (i : Fin 3) (q : ℂ × ℂ) : Fin 3 → ℂ :=
  Fin.insertNth i 1 ![q.1, q.2]

/-- The entry `1` of the affine vector. -/
theorem vec_self (i : Fin 3) (q : ℂ × ℂ) : vec i q i = 1 :=
  Fin.insertNth_apply_same i 1 _

/-- The other entries of the affine vector. -/
theorem vec_succAbove (i : Fin 3) (q : ℂ × ℂ) (k : Fin 2) :
    vec i q (i.succAbove k) = ![q.1, q.2] k :=
  Fin.insertNth_apply_succAbove i 1 _ k

/-- The affine vector is not zero. -/
theorem vec_ne_zero (i : Fin 3) (q : ℂ × ℂ) : vec i q ≠ 0 := fun h =>
  one_ne_zero ((vec_self i q).symm.trans (congrFun h i))

/-- The entries of the affine vector are complex-smooth. -/
theorem contDiff_vec (i k : Fin 3) : ContDiff ℂ ∞ fun q : ℂ × ℂ => vec i q k := by
  rcases Fin.eq_self_or_eq_succAbove i k with rfl | ⟨j, rfl⟩
  · simp only [vec_self]
    exact contDiff_const
  · simp only [vec_succAbove]
    fin_cases j
    · exact contDiff_fst
    · exact contDiff_snd

/-- The point with affine coordinates `x` in the chart `i`. -/
def chartInv (i : Fin 3) (x : EuclideanSpace ℝ (Fin 4)) : ProjectivePlane :=
  mk ⟨vec i (toR4.symm x), vec_ne_zero i _⟩

/-- The affine coordinates in the chart `i`. -/
def chartFun (i : Fin 3) (p : ProjectivePlane) : EuclideanSpace ℝ (Fin 4) :=
  toR4 (coord i (i.succAbove 0) p, coord i (i.succAbove 1) p)

/-- Affine coordinates lie in the domain of their chart. -/
theorem chartInv_mem_affine (i : Fin 3) (x : EuclideanSpace ℝ (Fin 4)) :
    chartInv i x ∈ affine i :=
  mk_mem_affine.2 (show vec i (toR4.symm x) i ≠ 0 by rw [vec_self]; exact one_ne_zero)

/-- The coordinates of the point with given coordinates. -/
theorem chartFun_chartInv (i : Fin 3) (x : EuclideanSpace ℝ (Fin 4)) :
    chartFun i (chartInv i x) = x := by
  simp only [chartFun, chartInv, coord_mk, vec_self, vec_succAbove, div_one]
  exact toR4.apply_symm_apply x

/-- The point with the coordinates of a given point. -/
theorem chartInv_chartFun {i : Fin 3} {p : ProjectivePlane} (hp : p ∈ affine i) :
    chartInv i (chartFun i p) = p := by
  obtain ⟨v, rfl⟩ := surjective_mk p
  have hi := mk_mem_affine.1 hp
  refine mk_eq_mk_iff.2 ⟨(v.1 i)⁻¹, funext fun k => ?_⟩
  simp only [chartFun, coord_mk, ContinuousLinearEquiv.symm_apply_apply, Pi.smul_apply,
    smul_eq_mul]
  rcases Fin.eq_self_or_eq_succAbove i k with rfl | ⟨j, rfl⟩
  · rw [vec_self, inv_mul_cancel₀ hi]
  · rw [vec_succAbove, inv_mul_eq_div]
    fin_cases j <;> rfl

/-- The affine coordinates of a point are a continuous parametrisation. -/
theorem continuous_chartInv (i : Fin 3) : Continuous (chartInv i) :=
  continuous_mk.comp (Continuous.subtype_mk
    (continuous_pi fun k => ((contDiff_vec i k).continuous.comp toR4.symm.continuous)) _)

/-- The affine chart `i`. -/
def chart (i : Fin 3) : OpenPartialHomeomorph ProjectivePlane (EuclideanSpace ℝ (Fin 4)) where
  toFun := chartFun i
  invFun := chartInv i
  source := affine i
  target := univ
  map_source' _ _ := mem_univ _
  map_target' x _ := chartInv_mem_affine i x
  left_inv' _ hp := chartInv_chartFun hp
  right_inv' x _ := chartFun_chartInv i x
  open_source := isOpen_affine i
  open_target := isOpen_univ
  continuousOn_toFun :=
    toR4.continuous.comp_continuousOn ((continuousOn_coord i _).prodMk (continuousOn_coord i _))
  continuousOn_invFun := (continuous_chartInv i).continuousOn

/-- An affine chart containing a given point. -/
def index (p : ProjectivePlane) : Fin 3 :=
  (exists_mem_affine p).choose

instance : ChartedSpace (EuclideanSpace ℝ (Fin 4)) ProjectivePlane where
  atlas := range chart
  chartAt p := chart (index p)
  mem_chart_source p := (exists_mem_affine p).choose_spec
  chart_mem_atlas _ := mem_range_self _

/-- The change of affine coordinates, in complex coordinates. -/
def transition (i j : Fin 3) (q : ℂ × ℂ) : ℂ × ℂ :=
  (vec i q (j.succAbove 0) / vec i q j, vec i q (j.succAbove 1) / vec i q j)

/-- The change of affine coordinates is holomorphic where it is defined. -/
theorem contDiffAt_transition {i j : Fin 3} {q : ℂ × ℂ} (hq : vec i q j ≠ 0) :
    ContDiffAt ℂ ∞ (transition i j) q :=
  ((contDiff_vec i _).contDiffAt.div (contDiff_vec i j).contDiffAt hq).prodMk
    ((contDiff_vec i _).contDiffAt.div (contDiff_vec i j).contDiffAt hq)

/-- The change of charts is the change of affine coordinates. -/
theorem chartFun_comp_chartInv (i j : Fin 3) :
    chartFun j ∘ chartInv i = toR4 ∘ transition i j ∘ toR4.symm :=
  rfl

/-- The change of charts is smooth on the common domain. -/
theorem contDiffAt_chartFun_chartInv {i j : Fin 3} {x : EuclideanSpace ℝ (Fin 4)}
    (hx : chartInv i x ∈ affine j) : ContDiffAt ℝ ∞ (chartFun j ∘ chartInv i) x := by
  rw [chartFun_comp_chartInv]
  exact toR4.contDiff.contDiffAt.comp x
    (((contDiffAt_transition (mk_mem_affine.1 hx)).restrict_scalars ℝ).comp x
      toR4.symm.contDiff.contDiffAt)

instance instIsManifold : IsManifold (𝓡 4) ∞ ProjectivePlane := by
  refine isManifold_of_contDiffOn _ _ _ ?_
  rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩ x hx
  simp only [mfld_simps] at hx ⊢
  exact (contDiffAt_chartFun_chartInv hx.2).contDiffWithinAt

/-- The charts are smooth. -/
theorem contMDiffAt_chartFun {i : Fin 3} {p : ProjectivePlane} (hp : p ∈ affine i) :
    ContMDiffAt (𝓡 4) (𝓡 4) ∞ (chartFun i) p :=
  contMDiffAt_of_mem_maximalAtlas (e := chart i)
    (IsManifold.subset_maximalAtlas (mem_range_self i)) hp

/-- The affine parametrisations are smooth. -/
theorem contMDiff_chartInv (i : Fin 3) : ContMDiff (𝓡 4) (𝓡 4) ∞ (chartInv i) := fun x =>
  contMDiffAt_symm_of_mem_maximalAtlas (e := chart i)
    (IsManifold.subset_maximalAtlas (mem_range_self i)) (mem_univ x)

/-- The differential of a change of charts has positive determinant. -/
theorem det_fderiv_chartFun_chartInv_pos {i j : Fin 3} {x : EuclideanSpace ℝ (Fin 4)}
    (hx : chartInv i x ∈ affine j) :
    0 < (fderiv ℝ (chartFun j ∘ chartInv i) x).det := by
  have hd : HasFDerivAt (chartFun j ∘ chartInv i)
      ((toR4 : ℂ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4)).comp
        (((fderiv ℂ (transition i j) (toR4.symm x)).restrictScalars ℝ).comp
          (toR4.symm : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℂ × ℂ))) x := by
    rw [chartFun_comp_chartInv]
    exact toR4.hasFDerivAt.comp x
      ((((contDiffAt_transition (mk_mem_affine.1 hx)).differentiableAt
        (by simp)).hasFDerivAt.restrictScalars ℝ).comp x toR4.symm.hasFDerivAt)
  have hnonneg : 0 ≤ (fderiv ℝ (chartFun j ∘ chartInv i) x).det := by
    rw [hd.fderiv]
    have h := LinearMap.det_conj
      ((fderiv ℂ (transition i j) (toR4.symm x)).restrictScalars ℝ : (ℂ × ℂ) →ₗ[ℝ] ℂ × ℂ)
      toR4.toLinearEquiv
    exact le_of_le_of_eq (det_restrictScalars_nonneg
      (fderiv ℂ (transition i j) (toR4.symm x) : (ℂ × ℂ) →ₗ[ℂ] ℂ × ℂ)) h.symm
  refine lt_of_le_of_ne hnonneg fun h0 => ?_
  have hback : ∀ᶠ y in 𝓝 x,
      (chartFun i ∘ chartInv j) ((chartFun j ∘ chartInv i) y) = y := by
    filter_upwards [((isOpen_affine j).preimage (continuous_chartInv i)).mem_nhds hx] with y hy
    show chartFun i (chartInv j (chartFun j (chartInv i y))) = y
    rw [chartInv_chartFun hy, chartFun_chartInv]
  have hx' : chartInv j ((chartFun j ∘ chartInv i) x) ∈ affine i := by
    show chartInv j (chartFun j (chartInv i x)) ∈ affine i
    rw [chartInv_chartFun hx]
    exact chartInv_mem_affine i x
  have h1 : (fderiv ℝ (chartFun i ∘ chartInv j) ((chartFun j ∘ chartInv i) x)).comp
      (fderiv ℝ (chartFun j ∘ chartInv i) x) = ContinuousLinearMap.id ℝ _ := by
    rw [← fderiv_comp x ((contDiffAt_chartFun_chartInv hx').differentiableAt (by simp))
      ((contDiffAt_chartFun_chartInv hx).differentiableAt (by simp))]
    exact (Filter.EventuallyEq.fderiv_eq hback).trans fderiv_id
  have h2 := congrArg ContinuousLinearMap.det h1
  have hone : (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 4))).det = 1 := LinearMap.det_id
  rw [hone, show ∀ A B : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4),
    (A.comp B).det = A.det * B.det from fun A B => LinearMap.det_comp _ _, ← h0, mul_zero] at h2
  exact zero_ne_one h2

/-- The change of coordinates between the preferred charts has positive determinant. -/
theorem det_tangentCoordChange_pos {x y : ProjectivePlane}
    (hx : x ∈ affine (index y)) :
    0 < (tangentCoordChange (𝓡 4) x y x).det := by
  have h : tangentCoordChange (𝓡 4) x y x =
      fderiv ℝ (chartFun (index y) ∘ chartInv (index x)) (chartFun (index x) x) := by
    rw [tangentCoordChange_def]
    simp only [mfld_simps, fderivWithin_univ]
    rfl
  rw [h]
  refine det_fderiv_chartFun_chartInv_pos ?_
  rwa [chartInv_chartFun (show x ∈ affine (index x) from (exists_mem_affine x).choose_spec)]

/-- The orientation of `ℝ⁴` by its standard basis. -/
abbrev standardOrientation :
    _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 4))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4)))) :=
  _root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 4))
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4)).symm)
    (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation

/-- The complex orientation exists: the standard orientation in the preferred charts. -/
theorem exists_orientation :
    ∃ o : Manifold.Orientation (𝓡 4) ProjectivePlane, ∀ p, o.toFun p = standardOrientation := by
  obtain ⟨o, ho⟩ := Manifold.Orientation.exists_of_sign (I := 𝓡 4) (M := ProjectivePlane)
    standardOrientation (fun _ => 1) fun x₀ => by
      filter_upwards [(isOpen_affine (index x₀)).mem_nhds (exists_mem_affine x₀).choose_spec]
        with x hx
      simpa using det_tangentCoordChange_pos hx
  exact ⟨o, fun x => by rw [ho x, if_pos one_pos]⟩

/-- The complex orientation of the projective plane. -/
def orientation : Manifold.Orientation (𝓡 4) ProjectivePlane :=
  exists_orientation.choose

/-- The complex orientation in the preferred charts. -/
theorem orientation_toFun (p : ProjectivePlane) : orientation.toFun p = standardOrientation :=
  exists_orientation.choose_spec p

/-- The affine parametrisations carry the standard orientation to the complex one. -/
theorem preservesAt_chartInv (i : Fin 3) (x : EuclideanSpace ℝ (Fin 4)) :
    (Manifold.Orientation.euclidean 4).PreservesAt orientation (chartInv i) x := by
  have hd : MDifferentiableAt (𝓡 4) (𝓡 4) (chartInv i) x :=
    ((contMDiff_chartInv i) x).mdifferentiableAt (by simp)
  have hD : mfderiv (𝓡 4) (𝓡 4) (chartInv i) x =
      fderiv ℝ (chartFun (index (chartInv i x)) ∘ chartInv i) x := by
    rw [hd.mfderiv]
    simp only [writtenInExtChartAt, mfld_simps, fderivWithin_univ]
    rfl
  exact Manifold.Orientation.preservesAt_of_det_mfderiv_pos rfl
    (orientation_toFun _) hD
    (det_fderiv_chartFun_chartInv_pos (exists_mem_affine (chartInv i x)).choose_spec)

/-- The normalised products of two homogeneous coordinates. -/
def pairing (p : ProjectivePlane) : Fin 3 × Fin 3 → ℂ :=
  Projectivization.lift (fun v : { v : Fin 3 → ℂ // v ≠ 0 } =>
    fun k : Fin 3 × Fin 3 => v.1 k.1 * conj (v.1 k.2) / ∑ l, v.1 l * conj (v.1 l))
    (fun a b t h => by
      have ht : t ≠ 0 := fun ht => a.2 (by rw [h, ht, zero_smul])
      funext k
      have e : ∀ x y : Fin 3, t * b.1 x * (conj t * conj (b.1 y)) =
          t * conj t * (b.1 x * conj (b.1 y)) := fun x y => by ring
      simp only [h, Pi.smul_apply, smul_eq_mul, map_mul, e, ← Finset.mul_sum]
      rw [mul_div_mul_left]
      exact mul_ne_zero ht (by simpa using ht)) p

/-- The sum of the squared moduli of nonzero coordinates is not zero. -/
theorem sum_mul_conj_ne_zero (v : { v : Fin 3 → ℂ // v ≠ 0 }) :
    ∑ l, v.1 l * conj (v.1 l) ≠ 0 := by
  simp only [Complex.mul_conj, ← Complex.ofReal_sum, ne_eq, Complex.ofReal_eq_zero]
  rw [Finset.sum_eq_zero_iff_of_nonneg fun l _ => Complex.normSq_nonneg _]
  exact fun h => v.2 (funext fun l => Complex.normSq_eq_zero.1 (h l (Finset.mem_univ l)))

instance : T2Space ProjectivePlane := by
  refine T2Space.of_injective_continuous (f := pairing) ?_ ?_
  · intro p p' h
    obtain ⟨v, rfl⟩ := surjective_mk p
    obtain ⟨w, rfl⟩ := surjective_mk p'
    obtain ⟨j, hj⟩ : ∃ j, w.1 j ≠ 0 := Function.ne_iff.1 w.2
    refine mk_eq_mk_iff.2 ⟨(∑ l, v.1 l * conj (v.1 l)) * conj (w.1 j) /
      ((∑ l, w.1 l * conj (w.1 l)) * conj (v.1 j)), funext fun k => ?_⟩
    have hv := sum_mul_conj_ne_zero v
    have hw := sum_mul_conj_ne_zero w
    have hjj : v.1 j * conj (v.1 j) / (∑ l, v.1 l * conj (v.1 l)) =
        w.1 j * conj (w.1 j) / (∑ l, w.1 l * conj (w.1 l)) := congrFun h (j, j)
    have hvj : conj (v.1 j) ≠ 0 := fun h0 => by
      rw [h0, mul_zero, zero_div, eq_comm, div_eq_zero_iff] at hjj
      simp [hw, hj] at hjj
    have hk : v.1 k * conj (v.1 j) / (∑ l, v.1 l * conj (v.1 l)) =
        w.1 k * conj (w.1 j) / (∑ l, w.1 l * conj (w.1 l)) := congrFun h (k, j)
    rw [div_eq_div_iff hv hw] at hk
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, div_eq_iff (mul_ne_zero hw hvj)]
    linear_combination -hk
  · refine continuous_coinduced_dom.2 (continuous_pi fun k => ?_)
    have hc : ∀ j, Continuous fun v : { v : Fin 3 → ℂ // v ≠ 0 } => v.1 j := fun j =>
      (continuous_apply j).comp continuous_subtype_val
    exact ((hc k.1).mul (Complex.continuous_conj.comp (hc k.2))).div
      (continuous_finsetSum _ fun l _ => (hc l).mul (Complex.continuous_conj.comp (hc l)))
      fun v => sum_mul_conj_ne_zero v

instance : CompactSpace ProjectivePlane := by
  have hsub : ∀ v : Metric.sphere (0 : Fin 3 → ℂ) 1, (v : Fin 3 → ℂ) ≠ 0 := fun v =>
    ne_zero_of_mem_unit_sphere v
  have hc : Continuous fun v : Metric.sphere (0 : Fin 3 → ℂ) 1 => mk ⟨v.1, hsub v⟩ :=
    continuous_mk.comp (continuous_subtype_val.subtype_mk _)
  refine Function.Surjective.compactSpace hc ?_
  intro p
  obtain ⟨v, rfl⟩ := surjective_mk p
  have hn : ‖v.1‖ ≠ 0 := norm_ne_zero_iff.2 v.2
  refine ⟨⟨((‖v.1‖⁻¹ : ℝ) : ℂ) • v.1, by
    rw [mem_sphere_zero_iff_norm, norm_smul, Complex.norm_real, norm_inv, norm_norm,
      inv_mul_cancel₀ hn]⟩, mk_eq_mk_iff.2 ⟨_, rfl⟩⟩

end ProjectivePlane

end Kirby
