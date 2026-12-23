/-
A cap: the 2-sphere of radius 1/2 less a ball that meets it in a flat disc.
-/
import Canon.Lasagna.Cable
import Canon.Lemmas.Lasagna.FlatDisc
import Canon.Lemmas.Manifold.Orientation.Descent
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# A cap diagram

One ball in the unit ball of `ℝ⁴` cuts from the 2-sphere `‖x‖ = 1/2`, `x₃ = 0` the small cap
`x₂ ≤ -2/5`, as the image of the flat disc.  The rest of the sphere, parametrised by inverse
stereographic projection of the scaled disc and framed by a field pointing inside it, is the
surface of a diagram from the round unknot to the empty link.

## Main results

* `Lasagna.CapDiagram.exists_diagram`: the diagram of a framed sphere less the cap.
* `Lasagna.CapDiagram.exists_cap`: cap diagrams exist.
* `Lasagna.CapDiagram.contractibleSpace_range_capDisc`: the surface of the cap is contractible.
-/

open scoped Manifold ContDiff
open Metric Module Knot Kirby.UnknotZeroTrace

noncomputable section

namespace Lasagna.CapDiagram

open FlatDisc

/-- The plane. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- The space of the diagrams. -/
abbrev Space : Type := EuclideanSpace ℝ (Fin 4)

local instance : ChartedSpace (EuclideanHalfSpace 2) SeifertSurface.Hemisphere.Hemi :=
  SeifertSurface.Hemisphere.hemiChartedSpace

local instance : IsManifold (𝓡∂ 2) ∞ SeifertSurface.Hemisphere.Hemi :=
  SeifertSurface.Hemisphere.hemiIsManifold

/-- The height of the sphere of radius `1/2` below the point `3/10 (p₀, p₁)`. -/
def height (p : Space) : ℝ := √(1 / 4 - 9 / 100 * (p 0 ^ 2 + p 1 ^ 2))

/-- The linear part of the parametrisation of the ball. -/
def scale : Space →L[ℝ] Space :=
  (EuclideanSpace.proj (0 : Fin 4)).smulRight (EuclideanSpace.single (0 : Fin 4) (3 / 10 : ℝ)) +
  (EuclideanSpace.proj (1 : Fin 4)).smulRight (EuclideanSpace.single (1 : Fin 4) (3 / 10 : ℝ)) +
  (EuclideanSpace.proj (2 : Fin 4)).smulRight (EuclideanSpace.single (2 : Fin 4) (1 / 4 : ℝ)) +
  (EuclideanSpace.proj (3 : Fin 4)).smulRight (EuclideanSpace.single (3 : Fin 4) (1 / 4 : ℝ))

theorem scale_apply (p : Space) :
    scale p = !₂[3 / 10 * p 0, 3 / 10 * p 1, p 2 / 4, p 3 / 4] := by
  ext i
  fin_cases i <;> simp [scale] <;> ring

/-- The parametrisation of the ball: a box, sheared onto the sphere. -/
def ballMap (p : Space) : Space := scale p - height p • normalVector

theorem ballMap_apply (p : Space) :
    ballMap p = !₂[3 / 10 * p 0, 3 / 10 * p 1, p 2 / 4 - height p, p 3 / 4] := by
  rw [ballMap, scale_apply]
  ext i
  fin_cases i <;> simp [normalVector]

theorem norm_sq_four (p : Space) : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]

theorem norm_sq_two (x : Plane) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]

theorem height_arg_pos {p : Space} (hp : p ∈ Metric.ball (0 : Space) (3 / 2)) :
    0 < 1 / 4 - 9 / 100 * (p 0 ^ 2 + p 1 ^ 2) := by
  have h : ‖p‖ < 3 / 2 := mem_ball_zero_iff.1 hp
  nlinarith [norm_sq_four p, norm_nonneg p, sq_nonneg (p 2), sq_nonneg (p 3)]

theorem height_nonneg (p : Space) : 0 ≤ height p := Real.sqrt_nonneg _

theorem height_sq {p : Space} (hp : p ∈ Metric.ball (0 : Space) (3 / 2)) :
    height p ^ 2 = 1 / 4 - 9 / 100 * (p 0 ^ 2 + p 1 ^ 2) :=
  Real.sq_sqrt (height_arg_pos hp).le

theorem mem_domain_of_norm_le {p : Space} (hp : ‖p‖ ≤ 1) : p ∈ Metric.ball (0 : Space) (3 / 2) := by
  rw [mem_ball_zero_iff]
  linarith

theorem two_fifths_le_height {p : Space} (hp : ‖p‖ ≤ 1) : 2 / 5 ≤ height p := by
  have h2 := height_sq (mem_domain_of_norm_le hp)
  nlinarith [norm_sq_four p, height_nonneg p, norm_nonneg p, sq_nonneg (p 2), sq_nonneg (p 3)]

/-- The differential of the height. -/
def dHeight (p : Space) : Space →L[ℝ] ℝ :=
  (1 / (2 * height p)) • (-(9 / 100 : ℝ)) •
    ((2 * p 0) • EuclideanSpace.proj (0 : Fin 4) + (2 * p 1) • EuclideanSpace.proj (1 : Fin 4))

theorem hasFDerivAt_ballMap {p : Space} (hp : p ∈ Metric.ball (0 : Space) (3 / 2)) :
    HasFDerivAt ballMap (scale - (dHeight p).smulRight normalVector) p := by
  have h0 : HasFDerivAt (fun q : Space => q 0) (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)) p :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).hasFDerivAt
  have h1 : HasFDerivAt (fun q : Space => q 1) (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)) p :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).hasFDerivAt
  have hq := (((h0.pow 2).add (h1.pow 2)).const_mul (9 / 100 : ℝ)).const_sub (1 / 4 : ℝ)
  have hh := hq.sqrt (height_arg_pos hp).ne'
  refine (scale.hasFDerivAt.sub ((hh.congr_fderiv ?_).smul_const normalVector))
  simp only [dHeight, height]
  ext v
  simp
  ring

theorem det_fderiv_ballMap_pos (p : Space) :
    0 < LinearMap.det ((scale - (dHeight p).smulRight normalVector : Space →L[ℝ] Space) :
      Space →ₗ[ℝ] Space) := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis,
    Matrix.det_of_isLowerTriangular]
  · simp [Fin.prod_univ_four, LinearMap.toMatrix_apply, scale, dHeight, normalVector]
  · intro i j (hij : i < j)
    fin_cases i <;> fin_cases j <;>
      simp_all [LinearMap.toMatrix_apply, scale, dHeight, normalVector]

theorem injOn_ballMap : Set.InjOn ballMap (Metric.ball (0 : Space) (3 / 2)) := by
  intro p _ q _ h
  rw [ballMap_apply, ballMap_apply] at h
  have e : ∀ i : Fin 4, _ = _ := fun i => congrArg (fun z : Space => z i) h
  have e0 : p 0 = q 0 := by simpa using e 0
  have e1 : p 1 = q 1 := by simpa using e 1
  have e3 : p 3 = q 3 := by simpa using e 3
  have e2 : p 2 = q 2 := by
    have hh : height p = height q := by simp [height, e0, e1]
    simpa [hh] using e 2
  ext i
  fin_cases i <;> assumption

theorem contDiffOn_ballMap : ContDiffOn ℝ ∞ ballMap (Metric.ball (0 : Space) (3 / 2)) := by
  have h : ∀ i : Fin 4, ContDiff ℝ ∞ fun q : Space => q i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  exact scale.contDiff.contDiffOn.sub
    (((contDiff_const.sub (contDiff_const.mul (((h 0).pow 2).add ((h 1).pow 2)))).contDiffOn.sqrt
      fun p hp => (height_arg_pos hp).ne').smul contDiffOn_const)

/-- The ball of the cap. -/
def capBall : Ball (Manifold.Orientation.euclidean 4) where
  toFun := ballMap
  exists_open' := ⟨Metric.ball (0 : Space) (3 / 2), isOpen_ball,
    fun _ hp => mem_domain_of_norm_le (mem_closedBall_zero_iff.1 hp),
    contMDiffOn_iff_contDiffOn.2 contDiffOn_ballMap, injOn_ballMap,
    fun p hp => Manifold.Orientation.preservesAt_of_det_mfderiv_pos rfl rfl
      (mfderiv_eq_fderiv.trans (hasFDerivAt_ballMap hp).fderiv) (det_fderiv_ballMap_pos p),
    fun _ _ => BoundarylessManifold.isInteriorPoint⟩

/-- The 2-sphere of radius `1/2` in `x₃ = 0`. -/
def twoSphere : Set Space := {x | ‖x‖ = 1 / 2 ∧ x 3 = 0}

theorem mem_twoSphere_iff (x : Space) :
    x ∈ twoSphere ↔ x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1 / 4 ∧ x 3 = 0 := by
  refine ⟨fun ⟨h, h3⟩ => ⟨?_, h3⟩, fun ⟨h, h3⟩ => ⟨?_, h3⟩⟩
  · have := norm_sq_four x
    rw [h, h3] at this
    linarith
  · rw [← pow_left_inj₀ (norm_nonneg x) (by norm_num) two_ne_zero, norm_sq_four, h3]
    linarith

theorem ballMap_image_inter :
    ballMap '' closedBall 0 1 ∩ twoSphere = ballMap '' flatDisc := by
  ext x
  constructor
  · rintro ⟨⟨p, hp, rfl⟩, hx⟩
    rw [mem_closedBall_zero_iff] at hp
    obtain ⟨hx, h3⟩ := (mem_twoSphere_iff _).1 hx
    rw [ballMap_apply] at hx h3
    simp at hx h3
    have hh := height_sq (mem_domain_of_norm_le hp)
    have hz : (p 2 / 4) * (p 2 / 4 - 2 * height p) = 0 := by nlinarith
    have hne : p 2 / 4 - 2 * height p ≠ 0 := by
      have := two_fifths_le_height hp
      have : p 2 ≤ 1 := by
        nlinarith [norm_sq_four p, norm_nonneg p, sq_nonneg (p 0), sq_nonneg (p 1),
          sq_nonneg (p 3)]
      intro h
      linarith
    exact ⟨p, ⟨hp, by linarith [(mul_eq_zero.1 hz).resolve_right hne], h3⟩, rfl⟩
  · rintro ⟨p, ⟨hp, h2, h3⟩, rfl⟩
    refine ⟨⟨p, mem_closedBall_zero_iff.2 hp, rfl⟩, (mem_twoSphere_iff _).2 ?_⟩
    rw [ballMap_apply]
    simp [h2, h3]
    linarith [height_sq (mem_domain_of_norm_le hp)]

/-- The point `(3 x₀, -3 x₁, 0, 0)`. -/
def turn : Plane →L[ℝ] Space :=
  (EuclideanSpace.proj (0 : Fin 2)).smulRight (EuclideanSpace.single (0 : Fin 4) (3 : ℝ)) +
    (EuclideanSpace.proj (1 : Fin 2)).smulRight (EuclideanSpace.single (1 : Fin 4) (-3 : ℝ))

theorem turn_apply (x : Plane) : turn x = !₂[3 * x 0, -(3 * x 1), 0, 0] := by
  ext i
  fin_cases i <;> simp [turn] <;> ring

/-- Inverse stereographic projection of the scaled plane to the sphere, from its south pole. -/
def param (x : Plane) : Space :=
  (1 + 9 * (x 0 ^ 2 + x 1 ^ 2))⁻¹ • (turn x + normalVector) - (1 / 2 : ℝ) • normalVector

theorem param_apply (x : Plane) :
    param x = !₂[3 * x 0 / (1 + 9 * (x 0 ^ 2 + x 1 ^ 2)), -(3 * x 1) / (1 + 9 * (x 0 ^ 2 + x 1 ^ 2)),
      (1 + 9 * (x 0 ^ 2 + x 1 ^ 2))⁻¹ - 1 / 2, 0] := by
  rw [param, turn_apply]
  ext i
  fin_cases i <;> simp [normalVector] <;> ring

theorem denom_pos (x : Plane) : 0 < 1 + 9 * (x 0 ^ 2 + x 1 ^ 2) := by positivity

theorem param_mem_twoSphere (x : Plane) : param x ∈ twoSphere := by
  rw [mem_twoSphere_iff, param_apply]
  have := denom_pos x
  refine ⟨?_, by simp⟩
  simp
  field_simp
  ring

/-- The projection from the south pole, inverse to `param`. -/
def paramInv (X : Space) : Plane := !₂[X 0 / (3 * (X 2 + 1 / 2)), -X 1 / (3 * (X 2 + 1 / 2))]

theorem paramInv_param (x : Plane) : paramInv (param x) = x := by
  have := denom_pos x
  rw [paramInv, param_apply]
  ext i
  fin_cases i <;> simp <;> field_simp

theorem contDiff_param : ContDiff ℝ ∞ param := by
  have h : ∀ i : Fin 2, ContDiff ℝ ∞ fun q : Plane => q i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  exact (((contDiff_const.add (contDiff_const.mul (((h 0).pow 2).add ((h 1).pow 2)))).inv
    fun x => (denom_pos x).ne').smul (turn.contDiff.add contDiff_const)).sub contDiff_const

theorem differentiableAt_param (x : Plane) : DifferentiableAt ℝ param x :=
  (contDiff_param.differentiable (by simp)) x

theorem differentiableAt_paramInv {X : Space} (h : X 2 + 1 / 2 ≠ 0) :
    DifferentiableAt ℝ paramInv X := by
  have hc : ∀ i : Fin 4, DifferentiableAt ℝ (fun q : Space => q i) X := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt
  have hd : DifferentiableAt ℝ (fun q : Space => 3 * (q 2 + 1 / 2)) X :=
    ((hc 2).add_const _).const_mul _
  have hne : 3 * (X 2 + 1 / 2) ≠ 0 := mul_ne_zero three_ne_zero h
  refine differentiableAt_euclidean.2 fun i => ?_
  have d0 : DifferentiableAt ℝ (fun q : Space => q 0 / (3 * (q 2 + 1 / 2))) X := by
    fun_prop (disch := assumption)
  have d1 : DifferentiableAt ℝ (fun q : Space => -q 1 / (3 * (q 2 + 1 / 2))) X := by
    fun_prop (disch := assumption)
  fin_cases i
  · simpa [paramInv] using d0
  · simpa [paramInv] using d1

theorem fderiv_param_injective (x : Plane) : Function.Injective (fderiv ℝ param x) := by
  have h2 : (param x) 2 + 1 / 2 ≠ 0 := by
    rw [param_apply]
    simp [(denom_pos x).ne']
  have h := fderiv_comp x (differentiableAt_paramInv h2) (differentiableAt_param x)
  rw [show paramInv ∘ param = id from funext paramInv_param, fderiv_id] at h
  intro u v huv
  have hu := congrArg (fun D : Plane →L[ℝ] Plane => D u) h
  have hv := congrArg (fun D : Plane →L[ℝ] Plane => D v) h
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.id_apply] at hu hv
  rw [hu, hv, huv]

theorem inner_param_fderiv (x w : Plane) : inner ℝ (param x) (fderiv ℝ param x w) = (0 : ℝ) := by
  have hc : (fun y => inner ℝ (param y) (param y)) = fun _ => (1 / 4 : ℝ) := funext fun y => by
    rw [real_inner_self_eq_norm_sq, (param_mem_twoSphere y).1]
    norm_num
  have h := fderiv_inner_apply ℝ (differentiableAt_param x) (differentiableAt_param x) w
  rw [hc] at h
  simp [real_inner_comm (param x)] at h
  linarith

/-- The framing field: `e₂ / 4` on the boundary, bent into the sphere. -/
def normalFun (x : Plane) : Space :=
  (1 / 4 : ℝ) • normalVector - (1 - (x 0 ^ 2 + x 1 ^ 2)) • param x

theorem contDiff_normalFun : ContDiff ℝ ∞ normalFun := by
  have h : ∀ i : Fin 2, ContDiff ℝ ∞ fun q : Plane => q i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  exact contDiff_const.sub ((contDiff_const.sub (((h 0).pow 2).add ((h 1).pow 2))).smul
    contDiff_param)

theorem inner_param_normalFun_neg {x : Plane} (hx : ‖x‖ ≤ 1) :
    inner ℝ (param x) (normalFun x) < (0 : ℝ) := by
  have hq : x 0 ^ 2 + x 1 ^ 2 ≤ 1 := by nlinarith [norm_sq_two x, norm_nonneg x]
  have h0 : 0 ≤ x 0 ^ 2 + x 1 ^ 2 := by positivity
  rw [normalFun, inner_sub_right, inner_smul_right, inner_smul_right,
    real_inner_self_eq_norm_sq, (param_mem_twoSphere x).1]
  have he : inner ℝ (param x) normalVector = (1 + 9 * (x 0 ^ 2 + x 1 ^ 2))⁻¹ - 1 / 2 := by
    rw [param_apply]
    simp [normalVector, EuclideanSpace.inner_single_right]
  rw [he]
  set q := x 0 ^ 2 + x 1 ^ 2
  have hn : 0 < 1 + 9 * q := by positivity
  field_simp
  nlinarith

/-- The surface of the cap, as a map of the disc. -/
def capDisc (s : Disc) : Space := param s.val

theorem contMDiff_capDisc : ContMDiff (𝓡∂ 2) (𝓡 4) ∞ capDisc :=
  contDiff_param.contMDiff.comp Disc.contMDiff_val

theorem mfderiv_capDisc (s : Disc) (w : TangentSpace (𝓡∂ 2) s) :
    mfderiv (𝓡∂ 2) (𝓡 4) capDisc s w =
      fderiv ℝ param s.val (mvfderiv (𝓡∂ 2) (Disc.val : Disc → Plane) s w) := by
  have h := HasMFDerivAt.comp s ((differentiableAt_param s.val).hasFDerivAt.hasMFDerivAt)
    ((Disc.contMDiff_val.mdifferentiable (by simp)) s).hasMFDerivAt
  have e : capDisc = param ∘ (Disc.val : Disc → Plane) := rfl
  rw [e, h.mfderiv]
  rfl

/-- The framing along the surface. -/
def capField (s : Disc) : TangentBundle (𝓡 4) Space := ⟨capDisc s, normalFun s.val⟩

theorem contMDiff_capField : ContMDiff (𝓡∂ 2) (𝓡 4).tangent ∞ capField := by
  intro s
  rw [Bundle.contMDiffAt_totalSpace]
  refine ⟨contMDiff_capDisc s, ?_⟩
  simp only [capField]
  exact ((contDiff_normalFun.contMDiff.comp Disc.contMDiff_val) s).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x => by simp)

theorem capField_ne (s : Disc) (w : TangentSpace (𝓡∂ 2) s) :
    capField s ≠ ⟨capDisc s, mfderiv (𝓡∂ 2) (𝓡 4) capDisc s w⟩ := fun h => by
  have h2 := eq_of_heq ((Bundle.TotalSpace.mk.injEq _ _ _ _).mp h).2
  have h3 := inner_param_normalFun_neg s.norm_val_le
  rw [show normalFun s.val = _ from h2.trans (mfderiv_capDisc s w), inner_param_fderiv] at h3
  exact lt_irrefl _ h3

theorem capDisc_injective : Function.Injective capDisc := fun s t h =>
  Disc.ext (by rw [← paramInv_param s.val, ← paramInv_param t.val]; exact congrArg paramInv h)

theorem mfderiv_capDisc_injective (s : Disc) :
    Function.Injective (mfderiv (𝓡∂ 2) (𝓡 4) capDisc s) := fun u w h => by
  rw [mfderiv_capDisc, mfderiv_capDisc] at h
  exact (bijective_mvfderiv_val s).1 (fderiv_param_injective _ h)

/-- The surface of the cap. -/
def capSurface : Surface (𝓡 4) Space where
  carrier := Set.range capDisc
  boundary := capDisc '' (𝓡∂ 2).boundary Disc
  frames := {p | ∃ (s : Disc) (b : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) s)),
    b.orientation = _root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) s)
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))) (Disc.orientation.toFun s) ∧
    p = (⟨capDisc s, mfderiv (𝓡∂ 2) (𝓡 4) capDisc s (b 0)⟩,
      ⟨capDisc s, mfderiv (𝓡∂ 2) (𝓡 4) capDisc s (b 1)⟩)}
  normal := Set.range capField
  exists_parametrization' := ⟨Disc, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, Disc.orientation, capDisc, capField, contMDiff_capDisc, capDisc_injective,
    mfderiv_capDisc_injective, contMDiff_capField, fun _ => rfl, capField_ne, rfl, rfl, rfl, rfl⟩

/-- Two vectors with positive determinant at a point of the disc are images of a positive basis. -/
theorem exists_frame {y u v : Plane} (hy : ‖y‖ ≤ 1) (hd : 0 < u 0 * v 1 - u 1 * v 0) :
    ((⟨param y, fderiv ℝ param y u⟩, ⟨param y, fderiv ℝ param y v⟩) :
      TangentBundle (𝓡 4) Space × TangentBundle (𝓡 4) Space) ∈ capSurface.frames := by
  obtain ⟨s, b, hb, rfl, rfl, rfl⟩ := FlatDisc.exists_basis hy hd
  refine ⟨s, b, hb, ?_⟩
  rw [mfderiv_capDisc, mfderiv_capDisc]
  rfl

theorem height_plane {y : Plane} (hy : y 0 ^ 2 + y 1 ^ 2 = 1) : height (plane y) = 2 / 5 := by
  rw [height, plane_apply]
  simp [hy]
  rw [show (4⁻¹ - 9 / 100 : ℝ) = (2 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- On the circle the two parametrisations differ by a reflection. -/
theorem param_eq_ballMap (t : ℝ) :
    param !₂[Real.cos t, -Real.sin t] = ballMap (plane !₂[Real.cos t, Real.sin t]) := by
  rw [param_apply, ballMap_apply, height_plane (by simp)]
  ext i
  fin_cases i <;> simp [plane_apply] <;> ring

theorem hasFDerivAt_param (x : Plane) :
    HasFDerivAt param ((1 + 9 * (x 0 ^ 2 + x 1 ^ 2))⁻¹ • turn +
      ((-((1 + 9 * (x 0 ^ 2 + x 1 ^ 2)) ^ 2)⁻¹) • (9 : ℝ) •
        ((2 * x 0) • EuclideanSpace.proj (0 : Fin 2) +
          (2 * x 1) • EuclideanSpace.proj (1 : Fin 2)) : Plane →L[ℝ] ℝ).smulRight
        (turn x + normalVector)) x := by
  have h0 : HasFDerivAt (fun q : Plane => q 0) (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
  have h1 : HasFDerivAt (fun q : Plane => q 1) (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
  have hn : HasFDerivAt (fun q : Plane => 1 + 9 * (q 0 ^ 2 + q 1 ^ 2))
      ((9 : ℝ) • ((2 * x 0) • EuclideanSpace.proj (0 : Fin 2) +
        (2 * x 1) • EuclideanSpace.proj (1 : Fin 2))) x :=
    ((((h0.pow 2).add (h1.pow 2)).const_mul (9 : ℝ)).const_add 1).congr_fderiv (by
      ext v; simp)
  exact ((((hasFDerivAt_inv (𝕜 := ℝ) (denom_pos x).ne').comp x hn).fun_smul
    (turn.hasFDerivAt.add_const normalVector)).sub_const _).congr_fderiv (by
      ext v; simp; ring)

theorem norm_circle (t : ℝ) : ‖(!₂[Real.cos t, Real.sin t] : Plane)‖ = 1 := by
  simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]

theorem norm_circle_neg (t : ℝ) : ‖(!₂[Real.cos t, -Real.sin t] : Plane)‖ = 1 := by
  simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]

/-- The differential of the ball at a point of the circle, on the radius and on the tangent. -/
theorem fderiv_agree (t c : ℝ) :
    fderiv ℝ param !₂[Real.cos t, -Real.sin t] ((-5 / 4 : ℝ) • !₂[Real.cos t, -Real.sin t]) =
        fderiv ℝ ballMap (plane !₂[Real.cos t, Real.sin t]) (plane !₂[Real.cos t, Real.sin t]) ∧
      fderiv ℝ param !₂[Real.cos t, -Real.sin t] (c • !₂[-Real.sin t, -Real.cos t]) =
        fderiv ℝ ballMap (plane !₂[Real.cos t, Real.sin t])
          (plane (c • !₂[-Real.sin t, Real.cos t])) := by
  have hn : ‖(plane !₂[Real.cos t, Real.sin t] : Space)‖ ≤ 1 := by
    rw [norm_plane, norm_circle]
  rw [(hasFDerivAt_param _).fderiv, (hasFDerivAt_ballMap (mem_domain_of_norm_le hn)).fderiv]
  have hh : height (plane !₂[Real.cos t, Real.sin t]) = 2 / 5 := height_plane (by simp)
  have hh' : height !₂[Real.cos t, Real.sin t, 0, 0] = 2 / 5 := by
    rwa [plane_apply] at hh
  constructor <;> ext i <;>
    fin_cases i <;>
    simp [dHeight, hh', scale, turn, plane_apply, normalVector] <;>
    grind [Real.cos_sq_add_sin_sq]

theorem fderiv_ballMap_normalVector (t : ℝ) :
    fderiv ℝ ballMap (plane !₂[Real.cos t, Real.sin t]) normalVector =
      (1 / 4 : ℝ) • normalVector := by
  have hn : ‖(plane !₂[Real.cos t, Real.sin t] : Space)‖ ≤ 1 := by
    rw [norm_plane, norm_circle]
  rw [(hasFDerivAt_ballMap (mem_domain_of_norm_le hn)).fderiv]
  ext i
  fin_cases i <;> simp [dHeight, scale, plane_apply, normalVector]

theorem carrier_roundUnknot :
    roundUnknot.carrier = Set.range (SphereTube.greatCircle 0) := by
  ext x
  constructor
  · rintro ⟨v, ⟨t, c, -, rfl⟩, rfl⟩
    exact ⟨t, rfl⟩
  · rintro ⟨t, rfl⟩
    exact ⟨_, ⟨t, 1, one_pos, rfl⟩, rfl⟩

theorem sphereMap_image_roundUnknot :
    capBall.sphereMap '' roundUnknot.carrier =
      Set.range fun t : ℝ => ballMap (plane !₂[Real.cos t, Real.sin t]) := by
  rw [carrier_roundUnknot, ← Set.range_comp]
  exact congrArg Set.range (funext fun t => congrArg ballMap (coe_greatCircle_eq_plane t))

theorem capDisc_image_boundary :
    capDisc '' (𝓡∂ 2).boundary Disc = capBall.sphereMap '' roundUnknot.carrier := by
  rw [sphereMap_image_roundUnknot]
  ext x
  constructor
  · rintro ⟨s, hs, rfl⟩
    have hn := (Disc.norm_val_eq_one_iff s).2 hs
    have h' : ‖(!₂[s.val 0, -(s.val 1)] : Plane)‖ = 1 := by
      rw [← hn]
      simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]
    obtain ⟨p, hp, hpe⟩ := disc_image_boundary.subset
      ⟨Disc.mk _ h'.le, (Disc.norm_val_eq_one_iff _).1 ((congrArg norm (Disc.val_mk _ _)).trans h'),
        rfl⟩
    obtain ⟨i, t, rfl⟩ := Set.mem_iUnion.1 hp
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rw [coe_greatCircle_eq_plane, show FlatDisc.disc _ = plane _ from rfl, Disc.val_mk] at hpe
    have he := plane_injective hpe
    have h0 : Real.cos t = s.val 0 := by simpa using congrArg (fun z : Plane => z 0) he
    have h1 : Real.sin t = -(s.val 1) := by simpa using congrArg (fun z : Plane => z 1) he
    refine ⟨t, (param_eq_ballMap t).symm.trans (congrArg param ?_)⟩
    ext j
    fin_cases j <;> simp [h0, h1]
  · rintro ⟨t, rfl⟩
    exact ⟨Disc.mk _ (norm_circle_neg t).le,
      (Disc.norm_val_eq_one_iff _).1 ((congrArg norm (Disc.val_mk _ _)).trans (norm_circle_neg t)),
      by rw [capDisc, Disc.val_mk, param_eq_ballMap]⟩

/-- The surface is the sphere less the open ball. -/
theorem range_capDisc : Set.range capDisc = twoSphere \ ballMap '' Metric.ball 0 1 := by
  ext x
  constructor
  · rintro ⟨s, rfl⟩
    refine ⟨param_mem_twoSphere _, fun ⟨p, hp, he⟩ => ?_⟩
    rw [mem_ball_zero_iff] at hp
    have hmem := ballMap_image_inter.subset
      ⟨⟨p, mem_closedBall_zero_iff.2 hp.le, rfl⟩, he ▸ param_mem_twoSphere _⟩
    obtain ⟨p', ⟨hp', h2, h3⟩, hpe⟩ := hmem
    obtain rfl : p' = p := injOn_ballMap (mem_domain_of_norm_le hp') (mem_domain_of_norm_le hp.le) hpe
    have hlt : 2 / 5 < height p' := by
      have h := height_sq (mem_domain_of_norm_le hp')
      nlinarith [norm_sq_four p', height_nonneg p', norm_nonneg p']
    have hz := congrArg (fun z : Space => z 2) he
    rw [ballMap_apply, capDisc, param_apply] at hz
    simp [h2] at hz
    have hq : s.val 0 ^ 2 + s.val 1 ^ 2 ≤ 1 := by
      nlinarith [norm_sq_two s.val, s.norm_val_le, norm_nonneg s.val]
    have hinv : (1 / 10 : ℝ) ≤ (1 + 9 * (s.val 0 ^ 2 + s.val 1 ^ 2))⁻¹ := by
      rw [one_div, inv_le_inv₀ (by norm_num) (denom_pos _)]
      linarith
    linarith
  · rintro ⟨hx, hnot⟩
    obtain ⟨hsum, h3⟩ := (mem_twoSphere_iff x).1 hx
    have hz : -(2 / 5) ≤ x 2 := by
      by_contra hlt
      rw [not_le] at hlt
      refine hnot ⟨!₂[10 / 3 * x 0, 10 / 3 * x 1, 0, 0], ?_, ?_⟩
      · rw [mem_ball_zero_iff, ← sq_lt_one_iff₀ (norm_nonneg _), norm_sq_four]
        simp
        nlinarith
      · have hh : height !₂[10 / 3 * x 0, 10 / 3 * x 1, 0, 0] = -x 2 := by
          rw [height]
          simp
          rw [show (4⁻¹ : ℝ) - 9 / 100 * ((10 / 3 * x 0) ^ 2 + (10 / 3 * x 1) ^ 2) =
            (-x 2) ^ 2 by linarith, Real.sqrt_sq (by linarith)]
        rw [ballMap_apply, hh]
        ext i
        fin_cases i <;> simp [h3] <;> ring
    have hd : 0 < x 2 + 1 / 2 := by linarith
    have hn : 1 + 9 * ((paramInv x) 0 ^ 2 + (paramInv x) 1 ^ 2) = (x 2 + 1 / 2)⁻¹ := by
      have e0 : (paramInv x) 0 = x 0 / (3 * (x 2 + 1 / 2)) := by simp [paramInv]
      have e1 : (paramInv x) 1 = -x 1 / (3 * (x 2 + 1 / 2)) := by simp [paramInv]
      rw [e0, e1, div_pow, div_pow, ← add_div, neg_sq,
        show x 0 ^ 2 + x 1 ^ 2 = (1 / 2 - x 2) * (x 2 + 1 / 2) by linarith]
      generalize hw : x 2 + 1 / 2 = w at hd
      rw [show (1 : ℝ) / 2 - x 2 = 1 - w by linarith]
      field_simp
      ring
    have hle : ‖paramInv x‖ ≤ 1 := by
      rw [← sq_le_one_iff₀ (norm_nonneg _), norm_sq_two]
      have : (x 2 + 1 / 2)⁻¹ ≤ (10 : ℝ) := by
        rw [inv_le_comm₀ hd (by norm_num)]
        linarith
      linarith
    refine ⟨Disc.mk _ hle, ?_⟩
    rw [capDisc, Disc.val_mk, param_apply, hn, inv_inv]
    have hd2 : x 2 * 2 + 1 ≠ 0 := by linarith
    ext i
    fin_cases i <;> simp [paramInv, h3] <;> field_simp

theorem mfderiv_sphereMap (p : sphere (0 : Space) 1) (v : TangentSpace (𝓡 3) p) :
    mfderiv (𝓡 3) (𝓡 4) capBall.sphereMap p v =
      fderiv ℝ ballMap p
        (mfderiv (𝓡 3) (𝓡 4) ((↑) : sphere (0 : Space) 1 → Space) p v) := by
  have : Fact (finrank ℝ Space = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hc : MDifferentiableAt (𝓡 3) (𝓡 4) ((↑) : sphere (0 : Space) 1 → Space) p :=
    ((contMDiff_coe_sphere (m := ∞)).mdifferentiable (by simp)) _
  have hb := hasFDerivAt_ballMap (mem_domain_of_norm_le (mem_sphere_zero_iff_norm.1 p.2).le)
  have h := (HasMFDerivAt.comp p hb.hasMFDerivAt hc.hasMFDerivAt).mfderiv
  have e : capBall.sphereMap = ballMap ∘ ((↑) : sphere (0 : Space) 1 → Space) := rfl
  rw [e, h, hb.fderiv]
  rfl

/-- The surface meets the closed ball in the image of the round unknot. -/
theorem carrier_inter_image :
    capSurface.carrier ∩ capBall.image = capBall.sphereMap '' roundUnknot.carrier := by
  rw [← capDisc_image_boundary]
  refine Set.Subset.antisymm ?_ ?_
  · rintro x ⟨hx, hi⟩
    have hx' := range_capDisc.subset hx
    obtain ⟨p, ⟨hp, h2, h3⟩, rfl⟩ := ballMap_image_inter.subset ⟨hi, hx'.1⟩
    have h1 : ‖p‖ = 1 := hp.antisymm (not_lt.1 fun h =>
      hx'.2 ⟨p, mem_ball_zero_iff.2 h, rfl⟩)
    have hn : ‖(!₂[p 0, -(p 1)] : Plane)‖ = 1 := by
      rw [← h1]
      simp [EuclideanSpace.norm_eq, Fin.sum_univ_two, Fin.sum_univ_four, h2, h3]
    refine ⟨Disc.mk _ hn.le,
      (Disc.norm_val_eq_one_iff _).1 ((congrArg norm (Disc.val_mk _ _)).trans hn), ?_⟩
    have hq : p 0 ^ 2 + p 1 ^ 2 = 1 := by
      have := norm_sq_four p
      rw [h1, h2, h3] at this
      linarith
    have hh : height p = 2 / 5 := by
      rw [height, hq, show (1 / 4 - 9 / 100 * 1 : ℝ) = (2 / 5) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [capDisc, Disc.val_mk, param_apply, ballMap_apply, hh]
    ext i
    fin_cases i <;> simp [h2, h3, hq] <;> ring
  · rintro x hx
    refine ⟨Set.image_subset_range _ _ hx, ?_⟩
    obtain ⟨p, -, rfl⟩ := capDisc_image_boundary.subset hx
    exact ⟨p, sphere_subset_closedBall p.2, rfl⟩

theorem crosses : capSurface.Crosses capBall roundUnknot := by
  refine ⟨?_, ?_, ?_⟩
  · refine Set.Subset.antisymm ?_ ?_
    · rintro x ⟨hx, p, rfl⟩
      exact carrier_inter_image.subset ⟨hx, p, sphere_subset_closedBall p.2, rfl⟩
    · rintro x hx
      exact ⟨(carrier_inter_image.symm.subset hx).1, Set.image_subset_range _ _ hx⟩
  · rintro v ⟨t, c, hc, rfl⟩
    refine ⟨plane !₂[Real.cos t, Real.sin t], ?_, ?_⟩
    · rw [coe_greatCircle_eq_plane, real_inner_self_eq_norm_sq, norm_plane, norm_circle]
      norm_num
    · obtain ⟨ha, hb⟩ := fderiv_agree t c
      have hfr := exists_frame (u := (-5 / 4 : ℝ) • !₂[Real.cos t, -Real.sin t])
        (v := c • !₂[-Real.sin t, -Real.cos t]) (norm_circle_neg t).le (by
          simp
          nlinarith [Real.cos_sq_add_sin_sq t])
      rw [ha, hb, param_eq_ballMap] at hfr
      convert hfr using 1
      refine Prod.ext ?_ ?_
      · refine Bundle.TotalSpace.ext (congrArg ballMap (coe_greatCircle_eq_plane t)) (heq_of_eq ?_)
        rw [← coe_greatCircle_eq_plane]
        exact congrArg (fun D : Space →L[ℝ] Space => D _) (mfderiv_eq_fderiv (f := ballMap))
      · refine Bundle.TotalSpace.ext (congrArg ballMap (coe_greatCircle_eq_plane t)) (heq_of_eq ?_)
        rw [← mfderiv_coe_greatCircle t c, ← coe_greatCircle_eq_plane]
        exact mfderiv_sphereMap _ _
  · rintro _ ⟨v, ⟨t, rfl⟩, rfl⟩
    refine ⟨Disc.mk _ (norm_circle_neg t).le, ?_⟩
    have h := tangentMap_coe_coreField t
    have hp := congrArg Bundle.TotalSpace.proj h
    have hv := eq_of_heq (Bundle.TotalSpace.ext_iff.1 h).2
    refine Bundle.TotalSpace.ext ?_ (heq_of_eq ?_)
    · exact ((congrArg capDisc rfl).trans ((congrArg param (Disc.val_mk _ _)).trans
        (param_eq_ballMap t))).trans (congrArg ballMap hp.symm)
    · refine Eq.trans ?_ (mfderiv_sphereMap _ _).symm
      refine Eq.trans ?_ (congrArg₂ (fun a b => fderiv ℝ ballMap a b) hp.symm hv.symm)
      rw [fderiv_ballMap_normalVector, show (capField (Disc.mk _ (norm_circle_neg t).le)).2 =
        normalFun (Disc.mk _ (norm_circle_neg t).le).val from rfl, Disc.val_mk, normalFun]
      simp
      rfl

/-- The surface lies in the ball of radius `1 / 2`. -/
theorem carrier_subset_closedBall : capSurface.carrier ⊆ closedBall 0 (1 / 2) := fun _ hx =>
  mem_closedBall_zero_iff.2 (range_capDisc.subset hx).1.1.le

/-- A surface with the points and the boundary of the cap which crosses its ball along the round
unknot makes a diagram from the round unknot to the empty link. -/
theorem exists_diagram (S : Surface (𝓡 4) Space) (hc : S.carrier = capSurface.carrier)
    (hb : S.boundary = capSurface.boundary) (hS : S.Crosses capBall roundUnknot) :
    ∃ E : Diagram (fun _ : Unit => roundUnknot)
        (OrientedFramedLink.empty (𝓡 3) (sphere (0 : Space) 1)),
      E.ball () = capBall ∧ E.surface = S := by
  refine ⟨{
    ball := fun _ => capBall
    surface := S
    disjoint' := fun i j h => (h (Subsingleton.elim i j)).elim
    inter_image' := fun _ => hc ▸ carrier_inter_image
    crosses' := fun _ => hS
    image_subset' := ?_
    carrier_subset' :=
      hc ▸ carrier_subset_closedBall.trans (closedBall_subset_closedBall (by norm_num))
    crosses_standard' := ⟨?_, fun v hv => hv.elim, by simp [OrientedFramedLink.empty]⟩
    boundary_eq' := ?_ }, rfl, rfl⟩
  · rintro _ _ ⟨p, hp, rfl⟩
    rw [mem_closedBall_zero_iff] at hp
    rw [mem_ball_zero_iff, ← sq_lt_one_iff₀ (norm_nonneg _), norm_sq_four]
    change (ballMap p) 0 ^ 2 + (ballMap p) 1 ^ 2 + (ballMap p) 2 ^ 2 + (ballMap p) 3 ^ 2 < 1
    rw [ballMap_apply]
    simp
    have hh := height_sq (mem_domain_of_norm_le hp)
    nlinarith [norm_sq_four p, norm_nonneg p, height_nonneg p, sq_nonneg (p 2 / 4 + height p)]
  · refine Set.Subset.antisymm (fun x hx => ?_) fun x hx => ?_
    · obtain ⟨h1, p, rfl⟩ := hx
      rw [hc] at h1
      have := mem_closedBall_zero_iff.1 (carrier_subset_closedBall h1)
      rw [show Ball.standard.sphereMap p = (p : Space) from rfl,
        mem_sphere_zero_iff_norm.1 p.2] at this
      norm_num at this
    · obtain ⟨p, ⟨v, hv, -⟩, -⟩ := hx
      exact hv.elim
  · rw [hb]
    simp [OrientedFramedLink.empty, OrientedFramedLink.carrier]
    exact capDisc_image_boundary.trans (Set.iUnion_const _).symm

/-- Cap diagrams exist, one of them through the north pole. -/
theorem exists_cap :
    ∃ E : Diagram (fun _ : Unit => roundUnknot)
        (OrientedFramedLink.empty (𝓡 3) (sphere (0 : Space) 1)),
      ((E.ball ()).toFun '' closedBall 0 1 ∩ twoSphere = (E.ball ()).toFun '' flatDisc ∧
        E.surface.carrier = twoSphere \ (E.ball ()).toFun '' Metric.ball 0 1) ∧
      EuclideanSpace.single 2 (1 / 2) ∈ E.surface.carrier := by
  obtain ⟨E, hball, hsurf⟩ := exists_diagram capSurface rfl rfl crosses
  refine ⟨E, ⟨?_, ?_⟩, ?_⟩
  · rw [hball]
    exact ballMap_image_inter
  · rw [hball, hsurf]
    exact range_capDisc
  · rw [hsurf]
    refine ⟨Disc.mk 0 (by simp), ?_⟩
    rw [capDisc, Disc.val_mk, param_apply]
    ext i
    fin_cases i <;> simp <;> norm_num

/-- The parametrised disc of the cap is contractible. -/
theorem contractibleSpace_range_capDisc : ContractibleSpace (Set.range capDisc) := by
  have hv : Set.range Disc.val = closedBall 0 1 := by
    ext y
    exact ⟨fun ⟨s, hs⟩ => hs ▸ mem_closedBall_zero_iff.2 s.norm_val_le, fun hy =>
      ⟨Disc.mk y (mem_closedBall_zero_iff.1 hy), Disc.val_mk _ _⟩⟩
  have : ContractibleSpace (Set.range Disc.val) := by
    rw [hv]
    exact (convex_closedBall _ _).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
  exact ((contMDiff_capDisc.continuous.isClosedEmbedding capDisc_injective).isEmbedding
    |>.toHomeomorph.symm.trans Disc.isEmbedding_val.toHomeomorph).contractibleSpace

end Lasagna.CapDiagram

end
