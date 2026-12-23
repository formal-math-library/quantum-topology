/-
The circle times the sphere in four projection charts, as a bifold without singular points.
-/
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Canon.Lemmas.InstantonFloer.Webs.FlatModel

/-!
# The circle times the sphere in four charts

Inverse stereographic projection of the circle from either of two opposite points, and of the
sphere from either pole, the second of each obtained from the first by a rotation.  The products
are four charts that fill space.  A change of charts is the product of `t ↦ t` or `t ↦ -1 / t`
with the identity or `(u, v) ↦ (-u, v) / (u² + v²)`, so they agree on an orientation.

## Main definitions

* `GaugeAnalysis.WebProductSphere.atlas`: the bifold.
* `GaugeAnalysis.WebProductSphere.curve`: the circle over the north pole.
-/

noncomputable section

namespace GaugeAnalysis.WebProductSphere

open scoped Manifold ContDiff Topology
open Set Metric
open InstantonWeb InstantonWeb.FlatModel

/-- The plane. -/
abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- The unit circle of the plane. -/
abbrev Ring : Type := sphere (0 : Plane) 1

/-- The unit sphere of space. -/
abbrev Ball : Type := sphere (0 : Coord 3) 1

theorem fact_plane : Fact (Module.finrank ℝ Plane = 1 + 1) := ⟨by simp⟩

theorem fact_space : Fact (Module.finrank ℝ (Coord 3) = 2 + 1) := ⟨by simp⟩

attribute [local instance] fact_plane fact_space

/-- The product manifold. -/
abbrev M : Type := Ring × Ball

/-- Its model with corners. -/
abbrev model : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2))
    (ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 2))) :=
  (𝓡 1).prod (𝓡 2)

/-- The sign of a choice of pole. -/
def sgn (a : Bool) : ℝ := if a then 1 else -1

theorem sgn_sq (a : Bool) : sgn a * sgn a = 1 := by cases a <;> simp [sgn]

/-- The inverse projection of the circle, turned by the half turn for the second choice. -/
def ringVal (a : Bool) (x : Coord 3) : Plane :=
  WithLp.toLp 2 ![sgn a * (x 0 ^ 2 - 1) / (x 0 ^ 2 + 1), sgn a * (2 * x 0) / (x 0 ^ 2 + 1)]

/-- The inverse projection of the sphere, turned about the axis `1` for the second choice. -/
def ballVal (b : Bool) (x : Coord 3) : Coord 3 :=
  pt (sgn b * (2 * x 1) / (x 1 ^ 2 + x 2 ^ 2 + 1)) (2 * x 2 / (x 1 ^ 2 + x 2 ^ 2 + 1))
    (sgn b * (x 1 ^ 2 + x 2 ^ 2 - 1) / (x 1 ^ 2 + x 2 ^ 2 + 1))

theorem ringVal_mem (a : Bool) (x : Coord 3) : ringVal a x ∈ sphere (0 : Plane) 1 := by
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one]
  simp only [ringVal, Real.norm_eq_abs, sq_abs, Fin.sum_univ_two]
  cases a <;> simp [sgn] <;> field_simp <;> ring

theorem ballVal_mem (b : Bool) (x : Coord 3) : ballVal b x ∈ sphere (0 : Coord 3) 1 := by
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one]
  simp only [ballVal, Real.norm_eq_abs, sq_abs, Fin.sum_univ_three, pt_zero, pt_one, pt_two]
  cases b <;> simp [sgn] <;> field_simp <;> ring

/-- The chart of a pair of choices. -/
def chart (i : Bool × Bool) (x : Coord 3) : M :=
  (⟨ringVal i.1 x, ringVal_mem i.1 x⟩, ⟨ballVal i.2 x, ballVal_mem i.2 x⟩)

/-- The circle over the north pole. -/
def curve : Set M := {p | (p.2 : Coord 3) 2 = 1}

/-- The inverse of a chart, on the pairs of the plane and space. -/
def coords (i : Bool × Bool) (p : Plane × Coord 3) : Coord 3 :=
  pt (sgn i.1 * p.1 1 / (1 - sgn i.1 * p.1 0))
    (sgn i.2 * p.2 0 / (1 - sgn i.2 * p.2 2)) (p.2 1 / (1 - sgn i.2 * p.2 2))

/-- The pair of the plane and space under a point. -/
def incl (p : M) : Plane × Coord 3 := ((p.1 : Plane), (p.2 : Coord 3))

/-- The open set on which `coords` is defined. -/
def half (i : Bool × Bool) : Set (Plane × Coord 3) :=
  {p | sgn i.1 * p.1 0 < 1 ∧ sgn i.2 * p.2 2 < 1}

theorem isOpen_half (i : Bool × Bool) : IsOpen (half i) := by
  have h1 : Continuous fun p : Plane × Coord 3 => sgn i.1 * p.1 0 := by fun_prop
  have h2 : Continuous fun p : Plane × Coord 3 => sgn i.2 * p.2 2 := by fun_prop
  exact (isOpen_lt h1 continuous_const).inter (isOpen_lt h2 continuous_const)

theorem incl_chart_mem (i : Bool × Bool) (x : Coord 3) : incl (chart i x) ∈ half i := by
  constructor
  · show sgn i.1 * ringVal i.1 x 0 < 1
    simp only [ringVal, Matrix.cons_val_zero, ← mul_div_assoc, ← mul_assoc, sgn_sq, one_mul]
    rw [div_lt_one (by positivity)]
    linarith
  · show sgn i.2 * ballVal i.2 x 2 < 1
    simp only [ballVal, pt_two, ← mul_div_assoc, ← mul_assoc, sgn_sq, one_mul]
    rw [div_lt_one (by positivity)]
    linarith

theorem coords_chart (i : Bool × Bool) (x : Coord 3) : coords i (incl (chart i x)) = x := by
  refine coord_ext fun k => ?_
  obtain ⟨a, b⟩ := i
  cases a <;> cases b <;> fin_cases k <;>
    simp [coords, incl, chart, ringVal, ballVal, sgn] <;> field_simp <;> ring

theorem ring_sq (p : Ring) : (p : Plane) 0 ^ 2 + (p : Plane) 1 ^ 2 = 1 := by
  have h : ‖(p : Plane)‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.1 p.2, one_pow]
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h
  simpa using h

theorem ball_sq (p : Ball) : (p : Coord 3) 0 ^ 2 + (p : Coord 3) 1 ^ 2 + (p : Coord 3) 2 ^ 2 = 1 := by
  have h : ‖(p : Coord 3)‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.1 p.2, one_pow]
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h
  simpa using h

theorem chart_coords (i : Bool × Bool) {p : M} (hp : incl p ∈ half i) :
    chart i (coords i (incl p)) = p := by
  obtain ⟨a, b⟩ := i
  obtain ⟨q, r⟩ := p
  obtain ⟨h1, h2⟩ := hp
  have e1 := ring_sq q
  have e2 := ball_sq r
  simp only [incl] at h1 h2
  have n1 : 1 - sgn a * (q : Plane) 0 ≠ 0 := by linarith
  have n2 : 1 - sgn b * (r : Coord 3) 2 ≠ 0 := by linarith
  have hs : ∀ c : Bool, sgn c ^ 2 = 1 := fun c => by rw [sq, sgn_sq]
  have d1 : coords (a, b) (incl (q, r)) 0 ^ 2 + 1 = 2 / (1 - sgn a * (q : Plane) 0) := by
    simp [coords, incl]
    field_simp
    linear_combination (hs a) * ((q : Plane) 0 ^ 2 + (q : Plane) 1 ^ 2) + e1
  have d2 : coords (a, b) (incl (q, r)) 1 ^ 2 + coords (a, b) (incl (q, r)) 2 ^ 2 + 1 =
      2 / (1 - sgn b * (r : Coord 3) 2) := by
    simp [coords, incl]
    field_simp
    linear_combination (hs b) * ((r : Coord 3) 0 ^ 2 + (r : Coord 3) 2 ^ 2) + e2
  refine Prod.ext (Subtype.ext (PiLp.ext fun k => ?_)) (Subtype.ext (coord_ext fun k => ?_))
  · show ringVal a (coords (a, b) (incl (q, r))) k = (q : Plane) k
    fin_cases k
    · simp only [ringVal, Matrix.cons_val_zero, Fin.zero_eta]
      rw [show coords (a, b) (incl (q, r)) 0 ^ 2 - 1 = 2 / (1 - sgn a * (q : Plane) 0) - 2 by
        linarith [d1], d1]
      field_simp
      linear_combination (q : Plane) 0 * sgn_sq a
    · simp only [ringVal, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.mk_one, d1]
      simp [coords, incl]
      field_simp
      linear_combination (q : Plane) 1 * sgn_sq a
  · show ballVal b (coords (a, b) (incl (q, r))) k = (r : Coord 3) k
    fin_cases k
    · simp only [ballVal, pt_zero, Fin.zero_eta, d2]
      simp [coords, incl]
      field_simp
      linear_combination (r : Coord 3) 0 * sgn_sq b
    · simp only [ballVal, pt_one, Fin.mk_one, d2]
      simp [coords, incl]
      field_simp
    · simp only [ballVal, pt_two, Fin.reduceFinMk]
      rw [show coords (a, b) (incl (q, r)) 1 ^ 2 + coords (a, b) (incl (q, r)) 2 ^ 2 - 1 =
        2 / (1 - sgn b * (r : Coord 3) 2) - 2 by linarith [d2], d2]
      field_simp
      linear_combination (r : Coord 3) 2 * sgn_sq b

theorem mem_range_chart {i : Bool × Bool} {p : M} : p ∈ range (chart i) ↔ incl p ∈ half i :=
  ⟨by rintro ⟨x, rfl⟩; exact incl_chart_mem i x, fun h => ⟨_, chart_coords i h⟩⟩

theorem chart_injective (i : Bool × Bool) : Function.Injective (chart i) := fun x y h => by
  rw [← coords_chart i x, h, coords_chart]

theorem contMDiff_chart (i : Bool × Bool) :
    ContMDiff 𝓘(ℝ, Coord 3) model ∞ (chart i) := by
  have c : ∀ k : Fin 3, ContDiff ℝ ∞ fun x : Coord 3 => x k := fun k =>
    contDiff_piLp_apply (𝕜 := ℝ) (p := 2) (E := fun _ : Fin 3 => ℝ) (i := k)
  have hr : ContDiff ℝ ∞ (ringVal i.1) := contDiff_euclidean.2 fun k => by
    fin_cases k <;> simp [ringVal] <;>
      exact ContDiff.div (by fun_prop) (((c 0).pow 2).add contDiff_const) fun x => by positivity
  have hb : ContDiff ℝ ∞ (ballVal i.2) := contDiff_euclidean.2 fun k => by
    fin_cases k <;> simp [ballVal] <;>
      exact ContDiff.div (by fun_prop) ((((c 1).pow 2).add ((c 2).pow 2)).add contDiff_const)
        fun x => by positivity
  exact ((contMDiff_iff_contDiff.2 hr).codRestrict_sphere fun x => ringVal_mem i.1 x).prodMk
    ((contMDiff_iff_contDiff.2 hb).codRestrict_sphere fun x => ballVal_mem i.2 x)

theorem continuous_incl : Continuous incl :=
  (continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)

theorem contMDiff_incl : ContMDiff model 𝓘(ℝ, Plane × Coord 3) ∞ incl :=
  (contMDiff_coe_sphere.comp contMDiff_fst).prodMk_space (contMDiff_coe_sphere.comp contMDiff_snd)

theorem contDiffOn_coords (i : Bool × Bool) : ContDiffOn ℝ ∞ (coords i) (half i) := by
  have c : ∀ k : Fin 3, ContDiff ℝ ∞ fun p : Plane × Coord 3 => p.2 k := fun k =>
    (contDiff_piLp_apply (𝕜 := ℝ) (p := 2) (E := fun _ : Fin 3 => ℝ) (i := k)).comp contDiff_snd
  have d : ∀ k : Fin 2, ContDiff ℝ ∞ fun p : Plane × Coord 3 => p.1 k := fun k =>
    (contDiff_piLp_apply (𝕜 := ℝ) (p := 2) (E := fun _ : Fin 2 => ℝ) (i := k)).comp contDiff_fst
  refine contDiffOn_euclidean.2 fun k => ?_
  fin_cases k <;> simp [coords]
  · exact (contDiff_const.mul (d 1)).contDiffOn.div
      (contDiff_const.sub (contDiff_const.mul (d 0))).contDiffOn fun p hp => by
        have := hp.1; linarith
  · exact (contDiff_const.mul (c 0)).contDiffOn.div
      (contDiff_const.sub (contDiff_const.mul (c 2))).contDiffOn fun p hp => by
        have := hp.2; linarith
  · exact (c 1).contDiffOn.div
      (contDiff_const.sub (contDiff_const.mul (c 2))).contDiffOn fun p hp => by
        have := hp.2; linarith

theorem image_chart (i : Bool × Bool) (U : Set (Coord 3)) :
    chart i '' U = incl ⁻¹' (half i ∩ coords i ⁻¹' U) := by
  ext p
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨incl_chart_mem i x, by rwa [mem_preimage, coords_chart]⟩
  · rintro ⟨hp, hU⟩
    exact ⟨_, hU, chart_coords i hp⟩

theorem bijective_mfderiv_chart (i : Bool × Bool) (x : Coord 3) :
    Function.Bijective (mfderiv 𝓘(ℝ, Coord 3) model (chart i) x) := by
  have hc := (contMDiff_chart i x).mdifferentiableAt (by simp)
  have hi := (contMDiff_incl (chart i x)).mdifferentiableAt (by simp)
  have hg : MDifferentiableAt 𝓘(ℝ, Plane × Coord 3) 𝓘(ℝ, Coord 3) (coords i)
      (incl (chart i x)) :=
    (((contDiffOn_coords i).contDiffAt ((isOpen_half i).mem_nhds
      (incl_chart_mem i x))).differentiableAt (by simp)).mdifferentiableAt
  have h := mfderiv_comp x (hg.comp (chart i x) hi) hc
  rw [show (coords i ∘ incl) ∘ chart i = id from funext (coords_chart i), mfderiv_id] at h
  let L : Coord 3 →L[ℝ] EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 2) :=
    mfderiv 𝓘(ℝ, Coord 3) model (chart i) x
  have inj : Function.Injective L := fun v w hvw =>
    ((DFunLike.congr_fun h v).trans
      (congrArg (mfderiv model 𝓘(ℝ, Coord 3) (coords i ∘ incl) (chart i x)) hvw)).trans
        (DFunLike.congr_fun h w).symm
  exact ⟨inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L.toLinearMap)
    (by simp)).1 inj⟩

/-- The bifold. -/
def atlas : BifoldAtlas 3 model M ∅ where
  Index := Bool × Bool
  axes _ := ∅
  card_axes _ := by simp
  domain _ := univ
  isOpen_domain _ := isOpen_univ
  stable_domain _ _ _ _ _ := mem_univ _
  chart := chart
  continuousOn_chart i := (contMDiff_chart i).continuous.continuousOn
  isOpen_image i U hU _ := by
    rw [image_chart]
    exact ((contDiffOn_coords i).continuousOn.isOpen_inter_preimage (isOpen_half i) hU).preimage
      continuous_incl
  chart_eq_iff i x _ y _ := by
    constructor
    · intro h
      exact ⟨1, one_mem_signGroup _, by rw [signAct_one, chart_injective i h]⟩
    · rintro ⟨s, hs, rfl⟩
      rw [mem_signGroup_empty.1 hs, signAct_one]
  chart_mem_iff i x _ := by simp [isFree_empty]
  exists_chart p := by
    refine ⟨(decide ((p.1 : Plane) 0 ≤ 0), decide ((p.2 : Coord 3) 2 ≤ 0)), _, mem_univ _,
      chart_coords _ ⟨?_, ?_⟩⟩
    · by_cases h : (p.1 : Plane) 0 ≤ 0 <;> simp [sgn, incl, h] <;> linarith
    · by_cases h : (p.2 : Coord 3) 2 ≤ 0 <;> simp [sgn, incl, h] <;> linarith
  contMDiffAt_chart i x _ _ := contMDiff_chart i x
  bijective_mfderiv i x _ _ := bijective_mfderiv_chart i x
  exists_lift i j x _ y _ h := by
    refine ⟨chart i ⁻¹' (incl ⁻¹' half j), fun r => coords j (incl (chart i r)),
      ((isOpen_half j).preimage continuous_incl).preimage (contMDiff_chart i).continuous, ?_,
      subset_univ _, ?_, fun _ _ => mem_univ _, ?_, fun r hr => chart_coords j hr⟩
    · rw [mem_preimage, h]
      exact incl_chart_mem j y
    · show coords j (incl (chart i x)) = y
      rw [h, coords_chart]
    · refine (contDiffOn_coords j).comp (ContDiff.contDiffOn ?_) fun _ hr => hr
      exact contMDiff_iff_contDiff.1 (contMDiff_incl.comp (contMDiff_chart i))

end GaugeAnalysis.WebProductSphere

end
