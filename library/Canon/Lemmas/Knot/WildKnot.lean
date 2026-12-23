/-
An embedded circle of the 3-sphere that is not a tame knot.
-/
import Canon.Knot.Tame
import Canon.Lemmas.FundamentalGroup.Commute
import Canon.Lemmas.Knot.KnottedCorePattern
import Canon.Lemmas.Knot.TubeCoreComplement
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# A wild knot

A simple closed curve of the `3`-sphere need not be tame.  The example is a periodic chain of
trefoils shrinking to a point.

The complement of the half great circle `{x | x 0 = x 1 = 0, x 2 ≤ 0}` is `ℂ × ℝ`: the point
`(w, t)` is the direction of `(σ w, t)`, where `σ` is the inverse stereographic projection onto
the `2`-sphere.  The knotted core of the solid torus `S¹ × D²` has a lift to `ℂ × ℝ` along
`(w, t) ↦ (exp (it), w)`, an infinite arc invariant under `t ↦ t + 2π`; together with the half
great circle it is a simple closed curve `K`.

The projection followed by the tube of `Knot.Pattern.knottedCoreTube` maps the complement of `K`
into the complement of the trefoil.  Two loops of the trefoil's complement that do not commute and
wind zero times around the axis of that tube lift to loops arbitrarily close to the pole
`(0, 0, 0, 1)`.  A tame knot has a neighbourhood in which its complement is `S¹ × (ℂ \ 0)`, with
commutative fundamental group, so `K` is not tame.

## Main results

* `Knot.WildKnot.isEmbedding_curve`: the curve is an embedding of the circle.
* `Knot.WildKnot.not_isTame_range_curve`: its image is not tame.
* `Knot.exists_isEmbedding_circle_not_isTame`: some embedded circle of the sphere is not tame.
-/

open Topology Set Metric unitInterval CubicCovering CoveringLift

namespace Knot.WildKnot

/-- The `3`-sphere. -/
abbrev Sphere₃ : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-! ### The tube of the knotted core on the open solid torus -/

/-- The tube of the knotted core, unnormalised and defined on `S¹ × ℂ`. -/
noncomputable def torusMapFun (q : Circle × ℂ) : EuclideanSpace ℝ (Fin 4) :=
  SphereTrefoil.pt (Pattern.shear ((q.1 : ℂ) - 4 * q.2)) (2 * q.2)

/-- The unnormalised tube does not vanish. -/
theorem torusMapFun_ne_zero (q : Circle × ℂ) : torusMapFun q ≠ 0 := by
  intro h
  have h2 : (2 : ℂ) * q.2 = 0 := by
    rw [← SphereTrefoil.zTwo_pt (Pattern.shear ((q.1 : ℂ) - 4 * q.2)) (2 * q.2)]
    change SphereTrefoil.zTwo (torusMapFun q) = 0
    rw [h]; simp [SphereTrefoil.zTwo, Complex.ext_iff]
  have h1 : Pattern.shear ((q.1 : ℂ) - 4 * q.2) = Pattern.shear 0 := by
    rw [← SphereTrefoil.zOne_pt (Pattern.shear ((q.1 : ℂ) - 4 * q.2)) (2 * q.2)]
    change SphereTrefoil.zOne (torusMapFun q) = _
    rw [h]; simp [SphereTrefoil.zOne, Pattern.shear, Complex.ext_iff]
  have h3 := Pattern.shear_injective h1
  rw [(mul_eq_zero.1 h2).resolve_left two_ne_zero, mul_zero, sub_zero] at h3
  exact q.1.coe_ne_zero h3

/-- The tube of the knotted core as a map of `S¹ × ℂ` into the sphere. -/
noncomputable def torusMap (q : Circle × ℂ) : Sphere₃ :=
  ⟨‖torusMapFun q‖⁻¹ • torusMapFun q, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (torusMapFun_ne_zero q))]⟩

/-- The map `torusMap` is continuous. -/
theorem continuous_torusMap : Continuous torusMap := by
  have h : Continuous torusMapFun := by
    have h1 : Continuous fun q : Circle × ℂ => (q.1 : ℂ) :=
      continuous_subtype_val.comp continuous_fst
    exact SphereTrefoil.continuous_pt
      (Pattern.continuous_shear.comp (h1.sub (continuous_const.mul continuous_snd)))
      (continuous_const.mul continuous_snd)
  exact ((h.norm.inv₀ fun q => norm_ne_zero_iff.2 (torusMapFun_ne_zero q)).smul h).subtype_mk _

/-- The map `torusMap` by scaled complex coordinates. -/
theorem torusMap_eq_iff (q : Circle × ℂ) (x : Sphere₃) :
    torusMap q = x ↔ ∃ c : ℝ, 0 < c ∧
      SphereTrefoil.zOne x.1 = c * Pattern.shear ((q.1 : ℂ) - 4 * q.2) ∧
        SphereTrefoil.zTwo x.1 = c * (2 * q.2) := by
  have hpos := norm_pos_iff.2 (torusMapFun_ne_zero q)
  constructor
  · rintro rfl
    refine ⟨_, inv_pos.2 hpos, ?_, ?_⟩
    · change SphereTrefoil.zOne (_ • torusMapFun q) = _
      rw [SphereTrefoil.zOne_smul, torusMapFun, SphereTrefoil.zOne_pt]
    · change SphereTrefoil.zTwo (_ • torusMapFun q) = _
      rw [SphereTrefoil.zTwo_smul, torusMapFun, SphereTrefoil.zTwo_pt]
  · rintro ⟨c, hc, h1, h2⟩
    have hx : x.1 = c • torusMapFun q := by
      rw [← SphereTrefoil.pt_zOne_zTwo x.1, h1, h2, SphereTrefoil.pt_smul]
      rfl
    have hn : ‖x.1‖ = 1 := mem_sphere_zero_iff_norm.1 x.2
    rw [hx, norm_smul, Real.norm_of_nonneg hc.le] at hn
    apply Subtype.ext
    change ‖torusMapFun q‖⁻¹ • torusMapFun q = x.1
    rw [hx, eq_inv_of_mul_eq_one_left hn]

/-- A point of `S¹ × ℂ` goes onto the trefoil only if it is a point of the knotted core. -/
theorem eq_of_torusMap_eq_curve {q : Circle × ℂ} {z : Circle}
    (h : torusMap q = SphereTrefoil.curve z) :
    q = ((Pattern.knottedCoreCurve z).1, ((Pattern.knottedCoreCurve z).2 : ℂ)) := by
  obtain ⟨c, hc, h1, h2⟩ := (torusMap_eq_iff _ _).1 h
  rw [SphereTrefoil.zOne_curve, ← Pattern.shear_ofReal_mul] at h1
  rw [SphereTrefoil.zTwo_curve] at h2
  have h3 : (c : ℂ) * ((q.1 : ℂ) - 4 * q.2) =
      3 * (z : ℂ) ^ 2 - 2 * (starRingEnd ℂ (z : ℂ)) ^ 2 := by
    rw [← Pattern.three_mul_shear_sub ((c : ℂ) * ((q.1 : ℂ) - 4 * q.2)), ← h1, map_pow]
  have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc.ne'
  have hu : (c : ℂ) * q.1 = Pattern.knottedCoreAux z := by
    unfold Pattern.knottedCoreAux
    linear_combination h3 - 2 * h2
  have hcn : c = ‖Pattern.knottedCoreAux z‖ := by
    rw [← hu, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hc.le]
  refine Prod.ext (Circle.coe_injective ?_) ?_
  · rw [Pattern.knottedCoreCurve_fst, Pattern.coe_direction (Pattern.knottedCoreAux_ne_zero z),
      ← hcn, ← hu]
    field_simp
  · rw [Pattern.knottedCoreCurve_snd, ← hcn]
    field_simp
    linear_combination -h2

/-! ### The periodic arc -/

/-- The angle between `z` and the circle coordinate of the knotted core at `z`. -/
noncomputable def angleShift (z : Circle) : ℝ :=
  Complex.arg (Pattern.knottedCoreAux z / z)

/-- The number `u / z` is off the closed negative half axis. -/
theorem knottedCoreAux_div_mem_slitPlane (z : Circle) :
    Pattern.knottedCoreAux z / z ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_contra hcon
  push Not at hcon
  obtain ⟨hre, him⟩ := hcon
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (Pattern.knottedCoreAux (z : ℂ) / z).re := ⟨_, rfl⟩
  have hu : Pattern.knottedCoreAux (z : ℂ) = (r : ℂ) * z := by
    rw [← div_eq_iff z.coe_ne_zero]
    exact Complex.ext (by simp [hr]) (by simp [him])
  have hr0 : r ≤ 0 := hr ▸ hre
  have hd : 0 < 1 - r := by linarith
  have ht : 1 / (1 - r) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, by rw [div_le_one hd]; linarith⟩
  refine Pattern.segment_knottedCoreAux_ne_zero ⟨1 / (1 - r), ht⟩ z ?_
  rw [hu]
  have hd' : (1 : ℂ) - (r : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  push_cast
  field_simp
  ring

/-- The angle shift is continuous. -/
theorem continuous_angleShift : Continuous angleShift := by
  have h : Continuous fun z : Circle => Pattern.knottedCoreAux z / (z : ℂ) :=
    (Pattern.continuous_knottedCoreAux.comp continuous_subtype_val).div continuous_subtype_val
      Circle.coe_ne_zero
  exact continuous_iff_continuousAt.2 fun z =>
    (Complex.continuousAt_arg (knottedCoreAux_div_mem_slitPlane z)).comp
      (f := fun z : Circle => Pattern.knottedCoreAux z / (z : ℂ)) h.continuousAt

/-- A lift to `ℝ` of the circle coordinate of the knotted core. -/
noncomputable def lineAngle (s : ℝ) : ℝ := s + angleShift (Circle.exp s)

/-- The lift projects to the circle coordinate. -/
theorem exp_lineAngle (s : ℝ) :
    Circle.exp (lineAngle s) = (Pattern.knottedCoreCurve (Circle.exp s)).1 := by
  have hu := Pattern.knottedCoreAux_ne_zero (Circle.exp s)
  have hz := (Circle.exp s).coe_ne_zero
  apply Circle.coe_injective
  rw [lineAngle, Circle.exp_add, Circle.coe_mul, Pattern.knottedCoreCurve_fst,
    Pattern.coe_direction hu, angleShift]
  have h := Complex.norm_mul_exp_arg_mul_I (Pattern.knottedCoreAux (Circle.exp s) / Circle.exp s)
  rw [norm_div, Circle.norm_coe, div_one] at h
  rw [Circle.coe_exp (Complex.arg _)]
  have hn : (‖Pattern.knottedCoreAux (Circle.exp s)‖ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hu)
  field_simp at h ⊢
  linear_combination h

/-- The periodic arc over the knotted core. -/
noncomputable def line (s : ℝ) : ℂ × ℝ :=
  (((Pattern.knottedCoreCurve (Circle.exp s)).2 : ℂ), lineAngle s)

/-- The periodic arc is continuous. -/
theorem continuous_line : Continuous line :=
  (continuous_subtype_val.comp (continuous_snd.comp
    (Pattern.continuous_knottedCoreCurve.comp Circle.exp.continuous))).prodMk
    (continuous_id.add (continuous_angleShift.comp Circle.exp.continuous))

/-- The projection `(w, t) ↦ torusMap (exp (it), w)` of `ℂ × ℝ`. -/
noncomputable def project (p : ℂ × ℝ) : Sphere₃ := torusMap (Circle.exp p.2, p.1)

/-- The projection is continuous. -/
theorem continuous_project : Continuous project :=
  continuous_torusMap.comp ((Circle.exp.continuous.comp continuous_snd).prodMk continuous_fst)

/-- The periodic arc lies over the trefoil. -/
theorem project_line (s : ℝ) : project (line s) = SphereTrefoil.curve (Circle.exp s) := by
  rw [project, line, exp_lineAngle, ← Pattern.knottedCoreTube_knottedCoreCurve]
  rfl

/-- The periodic arc consists of all the points over the trefoil. -/
theorem mem_range_line_iff (p : ℂ × ℝ) :
    p ∈ range line ↔ project p ∈ range SphereTrefoil.curve := by
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨_, (project_line s).symm⟩
  · rintro ⟨z, hz⟩
    obtain ⟨s₀, rfl⟩ := Circle.exp_surjective z
    have h := eq_of_torusMap_eq_curve hz.symm
    rw [Prod.ext_iff] at h
    dsimp only at h
    rw [← exp_lineAngle] at h
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h.1
    have he : Circle.exp (s₀ + m * (2 * Real.pi)) = Circle.exp s₀ := Circle.exp_eq_exp.2 ⟨m, rfl⟩
    refine ⟨s₀ + m * (2 * Real.pi), Prod.ext ?_ ?_⟩
    · change ((Pattern.knottedCoreCurve _).2 : ℂ) = p.1
      rw [he, h.2]
    · change lineAngle _ = p.2
      rw [hm, lineAngle, lineAngle, he]
      ring

/-- The trefoil curve is injective. -/
theorem injective_trefoilCurve : Function.Injective SphereTrefoil.curve := by
  intro z z' h
  have h1 := congrArg (fun x : Sphere₃ => SphereTrefoil.zOne x.1) h
  have h2 := congrArg (fun x : Sphere₃ => SphereTrefoil.zTwo x.1) h
  simp only [SphereTrefoil.zOne_curve, SphereTrefoil.zTwo_curve] at h1 h2
  apply Circle.coe_injective
  have e : ∀ a : ℂ, a ≠ 0 → a = a ^ 3 / a ^ 2 := fun a ha => by field_simp
  rw [e _ z.coe_ne_zero, e _ z'.coe_ne_zero, h1, h2]

/-- The periodic arc is injective. -/
theorem injective_line : Function.Injective line := by
  intro s s' h
  have h1 : Circle.exp s = Circle.exp s' := injective_trefoilCurve <| by
    rw [← project_line, ← project_line, h]
  have h2 := congrArg Prod.snd h
  simp only [line, lineAngle, h1] at h2
  linarith

/-! ### Coordinates off the half great circle -/

/-- The standard vector `(0, 0, 0, 1)`. -/
noncomputable def e₃ : EuclideanSpace ℝ (Fin 4) := !₂[(0 : ℝ), 0, 0, 1]

/-- The inverse stereographic projection of the plane onto the unit sphere of `x 3 = 0`. -/
noncomputable def stereo (w : ℂ) : EuclideanSpace ℝ (Fin 4) :=
  (1 + Complex.normSq w)⁻¹ • !₂[2 * w.re, 2 * w.im, 1 - Complex.normSq w, 0]

/-- The map `stereo` is continuous. -/
theorem continuous_stereo : Continuous stereo := by
  unfold stereo
  refine ((continuous_const.add Complex.continuous_normSq).inv₀ fun w => ?_).smul ?_
  · have := Complex.normSq_nonneg w
    simp only [Pi.add_apply]
    linarith
  · refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i <;> simp <;> fun_prop

/-- The norm of `stereo w + t e₃`. -/
theorem norm_stereo_add (w : ℂ) (t : ℝ) : ‖stereo w + t • e₃‖ = Real.sqrt (1 + t ^ 2) := by
  rw [EuclideanSpace.norm_eq]
  congr 1
  have hd : 1 + Complex.normSq w ≠ 0 := by linarith [Complex.normSq_nonneg w]
  simp [stereo, e₃, Fin.sum_univ_four, Real.norm_eq_abs, sq_abs]
  field_simp
  simp [Complex.normSq_apply]
  ring

/-- The direction of a nonzero vector of `ℝ⁴`, with the value `e₃` at `0`. -/
noncomputable def direction₄ (v : EuclideanSpace ℝ (Fin 4)) : Sphere₃ :=
  if h : v = 0 then ⟨e₃, by simp [e₃, EuclideanSpace.norm_eq, Fin.sum_univ_four]⟩
  else ⟨‖v‖⁻¹ • v, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]⟩

/-- The direction of a nonzero vector. -/
theorem coe_direction₄ {v : EuclideanSpace ℝ (Fin 4)} (h : v ≠ 0) :
    (direction₄ v : EuclideanSpace ℝ (Fin 4)) = ‖v‖⁻¹ • v := by simp [direction₄, h]

/-- The direction is continuous along a nowhere vanishing map. -/
theorem continuous_direction₄_comp {X : Type*} [TopologicalSpace X]
    {f : X → EuclideanSpace ℝ (Fin 4)} (hf : Continuous f) (h : ∀ x, f x ≠ 0) :
    Continuous fun x => direction₄ (f x) := by
  refine continuous_induced_rng.2 ?_
  exact ((hf.norm.inv₀ fun x => norm_ne_zero_iff.2 (h x)).smul hf).congr fun x =>
    (coe_direction₄ (h x)).symm

/-- The direction of a positive multiple. -/
theorem direction₄_smul {c : ℝ} (hc : 0 < c) (v : EuclideanSpace ℝ (Fin 4)) :
    direction₄ (c • v) = direction₄ v := by
  rcases eq_or_ne v 0 with rfl | hv
  · rw [smul_zero]
  · apply Subtype.ext
    rw [coe_direction₄ (smul_ne_zero hc.ne' hv), coe_direction₄ hv, norm_smul,
      Real.norm_of_nonneg hc.le, smul_smul]
    congr 1
    field_simp

/-- The vector `stereo w + t e₃` does not vanish. -/
theorem stereo_add_ne_zero (w : ℂ) (t : ℝ) : stereo w + t • e₃ ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_stereo_add]
  positivity

/-- The coordinates `(w, t) ↦` direction of `stereo w + t e₃`. -/
noncomputable def place (p : ℂ × ℝ) : Sphere₃ := direction₄ (stereo p.1 + p.2 • e₃)

/-- The coordinates are continuous. -/
theorem continuous_place : Continuous place :=
  continuous_direction₄_comp
    ((continuous_stereo.comp continuous_fst).add (continuous_snd.smul continuous_const))
    fun _ => stereo_add_ne_zero _ _

/-- The distance from the axis of the last coordinate. -/
noncomputable def rad (x : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  Real.sqrt (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2)

/-- The distance from the axis is continuous. -/
theorem continuous_rad : Continuous rad := by
  unfold rad
  fun_prop

/-- The closed half great circle left out by the coordinates. -/
def halfCircle : Set Sphere₃ := {x | rad x.1 + x.1 2 ≤ 0}

/-- The plane coordinate. -/
noncomputable def planeCoord (x : EuclideanSpace ℝ (Fin 4)) : ℂ :=
  (⟨x 0, x 1⟩ : ℂ) / ((rad x + x 2 : ℝ) : ℂ)

/-- The height coordinate. -/
noncomputable def heightCoord (x : EuclideanSpace ℝ (Fin 4)) : ℝ := x 3 / rad x

/-- Off the half great circle the distance from the axis is positive. -/
theorem rad_pos_of_notMem {x : Sphere₃} (hx : x ∉ halfCircle) : 0 < rad x.1 := by
  have h : 0 < rad x.1 + x.1 2 := not_le.1 hx
  have h2 : |x.1 2| ≤ rad x.1 := Real.abs_le_sqrt
    (by nlinarith [sq_nonneg (x.1 0), sq_nonneg (x.1 1)])
  linarith [le_abs_self (x.1 2)]

/-- The coordinates `(planeCoord, heightCoord)` of a placed point. -/
theorem coords_place (p : ℂ × ℝ) :
    place p ∉ halfCircle ∧ planeCoord (place p).1 = p.1 ∧ heightCoord (place p).1 = p.2 := by
  obtain ⟨w, t⟩ := p
  have hn := stereo_add_ne_zero w t
  obtain ⟨l, hl, hx⟩ : ∃ l : ℝ, 0 < l ∧ (place (w, t)).1 = l • (stereo w + t • e₃) :=
    ⟨_, inv_pos.2 (norm_pos_iff.2 hn), coe_direction₄ hn⟩
  have hd : 0 < 1 + Complex.normSq w := by linarith [Complex.normSq_nonneg w]
  have hr : rad (place (w, t)).1 = l := by
    rw [hx, rad, Real.sqrt_eq_iff_eq_sq (by positivity) hl.le]
    simp [stereo, e₃]
    field_simp
    simp [Complex.normSq_apply]
    ring
  have h2 : rad (place (w, t)).1 + (place (w, t)).1 2 = 2 * l / (1 + Complex.normSq w) := by
    rw [hr, hx]
    simp [stereo, e₃]
    field_simp
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [halfCircle, mem_ofPred_eq, h2, not_le]
    positivity
  · rw [planeCoord, h2, hx]
    have hl' : (l : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
    have hd' : (1 : ℂ) + Complex.normSq w ≠ 0 := by exact_mod_cast hd.ne'
    apply Complex.ext
    · rw [Complex.div_ofReal_re]
      simp [stereo, e₃]
      field_simp
    · rw [Complex.div_ofReal_im]
      simp [stereo, e₃]
      field_simp
  · rw [heightCoord, hr, hx]
    simp [stereo, e₃]
    field_simp

/-- The coordinates are injective. -/
theorem injective_place : Function.Injective place := by
  intro p q h
  exact Prod.ext (by rw [← (coords_place p).2.1, h, (coords_place q).2.1])
    (by rw [← (coords_place p).2.2, h, (coords_place q).2.2])

/-- Every point off the half great circle is placed at its coordinates. -/
theorem place_coords {x : Sphere₃} (hx : x ∉ halfCircle) :
    place (planeCoord x.1, heightCoord x.1) = x := by
  have hr := rad_pos_of_notMem hx
  have hs : 0 < rad x.1 + x.1 2 := not_le.1 hx
  have hsq : rad x.1 ^ 2 = x.1 0 ^ 2 + x.1 1 ^ 2 + x.1 2 ^ 2 := Real.sq_sqrt (by positivity)
  have hq : Complex.normSq (planeCoord x.1) = (rad x.1 - x.1 2) / (rad x.1 + x.1 2) := by
    simp [planeCoord, Complex.normSq_apply]
    field_simp
    linear_combination -hsq
  have hv : stereo (planeCoord x.1) + heightCoord x.1 • e₃ = (rad x.1)⁻¹ • x.1 := by
    have hre : (planeCoord x.1).re = x.1 0 / (rad x.1 + x.1 2) := by
      rw [planeCoord, Complex.div_ofReal_re]
    have him : (planeCoord x.1).im = x.1 1 / (rad x.1 + x.1 2) := by
      rw [planeCoord, Complex.div_ofReal_im]
    ext i
    fin_cases i <;> simp [stereo, e₃, heightCoord, hq, hre, him] <;> field_simp <;> ring_nf <;>
      field_simp
  have hx0 : x.1 ≠ 0 := ne_zero_of_mem_unit_sphere x
  rw [place, hv, direction₄_smul (inv_pos.2 hr)]
  apply Subtype.ext
  rw [coe_direction₄ hx0, mem_sphere_zero_iff_norm.1 x.2, inv_one, one_smul]

/-! ### The wild knot -/

/-- The periodic arc and the half great circle. -/
def carrier : Set Sphere₃ := place '' range line ∪ halfCircle

/-- A placed point is on the knot exactly when it is over the trefoil. -/
theorem place_mem_carrier_iff (p : ℂ × ℝ) :
    place p ∈ carrier ↔ project p ∈ range SphereTrefoil.curve := by
  rw [← mem_range_line_iff]
  constructor
  · rintro (⟨q, hq, hqp⟩ | h)
    · rwa [← injective_place hqp]
    · exact absurd h (coords_place p).1
  · exact fun h => Or.inl ⟨p, h, rfl⟩

/-- The map of the complement of the knot into the complement of the trefoil. -/
noncomputable def collapse (x : ↥carrierᶜ) : SphereTrefoil.Compl :=
  ⟨project (planeCoord x.1.1, heightCoord x.1.1), fun h => x.2 <| by
    rw [← place_coords fun hh => x.2 (Or.inr hh)]
    exact (place_mem_carrier_iff _).2 h⟩

/-- The collapse is continuous. -/
theorem continuous_collapse : Continuous collapse := by
  have hv : Continuous fun x : ↥carrierᶜ => x.1.1 :=
    continuous_subtype_val.comp continuous_subtype_val
  have hr : ∀ x : ↥carrierᶜ, 0 < rad x.1.1 := fun x =>
    rad_pos_of_notMem fun hh => x.2 (Or.inr hh)
  have hs : ∀ x : ↥carrierᶜ, rad x.1.1 + x.1.1 2 ≠ 0 := fun x =>
    (not_le.1 fun hh => x.2 (Or.inr hh)).ne'
  have hco : ∀ i, Continuous fun x : ↥carrierᶜ => x.1.1 i := fun i =>
    (PiLp.continuous_apply 2 _ i).comp hv
  refine Continuous.subtype_mk (continuous_project.comp (Continuous.prodMk ?_ ?_)) _
  · unfold planeCoord
    refine Continuous.div ?_ (Complex.continuous_ofReal.comp
      ((continuous_rad.comp hv).add (hco 2))) fun x => Complex.ofReal_ne_zero.2 (hs x)
    exact (Complex.equivRealProdCLM.symm.continuous.comp ((hco 0).prodMk (hco 1))).congr fun x =>
      rfl
  · exact (hco 3).div (continuous_rad.comp hv) fun x => (hr x).ne'

/-! ### Loops over the loops of the trefoil -/

/-- The part of `ℂ × ℝ` over the complement of the trefoil. -/
abbrev Cover : Type := {p : ℂ × ℝ // project p ∉ range SphereTrefoil.curve}

/-- The projection of the covering space. -/
noncomputable def coverProj (p : Cover) : SphereTrefoil.Compl := ⟨project p.1, p.2⟩

/-- The projection of the covering space is continuous. -/
theorem continuous_coverProj : Continuous coverProj :=
  (continuous_project.comp continuous_subtype_val).subtype_mk _

/-- Placing a point of the covering space in the complement of the knot. -/
noncomputable def placeCompl (p : Cover) : ↥carrierᶜ :=
  ⟨place p.1, fun h => p.2 ((place_mem_carrier_iff _).1 h)⟩

/-- Placing is continuous. -/
theorem continuous_placeCompl : Continuous placeCompl :=
  (continuous_place.comp continuous_subtype_val).subtype_mk _

/-- The collapse of a placed point is its projection. -/
theorem collapse_placeCompl (p : Cover) : collapse (placeCompl p) = coverProj p := by
  refine Subtype.ext ?_
  change project (planeCoord (place p.1).1, heightCoord (place p.1).1) = project p.1
  rw [(coords_place p.1).2.1, (coords_place p.1).2.2]

/-- A path of the complement of the trefoil lifts along given coordinates. -/
noncomputable def liftPath {a b : SphereTrefoil.Compl} (γ : Path a b) (f : C(I, ℂ × ℝ))
    (h : ∀ s, project (f s) = (γ s).1) {u v : Cover} (h0 : u.1 = f 0) (h1 : v.1 = f 1) :
    Path u v where
  toFun s := ⟨f s, by rw [h s]; exact (γ s).2⟩
  continuous_toFun := f.continuous.subtype_mk _
  source' := Subtype.ext h0.symm
  target' := Subtype.ext h1.symm

/-- A lifted path lies over the path. -/
theorem coverProj_liftPath {a b : SphereTrefoil.Compl} (γ : Path a b) (f : C(I, ℂ × ℝ))
    (h : ∀ s, project (f s) = (γ s).1) {u v : Cover} (h0 : u.1 = f 0) (h1 : v.1 = f 1) (s : I) :
    coverProj (liftPath γ f h h0 h1 s) = γ s :=
  Subtype.ext (h s)

/-- The angle over the base point in the `n`-th period. -/
noncomputable def baseAngle (n : ℕ) : ℝ := Real.pi + 2 * Real.pi * n

/-- The circle point at the angle `baseAngle n` is `-1`. -/
theorem coe_exp_baseAngle_add (n : ℕ) (t : ℝ) :
    (Circle.exp (baseAngle n + t) : ℂ) = -SphereTrefoil.ex t := by
  rw [Circle.coe_exp, SphereTrefoil.ex, baseAngle]
  push_cast
  rw [add_mul, add_mul, Complex.exp_add, Complex.exp_add, Complex.exp_pi_mul_I,
    show (2 : ℂ) * Real.pi * n * Complex.I = n * (2 * Real.pi * Complex.I) by ring,
    Complex.exp_nat_mul_two_pi_mul_I]
  ring

/-- The point over `corePoint` in the `n`-th period lies over it. -/
theorem project_core (n : ℕ) :
    project (0, baseAngle n) = SphereTrefoil.corePoint.1 := by
  refine (torusMap_eq_iff _ _).2 ⟨Real.sqrt 2, Real.sqrt_pos.2 two_pos, ?_, ?_⟩
  · have he := coe_exp_baseAngle_add n 0
    rw [add_zero, SphereTrefoil.ex_zero] at he
    rw [he]
    change SphereTrefoil.zOne (SphereTrefoil.pt (-SphereTrefoil.rt) 0) = _
    rw [SphereTrefoil.zOne_pt]
    simp [Pattern.shear, SphereTrefoil.rt]
    ring
  · change SphereTrefoil.zTwo (SphereTrefoil.pt (-SphereTrefoil.rt) 0) = _
    rw [SphereTrefoil.zTwo_pt]
    simp

/-- The point over `origin` in the `n`-th period lies over it. -/
theorem project_base (n : ℕ) :
    project (-(1 / 4), baseAngle n) = SphereTrefoil.origin.1 := by
  refine (torusMap_eq_iff _ _).2 ⟨2 * Real.sqrt 2, by positivity, ?_, ?_⟩
  · have he := coe_exp_baseAngle_add n 0
    rw [add_zero, SphereTrefoil.ex_zero] at he
    rw [he]
    change SphereTrefoil.zOne (SphereTrefoil.pt 0 (-SphereTrefoil.rt)) = _
    rw [SphereTrefoil.zOne_pt]
    norm_num [Pattern.shear]
  · change SphereTrefoil.zTwo (SphereTrefoil.pt 0 (-SphereTrefoil.rt)) = _
    rw [SphereTrefoil.zTwo_pt, SphereTrefoil.rt]
    push_cast
    ring

/-- The point of the cover over `origin` in the `n`-th period. -/
noncomputable def base (n : ℕ) : Cover :=
  ⟨(-(1 / 4), baseAngle n), by rw [project_base]; exact SphereTrefoil.origin.2⟩

/-- The point of the cover over `corePoint` in the `n`-th period. -/
noncomputable def core (n : ℕ) : Cover :=
  ⟨(0, baseAngle n), by rw [project_core]; exact SphereTrefoil.corePoint.2⟩

/-- The coordinates of the lift of `betaPath`. -/
noncomputable def betaCoord (n : ℕ) : C(I, ℂ × ℝ) :=
  ⟨fun s => (-SphereTrefoil.ex (2 * Real.pi * s) / 4, baseAngle n + 2 * Real.pi * s), by
    have := SphereTrefoil.continuous_ex
    fun_prop⟩

/-- The lift of `betaPath` goes from one period to the next. -/
noncomputable def betaLift (n : ℕ) : Path (base n) (base (n + 1)) :=
  liftPath SphereTrefoil.betaPath (betaCoord n)
    (fun s => by
      refine (torusMap_eq_iff _ _).2 ⟨2 * Real.sqrt 2, by positivity, ?_, ?_⟩
      · change SphereTrefoil.zOne (SphereTrefoil.pt _ _) = _
        rw [SphereTrefoil.zOne_pt]
        simp only [betaCoord, ContinuousMap.coe_mk]
        rw [coe_exp_baseAngle_add, show -SphereTrefoil.ex (2 * Real.pi * s) -
          4 * (-SphereTrefoil.ex (2 * Real.pi * s) / 4) = 0 by ring]
        simp [Pattern.shear]
      · change SphereTrefoil.zTwo (SphereTrefoil.pt _ _) = _
        rw [SphereTrefoil.zTwo_pt]
        simp [betaCoord, SphereTrefoil.rt]
        ring)
    (by simp [base, betaCoord, SphereTrefoil.ex_zero]; norm_num)
    (by
      simp [base, betaCoord, SphereTrefoil.ex_two_pi, baseAngle]
      refine ⟨by norm_num, ?_⟩
      ring)

/-- On the quarter circle the sine and the cosine are non-negative and not both zero. -/
theorem quarter_pos (s : I) :
    0 ≤ Real.sin (Real.pi * s / 2) ∧ 0 ≤ Real.cos (Real.pi * s / 2) ∧
      0 < Real.sin (Real.pi * s / 2) + 2 * Real.cos (Real.pi * s / 2) := by
  have h0 := s.2.1
  have h1 := s.2.2
  have hp := Real.pi_pos
  have hs : 0 ≤ Real.sin (Real.pi * s / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith)
  have hc : 0 ≤ Real.cos (Real.pi * s / 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by nlinarith, by nlinarith⟩
  refine ⟨hs, hc, ?_⟩
  nlinarith [Real.sin_sq_add_cos_sq (Real.pi * s / 2)]

/-- The coordinates of the lift of `gammaPath`. -/
noncomputable def gammaCoord (n : ℕ) : C(I, ℂ × ℝ) :=
  ⟨fun s => (((-Real.cos (Real.pi * s / 2) /
      (2 * (Real.sin (Real.pi * s / 2) + 2 * Real.cos (Real.pi * s / 2))) : ℝ) : ℂ),
      baseAngle n), by
    refine (Complex.continuous_ofReal.comp ?_).prodMk continuous_const
    exact Continuous.div (by fun_prop) (by fun_prop)
      fun s => mul_ne_zero two_ne_zero (quarter_pos s).2.2.ne'⟩

/-- The lift of `gammaPath` stays in one period. -/
noncomputable def gammaLift (n : ℕ) : Path (base n) (core n) :=
  liftPath SphereTrefoil.gammaPath (gammaCoord n)
    (fun s => by
      have hu := (quarter_pos s).2.2
      refine (torusMap_eq_iff _ _).2
        ⟨Real.sqrt 2 * (Real.sin (Real.pi * s / 2) + 2 * Real.cos (Real.pi * s / 2)),
          by positivity, ?_, ?_⟩
      · change SphereTrefoil.zOne (SphereTrefoil.pt _ _) = _
        rw [SphereTrefoil.zOne_pt, gammaCoord]
        have he := coe_exp_baseAngle_add n 0
        rw [add_zero, SphereTrefoil.ex_zero] at he
        simp only [ContinuousMap.coe_mk, he]
        have hsh : ∀ r : ℝ, Pattern.shear (-1 - 4 * (r : ℂ)) = ((-1 - 4 * r : ℝ) : ℂ) := fun r => by
          simp [Pattern.shear, map_ofNat]
          ring
        rw [hsh, ← Complex.ofReal_mul, Complex.ofReal_inj]
        field_simp
        ring
      · change SphereTrefoil.zTwo (SphereTrefoil.pt _ _) = _
        rw [SphereTrefoil.zTwo_pt, gammaCoord]
        simp only [ContinuousMap.coe_mk]
        rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_inj]
        field_simp)
    (by simp [base, gammaCoord]; norm_num)
    (by simp [core, gammaCoord])

/-- The factor `3 - 2 ē²` of the axis coordinate along the loop `alphaFun`. -/
noncomputable def alphaFactor (s : ℝ) : ℂ :=
  3 - 2 * starRingEnd ℂ (SphereTrefoil.ex (2 * Real.pi * s)) ^ 2

/-- The factor has real part at least `1`. -/
theorem one_le_re_alphaFactor (s : ℝ) : 1 ≤ (alphaFactor s).re := by
  have h : ‖starRingEnd ℂ (SphereTrefoil.ex (2 * Real.pi * s)) ^ 2‖ = 1 := by
    rw [norm_pow, Complex.norm_conj, SphereTrefoil.ex, Complex.norm_exp_ofReal_mul_I, one_pow]
  have h2 := Complex.re_le_norm (starRingEnd ℂ (SphereTrefoil.ex (2 * Real.pi * s)) ^ 2)
  rw [h] at h2
  unfold alphaFactor
  simp only [Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul,
    sub_zero]
  linarith

/-- The coordinates of the lift of `alphaPath`. -/
noncomputable def alphaCoord (n : ℕ) : C(I, ℂ × ℝ) :=
  ⟨fun s => (0, baseAngle n + (2 * Real.pi * s + Complex.arg (alphaFactor s))), by
    refine continuous_const.prodMk (continuous_const.add ((by fun_prop : Continuous fun s : I =>
      2 * Real.pi * (s : ℝ)).add ?_))
    have hc : Continuous fun s : I => alphaFactor s := by
      unfold alphaFactor
      have := SphereTrefoil.continuous_ex
      fun_prop
    exact continuous_iff_continuousAt.2 fun s => (Complex.continuousAt_arg (Or.inl (lt_of_lt_of_le
      one_pos (one_le_re_alphaFactor s)))).comp (f := fun s : I => alphaFactor s) hc.continuousAt⟩

/-- The lift of `alphaPath` goes from one period to the next. -/
noncomputable def alphaLift (n : ℕ) : Path (core n) (core (n + 1)) :=
  liftPath SphereTrefoil.alphaPath (alphaCoord n)
    (fun s => by
      have hpos : 0 < ‖alphaFactor s‖ := norm_pos_iff.2 fun h => by
        have := one_le_re_alphaFactor s
        rw [h] at this
        norm_num at this
      refine (torusMap_eq_iff _ _).2 ⟨Real.sqrt 2 * ‖alphaFactor s‖, by positivity, ?_, ?_⟩
      · change SphereTrefoil.zOne (SphereTrefoil.pt _ _) = _
        rw [SphereTrefoil.zOne_pt, alphaCoord]
        simp only [ContinuousMap.coe_mk, mul_zero, sub_zero]
        rw [← Pattern.shear_three_mul_sub (-SphereTrefoil.rt * _),
          ← Pattern.shear_ofReal_mul]
        congr 1
        rw [coe_exp_baseAngle_add]
        have hex : SphereTrefoil.ex (2 * Real.pi * s + Complex.arg (alphaFactor s)) =
            SphereTrefoil.ex (2 * Real.pi * s) *
              Complex.exp (Complex.arg (alphaFactor s) * Complex.I) := by
          rw [SphereTrefoil.ex, SphereTrefoil.ex, ← Complex.exp_add]
          congr 1
          push_cast
          ring
        have h := Complex.norm_mul_exp_arg_mul_I (alphaFactor s)
        have hee : SphereTrefoil.ex (2 * Real.pi * s) *
            starRingEnd ℂ (SphereTrefoil.ex (2 * Real.pi * s)) = 1 := by
          rw [Complex.mul_conj, SphereTrefoil.normSq_ex, Complex.ofReal_one]
        rw [hex, map_mul, map_neg, SphereTrefoil.rt, Complex.conj_ofReal]
        unfold alphaFactor at h ⊢
        push_cast
        linear_combination ((Real.sqrt 2 : ℂ) * SphereTrefoil.ex (2 * Real.pi * s)) * h -
          (2 * (Real.sqrt 2 : ℂ) * starRingEnd ℂ (SphereTrefoil.ex (2 * Real.pi * s))) * hee
      · change SphereTrefoil.zTwo (SphereTrefoil.pt _ _) = _
        rw [SphereTrefoil.zTwo_pt]
        simp [alphaCoord])
    (by simp [core, alphaCoord, alphaFactor, SphereTrefoil.ex_zero]; norm_num)
    (by
      simp [core, alphaCoord, alphaFactor, SphereTrefoil.ex_two_pi, baseAngle]
      norm_num
      ring)

/-- The lift of `corePath` goes from one period to the next. -/
noncomputable def coreLift (n : ℕ) : Path (base n) (base (n + 1)) :=
  ((gammaLift n).trans (alphaLift n)).trans (gammaLift (n + 1)).symm

/-- The loop `β⁻¹ · c` in the `(n + 1)`-st period, `c` the lift of `corePath`. -/
noncomputable def loopQ (n : ℕ) : Path (base (n + 1)) (base (n + 1)) :=
  (betaLift n).symm.trans (coreLift n)

/-- The loop `c · β⁻¹` in the `(n + 1)`-st period, `c` the lift of `corePath`. -/
noncomputable def loopP (n : ℕ) : Path (base (n + 1)) (base (n + 1)) :=
  (coreLift (n + 1)).trans (betaLift (n + 1)).symm

/-- Three turns of the roots give back the roots. -/
theorem rotate_rotate_rotate (p : ℂ × ℂ) : rotate (rotate (rotate p)) = p := by
  unfold rotate
  ext <;> ring

open SphereTrefoil in
/-- In the complement of the trefoil the loops `c · β⁻¹` and `β⁻¹ · c` do not commute. -/
theorem not_homotopic_trefoil_loops :
    ¬ ((corePath.trans betaPath.symm).trans (betaPath.symm.trans corePath)).Homotopic
      ((betaPath.symm.trans corePath).trans (corePath.trans betaPath.symm)) := by
  have hb : Lifts coeffMap toCoeff betaPath.symm root₀ (rotate (rotate root₀)) := by
    have := ((lifts_beta.map continuous_rotate coeffMap_rotate).map continuous_rotate
      coeffMap_rotate).symm
    rwa [rotate_rotate_rotate] at this
  have hp : Lifts coeffMap toCoeff (corePath.trans betaPath.symm) root₀
      (swapLast (rotate (rotate root₀))) :=
    lifts_core.trans (hb.map continuous_swapLast coeffMap_swapLast)
  have hq : Lifts coeffMap toCoeff (betaPath.symm.trans corePath) root₀
      (rotate (rotate (swapLast root₀))) :=
    hb.trans ((lifts_core.map continuous_rotate coeffMap_rotate).map continuous_rotate
      coeffMap_rotate)
  refine not_homotopic_of_lifts isCoveringMapOn_coeffMap continuous_toCoeff toCoeff_mem_base
    hp (((hq.map continuous_rotate coeffMap_rotate).map continuous_rotate coeffMap_rotate).map
      continuous_swapLast coeffMap_swapLast) hq
    (((hp.map continuous_swapLast coeffMap_swapLast).map continuous_rotate coeffMap_rotate).map
      continuous_rotate coeffMap_rotate) ?_
  intro h
  have h1 := congrArg (fun p : ℂ × ℂ => p.1.im) h
  have h3 : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hr : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  simp [swapLast, rotate, root₀, TrefoilComplement.omega, rt] at h1
  nlinarith [mul_pos hr h3]

/-- The projections of the two loops do not commute. -/
theorem not_homotopic_map_loops (n : ℕ) :
    ¬ (((loopP n).map continuous_coverProj).trans ((loopQ n).map continuous_coverProj)).Homotopic
      (((loopQ n).map continuous_coverProj).trans ((loopP n).map continuous_coverProj)) := by
  intro h
  have e : coverProj (base (n + 1)) = SphereTrefoil.origin := Subtype.ext (project_base _)
  have h' := h.pathCast e.symm e.symm
  have hbeta : ∀ m s, coverProj (betaLift m s) = SphereTrefoil.betaPath s := fun m s => by
    unfold betaLift
    exact coverProj_liftPath _ _ _ _ _ s
  have hgamma : ∀ m s, coverProj (gammaLift m s) = SphereTrefoil.gammaPath s := fun m s => by
    unfold gammaLift
    exact coverProj_liftPath _ _ _ _ _ s
  have halpha : ∀ m s, coverProj (alphaLift m s) = SphereTrefoil.alphaPath s := fun m s => by
    unfold alphaLift
    exact coverProj_liftPath _ _ _ _ _ s
  have hcore : ∀ m s, coverProj (coreLift m s) = SphereTrefoil.corePath s := by
    intro m s
    simp only [coreLift, SphereTrefoil.corePath, Path.trans_apply, Path.symm_apply]
    split_ifs
    · exact hgamma _ _
    · exact halpha _ _
    · exact hgamma _ _
  have hP : ∀ s, coverProj (loopP n s) =
      SphereTrefoil.corePath.trans SphereTrefoil.betaPath.symm s := by
    intro s
    simp only [loopP, Path.trans_apply, Path.symm_apply]
    split_ifs
    · exact hcore _ _
    · exact hbeta _ _
  have hQ : ∀ s, coverProj (loopQ n s) =
      SphereTrefoil.betaPath.symm.trans SphereTrefoil.corePath s := by
    intro s
    simp only [loopQ, Path.trans_apply, Path.symm_apply]
    split_ifs
    · exact hbeta _ _
    · exact hcore _ _
  apply not_homotopic_trefoil_loops
  have hPe : ((loopP n).map continuous_coverProj).cast e.symm e.symm =
      SphereTrefoil.corePath.trans SphereTrefoil.betaPath.symm := Path.ext (funext hP)
  have hQe : ((loopQ n).map continuous_coverProj).cast e.symm e.symm =
      SphereTrefoil.betaPath.symm.trans SphereTrefoil.corePath := Path.ext (funext hQ)
  have hcast : ∀ a b : Path (coverProj (base (n + 1))) (coverProj (base (n + 1))),
      (a.trans b).cast e.symm e.symm = (a.cast e.symm e.symm).trans (b.cast e.symm e.symm) := by
    intro a b
    ext s
    simp only [Path.cast_coe, Path.trans_apply]
  rwa [hcast, hcast, hPe, hQe] at h'

/-- The loops of the `(n + 1)`-st period have height at least `n`. -/
theorem le_height_loops (n : ℕ) (s : I) :
    (n : ℝ) ≤ (loopP n s).1.2 ∧ (n : ℝ) ≤ (loopQ n s).1.2 := by
  have hb : ∀ m, n ≤ m → (n : ℝ) ≤ baseAngle m := by
    intro m hm
    have h1 : (n : ℝ) ≤ m := Nat.cast_le.2 hm
    unfold baseAngle
    nlinarith [Real.pi_gt_three, (n.cast_nonneg : (0 : ℝ) ≤ n)]
  have hbeta : ∀ m, n ≤ m → ∀ s, (n : ℝ) ≤ (betaLift m s).1.2 := by
    intro m hm s
    change _ ≤ baseAngle m + 2 * Real.pi * s
    nlinarith [hb m hm, Real.pi_pos, s.2.1]
  have halpha : ∀ m, n ≤ m → ∀ s, (n : ℝ) ≤ (alphaLift m s).1.2 := by
    intro m hm s
    change _ ≤ baseAngle m + (2 * Real.pi * s + Complex.arg (alphaFactor s))
    have h1 : (n : ℝ) ≤ m := Nat.cast_le.2 hm
    unfold baseAngle
    nlinarith [Real.pi_gt_three, (n.cast_nonneg : (0 : ℝ) ≤ n), s.2.1,
      Complex.neg_pi_lt_arg (alphaFactor s)]
  have hgamma : ∀ m, n ≤ m → ∀ s, (n : ℝ) ≤ (gammaLift m s).1.2 := fun m hm _ => hb m hm
  have hcore : ∀ m, n ≤ m → ∀ s, (n : ℝ) ≤ (coreLift m s).1.2 := by
    intro m hm s
    simp only [coreLift, Path.trans_apply, Path.symm_apply]
    split_ifs
    · exact hgamma _ hm _
    · exact halpha _ hm _
    · exact hgamma _ (hm.trans m.le_succ) _
  constructor
  · simp only [loopP, Path.trans_apply, Path.symm_apply]
    split_ifs
    · exact hcore _ n.le_succ _
    · exact hbeta _ n.le_succ _
  · simp only [loopQ, Path.trans_apply, Path.symm_apply]
    split_ifs
    · exact hbeta _ le_rfl _
    · exact hcore _ le_rfl _

/-! ### The knot is not tame -/

/-- The pole `(0, 0, 0, 1)`. -/
noncomputable def pole : Sphere₃ :=
  ⟨e₃, by simp [e₃, EuclideanSpace.norm_eq, Fin.sum_univ_four]⟩

/-- The pole is a point of the knot. -/
theorem pole_mem_carrier : pole ∈ carrier :=
  Or.inr (by simp [halfCircle, pole, e₃, rad])

/-- Points of great height are close to the pole. -/
theorem dist_place_pole_le {p : ℂ × ℝ} (ht : 1 ≤ p.2) : dist (place p) pole ≤ 2 / p.2 := by
  obtain ⟨w, t⟩ := p
  have ht0 : 0 < t := lt_of_lt_of_le one_pos ht
  have hN : Real.sqrt (1 + t ^ 2) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt (by positivity)
  have hNt : t ≤ Real.sqrt (1 + t ^ 2) := Real.le_sqrt_of_sq_le (by linarith)
  have hN0 : 0 < Real.sqrt (1 + t ^ 2) := lt_of_lt_of_le ht0 hNt
  have hone : ‖stereo w‖ = 1 := by simpa using norm_stereo_add w 0
  have he : ‖e₃‖ = 1 := by simp [e₃, EuclideanSpace.norm_eq, Fin.sum_univ_four]
  rw [Subtype.dist_eq, dist_eq_norm, place, coe_direction₄ (stereo_add_ne_zero w t),
    norm_stereo_add]
  have e : (Real.sqrt (1 + t ^ 2))⁻¹ • (stereo w + t • e₃) - (pole : Sphere₃).1 =
      (Real.sqrt (1 + t ^ 2))⁻¹ • stereo w + (t / Real.sqrt (1 + t ^ 2) - 1) • e₃ := by
    simp only [pole, smul_add, smul_smul, sub_smul, one_smul]
    rw [div_eq_inv_mul]
    abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, hone, he, mul_one, mul_one, norm_inv,
    Real.norm_of_nonneg hN0.le, Real.norm_eq_abs,
    abs_of_nonpos (by rw [sub_nonpos, div_le_one hN0]; exact hNt)]
  have h1 : (Real.sqrt (1 + t ^ 2))⁻¹ ≤ 1 / t := by
    rw [one_div]; exact inv_anti₀ ht0 hNt
  have h2 : 1 - t / Real.sqrt (1 + t ^ 2) ≤ 1 / t := by
    rw [one_sub_div hN0.ne', div_le_div_iff₀ hN0 ht0]
    nlinarith
  calc _ ≤ 1 / t + 1 / t := by linarith
    _ = 2 / t := by ring

/-- Near a tame knot the complement is `S¹ × ℂˣ`, so it has a neighbourhood in which any two
loops of the complement at a common base point commute. -/
theorem exists_isOpen_forall_homotopic_trans_comm {K : Set Sphere₃} (hK : IsTame K) :
    ∃ O : Set Sphere₃, IsOpen O ∧ K ⊆ O ∧ ∀ (x : ↥Kᶜ) (a b : Path x x),
      (∀ s, (a s).1 ∈ O) → (∀ s, (b s).1 ∈ O) → (a.trans b).Homotopic (b.trans a) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨ν, hν, hcore, -⟩ := hK
  have he := TubeCore.isOpenEmbedding_openTube hν.continuous hν.injective
  refine ⟨range (TubeCore.openTube ν), he.isOpen_range, ?_, ?_⟩
  · rw [← hcore, ← TubeCore.image_openTube_core]
    exact image_subset_range _ _
  intro x a b ha hb
  let f : Circle × ℂˣ → Sphere₃ := fun q => TubeCore.openTube ν (q.1, (q.2 : ℂ))
  have hf : IsOpenEmbedding f :=
    he.comp (IsOpenEmbedding.id.prodMap Units.isOpenEmbedding_val)
  have hfK : ∀ q, f q ∈ Kᶜ := by
    intro q hq
    rw [← hcore, ← TubeCore.image_openTube_core] at hq
    obtain ⟨q', hq', h⟩ := hq
    have h2 := congrArg Prod.snd (he.injective h)
    exact q.2.ne_zero (h2.symm.trans hq')
  let V : Set ↥Kᶜ := {y | y.1 ∈ range f}
  have hmem : ∀ y : ↥Kᶜ, y.1 ∈ range (TubeCore.openTube ν) → y ∈ V := by
    rintro y ⟨q, hq⟩
    have hne : q.2 ≠ 0 := fun h0 => y.2 <| by
      have hc : TubeCore.openTube ν q ∈ TubeCore.openTube ν '' {q | q.2 = 0} := ⟨q, h0, rfl⟩
      rwa [TubeCore.image_openTube_core, hcore, hq] at hc
    exact ⟨(q.1, Units.mk0 q.2 hne), hq⟩
  have hxV : x ∈ V := by simpa using hmem _ (ha 0)
  let ψ := hf.isEmbedding.toHomeomorph
  refine FundamentalGroup.homotopic_trans_comm_of_forall_mem hxV ?_ a b (fun s => hmem _ (ha s))
    (fun s => hmem _ (hb s))
  refine FundamentalGroup.mul_comm_of_leftInverse
    (⟨fun y => ψ.symm ⟨y.1.1, y.2⟩, by fun_prop⟩ : C(V, Circle × ℂˣ))
    (⟨fun q => ⟨⟨f q, hfK q⟩, q, rfl⟩,
      ((hf.continuous.subtype_mk _).subtype_mk _)⟩ : C(Circle × ℂˣ, V)) ?_
    (FundamentalGroup.mul_comm_of_isTopologicalGroup _)
  intro y
  refine Subtype.ext (Subtype.ext ?_)
  change f (ψ.symm ⟨y.1.1, y.2⟩) = y.1.1
  exact congrArg Subtype.val (ψ.apply_symm_apply ⟨y.1.1, y.2⟩)

/-- The carrier of the wild knot is not tame. -/
theorem not_isTame_carrier : ¬ IsTame carrier := by
  intro hK
  obtain ⟨O, hO, hKO, hcomm⟩ := exists_isOpen_forall_homotopic_trans_comm hK
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hO pole (hKO pole_mem_carrier)
  obtain ⟨n, hn⟩ := exists_nat_gt (max 1 (2 / ε))
  have hn1 : (1 : ℝ) < n := (le_max_left _ _).trans_lt hn
  have hn2 : 2 / ε < n := (le_max_right _ _).trans_lt hn
  have hin : ∀ p : ℂ × ℝ, (n : ℝ) ≤ p.2 → place p ∈ O := by
    intro p hp
    apply hball
    rw [Metric.mem_ball]
    refine (dist_place_pole_le (hn1.le.trans hp)).trans_lt ?_
    rw [div_lt_iff₀ (by linarith)]
    rw [div_lt_iff₀ hε] at hn2
    nlinarith
  have h := hcomm _ ((loopP n).map continuous_placeCompl) ((loopQ n).map continuous_placeCompl)
    (fun s => hin _ (le_height_loops n s).1) (fun s => hin _ (le_height_loops n s).2)
  have h2 := h.map ⟨collapse, continuous_collapse⟩
  apply not_homotopic_map_loops n
  have e : collapse (placeCompl (base (n + 1))) = coverProj (base (n + 1)) :=
    collapse_placeCompl _
  convert h2.pathCast e.symm e.symm using 1 <;>
  · ext s
    simp only [Path.cast_coe, Path.map_coe, Function.comp_apply, Path.trans_apply,
      ContinuousMap.coe_mk]
    split_ifs <;> simp only [collapse_placeCompl]

/-! ### The knot is a simple closed curve -/

/-- The part of the parametrisation on the arc, extended by `0` at the poles. -/
noncomputable def curveArc (c : Circle) : EuclideanSpace ℝ (Fin 4) :=
  if (c : ℂ).re = 0 then 0 else
    (c : ℂ).re • (stereo (line ((c : ℂ).im / (c : ℂ).re)).1 +
      angleShift (Circle.exp ((c : ℂ).im / (c : ℂ).re)) • e₃)

/-- The part of the parametrisation on the arc is continuous. -/
theorem continuous_curveArc : Continuous curveArc := by
  have hre : Continuous fun c : Circle => (c : ℂ).re :=
    Complex.continuous_re.comp continuous_subtype_val
  have him : Continuous fun c : Circle => (c : ℂ).im :=
    Complex.continuous_im.comp continuous_subtype_val
  refine continuous_iff_continuousAt.2 fun c => ?_
  rcases eq_or_ne (c : ℂ).re 0 with h0 | h0
  · have hval : curveArc c = 0 := if_pos h0
    rw [ContinuousAt, hval]
    refine squeeze_zero_norm (a := fun d : Circle => |(d : ℂ).re| * (1 + Real.pi)) (fun d => ?_) ?_
    · unfold curveArc
      split_ifs with hd
      · rw [norm_zero]
        positivity
      · rw [norm_smul, Real.norm_eq_abs]
        refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (abs_nonneg _)
        rw [norm_smul, Real.norm_eq_abs,
          show ‖stereo _‖ = 1 by simpa using norm_stereo_add _ 0,
          show ‖e₃‖ = 1 by simp [e₃, EuclideanSpace.norm_eq, Fin.sum_univ_four], mul_one]
        exact add_le_add le_rfl (Complex.abs_arg_le_pi _)
    · have h := (hre.abs.mul (continuous_const (y := 1 + Real.pi))).continuousAt (x := c)
      simpa [ContinuousAt, h0, Pi.mul_def] using h
  · have hd : ContinuousAt (fun d : Circle => (d : ℂ).im / (d : ℂ).re) c :=
      him.continuousAt.div hre.continuousAt h0
    have hev : ∀ᶠ d : Circle in nhds c, (d : ℂ).re ≠ 0 := hre.continuousAt.eventually_ne h0
    refine (hre.continuousAt.smul (((continuous_stereo.comp
        (continuous_fst.comp continuous_line)).continuousAt.comp hd).add
      (((continuous_angleShift.comp Circle.exp.continuous).continuousAt.comp hd).smul
        (continuousAt_const (y := e₃))))).congr ?_
    filter_upwards [hev] with d hd'
    simp [curveArc, hd']

/-- The vector whose direction is the parametrisation on the closed right half circle. -/
noncomputable def curveVec (c : Circle) : EuclideanSpace ℝ (Fin 4) :=
  (c : ℂ).im • e₃ + curveArc c

/-- A point of the circle has norm one. -/
theorem re_sq_add_im_sq (c : Circle) : (c : ℂ).re ^ 2 + (c : ℂ).im ^ 2 = 1 := by
  have := Circle.normSq_coe c
  rw [Complex.normSq_apply] at this
  linarith

/-- On the open right half circle the parametrising vector is a positive multiple of a point of
the placed arc. -/
theorem curveVec_eq_smul {c : Circle} (h : (c : ℂ).re ≠ 0) :
    curveVec c = (c : ℂ).re • (stereo (line ((c : ℂ).im / (c : ℂ).re)).1 +
      (line ((c : ℂ).im / (c : ℂ).re)).2 • e₃) := by
  rw [curveVec, curveArc, if_neg h, line, lineAngle, add_smul, smul_add, smul_add, smul_add,
    smul_smul _ ((c : ℂ).im / (c : ℂ).re), mul_div_cancel₀ _ h]
  abel

/-- The parametrising vector does not vanish. -/
theorem curveVec_ne_zero (c : Circle) : curveVec c ≠ 0 := by
  rcases eq_or_ne (c : ℂ).re 0 with h | h
  · have h1 := re_sq_add_im_sq c
    rw [h] at h1
    rw [curveVec, curveArc, if_pos h, add_zero]
    refine smul_ne_zero (fun h2 => by rw [h2] at h1; norm_num at h1) fun he => ?_
    simpa [e₃] using congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 3) he
  · rw [curveVec_eq_smul h]
    exact smul_ne_zero h (stereo_add_ne_zero _ _)

/-- The half great circle, parametrised by the left half of the unit circle. -/
noncomputable def semicircle (c : Circle) : Sphere₃ :=
  ⟨!₂[(0 : ℝ), 0, (c : ℂ).re, (c : ℂ).im], by
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_four, re_sq_add_im_sq]⟩

/-- The parametrisation of the wild knot. -/
noncomputable def curve (c : Circle) : Sphere₃ :=
  if (c : ℂ).re ≤ 0 then semicircle c else direction₄ (curveVec c)

/-- The parametrisation is continuous. -/
theorem continuous_curve : Continuous curve := by
  have hre : Continuous fun c : Circle => (c : ℂ).re :=
    Complex.continuous_re.comp continuous_subtype_val
  have him : Continuous fun c : Circle => (c : ℂ).im :=
    Complex.continuous_im.comp continuous_subtype_val
  refine continuous_if_le hre continuous_const ?_ ?_ ?_
  · refine (((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)).subtype_mk _).continuousOn
    fin_cases i <;> simp <;> fun_prop
  · exact (continuous_direction₄_comp ((him.smul continuous_const).add continuous_curveArc)
      curveVec_ne_zero).continuousOn
  · intro c hc
    apply Subtype.ext
    rw [coe_direction₄ (curveVec_ne_zero c), curveVec, curveArc, if_pos hc, add_zero]
    have h1 := re_sq_add_im_sq c
    have he : ‖e₃‖ = 1 := by simp [e₃, EuclideanSpace.norm_eq, Fin.sum_univ_four]
    have habs : |(c : ℂ).im| = 1 := by
      rw [hc] at h1
      rw [← sq_eq_one_iff.2 (Or.inl rfl)] at h1
      nlinarith [sq_abs (c : ℂ).im, abs_nonneg (c : ℂ).im]
    rw [norm_smul, he, Real.norm_eq_abs, habs, mul_one, inv_one, one_smul]
    ext i
    fin_cases i <;> simp [semicircle, e₃, hc]

/-- On the open right half circle the curve runs along the placed arc. -/
theorem curve_of_pos {c : Circle} (h : 0 < (c : ℂ).re) :
    curve c = place (line ((c : ℂ).im / (c : ℂ).re)) := by
  rw [curve, if_neg (not_le.2 h), curveVec_eq_smul h.ne', direction₄_smul h]
  rfl

/-- On the closed left half circle the curve lies on the half great circle. -/
theorem curve_mem_halfCircle {c : Circle} (h : (c : ℂ).re ≤ 0) : curve c ∈ halfCircle := by
  rw [curve, if_pos h]
  simp [halfCircle, semicircle, rad, Real.sqrt_sq_eq_abs, abs_of_nonpos h]

/-- The parametrisation is injective. -/
theorem injective_curve : Function.Injective curve := by
  intro c d h
  rcases le_or_gt (c : ℂ).re 0 with hc | hc <;> rcases le_or_gt (d : ℂ).re 0 with hd | hd
  · rw [curve, curve, if_pos hc, if_pos hd] at h
    have h' : ∀ i, (semicircle c).1 i = (semicircle d).1 i := fun i => by rw [h]
    exact Circle.coe_injective (Complex.ext (by simpa [semicircle] using h' 2)
      (by simpa [semicircle] using h' 3))
  · have h1 := curve_mem_halfCircle hc
    rw [h, curve_of_pos hd] at h1
    exact absurd h1 (coords_place _).1
  · have h1 := curve_mem_halfCircle hd
    rw [← h, curve_of_pos hc] at h1
    exact absurd h1 (coords_place _).1
  · rw [curve_of_pos hc, curve_of_pos hd] at h
    have hs := injective_line (injective_place h)
    rw [div_eq_div_iff hc.ne' hd.ne'] at hs
    have h1 := re_sq_add_im_sq c
    have h2 := re_sq_add_im_sq d
    have hre : (c : ℂ).re = (d : ℂ).re := by
      have h3 : (c : ℂ).re ^ 2 = (d : ℂ).re ^ 2 := by
        linear_combination (d : ℂ).re ^ 2 * h1 - (c : ℂ).re ^ 2 * h2 -
          ((c : ℂ).im * (d : ℂ).re + (d : ℂ).im * (c : ℂ).re) * hs
      nlinarith [mul_pos hc hd]
    refine Circle.coe_injective (Complex.ext hre ?_)
    rw [hre] at hs
    exact mul_right_cancel₀ hd.ne' hs

/-- The wild knot is an embedding of the circle. -/
theorem isEmbedding_curve : IsEmbedding curve :=
  (continuous_curve.isClosedEmbedding injective_curve).isEmbedding

/-- The image of the parametrisation is the periodic arc with the half great circle. -/
theorem range_curve : range curve = carrier := by
  ext x
  constructor
  · rintro ⟨c, rfl⟩
    rcases le_or_gt (c : ℂ).re 0 with hc | hc
    · exact Or.inr (curve_mem_halfCircle hc)
    · exact Or.inl ⟨_, mem_range_self _, (curve_of_pos hc).symm⟩
  · rintro (⟨_, ⟨s, rfl⟩, rfl⟩ | hx)
    · let N : ℝ := Real.sqrt (1 + s ^ 2)
      have hN : 0 < N := Real.sqrt_pos.2 (by positivity)
      have hN2 : N ^ 2 = 1 + s ^ 2 := Real.sq_sqrt (by positivity)
      let c : Circle := ⟨⟨1 / N, s / N⟩, by
        simp [Submonoid.unitSphere, Complex.norm_def, Complex.normSq_apply]
        field_simp
        linarith⟩
      refine ⟨c, ?_⟩
      rw [curve_of_pos (c := c) (by change 0 < 1 / N; positivity)]
      congr 2
      change (s / N) / (1 / N) = s
      field_simp
    · have h : rad x.1 + x.1 2 ≤ 0 := hx
      have hsq : rad x.1 ^ 2 = x.1 0 ^ 2 + x.1 1 ^ 2 + x.1 2 ^ 2 := Real.sq_sqrt (by positivity)
      have hr : 0 ≤ rad x.1 := Real.sqrt_nonneg _
      have h0 : x.1 0 = 0 := by nlinarith [sq_nonneg (x.1 1)]
      have h1 : x.1 1 = 0 := by nlinarith [sq_nonneg (x.1 0)]
      have hn := mem_sphere_zero_iff_norm.1 x.2
      rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one] at hn
      simp [Fin.sum_univ_four, h0, h1] at hn
      let c : Circle := ⟨⟨x.1 2, x.1 3⟩, by
        simp [Submonoid.unitSphere, Complex.norm_def, Complex.normSq_apply, ← pow_two, hn]⟩
      refine ⟨c, ?_⟩
      rw [curve, if_pos (show (c : ℂ).re ≤ 0 by change x.1 2 ≤ 0; linarith)]
      apply Subtype.ext
      ext i
      fin_cases i <;> simp [semicircle, c, h0, h1]

/-- The wild knot is not tame. -/
theorem not_isTame_range_curve : ¬ IsTame (range curve) := by
  rw [range_curve]
  exact not_isTame_carrier

end Knot.WildKnot

namespace Knot

/-- There is an embedded circle of the `3`-sphere that is not a tame knot. -/
theorem exists_isEmbedding_circle_not_isTame :
    ∃ f : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      IsEmbedding f ∧ ¬ IsTame (range f) :=
  ⟨WildKnot.curve, WildKnot.isEmbedding_curve, WildKnot.not_isTame_range_curve⟩

end Knot
