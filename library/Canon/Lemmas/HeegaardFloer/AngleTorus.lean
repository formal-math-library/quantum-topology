/-
The torus of two angles as a Riemann surface.
-/
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-!
# The torus of two angles as a Riemann surface

The product of two circles is a Riemann surface when the two angles `x`, `y` of a point are put
together into the complex coordinate `x + i y`: it is the quotient of the complex plane by the
lattice of the numbers `2π (m + i n)`.

## Main definitions

* `HeegaardFloer.AngleTorus`: the product of two circles, as a type of its own.
* `HeegaardFloer.AngleTorus.proj`: the projection `z ↦ (exp (i z.re), exp (i z.im))` of the
  complex plane onto the torus.
* `HeegaardFloer.AngleTorus.chart p`: the complex coordinate around the point `p`, which sends
  `(u, v)` to `arg (u / p.1) + i arg (v / p.2)`.

## Main results

* `HeegaardFloer.AngleTorus.eventually_chart_proj`: every chart is locally a translation after
  the projection; so the torus is a Riemann surface (the instance `IsManifold 𝓘(ℂ) ω`), the
  projection is holomorphic, and `HeegaardFloer.AngleTorus.contMDiff_proj_comp`: the projection
  of a smooth curve of the plane is a smooth curve of the torus.
* `HeegaardFloer.AngleTorus.hasDerivAt_chartAt_proj_comp`: the velocity of the projection of a
  curve of the plane, in the chart at its point, is the velocity of the curve.
-/

open scoped Manifold ContDiff Real
open Set Filter Topology

namespace HeegaardFloer

/-- The torus of two angles: the product of two circles. -/
def AngleTorus : Type := Circle × Circle

namespace AngleTorus

/-- The torus of two angles carries the product topology of the two circles. -/
noncomputable instance : TopologicalSpace AngleTorus :=
  inferInstanceAs (TopologicalSpace (Circle × Circle))

/-- The torus of two angles is compact. -/
instance : CompactSpace AngleTorus := inferInstanceAs (CompactSpace (Circle × Circle))

/-- The torus of two angles is a Hausdorff space. -/
instance : T2Space AngleTorus := inferInstanceAs (T2Space (Circle × Circle))

/-- The point of the torus of two angles with the coordinates `u` and `v`. -/
def mk (u v : Circle) : AngleTorus := (u, v)

/-- The point `mk (f x) (g x)` of the torus of two angles depends continuously on `x` when `f` and
`g` are continuous. -/
theorem continuous_mk {X : Type*} [TopologicalSpace X] {f g : X → Circle} (hf : Continuous f)
    (hg : Continuous g) : Continuous fun x => mk (f x) (g x) :=
  hf.prodMk hg

/-- The first coordinate of a point of the torus of two angles is a continuous function of the
point. -/
theorem continuous_fst : Continuous fun p : AngleTorus => p.1 := _root_.continuous_fst

/-- The second coordinate of a point of the torus of two angles is a continuous function of the
point. -/
theorem continuous_snd : Continuous fun p : AngleTorus => p.2 := _root_.continuous_snd

/-- The projection of the complex plane onto the torus of two angles: the point `x + i y` goes
to the point of angles `x` and `y`. -/
noncomputable def proj (z : ℂ) : AngleTorus := mk (Circle.exp z.re) (Circle.exp z.im)

/-- The projection `proj` of the complex plane onto the torus of two angles is continuous. -/
theorem continuous_proj : Continuous proj :=
  continuous_mk (Circle.exp.continuous.comp Complex.continuous_re)
    (Circle.exp.continuous.comp Complex.continuous_im)

/-- The angle coordinate of the circle around the point `u₀`: it sends `u` to the argument of
`u / u₀`, and is defined away from the point opposite to `u₀`. -/
noncomputable def angleChart (u₀ : Circle) : OpenPartialHomeomorph Circle ℝ where
  toFun u := ((u / u₀ : Circle) : ℂ).arg
  invFun x := u₀ * Circle.exp x
  source := {u | ((u / u₀ : Circle) : ℂ) ∈ Complex.slitPlane}
  target := Ioo (-π) π
  map_source' u hu :=
    ⟨Complex.neg_pi_lt_arg _, lt_of_le_of_ne (Complex.arg_le_pi _)
      (Complex.mem_slitPlane_iff_arg.1 hu).1⟩
  map_target' x hx := by
    change ((u₀ * Circle.exp x / u₀ : Circle) : ℂ) ∈ Complex.slitPlane
    rw [mul_div_cancel_left, Complex.mem_slitPlane_iff_arg, Circle.arg_exp hx.1 hx.2.le]
    exact ⟨hx.2.ne, Circle.coe_ne_zero _⟩
  left_inv' u _ := by rw [Circle.exp_arg, mul_div_cancel]
  right_inv' x hx := by rw [mul_div_cancel_left, Circle.arg_exp hx.1 hx.2.le]
  open_source := Complex.isOpen_slitPlane.preimage
    (continuous_subtype_val.comp (continuous_id.div_const u₀))
  open_target := isOpen_Ioo
  continuousOn_toFun u hu := ContinuousAt.continuousWithinAt
    (ContinuousAt.comp (f := fun u : Circle => ((u / u₀ : Circle) : ℂ))
      (Complex.continuousAt_arg hu)
      (continuous_subtype_val.comp (continuous_id.div_const u₀)).continuousAt)
  continuousOn_invFun := (continuous_const.mul Circle.exp.continuous).continuousOn

/-- The angle coordinate `angleChart u₀` sends `u` to the argument of `u / u₀`. -/
theorem angleChart_apply (u₀ u : Circle) : angleChart u₀ u = ((u / u₀ : Circle) : ℂ).arg := rfl

/-- A point `u` of the circle lies in the source of `angleChart u₀` exactly when `u / u₀` lies in
the slit plane. -/
theorem mem_angleChart_source (u₀ u : Circle) :
    u ∈ (angleChart u₀).source ↔ ((u / u₀ : Circle) : ℂ) ∈ Complex.slitPlane := Iff.rfl

/-- The point `u₀` lies in the source of its angle coordinate `angleChart u₀`. -/
theorem self_mem_angleChart_source (u₀ : Circle) : u₀ ∈ (angleChart u₀).source := by
  rw [mem_angleChart_source, div_self']
  exact Complex.one_mem_slitPlane

/-- The angle coordinate around `u₀` of the point `u₀ exp (i θ)` is `θ`, for `|θ| < π`. -/
theorem angleChart_mul_exp (u₀ : Circle) {θ : ℝ} (h₁ : -π < θ) (h₂ : θ < π) :
    angleChart u₀ (u₀ * Circle.exp θ) = θ := by
  rw [angleChart_apply, mul_div_cancel_left, Circle.arg_exp h₁ h₂.le]

/-- Every angle coordinate of the circle is locally a translation after the exponential. -/
theorem eventually_angleChart_exp (u₀ : Circle) (x₀ : ℝ)
    (h : Circle.exp x₀ ∈ (angleChart u₀).source) :
    ∃ c : ℝ, ∀ᶠ x in 𝓝 x₀, angleChart u₀ (Circle.exp x) = x + c := by
  have hm : angleChart u₀ (Circle.exp x₀) ∈ Ioo (-π) π := (angleChart u₀).map_source h
  set θ₀ := angleChart u₀ (Circle.exp x₀) with hθ₀
  have he : Circle.exp x₀ = u₀ * Circle.exp θ₀ := ((angleChart u₀).left_inv h).symm
  refine ⟨θ₀ - x₀, ?_⟩
  have hev : ∀ᶠ x in 𝓝 x₀, x + (θ₀ - x₀) ∈ Ioo (-π) π :=
    ((continuous_id.add continuous_const).tendsto x₀).eventually
      (isOpen_Ioo.mem_nhds (by simpa using hm))
  filter_upwards [hev] with x hx
  have h1 : Circle.exp x = u₀ * Circle.exp (x + (θ₀ - x₀)) := by
    have h2 : x = x₀ + (x - x₀) := by ring
    have h3 : x + (θ₀ - x₀) = θ₀ + (x - x₀) := by ring
    rw [h3, Circle.exp_add, ← mul_assoc, ← he, ← Circle.exp_add, ← h2]
  rw [h1, angleChart_mul_exp u₀ hx.1 hx.2]

/-- The complex coordinate of the torus of two angles around the point `p`: it sends `(u, v)`
to `arg (u / p.1) + i arg (v / p.2)`. -/
noncomputable def chart (p : AngleTorus) : OpenPartialHomeomorph AngleTorus ℂ :=
  ((angleChart p.1).prod (angleChart p.2)).transHomeomorph
    Complex.equivRealProdCLM.symm.toHomeomorph

/-- The complex coordinate `chart p` sends `q` to the number whose real part is the angle coordinate
of `q.1` around `p.1` and whose imaginary part is the angle coordinate of `q.2` around `p.2`. -/
theorem chart_apply (p q : AngleTorus) :
    chart p q = (angleChart p.1 q.1 : ℂ) + (angleChart p.2 q.2 : ℂ) * Complex.I := by
  change Complex.equivRealProdCLM.symm (angleChart p.1 q.1, angleChart p.2 q.2) = _
  rw [Complex.equivRealProdCLM_symm_apply]

/-- The inverse of the complex coordinate `chart p` sends `z` to the point `mk (p.1 * Circle.exp
z.re) (p.2 * Circle.exp z.im)`. -/
theorem chart_symm_apply (p : AngleTorus) (z : ℂ) :
    (chart p).symm z = mk (p.1 * Circle.exp z.re) (p.2 * Circle.exp z.im) := rfl

/-- Every chart of the torus of two angles is locally a translation after the projection. -/
theorem eventually_chart_proj (p : AngleTorus) (z₀ : ℂ) (h : proj z₀ ∈ (chart p).source) :
    ∃ c : ℂ, ∀ᶠ z in 𝓝 z₀, chart p (proj z) = z + c := by
  obtain ⟨k, hk⟩ := eventually_angleChart_exp p.1 z₀.re h.1
  obtain ⟨l, hl⟩ := eventually_angleChart_exp p.2 z₀.im h.2
  refine ⟨k + l * Complex.I, ?_⟩
  filter_upwards [Complex.continuous_re.continuousAt.eventually hk,
    Complex.continuous_im.continuousAt.eventually hl] with z hzk hzl
  rw [chart_apply]
  change ((angleChart p.1 (Circle.exp z.re) : ℝ) : ℂ) +
    ((angleChart p.2 (Circle.exp z.im) : ℝ) : ℂ) * Complex.I = _
  rw [hzk, hzl]
  apply Complex.ext <;> simp

/-- The charts of the torus of two angles: the complex coordinates around its points. -/
noncomputable instance : ChartedSpace ℂ AngleTorus where
  atlas := range chart
  chartAt := chart
  mem_chart_source p := ⟨self_mem_angleChart_source p.1, self_mem_angleChart_source p.2⟩
  chart_mem_atlas p := mem_range_self p

/-- The chart of the torus of two angles at the point `(u₀, v₀)` sends `(u, v)` to
`arg (u / u₀) + i arg (v / v₀)`. -/
theorem chartAt_mk_apply (u₀ v₀ u v : Circle) :
    chartAt ℂ (mk u₀ v₀) (mk u v) =
      (((u / u₀ : Circle) : ℂ).arg : ℂ) + (((v / v₀ : Circle) : ℂ).arg : ℂ) * Complex.I :=
  chart_apply (mk u₀ v₀) (mk u v)

/-- The inverse of a chart is the projection after a translation. -/
theorem chart_symm_eq_proj (p : AngleTorus) (z : ℂ) :
    (chart p).symm z = proj (z + (((p.1 : ℂ).arg : ℂ) + ((p.2 : ℂ).arg : ℂ) * Complex.I)) := by
  rw [chart_symm_apply, proj]
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add,
    add_zero, sub_self]
  rw [add_comm z.re, add_comm z.im, Circle.exp_add, Circle.exp_add, Circle.exp_arg,
    Circle.exp_arg]

/-- The torus of two angles is a Riemann surface: its transition maps are locally
translations. -/
instance : IsManifold 𝓘(ℂ) ω AngleTorus := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id,
    Function.id_comp, preimage_id, range_id, inter_univ]
  intro z hz
  have hz2 : (chart p).symm z ∈ (chart q).source := hz.2
  rw [chart_symm_eq_proj] at hz2
  obtain ⟨c, hc⟩ := eventually_chart_proj q _ hz2
  refine ContDiffAt.contDiffWithinAt (((contDiffAt_id.add (contDiffAt_const
    (c := ((p.1 : ℂ).arg : ℂ) + ((p.2 : ℂ).arg : ℂ) * Complex.I))).add
    (contDiffAt_const (c := c))).congr_of_eventuallyEq ?_)
  filter_upwards [(continuous_id.add continuous_const).continuousAt.eventually hc] with w hw
  change chart q ((chart p).symm w) = _
  rw [chart_symm_eq_proj]
  exact hw

/-- Near a point of its source, every chart composed with the projection is a translation. -/
theorem eventually_chartAt_proj (p : AngleTorus) (z₀ : ℂ) (h : proj z₀ ∈ (chartAt ℂ p).source) :
    ∃ c : ℂ, ∀ᶠ z in 𝓝 z₀, chartAt ℂ p (proj z) = z + c :=
  eventually_chart_proj p z₀ h

/-- The velocity of the projection of a curve of the plane, in any chart of the torus, is the
velocity of the curve. -/
theorem hasDerivAt_chartAt_proj_comp {p : AngleTorus} {φ : ℝ → ℂ} {φ' : ℂ} {s : ℝ}
    (hφ : HasDerivAt φ φ' s) (hs : proj (φ s) ∈ (chartAt ℂ p).source) :
    HasDerivAt (fun θ => chartAt ℂ p (proj (φ θ))) φ' s := by
  obtain ⟨c, hc⟩ := eventually_chartAt_proj p (φ s) hs
  refine HasDerivAt.congr_of_eventuallyEq (hφ.add_const c) ?_
  filter_upwards [hφ.continuousAt.eventually hc] with u hu
  exact hu

/-- The projection of a smooth curve of the plane is a smooth curve of the torus. -/
theorem contMDiff_proj_comp {φ : ℝ → ℂ} (hφ : ContDiff ℝ ∞ φ) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ (fun θ => proj (φ θ)) := by
  intro s
  rw [contMDiffAt_iff]
  refine ⟨(continuous_proj.comp hφ.continuous).continuousAt, ?_⟩
  obtain ⟨c, hc⟩ := eventually_chartAt_proj (proj (φ s)) (φ s) (mem_chart_source ℂ _)
  simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe,
    Function.comp_id, modelWithCornersSelf_coe, range_id, id]
  refine ContDiffAt.contDiffWithinAt
    ((hφ.contDiffAt.add (contDiffAt_const (c := c))).congr_of_eventuallyEq ?_)
  filter_upwards [hφ.continuous.continuousAt.eventually hc] with u hu
  exact hu

/-! ### Closed curves on the torus -/

/-- The velocity at the parameter `s`, in the chart at its point, of a closed curve `c` of the
torus which is the projection of a curve `φ` of the plane near `s`. -/
theorem deriv_chartAt_of_eq_proj {c : Circle → AngleTorus} {s : Circle} {φ : ℝ → ℂ} {φ' : ℂ}
    (hc : ∀ θ : ℝ, c (s * Circle.exp θ) = proj (φ θ)) (hφ : HasDerivAt φ φ' 0) :
    deriv (fun θ : ℝ => chartAt ℂ (c s) (c (s * Circle.exp θ))) 0 = φ' := by
  have h0 : c s = proj (φ 0) := by simpa using hc 0
  simp_rw [hc]
  refine (hasDerivAt_chartAt_proj_comp hφ ?_).deriv
  rw [← h0]
  exact _root_.mem_chart_source ℂ _

/-- A closed curve of the torus which is the projection of a smooth curve of the plane is
smooth. -/
theorem contMDiff_of_eq_proj {c : Circle → AngleTorus} {φ : ℝ → ℂ}
    (hc : ∀ θ : ℝ, c (Circle.exp θ) = proj (φ θ)) (hφ : ContDiff ℝ ∞ φ) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ (fun θ : ℝ => c (Circle.exp θ)) := by
  simp_rw [hc]
  exact contMDiff_proj_comp hφ

/-- For real `x` and `y`, the projection `proj` sends `x + y * I` to the point of the torus with the
angles `x` and `y`. -/
theorem proj_ofReal_add (x y : ℝ) :
    proj ((x : ℂ) + (y : ℂ) * Complex.I) = mk (Circle.exp x) (Circle.exp y) := by
  simp [proj]

/-- The affine curve `θ ↦ (x + k θ) + i (y + l θ)` of the plane has velocity `k + i l`. -/
theorem hasDerivAt_affine (x y k l θ₀ : ℝ) :
    HasDerivAt (fun θ : ℝ => (((x + k * θ : ℝ) : ℂ) + ((y + l * θ : ℝ) : ℂ) * Complex.I))
      ((k : ℂ) + (l : ℂ) * Complex.I) θ₀ := by
  have h0 : HasDerivAt (fun θ : ℝ => (θ : ℂ)) 1 θ₀ := HasDerivAt.ofReal_comp (hasDerivAt_id θ₀)
  have h1 : HasDerivAt (fun θ : ℝ => ((x : ℂ) + (y : ℂ) * Complex.I) +
      (θ : ℂ) * ((k : ℂ) + (l : ℂ) * Complex.I)) (1 * ((k : ℂ) + (l : ℂ) * Complex.I)) θ₀ :=
    HasDerivAt.const_add _ (HasDerivAt.mul_const h0 _)
  rw [one_mul] at h1
  refine HasDerivAt.congr_of_eventuallyEq h1 (Eventually.of_forall fun θ => ?_)
  push_cast
  ring

/-- The affine curve `θ ↦ (x + k θ) + i (y + l θ)` of the plane is smooth. -/
theorem contDiff_affine (x y k l : ℝ) :
    ContDiff ℝ ∞ (fun θ : ℝ => (((x + k * θ : ℝ) : ℂ) + ((y + l * θ : ℝ) : ℂ) * Complex.I)) :=
  (Complex.ofRealCLM.contDiff.comp (contDiff_const.add (contDiff_const.mul contDiff_id))).add
    ((Complex.ofRealCLM.contDiff.comp
      (contDiff_const.add (contDiff_const.mul contDiff_id))).mul contDiff_const)

/-- The circle `u ↦ (u, v₀)` of the torus has velocity `1` at every point. -/
theorem deriv_chartAt_fst (v₀ s : Circle) :
    deriv (fun θ : ℝ => chartAt ℂ (mk s v₀)
      (mk (s * Circle.exp θ) v₀)) 0 = 1 := by
  have h := deriv_chartAt_of_eq_proj (c := fun u => mk u v₀) (s := s)
    (φ := fun θ : ℝ => ((((s : ℂ).arg + 1 * θ : ℝ) : ℂ) +
      ((((v₀ : ℂ).arg + 0 * θ : ℝ) : ℝ) : ℂ) * Complex.I))
    (fun θ => by
      rw [proj_ofReal_add, zero_mul, add_zero, one_mul, Circle.exp_add, Circle.exp_arg,
        Circle.exp_arg])
    (hasDerivAt_affine _ _ 1 0 0)
  simpa using h

/-- The circle `u ↦ (u₀, u)` of the torus has velocity `i` at every point. -/
theorem deriv_chartAt_snd (u₀ t : Circle) :
    deriv (fun θ : ℝ => chartAt ℂ (mk u₀ t)
      (mk u₀ (t * Circle.exp θ))) 0 = Complex.I := by
  have h := deriv_chartAt_of_eq_proj (c := fun u => mk u₀ u) (s := t)
    (φ := fun θ : ℝ => ((((u₀ : ℂ).arg + 0 * θ : ℝ) : ℂ) +
      ((((t : ℂ).arg + 1 * θ : ℝ) : ℝ) : ℂ) * Complex.I))
    (fun θ => by
      rw [proj_ofReal_add, zero_mul, add_zero, one_mul, Circle.exp_add, Circle.exp_arg,
        Circle.exp_arg])
    (hasDerivAt_affine _ _ 0 1 0)
  simpa using h

/-- The circle `u ↦ (u⁻¹, v₀)` of the torus has velocity `-1` at every point. -/
theorem deriv_chartAt_fst_inv (v₀ s : Circle) :
    deriv (fun θ : ℝ => chartAt ℂ (mk s⁻¹ v₀)
      (mk (s * Circle.exp θ)⁻¹ v₀)) 0 = -1 := by
  have h := deriv_chartAt_of_eq_proj (c := fun u => mk u⁻¹ v₀) (s := s)
    (φ := fun θ : ℝ => (((((s⁻¹ : Circle) : ℂ).arg + (-1) * θ : ℝ) : ℂ) +
      ((((v₀ : ℂ).arg + 0 * θ : ℝ) : ℝ) : ℂ) * Complex.I))
    (fun θ => by
      rw [proj_ofReal_add, zero_mul, add_zero, neg_one_mul, Circle.exp_add, Circle.exp_arg,
        Circle.exp_arg, Circle.exp_neg, mul_inv])
    (hasDerivAt_affine _ _ (-1) 0 0)
  simpa using h

/-- The circles `u ↦ (u, v₀)` of the torus are smooth. -/
theorem contMDiff_fst (v₀ : Circle) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ (fun θ : ℝ => mk (Circle.exp θ) v₀) :=
  contMDiff_of_eq_proj (c := fun u => mk u v₀)
    (φ := fun θ : ℝ => ((((0 : ℝ) + 1 * θ : ℝ) : ℂ) +
      ((((v₀ : ℂ).arg + 0 * θ : ℝ) : ℝ) : ℂ) * Complex.I))
    (fun θ => by rw [proj_ofReal_add, zero_mul, add_zero, one_mul, zero_add, Circle.exp_arg])
    (contDiff_affine _ _ 1 0)

/-- The circles `u ↦ (u₀, u)` of the torus are smooth. -/
theorem contMDiff_snd (u₀ : Circle) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ (fun θ : ℝ => mk u₀ (Circle.exp θ)) :=
  contMDiff_of_eq_proj (c := fun u => mk u₀ u)
    (φ := fun θ : ℝ => ((((u₀ : ℂ).arg + 0 * θ : ℝ) : ℂ) +
      ((((0 : ℝ) + 1 * θ : ℝ) : ℝ) : ℂ) * Complex.I))
    (fun θ => by rw [proj_ofReal_add, zero_mul, add_zero, one_mul, zero_add, Circle.exp_arg])
    (contDiff_affine _ _ 0 1)

/-- The circles `u ↦ (u⁻¹, v₀)` of the torus are smooth. -/
theorem contMDiff_fst_inv (v₀ : Circle) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ (fun θ : ℝ => mk (Circle.exp θ)⁻¹ v₀) :=
  contMDiff_of_eq_proj (c := fun u => mk u⁻¹ v₀)
    (φ := fun θ : ℝ => ((((0 : ℝ) + (-1) * θ : ℝ) : ℂ) +
      ((((v₀ : ℂ).arg + 0 * θ : ℝ) : ℝ) : ℂ) * Complex.I))
    (fun θ => by
      rw [proj_ofReal_add, zero_mul, add_zero, neg_one_mul, zero_add, Circle.exp_arg,
        Circle.exp_neg])
    (contDiff_affine _ _ (-1) 0)

/-- The closed curve `u ↦ (u exp (-i Im u), v₀)` of the torus, which is the circle `u ↦ (u, v₀)`
run with a stop at the parameter `1`, has velocity `0` there. -/
theorem deriv_chartAt_stop (v₀ : Circle) :
    deriv (fun θ : ℝ => chartAt ℂ (mk ((1 : Circle) * Circle.exp (-((1 : Circle) : ℂ).im)) v₀)
      (mk (1 * Circle.exp θ * Circle.exp (-((1 * Circle.exp θ : Circle) : ℂ).im)) v₀)) 0 = 0 := by
  have hd : HasDerivAt (fun θ : ℝ => (((θ - Real.sin θ : ℝ) : ℂ) +
      ((v₀ : ℂ).arg : ℂ) * Complex.I)) 0 0 := by
    have h1 : HasDerivAt (fun θ : ℝ => θ - Real.sin θ) (1 - Real.cos 0) 0 :=
      HasDerivAt.sub (hasDerivAt_id 0) (Real.hasDerivAt_sin 0)
    have h2 := HasDerivAt.add_const (((v₀ : ℂ).arg : ℂ) * Complex.I) (HasDerivAt.ofReal_comp h1)
    simpa using h2
  exact deriv_chartAt_of_eq_proj (c := fun u => mk (u * Circle.exp (-(u : ℂ).im)) v₀) (s := 1)
    (fun θ => by
      have him : ((1 * Circle.exp θ : Circle) : ℂ).im = Real.sin θ := by
        rw [one_mul, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
      rw [proj_ofReal_add, him, sub_eq_add_neg, Circle.exp_add, Circle.exp_arg, one_mul])
    hd

end AngleTorus

end HeegaardFloer
