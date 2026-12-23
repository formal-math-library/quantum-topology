/-
A marked connection on the circle times the sphere that is neither critical nor non-degenerate.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Canon.InstantonFloer.Webs.FloerComplex
import Canon.Lemmas.GaugeAnalysis.CritFinite.TameWeightLift
import Canon.Lemmas.GaugeAnalysis.FrameAlgebra
import Canon.Lemmas.GaugeAnalysis.Marking.CodimTwo
import Canon.Lemmas.GaugeAnalysis.WebProductSphere.Data
import Canon.Lemmas.GaugeAnalysis.WebsProbes.SharpValues

/-!
# The monopole on the circle times the sphere

The bundle that is glued along the equator by one turn about the first axis has `w₂` dual to the
circle over a pole.  In every chart `(u dv - v du) / (1 + u² + v²)` times the generator of the turns
is a connection on it, and off that circle the bundle is trivial.  So there are marked connections
for the data of `GaugeAnalysis.WebProductSphere`, though none of them is critical; this one is
reducible, so it is degenerate.

## Main results

* `GaugeAnalysis.WebProductSphere.monopole`: the marked connection.
* `GaugeAnalysis.WebProductSphere.not_isNondegenerate_monopole`: it is degenerate.
-/

noncomputable section

namespace GaugeAnalysis.WebProductSphere

open scoped Manifold ContDiff Topology Quaternion
open Set Filter
open InstantonWeb InstantonWeb.FlatModel
open GaugeAnalysis.WebsProbes (turnLift liftsRotation_rotation)

attribute [local instance] fact_plane fact_space

/-- Zero on the chart that misses the circle, one on the other. -/
def winding (b : Bool) : ℝ := if b then 0 else 1

/-- The angle about the vertical axis of the sphere. -/
def angle (p : M) : ℝ := Complex.arg ⟨(p.2 : Coord 3) 0, (p.2 : Coord 3) 1⟩

/-- The change of frames in coordinates. -/
def gluing (i j : Bool × Bool) (x : Coord 3) : End3 :=
  if i.2 = j.2 then 1 else
    ofMatrix (Matrix.diagonal ![1, 0, 0]) +
      (sgn i.2 * x 1 * (Real.sqrt (x 1 ^ 2 + x 2 ^ 2))⁻¹) • ofMatrix (Matrix.diagonal ![0, 1, 1]) +
      (sgn i.2 * x 2 * (Real.sqrt (x 1 ^ 2 + x 2 ^ 2))⁻¹) • generator

theorem rotation_angle (i j : Bool × Bool) {x : Coord 3} (h : x ∈ overlap i j) :
    rotation ((winding j.2 - winding i.2) * angle (chart i x)) = gluing i j x := by
  obtain ⟨a, b⟩ := i
  obtain ⟨a', b'⟩ := j
  rcases Bool.eq_or_eq_not b' b with rfl | rfl
  · simp [gluing, rotation_zero]
  have hq : x 1 ^ 2 + x 2 ^ 2 ≠ 0 := h.2.resolve_left (by simp)
  set q := Real.sqrt (x 1 ^ 2 + x 2 ^ 2) with hqdef
  have hq0 : 0 < q := Real.sqrt_pos.2 (lt_of_le_of_ne (by positivity) (Ne.symm hq))
  have hD : 0 < x 1 ^ 2 + x 2 ^ 2 + 1 := by positivity
  set z : ℂ := ⟨ballVal b x 0, ballVal b x 1⟩
  have hn : ‖z‖ = 2 * q / (x 1 ^ 2 + x 2 ^ 2 + 1) := by
    rw [Complex.norm_def, Real.sqrt_eq_iff_mul_self_eq (Complex.normSq_nonneg _) (by positivity)]
    simp [z, Complex.normSq_apply, ballVal]
    have hs := Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ x 1 ^ 2 + x 2 ^ 2)
    rw [← hqdef] at hs
    cases b <;> simp [sgn] <;> field_simp <;> linear_combination -hs
  have hz : z ≠ 0 := fun e => by
    rw [e, norm_zero] at hn
    exact absurd hn.symm (by positivity)
  have ec : Real.cos (angle (chart (a, b) x)) = sgn b * x 1 * q⁻¹ := by
    show Real.cos z.arg = _
    rw [Complex.cos_arg hz, hn]
    simp [z, ballVal]
    field_simp
  have es : Real.sin (angle (chart (a, b) x)) = x 2 * q⁻¹ := by
    show Real.sin z.arg = _
    rw [Complex.sin_arg, hn]
    simp [z, ballVal]
    field_simp
  rw [rotation_eq]
  cases b <;> simp [winding, gluing, sgn, ← hqdef, ec, es, Real.cos_neg, Real.sin_neg] at *

theorem contDiffOn_gluing (i j : Bool × Bool) : ContDiffOn ℝ ∞ (gluing i j) (overlap i j) := by
  by_cases hb : i.2 = j.2
  · show ContDiffOn ℝ ∞ (fun x => gluing i j x) _
    simp only [gluing, if_pos hb]
    exact contDiffOn_const
  show ContDiffOn ℝ ∞ (fun x => gluing i j x) _
  simp only [gluing, if_neg hb]
  have c : ∀ k : Fin 3, ContDiff ℝ ∞ fun x : Coord 3 => x k := fun k =>
    contDiff_piLp_apply (𝕜 := ℝ) (p := 2) (E := fun _ : Fin 3 => ℝ) (i := k)
  have hne : ∀ x ∈ overlap i j, x 1 ^ 2 + x 2 ^ 2 ≠ 0 := fun x hx => hx.2.resolve_left hb
  have hq : ContDiffOn ℝ ∞ (fun x : Coord 3 => (Real.sqrt (x 1 ^ 2 + x 2 ^ 2))⁻¹) (overlap i j) :=
    ((((c 1).pow 2).add ((c 2).pow 2)).contDiffOn.sqrt hne).inv fun x hx =>
      (Real.sqrt_pos.2 (lt_of_le_of_ne (by positivity) (Ne.symm (hne x hx)))).ne'
  exact (contDiffOn_const.add (((contDiffOn_const.mul (c 1).contDiffOn).mul hq).smul
    contDiffOn_const)).add (((contDiffOn_const.mul (c 2).contDiffOn).mul hq).smul contDiffOn_const)

/-- The bundle glued by one turn. -/
def monopoleBundle : BifoldBundle atlas where
  transition i j x _ := rotation ((winding j.2 - winding i.2) * angle (chart i x))
  isRotation _ _ _ _ _ _ _ := isRotation_rotation _
  transition_self i x _ := by simp [rotation_zero]
  transition_comp i j l x y z _ _ _ h _ := by
    have h' : chart i x = chart j y := h
    rw [← rotation_add, ← h']
    congr 1
    ring
  exists_extension i j U ψ hl := ⟨gluing i j,
    (contDiffOn_gluing i j).mono fun r hr => (lift_spec hl hr).1,
    fun r hr _ => (rotation_angle i j (lift_spec hl hr).1).symm⟩
  nontrivial_action _ x _ s hs h1 := absurd (mem_signGroup_empty.1 hs) h1

/-- The weights `(0, -v, u) / (1 + u² + v²)`. -/
def monopoleWeight (x : Coord 3) : Fin 3 → ℝ :=
  ![0, -(x 2) / (x 1 ^ 2 + x 2 ^ 2 + 1), x 1 / (x 1 ^ 2 + x 2 ^ 2 + 1)]

/-- The components of the connection. -/
def monopoleForm : FrameOneForm atlas := fun _ x μ => monopoleWeight x μ • generator

theorem generator_gluing (i j : Bool × Bool) (x : Coord 3) :
    generator * gluing i j x = gluing i j x * generator := by
  refine ContinuousLinearMap.ext fun v => coord_ext fun k => ?_
  unfold gluing
  split_ifs <;> fin_cases k <;>
    simp [mul_apply_eq_comp, generator, ofMatrix_apply, Fin.sum_univ_three]

/-- The gluing turns at the rate `(u dv - v du) / (u² + v²)`. -/
theorem pderiv_gluing {i j : Bool × Bool} {x : Coord 3} (h : x ∈ overlap i j) (μ : Fin 3) :
    pderiv μ (gluing i j) x = (if i.2 = j.2 then 0 else
      ![0, -(x 2) / (x 1 ^ 2 + x 2 ^ 2), x 1 / (x 1 ^ 2 + x 2 ^ 2)] μ) •
        (gluing i j x * generator) := by
  by_cases hb : i.2 = j.2
  · have e : gluing i j = fun _ => (1 : End3) := funext fun y => if_pos hb
    rw [if_pos hb, zero_smul_end]
    simp [e, pderiv]
  have hq : x 1 ^ 2 + x 2 ^ 2 ≠ 0 := h.2.resolve_left hb
  set q := Real.sqrt (x 1 ^ 2 + x 2 ^ 2) with hqdef
  have hq0 : 0 < q := Real.sqrt_pos.2 (lt_of_le_of_ne (by positivity) (Ne.symm hq))
  have hs : q ^ 2 = x 1 ^ 2 + x 2 ^ 2 := Real.sq_sqrt (by positivity)
  let p : Fin 3 → (Coord 3 →L[ℝ] ℝ) := fun k => EuclideanSpace.proj (𝕜 := ℝ) k
  have hp : ∀ k, HasFDerivAt (fun y : Coord 3 => y k) (p k) x := fun k => (p k).hasFDerivAt
  have hr := (hasDerivAt_inv hq0.ne').comp_hasFDerivAt x
    (((hp 1).pow 2).add ((hp 2).pow 2) |>.sqrt hq)
  have h1 := (((hp 1).const_mul (sgn i.2)).mul hr).smul_const
    (ofMatrix (Matrix.diagonal ![(0 : ℝ), 1, 1]))
  have h2 := (((hp 2).const_mul (sgn i.2)).mul hr).smul_const generator
  have hG : HasFDerivAt (gluing i j) _ x := ((h1.const_add
    (ofMatrix (Matrix.diagonal ![(1 : ℝ), 0, 0]))).add h2).congr_of_eventuallyEq
      (Eventually.of_forall fun y => by simp [gluing, if_neg hb])
  rw [if_neg hb, pderiv, hG.fderiv]
  refine ContinuousLinearMap.ext fun v => coord_ext fun k => ?_
  simp only [gluing, if_neg hb, ← hqdef]
  fin_cases μ <;> fin_cases k <;>
    simp [p, mul_apply_eq_comp, generator, ofMatrix_apply, Fin.sum_univ_three, ← hs] <;>
    field_simp <;> (try rw [hs]) <;> ring

/-- The form is a connection on the bundle. -/
theorem isConnection_monopole : monopoleBundle.IsConnection monopoleForm := by
  have c : ∀ k : Fin 3, ContDiff ℝ ∞ fun x : Coord 3 => x k := fun k =>
    contDiff_piLp_apply (𝕜 := ℝ) (p := 2) (E := fun _ : Fin 3 => ℝ) (i := k)
  have cD : ContDiff ℝ ∞ fun x : Coord 3 => x 1 ^ 2 + x 2 ^ 2 + 1 :=
    (((c 1).pow 2).add ((c 2).pow 2)).add contDiff_const
  have cW : ∀ μ, ContDiff ℝ ∞ fun x : Coord 3 => monopoleWeight x μ := fun μ => ?_
  refine ⟨fun i μ => ((cW μ).smul (contDiff_const (c := generator))).contDiffOn,
    fun i x hx => absurd (mem_univ x) hx, fun i x μ => ?_, fun i j U ψ hl r hr _ μ => ?_⟩
  rotate_right
  · fin_cases μ <;> simp [monopoleWeight]
    · exact contDiff_const
    · exact (c 2).neg.div cD fun x => by positivity
    · exact (c 1).div cD fun x => by positivity
  · simp [monopoleForm, star_generator]
  obtain ⟨hm, hψ, hJ⟩ := lift_spec hl hr
  have hE : (fun t => monopoleBundle.transition i j t (ψ t)) =ᶠ[𝓝 r] gluing i j :=
    eventually_of_mem (hl.1.mem_nhds hr) fun t ht => rotation_angle i j (lift_spec hl ht).1
  have hd : pderiv μ (fun t => monopoleBundle.transition i j t (ψ t)) r =
      pderiv μ (gluing i j) r := by simp [pderiv, hE.fderiv_eq]
  rw [hd, pderiv_gluing hm μ, show monopoleBundle.transition i j r (ψ r) = gluing i j r from
    rotation_angle i j hm, hJ, hψ]
  simp only [monopoleForm, smul_smul, ← Finset.sum_smul, smul_mul_end3, mul_smul_end3]
  erw [generator_gluing]
  refine Eq.trans ?_ (sub_smul _ _ _)
  congr 1
  obtain ⟨a, b⟩ := i
  obtain ⟨a', b'⟩ := j
  rcases Bool.eq_or_eq_not b' b with rfl | rfl
  · fin_cases μ <;> simp [Fin.sum_univ_three, changeMatrix, monopoleWeight, change]
  have hq : r 1 ^ 2 + r 2 ^ 2 ≠ 0 := hm.2.resolve_left (by simp)
  have hD : r 1 ^ 2 + r 2 ^ 2 + 1 ≠ 0 := by positivity
  fin_cases μ <;> simp [Fin.sum_univ_three, changeMatrix, monopoleWeight, change] <;>
    field_simp <;> ring

/-- The lift off the circle, in the charts that miss it. -/
def monopoleLift : SpinLift monopoleBundle ((univ : Set M) \ (∅ ∪ curve)) where
  pieces := {p | p.1.2 = true ∧ p.2 = univ}
  isOpen_piece p hp := by
    refine ⟨hp.2 ▸ isOpen_univ, fun x _ => ⟨⟨mem_univ _, isFree_empty x⟩, mem_univ _, ?_⟩⟩
    rintro (h | h)
    · exact h
    · have := (incl_chart_mem p.1 x).2
      change ballVal p.1.2 x 2 = 1 at h
      rw [hp.1] at h
      simp [incl, chart, hp.1, sgn] at this
      linarith
  exists_piece m hm := by
    have hz : (m.2 : Coord 3) 2 < 1 :=
      lt_of_le_of_ne (height_le m).1 fun h => hm.2 (Or.inr h)
    refine ⟨((decide ((m.1 : Plane) 0 ≤ 0), true), univ), ⟨rfl, rfl⟩, _, mem_univ _,
      chart_coords _ ⟨?_, ?_⟩⟩
    · by_cases h : (m.1 : Plane) 0 ≤ 0 <;> simp [sgn, incl, h] <;> linarith
    · simpa [sgn, incl] using hz
  lift _ _ _ _ := 1
  liftsRotation p hp q hq x _ y _ _ := by
    show LiftsRotation 1 (rotation ((winding q.1.2 - winding p.1.2) * _))
    simp [hp.1, hq.1, rotation_zero, liftsRotation_one]
  lift_comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ := one_mul 1
  continuousOn_lift _ _ _ _ _ _ _ := continuousOn_const

/-- The circle in coordinates. -/
theorem chart_mem_curve_iff {j : Bool × Bool} {y : Coord 3} :
    chart j y ∈ curve ↔ j.2 = false ∧ y 1 = 0 ∧ y 2 = 0 := by
  refine ⟨fun hy1 => ?_, fun h => by simp [curve, chart, ballVal, h.1, h.2.1, h.2.2, sgn]⟩
  replace hy1 : ballVal j.2 y 2 = 1 := hy1
  have hD : (0 : ℝ) < y 1 ^ 2 + y 2 ^ 2 + 1 := by positivity
  simp [ballVal] at hy1
  cases h : j.2 <;> simp [h, sgn] at hy1 <;> field_simp at hy1
  · exact ⟨rfl, by nlinarith, by nlinarith⟩
  · linarith

/-- The circle is a submanifold of codimension two. -/
theorem isCodimTwoAt_curve {m : M} (hm : m ∈ curve) : IsCodimTwoAt 3 (univ \ ∅) curve m := by
  obtain ⟨j, y, -, rfl⟩ := atlas.exists_chart m
  obtain ⟨hj, h1, h2⟩ := chart_mem_curve_iff.1 hm
  refine Marking.isCodimTwoAt_chart (A := atlas) (i := j) ⟨mem_univ y, isFree_empty y⟩
    (a := 1) (b := 2) (by decide) (.of_forall fun z => ?_) (by simp)
  rw [h1, h2]
  exact chart_mem_curve_iff.trans (and_iff_right hj)

/-- Round the circle the lift has monodromy `-1`. -/
theorem isMarking_monopole : monopoleLift.IsMarking univ curve := by
  refine ⟨rfl, fun m hm => ⟨isCodimTwoAt_curve hm.1.1, fun N hN hmN _ L' ⟨u, hu1, _, hu3⟩ => ?_⟩⟩
  obtain ⟨q, hq, y, hy, hym⟩ := L'.exists_piece m hmN
  obtain ⟨j, Q⟩ := q
  change chart j y = m at hym
  have hj := chart_mem_curve_iff.1 (hym ▸ hm.1.1)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 ((L'.isOpen_piece _ hq).1.inter
    (hN.preimage (contMDiff_chart j).continuous)) y ⟨hy, by rw [mem_preimage, hym]; exact hmN⟩
  set δ := ε / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  let i : Bool × Bool := (j.1, true)
  let r : ℝ → Coord 3 := fun φ => pt (y 0) (-(Real.cos φ / δ)) (Real.sin φ / δ)
  have hr : ∀ φ, r φ 1 ^ 2 + r φ 2 ^ 2 = (δ ^ 2)⁻¹ := fun φ => by
    simp only [r, pt_one, pt_two, neg_sq, div_pow, ← add_div, Real.cos_sq_add_sin_sq, one_div]
  have hov : ∀ φ, r φ ∈ overlap i j := fun φ =>
    ⟨Or.inl rfl, Or.inr (by rw [hr]; positivity)⟩
  have hc : ∀ φ, change i j (r φ) = pt (y 0) (δ * Real.cos φ) (δ * Real.sin φ) := fun φ => by
    refine coord_ext fun k => ?_
    fin_cases k <;> simp [change, i, hj.1, hr] <;> simp [r] <;> field_simp
  have hin : ∀ φ, change i j (r φ) ∈ Q ∩ chart j ⁻¹' N := fun φ => hball (by
    rw [Metric.mem_ball, dist_eq_norm, EuclideanSpace.norm_eq, Real.sqrt_lt' hε, hc]
    simp [Fin.sum_univ_three, hj.2.1, hj.2.2, mul_pow, ← mul_add]
    nlinarith [hδ])
  have hcg : ∀ x ∈ overlap i j, chart j (change i j x) = chart i x := fun x hx => by
    rw [← coords_chart_eq hx]
    exact chart_coords j ((incl_chart_mem_iff i j x).2 hx)
  have hopen : IsOpen (overlap i j) := by
    simp only [overlap, i, true_or, true_and, hj.1, Bool.true_eq_false, false_or]
    exact isOpen_ne_fun (by fun_prop) continuous_const
  have hlift : atlas.IsLift i j (overlap i j) (change i j) :=
    ⟨hopen, subset_univ _, fun _ _ => mem_univ _,
      (((contDiffOn_coords j).comp (contMDiff_iff_contDiff.1
        (contMDiff_incl.comp (contMDiff_chart i))).contDiffOn fun x hx =>
          (incl_chart_mem_iff i j x).2 hx)).congr fun x hx => (coords_chart_eq hx).symm,
      hcg⟩
  let P : atlas.Index × Set (Coord 3) := (i, univ)
  have hP : P ∈ monopoleLift.pieces := ⟨rfl, rfl⟩
  let g : ℝ → ℍ[ℝ] := fun φ => u P (j, Q) (r φ) (change i j (r φ))
  have hT : ∀ φ, chart i (r φ) ∈ N \ curve := fun φ => by
    refine ⟨by rw [← hcg _ (hov φ)]; exact (hin φ).2, fun h => ?_⟩
    exact ((monopoleLift.isOpen_piece P hP).2 (r φ) (mem_univ _)).2.2 (Or.inr h)
  have hg : Continuous g := (hu3 P hP (j, Q) hq _ _ hlift).comp_continuous
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => by fin_cases k <;> simp <;> fun_prop))
    fun φ => ⟨⟨hov φ, mem_univ _⟩, (hin φ).1, hT φ⟩
  have hl : ∀ φ, g φ = turnLift (Real.pi - φ) ∨ g φ = -turnLift (Real.pi - φ) := fun φ => by
    have h := hu1 P hP (j, Q) hq (r φ) (mem_univ _) _ (hin φ).1 (hcg _ (hov φ)).symm (hT φ)
    have e : monopoleBundle.transition i j (r φ) (change i j (r φ)) =
        rotation (Real.pi - φ) := by
      show rotation _ = _
      rw [rotation_angle i j (hov φ), rotation_eq]
      simp only [gluing]
      rw [if_neg (by simp [i, hj.1]), hr, Real.sqrt_inv, Real.sqrt_sq hδ0.le, inv_inv,
        Real.cos_pi_sub, Real.sin_pi_sub]
      simp [r, i, sgn]
      field_simp
    change LiftsRotation (g φ) (monopoleBundle.transition i j (r φ) (change i j (r φ)) * 1) at h
    rw [e, mul_one] at h
    exact GaugeAnalysis.eq_or_eq_neg_of_liftsRotation (liftsRotation_rotation _) h
  have ht : Continuous fun φ => turnLift (Real.pi - φ) := by
    have : (fun φ : ℝ => turnLift (Real.pi - φ)) = fun φ : ℝ =>
        Real.cos ((Real.pi - φ) / 2) • (1 : ℍ[ℝ]) +
          Real.sin ((Real.pi - φ) / 2) • unitI := funext fun φ => by
      ext <;> simp [turnLift, unitI_re, unitI_imI, unitI_imJ, unitI_imK]
    rw [this]
    fun_prop
  have hs : ∀ φ, star (turnLift (Real.pi - φ)) * g φ ∈ ({1, -1} : Set ℍ[ℝ]) := fun φ => by
    have := (FarTopology.Excision.ParallelFrame.unit_mul_star
      (liftsRotation_rotation (Real.pi - φ)).1).2
    rcases hl φ with h | h <;> simp [h, this]
  have hconst := isPreconnected_univ.constant_of_mapsTo
    (Set.toFinite ({1, -1} : Set ℍ[ℝ])).isDiscrete
    ((continuous_star.comp ht).mul hg).continuousOn (fun φ _ => hs φ)
    (x := 0) (y := 2 * Real.pi) (mem_univ _) (mem_univ _)
  have h02 : g (2 * Real.pi) = g 0 := by
    show u P (j, Q) (r _) (change i j (r _)) = u P (j, Q) (r _) (change i j (r _))
    simp [r]
  have e0 : turnLift (Real.pi - 0) = unitI := by
    ext <;> simp [turnLift, unitI_re, unitI_imI, unitI_imJ, unitI_imK]
  have e2 : turnLift (Real.pi - 2 * Real.pi) = -unitI := by
    ext <;> simp [turnLift, neg_div, unitI_re, unitI_imI, unitI_imJ, unitI_imK,
      show Real.pi - 2 * Real.pi = -Real.pi by ring]
  simp only [Pi.mul_apply, Function.comp_apply, h02] at hconst
  rw [e0, e2, star_neg, neg_mul] at hconst
  have h0 := hs 0
  rw [e0, mem_insert_iff, mem_singleton_iff] at h0
  have := congrArg (·.re) hconst
  rcases h0 with h | h <;> rw [h] at this <;> simp at this <;> linarith

/-- The marked connection. -/
def monopole : MarkedConnection atlas (univ : Set M) curve where
  bundle := monopoleBundle
  form := monopoleForm
  isConnection := isConnection_monopole
  spin := monopoleLift
  isMarking := isMarking_monopole

/-- It is reducible, so the constant generator of the turns is in the kernel of the extended
Hessian. -/
theorem not_isNondegenerate_monopole :
    ¬ IsNondegenerate metric ([] : Perturbation atlas (univ : Set M) curve) monopole.spin
      monopole.form := fun h => by
  let γ : FrameZeroForm atlas := fun _ _ => generator
  have hγ : monopoleBundle.IsZeroForm γ := ⟨fun _ => contDiffOn_const,
    fun _ x hx => absurd (mem_univ x) hx, fun _ _ => star_generator,
    fun _ _ _ _ _ _ _ _ => generator_rotation _⟩
  have h0 : monopoleBundle.IsOneForm 0 := ⟨fun _ _ => contDiffOn_const, fun _ _ _ => rfl,
    fun _ _ _ => star_zero_end.trans neg_zero.symm, fun _ _ _ _ _ _ _ _ μ => by
      simp [smul_zero_end]⟩
  have hr : ∀ i μ, raised metric (0 : FrameOneForm atlas) i μ = fun _ => 0 := fun i μ => by
    funext y
    simp [raised, smul_zero_end]
  have e := h (γ, 0) hγ h0 fun i x _ => ⟨?_, funext fun μ => ?_⟩
  · have := congrArg (fun u : FramePair atlas => u.1 (true, true) 0
      (EuclideanSpace.single 1 1) 2) e
    simp [γ, generator, ofMatrix_apply] at this
    exact one_ne_zero this
  · simp [extendedHessian, covAdjoint, hr, pderiv]
  · simp [extendedHessian, starTwo, covCurl, covDeriv, Perturbation.gradientDeriv,
      gradient_nil_eq, γ, monopole, monopoleForm, pderiv, smul_mul_end3, mul_smul_end3]

end GaugeAnalysis.WebProductSphere

end
