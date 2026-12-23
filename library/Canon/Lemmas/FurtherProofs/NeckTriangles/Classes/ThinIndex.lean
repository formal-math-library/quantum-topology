/-
The index of the triangles of a thin triple.
-/
import Canon.FloerAnalysis.Triangle
import Canon.Lemmas.FloerAnalysis.HS.ImmersedChart
import Canon.Lemmas.FloerAnalysis.HS.PairData
import Canon.Lemmas.FloerAnalysis.HS.ProductTriangleIndex
import Canon.Lemmas.FloerAnalysis.TRI.PolygonTurns
import Canon.Lemmas.Manifold.FiniteSetChart
import Canon.Lemmas.FurtherProofs.NeckTriangles.DiscLift
import Canon.Lemmas.FurtherProofs.NeckTriangles.TorusDiagram

/-!
# The index of the triangles of a thin triple

The projection of the plane onto the torus of two angles has charts inverse to it, in which a curve
has the velocity of its lift.  So along a triangle of a thin triple with a lift to the plane the
directions of the three circles are those of the real line, of the graph and of the imaginary line,
and the index is zero when the graph rises at the first corner and `-1` when it falls there.

## Main definitions

* `FurtherProofs.NeckTriangles.planeChart`: the charts.

## Main results

* `FurtherProofs.NeckTriangles.isImmersedChart_proj`: they are inverse to the projection.
* `FurtherProofs.NeckTriangles.exists_thinTurns`: the directions of the edges.
* `FurtherProofs.NeckTriangles.isTriangleIndex_of_hasThinEdges`: the index.
-/

open Set Metric Filter Topology HeegaardFloer HeegaardFloer.ClassMaslov HeegaardFloer.ModelDisk
  FloerAnalysis
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.NeckTriangles

open FloerAnalysis.Stab FloerAnalysis.OneHandle AngleTorus

/-- The chart of the torus about the image of `w` that is inverse to the projection. -/
def planeChart (w : ℂ) : OpenPartialHomeomorph AngleTorus ℂ :=
  AngleTorus.chart (proj w) ≫ₕ (Homeomorph.addRight w).toOpenPartialHomeomorph

/-- **The charts are inverse to the projection.** -/
theorem isImmersedChart_proj : IsImmersedChart proj univ planeChart where
  isOpen := isOpen_univ
  mem_maximalAtlas w _ := StructureGroupoid.trans_mem_maximalAtlas
    (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) (proj w))
    (addRight_mem_contDiffGroupoid ω w)
  mem_target w _ := by
    refine ⟨trivial, ?_⟩
    show w + -w ∈ (AngleTorus.chart (proj w)).target
    have h : AngleTorus.chart (proj w) (proj w) = 0 := by
      simp [AngleTorus.chart_apply, AngleTorus.angleChart_apply]
    rw [add_neg_cancel, ← h]
    exact (AngleTorus.chart (proj w)).map_source (_root_.mem_chart_source ℂ (proj w))
  eqOn w _ z _ := by
    show (AngleTorus.chart (proj w)).symm (z + -w) = proj z
    rw [AngleTorus.chart_symm_apply]
    show AngleTorus.mk (Circle.exp w.re * Circle.exp (z + -w).re)
      (Circle.exp w.im * Circle.exp (z + -w).im) = _
    rw [← Circle.exp_add, ← Circle.exp_add]
    simp [proj]

/-- In a chart of an immersed domain a curve has the velocity of its lift. -/
theorem chartVelocity_eq_of_lift {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {p : ℂ → S}
    {O : Set ℂ} {χ : ℂ → OpenPartialHomeomorph S ℂ} (hp : IsImmersedChart p O χ) {c : Circle → S}
    {s : Circle} {φ : ℝ → ℂ} {v w : ℂ} (hφ : HasDerivAt φ v 0) (hw : φ 0 = w) (hO : w ∈ O)
    (hc : ∀ θ : ℝ, c (s * Circle.exp θ) = p (φ θ)) : chartVelocity (χ w) c s = v := by
  subst hw
  refine (hφ.congr_of_eventuallyEq ?_).deriv
  filter_upwards [hφ.continuousAt.eventually_mem
    ((χ (φ 0)).open_target.mem_nhds (hp.mem_target _ hO))] with θ hθ
  rw [hc]
  exact (hp.mem_source_of_mem_target hO hθ).2

variable {h : ℝ}

/-- The circles of a thin triple along their lifts, with their velocities. -/
theorem exists_thinTriple_eq_proj (w : ℂ) :
    (w.im = 0 → thinTriple h 0 (Circle.exp w.re) = proj w ∧
      chartVelocity (planeChart w) (thinTriple h 0) (Circle.exp w.re) = 1) ∧
    (w.im = h * thinHeight w.re → thinTriple h 1 (Circle.exp w.re) = proj w ∧
      chartVelocity (planeChart w) (thinTriple h 1) (Circle.exp w.re) =
        1 + ((h * deriv thinHeight w.re : ℝ) : ℂ) * Complex.I) ∧
    (w.re = 0 → thinTriple h 2 (Circle.exp w.im) = proj w ∧
      chartVelocity (planeChart w) (thinTriple h 2) (Circle.exp w.im) = Complex.I) := by
  have key : ∀ {c : Circle → AngleTorus} {s : Circle} {φ : ℝ → ℂ} {v : ℂ}, HasDerivAt φ v 0 →
      φ 0 = w → (∀ θ : ℝ, c (s * Circle.exp θ) = proj (φ θ)) →
        c s = proj w ∧ chartVelocity (planeChart w) c s = v := fun hφ hw hc =>
    ⟨by simpa [hw] using hc 0, chartVelocity_eq_of_lift isImmersedChart_proj hφ hw (mem_univ _) hc⟩
  refine ⟨fun hw => ?_, fun hw => ?_, fun hw => ?_⟩
  · refine key (φ := fun θ => w + θ) ((hasDerivAt_id (0 : ℝ)).ofReal_comp.const_add w) (by simp)
      fun θ => ?_
    rw [← Circle.exp_add]
    exact Prod.ext (by simp [proj, thinTriple, torusLower, AngleTorus.mk])
      (by simp [proj, thinTriple, torusLower, AngleTorus.mk, hw])
  · refine key (hasDerivAt_thinGraph h w.re) ?_ fun θ => ?_
    · rw [add_zero, ← hw, Complex.re_add_im]
    · rw [← Circle.exp_add]
      exact thinLower_exp h _
  · refine key (φ := fun θ => w + θ * Complex.I)
      ((((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const _).const_add w).congr_deriv (by simp))
      (by simp) fun θ => ?_
    rw [← Circle.exp_add]
    exact Prod.ext (by simp [proj, thinTriple, torusUpper, AngleTorus.mk, hw])
      (by simp [proj, thinTriple, torusUpper, AngleTorus.mk])

/-- Where the cosine vanishes the slope of the height is minus the sine. -/
theorem deriv_thinHeight_eq_neg_sin {θ : ℝ} (hθ : Real.cos θ = 0) :
    deriv thinHeight θ = -Real.sin θ := by
  have hs : Real.sin (θ + π / 2) = 0 := by rwa [Real.sin_add_pi_div_two]
  obtain ⟨j, hj⟩ := Real.sin_eq_zero_iff.1 hs
  have e : deriv thinHeight θ = deriv lensHeight (θ + π / 2) :=
    deriv_comp_add_const (f := lensHeight) (π / 2) θ
  rw [e, ← hj, deriv_lensHeight_int_mul_pi, ← Real.cos_int_mul_pi, hj, Real.cos_add_pi_div_two]

/-- The first corner of a lift is over a zero of the cosine. -/
theorem HasThinEdges.corner (h0 : 0 < h) {F : ℂ → ℂ} (hE : HasThinEdges h F) :
    (F (-Complex.I)).im = 0 ∧ Real.cos (F (-Complex.I)).re = 0 := by
  have him := hE.im_eq_zero (-Complex.I) (by simp) (by simp)
  have h2 := hE.im_eq (-Complex.I) (by simp) (by simp) (by simp)
  rw [him] at h2
  have h3 := (mul_eq_zero.1 h2.symm).resolve_left h0.ne'
  exact ⟨him, by rwa [thinHeight, lensHeight_eq_zero_iff, Real.sin_add_pi_div_two] at h3⟩

/-- **The directions of the edges** of a triangle with a lift: that of the real line, a continuous
angle `L` and that of the imaginary line, with the turns at the corners. -/
theorem exists_thinTurns (h0 : 0 < h) {F : ℂ → ℂ} (hF : ContinuousOn F (closedBall 0 1))
    (hE : HasThinEdges h F) :
    ∃ L : ℝ → ℝ, Continuous L ∧
      (∀ t ∈ Icc (-(π / 2)) (π / 2), ∀ w, w = F (Complex.exp (t * Complex.I)) →
        thinTriple h 0 (Circle.exp w.re) = proj w ∧
        turn (chartVelocity (planeChart w) (thinTriple h 0) (Circle.exp w.re)) =
          Complex.exp ((2 * 0 : ℝ) * Complex.I)) ∧
      (∀ t ∈ Icc (π / 2) π, ∀ w, w = F (Complex.exp (t * Complex.I)) →
        thinTriple h 2 (Circle.exp w.im) = proj w ∧
        turn (chartVelocity (planeChart w) (thinTriple h 2) (Circle.exp w.im)) =
          Complex.exp ((2 * (π / 2) : ℝ) * Complex.I)) ∧
      (∀ t ∈ Icc π (3 * π / 2), ∀ w, w = F (Complex.exp (t * Complex.I)) →
        thinTriple h 1 (Circle.exp w.re) = proj w ∧
        turn (chartVelocity (planeChart w) (thinTriple h 1) (Circle.exp w.re)) =
          Complex.exp ((2 * L t : ℝ) * Complex.I)) ∧
      L (3 * π / 2) - 0 +
        ((if Real.sin (F (-Complex.I)).re = 1 then 1 else 0 : ℤ) : ℝ) * π ∈ Ioo 0 π ∧
      π / 2 - L π + ((0 : ℤ) : ℝ) * π ∈ Ioo 0 π ∧ π / 2 - 0 + ((0 : ℤ) : ℝ) * π ∈ Ioo 0 π := by
  have hπ := Real.pi_pos
  have hb : ∀ t : ℝ, Complex.exp (t * Complex.I) ∈ closedBall (0 : ℂ) 1 := fun t =>
    mem_closedBall_zero_iff.2 (Complex.norm_exp_ofReal_mul_I t).le
  have hFc : Continuous fun t : ℝ => F (Complex.exp (t * Complex.I)) :=
    hF.comp_continuous (by fun_prop) hb
  have hslit : ∀ r : ℝ, 1 + (r : ℂ) * Complex.I ∈ Complex.slitPlane := fun r => Or.inl (by simp)
  -- the direction of the thin circle
  set L : ℝ → ℝ := fun t => (1 + ((h * deriv thinHeight (F (Complex.exp (t * Complex.I))).re : ℝ) :
    ℂ) * Complex.I).arg with hL
  have hLc : Continuous L := by
    refine continuous_iff_continuousAt.2 fun t => (Complex.continuousAt_arg (hslit _)).comp
      (f := fun t : ℝ => 1 + ((h * deriv thinHeight (F (Complex.exp (t * Complex.I))).re : ℝ) : ℂ) *
        Complex.I) (Continuous.continuousAt ?_)
    have := (contDiff_thinHeight.continuous_deriv (by simp)).comp (Complex.continuous_re.comp hFc)
    exact continuous_const.add ((Complex.continuous_ofReal.comp (continuous_const.mul this)).mul
      continuous_const)
  have hangle : ∀ t, L t ∈ Ioo (-(π / 2)) (π / 2) := fun t =>
    abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl (by simp)))
  -- the edges
  have hcos : ∀ t ∈ Icc (π / 2) (3 * π / 2), (Complex.exp (t * Complex.I)).re ≤ 0 := fun t ht => by
    rw [Complex.exp_ofReal_mul_I_re]
    exact Real.cos_nonpos_of_pi_div_two_le_of_le ht.1 (by linarith [ht.2])
  have hn : ∀ t : ℝ, ‖Complex.exp (t * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I
  refine ⟨L, hLc, fun t ht w hw => ?_, fun t ht w hw => ?_, fun t ht w hw => ?_, ?_, ?_, ?_⟩
  · obtain ⟨e₁, e₂⟩ := (exists_thinTriple_eq_proj (h := h) w).1 (hw ▸ hE.im_eq_zero _ (hn t) (by
      rw [Complex.exp_ofReal_mul_I_re]; exact Real.cos_nonneg_of_mem_Icc ht))
    exact ⟨e₁, by rw [e₂, Polygon.turn_eq_exp_arg one_ne_zero, Complex.arg_one]⟩
  · obtain ⟨e₁, e₂⟩ := (exists_thinTriple_eq_proj (h := h) w).2.2 (hw ▸ hE.re_eq_zero _ (hn t)
      (hcos t ⟨ht.1, by linarith [ht.2]⟩) (by
        rw [Complex.exp_ofReal_mul_I_im]
        exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1]) ht.2))
    exact ⟨e₁, by rw [e₂, Polygon.turn_eq_exp_arg Complex.I_ne_zero, Complex.arg_I]⟩
  · subst hw
    obtain ⟨e₁, e₂⟩ := (exists_thinTriple_eq_proj (h := h) _).2.1 (hE.im_eq _ (hn t)
      (hcos t ⟨by linarith [ht.1], ht.2⟩) (by
        rw [Complex.exp_ofReal_mul_I_im, show t = t - 2 * π + 2 * π by ring, Real.sin_add_two_pi]
        exact Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [ht.2]) (by linarith [ht.1])))
    exact ⟨e₁, by rw [e₂, Polygon.turn_eq_exp_arg (Complex.slitPlane_ne_zero (hslit _))]⟩
  · have hcos0 := (hE.corner h0).2
    have hL3 : L (3 * π / 2) =
        (1 + ((h * -Real.sin (F (-Complex.I)).re : ℝ) : ℂ) * Complex.I).arg := by
      rw [hL, ← deriv_thinHeight_eq_neg_sin hcos0]
      simp only [exp_three_pi_div_two_mul_I]
    have hlt := hangle (3 * π / 2)
    rw [sub_zero]
    split_ifs with hs
    · have hneg : L (3 * π / 2) < 0 := by
        rw [hL3, hs]
        exact Complex.arg_neg_iff.2 (by simpa using h0)
      rw [Int.cast_one, one_mul]
      exact ⟨by linarith [hlt.1], by linarith⟩
    · have hs' : Real.sin (F (-Complex.I)).re = -1 := by
        have := Real.sin_sq_add_cos_sq (F (-Complex.I)).re
        rw [hcos0, zero_pow two_ne_zero, add_zero, sq_eq_one_iff] at this
        exact this.resolve_left hs
      have hpos : 0 < L (3 * π / 2) := by
        rw [hL3, hs', neg_neg]
        refine lt_of_le_of_ne (Complex.arg_nonneg_iff.2 (by simpa using h0.le)) fun e => h0.ne' ?_
        simpa using (Complex.arg_eq_zero_iff.1 e.symm).2
      rw [Int.cast_zero, zero_mul, add_zero]
      exact ⟨hpos, by linarith [hlt.2]⟩
  · rw [Int.cast_zero, zero_mul, add_zero]
    exact ⟨by linarith [(hangle π).2], by linarith [(hangle π).1]⟩
  · rw [Int.cast_zero, zero_mul, add_zero, sub_zero]
    exact ⟨by linarith, by linarith⟩

/-- **The index of a triangle with a lift** is zero when the thin circle rises at the first corner,
over an angle of sine `-1`, and `-1` when it falls there. -/
theorem isTriangleIndex_of_hasThinEdges (h0 : 0 < h) (h1 : h ≤ 1) {F : ℂ → ℂ}
    (hF : ContinuousOn F (closedBall 0 1)) (hE : HasThinEdges h F)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace AngleTorus 1)}
    (hu : ∀ z ∈ closedBall (0 : ℂ) 1,
      diskExtension u z = SymmetricProductSpace.mk fun _ => proj (F z))
    {x y v : SymmetricProductSpace AngleTorus 1}
    (hW : IsWhitneyTriangle (torus fun _ => range (thinTriple h 0))
      (torus fun _ => range (thinTriple h 1)) (torus fun _ => range (thinTriple h 2)) x y v u) :
    IsTriangleIndex (fun _ => range (thinTriple h 0)) (fun _ => range (thinTriple h 1))
      (fun _ => range (thinTriple h 2)) (Quot.mk _ ⟨u, hW⟩)
      (if Real.sin (F (-Complex.I)).re = 1 then -1 else 0) := by
  have hfam := (torusMultiDiagram (n := 3) (by norm_num) (isTorusSystem_thinTriple h0.ne'
    (abs_le.2 ⟨by linarith, h1⟩))).isCurveFamily_curve
  obtain ⟨L, hLc, ha, hc, hb, hx, hy, hv⟩ := exists_thinTurns h0 hF hE
  obtain ⟨Ψ, ϑa, ϑb, ϑc, Θx, Θy, Θv, k1, k2, k3, k4, k5, k6, k7, k8⟩ :=
    exists_turns_product (d := 1) (φ := fun z _ => planeChart (F z)) (P := fun z _ => proj (F z))
      (u := u) (a := fun _ => thinTriple h 0) (b := fun _ => thinTriple h 1)
      (c := fun _ => thinTriple h 2)
      (σa := fun t _ => Circle.exp (F (Complex.exp (t * Complex.I))).re)
      (σb := fun t _ => Circle.exp (F (Complex.exp (t * Complex.I))).re)
      (σc := fun t _ => Circle.exp (F (Complex.exp (t * Complex.I))).im)
      (La := fun _ _ => 0) (Lb := fun t _ => L t) (Lc := fun _ _ => π / 2)
      (my := fun _ => 0) (mv := fun _ => 0)
      (fun _ => continuous_proj.comp_continuousOn hF) hu
      (fun z _ _ => isImmersedChart_proj.mem_maximalAtlas _ (mem_univ _))
      (fun z _ _ => (isImmersedChart_proj.mem_source (mem_univ _)).1)
      (fun z hz => Filter.eventually_all.2 fun _ =>
        isImmersedChart_proj.eventually_chart_eq (hF z hz) (mapsTo_univ _ _) hz)
      (fun z _ => Function.injective_of_subsingleton _)
      (hfam 0) (hfam 1) (hfam 2) 1 1 1 (fun t ht _ => (ha t ht _ rfl).1)
      (fun t ht _ => (hc t ht _ rfl).1) (fun t ht _ => (hb t ht _ rfl).1)
      (fun _ => continuousOn_const) (fun _ => continuousOn_const) (fun _ => hLc.continuousOn)
      (fun t ht _ => (ha t ht _ rfl).2) (fun t ht _ => (hc t ht _ rfl).2)
      (fun t ht _ => (hb t ht _ rfl).2) (fun _ => hx) (fun _ => hy) (fun _ => hv)
  have hcorner : ∀ z : ℂ, ∀ hz : z ∈ closedBall (0 : ℂ) 1, diskExtension u z = u ⟨z, hz⟩ :=
    fun z hz => dif_pos hz
  rw [hcorner _ (by simp), hW.1 _ rfl] at k5
  rw [hcorner _ (by simp), hW.2.1 _ rfl] at k6
  rw [hcorner _ (by simp), hW.2.2.1 _ rfl] at k7
  refine ⟨u, hW, rfl, Ψ, ϑa, ϑb, ϑc, Θx, Θy, Θv, k1, k2, k3, k4, k5, k6, k7, k8 ▸ ?_⟩
  split_ifs <;> simp

end FurtherProofs.NeckTriangles

end
