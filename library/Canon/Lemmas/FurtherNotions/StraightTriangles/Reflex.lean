/-
A holomorphic triangle of index one on the torus.
-/
import Canon.Lemmas.FloerTheory.TriangleStepTests.FingerTriangle.Points
import Canon.Lemmas.FloerAnalysis.Triangle.QuarterDisc
import Canon.Lemmas.FurtherNotions.StraightTriangles.Corners

/-!
# A triangle with a reflex corner

On the torus two straight circles through the origin and the image of the unit circle of the plane
cross pairwise without a common point.  The cube of the conformal map of the disc onto a quarter of
the unit disc is a holomorphic triangle between them.  It covers three of the four quarters, so its
corner at the origin is three right angles wide, and its class has index one.

## Main definitions and results

* `FurtherNotions.StraightTriangles.roundCurve`: the third circle.
* `FurtherNotions.StraightTriangles.exists_reflexTriangle`: the triangle.
* `FurtherNotions.StraightTriangles.isTriangleIndex_one`: its index.
-/

open scoped Manifold ContDiff Real
open Set Metric Complex HeegaardFloer HeegaardFloer.AngleTorus HeegaardFloer.CurveFamily
open FloerAnalysis FloerAnalysis.ScaledTriangle FloerAnalysis.TorusTriple
open FloerAnalysis.TriangleModel
open FloerTheory.FingerTriangle (contMDiff_proj)
open FloerAnalysis.QuarterDisc (fromDisc)
open HeegaardFloer.ClassMaslov (turn)
open FurtherProofs.NeckTriangles (isImmersedChart_proj planeChart chartVelocity_eq_of_lift)

noncomputable section

namespace FurtherNotions.StraightTriangles

/-- The unit circle of the plane, on the torus. -/
def roundCurve (_ : Fin 1) (s : Circle) : AngleTorus := proj (s : ℂ)

/-- The circle from a given point on. -/
theorem roundCurve_mul_exp (k : Fin 1) (s : Circle) (θ : ℝ) :
    roundCurve k (s * Circle.exp θ) = proj (s * exp (θ * I)) := by
  rw [roundCurve, Circle.coe_mul, Circle.coe_exp]

/-- The derivative of a rotation. -/
theorem hasDerivAt_rotate (s : Circle) :
    HasDerivAt (fun θ : ℝ => (s : ℂ) * exp (θ * I)) (s * I) 0 := by
  have h := ((ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const I).cexp.const_mul (s : ℂ)
  simpa using h

/-- The velocity of the circle. -/
theorem velocity_roundCurve (k : Fin 1) (s : Circle) : velocity (roundCurve k) s = s * I :=
  deriv_chartAt_of_eq_proj (roundCurve_mul_exp k s) (hasDerivAt_rotate s)

/-- The circle is smooth. -/
theorem contMDiff_roundCurve (k : Fin 1) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => roundCurve k (Circle.exp θ) :=
  contMDiff_of_eq_proj (φ := fun θ => exp (θ * I)) (fun θ => by rw [roundCurve, Circle.coe_exp])
    (ofRealCLM.contDiff.mul contDiff_const).cexp

/-- Small real numbers are determined by their points of the circle. -/
theorem eq_of_exp_eq {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) (h : Circle.exp x = Circle.exp y) :
    x = y := by
  have hπ := Real.pi_gt_three
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
  have hm0 : m = 0 := by
    have h1 := abs_le.1 hx
    have h2 := abs_le.1 hy
    have h3 : (m : ℝ) < 1 := by nlinarith
    have h4 : (-1 : ℝ) < m := by nlinarith
    have h3' : m < 1 := by exact_mod_cast h3
    have h4' : -1 < m := by exact_mod_cast h4
    omega
  rw [hm, hm0, Int.cast_zero, zero_mul, add_zero]

/-- The coordinates of the points of the unit circle. -/
theorem abs_le_one (s : Circle) : |(s : ℂ).re| ≤ 1 ∧ |(s : ℂ).im| ≤ 1 :=
  ⟨(abs_re_le_norm _).trans (Circle.norm_coe s).le, (abs_im_le_norm _).trans (Circle.norm_coe s).le⟩

/-- The circle is embedded. -/
theorem isCurveFamily_roundCurve : IsCurveFamily roundCurve where
  injective _ s t h := Circle.ext (Complex.ext
    (eq_of_exp_eq (abs_le_one s).1 (abs_le_one t).1 (congrArg Prod.fst h))
    (eq_of_exp_eq (abs_le_one s).2 (abs_le_one t).2 (congrArg Prod.snd h)))
  disjoint i j h := absurd (Subsingleton.elim i j) h
  contMDiff k := (contMDiff_roundCurve k).of_le (by exact_mod_cast le_top)
  velocity_ne_zero k s := by
    rw [velocity_roundCurve]
    exact mul_ne_zero (Circle.coe_ne_zero s) I_ne_zero

/-- Where the unit circle meets the first circle and where it meets the second one. -/
theorem mem_range_iff (k : Fin 1) (s : Circle) :
    (roundCurve k s ∈ range (curve 1) ↔ (s : ℂ).im = 0) ∧
      (roundCurve k s ∈ range (curve 0) ↔ (s : ℂ).re = 0) := by
  have h0 : ∀ {x : ℝ}, |x| ≤ 1 → (Circle.exp x = 1 ↔ x = 0) := fun {x} hx =>
    ⟨fun h => eq_of_exp_eq hx (by simp) (h.trans Circle.exp_zero.symm),
      fun h => h ▸ Circle.exp_zero⟩
  exact ⟨(proj_mem_range_curve _ 1).trans (h0 (abs_le_one s).2),
    (proj_mem_range_curve _ 0).trans (h0 (abs_le_one s).1)⟩

/-- It crosses the two straight circles. -/
theorem crosses_roundCurve : Crosses curveA roundCurve ∧ Crosses curveB roundCurve := by
  refine ⟨fun i j s t h => ?_, fun i j s t h => ?_⟩
  · have him := (mem_range_iff j t).1.1 ⟨s, h⟩
    have hn := Circle.normSq_coe t
    rw [velocity_roundCurve, show velocity (curveA i) s = 1 from velocity_curve 1 s]
    simp [normSq_apply, him] at hn ⊢
    exact fun h => by simp [h] at hn
  · have hre := (mem_range_iff j t).2.1 ⟨s, h⟩
    have hn := Circle.normSq_coe t
    rw [velocity_roundCurve, show velocity (curveB i) s = I from velocity_curve 0 s]
    simp [normSq_apply, hre] at hn ⊢
    exact fun h => by simp [h] at hn

/-- The three circles have no common point. -/
theorem no_common_point (i j k : Fin 1) :
    range (curveA i) ∩ range (curveB j) ∩ range (roundCurve k) = ∅ := by
  refine eq_empty_of_forall_notMem ?_
  rintro _ ⟨⟨h1, h2⟩, s, rfl⟩
  have hn := Circle.normSq_coe s
  rw [normSq_apply, (mem_range_iff k s).1.1 h1, (mem_range_iff k s).2.1 h2] at hn
  simp at hn

/-- The cube of the conformal map of the disc onto the quarter of the unit disc: it wraps the disc
onto three quarters of the unit disc. -/
def threeQuarters (z : ℂ) : ℂ := fromDisc z ^ 3

/-- The map is continuous up to the boundary. -/
theorem continuousOn_threeQuarters : ContinuousOn threeQuarters (closedBall 0 1) :=
  QuarterDisc.continuousOn_fromDisc.pow 3

/-- The edges of the triangle. -/
theorem mem_edges {z : ℂ} (hz : ‖z‖ = 1) :
    (0 ≤ z.re → (threeQuarters z).im = 0) ∧ (z.re ≤ 0 → z.im ≤ 0 → (threeQuarters z).re = 0) ∧
      (z.re ≤ 0 → 0 ≤ z.im → ‖threeQuarters z‖ = 1) := by
  obtain ⟨h1, h2, h3⟩ := QuarterDisc.fromDisc_mem_arcs hz
  refine ⟨fun h => ?_, fun h hi => ?_, fun h hi => ?_⟩
  · simp [threeQuarters, pow_succ, (h1 h).1]
  · simp [threeQuarters, pow_succ, (h2 h hi).1]
  · rw [threeQuarters, norm_pow, (h3 h hi).1, one_pow]

/-- **A holomorphic triangle** between the three circles. -/
theorem exists_reflexTriangle :
    ∃ u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace AngleTorus 1),
      (∀ z, u z = SymmetricProductSpace.mk fun _ => proj (threeQuarters z)) ∧
      IsWhitneyTriangle (torus (range ∘ curveA)) (torus (range ∘ curveB))
        (torus (range ∘ roundCurve)) (torusPt 0) (torusPt (-I)) (torusPt 1) u ∧
      IsHolomorphicDisk 𝓘(ℝ, Fin 1 → ℂ) StandardDisk.smulI u := by
  obtain ⟨u, hu, hol⟩ := exists_productDisc (S := AngleTorus)
    (Ψ := fun _ : Fin 1 => fun z => proj (threeQuarters z))
    (fun _ => continuous_proj.comp_continuousOn continuousOn_threeQuarters)
    fun _ z hz => ((contMDiff_proj (threeQuarters z)).mdifferentiableAt (by simp)).comp z
      (mdifferentiableAt_iff_differentiableAt.2
        ((QuarterDisc.differentiableAt_fromDisc hz).pow 3))
  obtain ⟨h0, hI, h1⟩ := QuarterDisc.fromDisc_vertices
  refine ⟨u, hu, ⟨fun z hz => ?_, fun z hz => ?_, fun z hz => ?_, fun z hz h => ?_,
    fun z hz h hi => ?_, fun z hz h hi => ?_⟩, hol⟩
  · rw [hu, hz, threeQuarters, h0, zero_pow three_ne_zero]; rfl
  · rw [hu, hz, threeQuarters, hI, show (I : ℂ) ^ 3 = -I by rw [pow_succ, I_sq]; ring]; rfl
  · rw [hu, hz, threeQuarters, h1, one_pow]; rfl
  · rw [hu]
    exact ⟨_, fun _ => (proj_mem_range_curve _ 1).2
      ((congrArg Circle.exp ((mem_edges hz).1 h)).trans Circle.exp_zero), rfl⟩
  · rw [hu]
    exact ⟨_, fun _ => (proj_mem_range_curve _ 0).2
      ((congrArg Circle.exp ((mem_edges hz).2.1 h hi)).trans Circle.exp_zero), rfl⟩
  · rw [hu]
    exact ⟨_, fun _ => ⟨⟨_, mem_sphere_zero_iff_norm.2 ((mem_edges hz).2.2 h hi)⟩, rfl⟩, rfl⟩

/-- **The index of the triangle** is one. -/
theorem isTriangleIndex_one {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace AngleTorus 1)}
    (hu : ∀ z, u z = SymmetricProductSpace.mk fun _ => proj (threeQuarters z))
    (hW : IsWhitneyTriangle (torus (range ∘ curveA)) (torus (range ∘ curveB))
        (torus (range ∘ roundCurve)) (torusPt 0) (torusPt (-I)) (torusPt 1) u) :
    IsTriangleIndex (range ∘ curveA) (range ∘ curveB) (range ∘ roundCurve)
      (Quot.mk _ ⟨u, hW⟩ : TriangleClass (torus (range ∘ curveA)) (torus (range ∘ curveB))
        (torus (range ∘ roundCurve)) (torusPt 0) (torusPt (-I)) (torusPt 1)) 1 := by
  have hπ := Real.pi_pos
  have hn : ∀ t : ℝ, ‖exp (t * I)‖ = 1 := norm_exp_ofReal_mul_I
  have hball : ∀ t : ℝ, exp (t * I) ∈ closedBall (0 : ℂ) 1 := fun t =>
    mem_closedBall_zero_iff.2 (hn t).le
  set A : ℝ → ℝ := fun t => (fromDisc (exp (t * I))).arg with hA
  have hround : ∀ t ∈ Icc (π / 2) π, ‖fromDisc (exp (t * I))‖ = 1 := fun t ht =>
    ((QuarterDisc.fromDisc_mem_arcs (hn t)).2.2 (by
      rw [exp_ofReal_mul_I_re]
      exact Real.cos_nonpos_of_pi_div_two_le_of_le ht.1 (by linarith [ht.2])) (by
      rw [exp_ofReal_mul_I_im]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1]) ht.2)).1
  have hAc : ContinuousOn A (Icc (π / 2) π) := fun t ht => by
    refine (continuousAt_arg ?_).comp_continuousWithinAt
      (f := fun t : ℝ => fromDisc (exp (t * I))) ((QuarterDisc.continuousOn_fromDisc.comp_continuous
        (by fun_prop) hball).continuousWithinAt)
    obtain ⟨-, hre, him⟩ := (QuarterDisc.fromDisc_mem (hball t)).1
    have h := hround t ht
    refine hre.lt_or_eq.imp id fun e => fun e' => ?_
    rw [show fromDisc (exp (t * I)) = 0 from Complex.ext e.symm e', norm_zero] at h
    exact zero_ne_one h
  have hσ : ∀ t ∈ Icc (π / 2) π, (Circle.exp (3 * A t) : ℂ) = threeQuarters (exp (t * I)) := by
    intro t ht
    have h := norm_mul_exp_arg_mul_I (fromDisc (exp (t * I)))
    rw [hround t ht, ofReal_one, one_mul] at h
    rw [threeQuarters, ← h, Circle.coe_exp, ← exp_nat_mul]
    push_cast
    congr 1
    ring
  have hA0 : A (π / 2) = 0 := by
    show (fromDisc (exp ((π / 2 : ℝ) * I))).arg = 0
    rw [ofReal_div, ofReal_ofNat, exp_pi_div_two_mul_I, QuarterDisc.fromDisc_vertices.2.2, arg_one]
  have hA1 : A π = π / 2 := by
    show (fromDisc (exp (π * I))).arg = π / 2
    rw [exp_pi_mul_I, QuarterDisc.fromDisc_vertices.2.1, arg_I]
  have ha : ∀ t ∈ Icc (-(π / 2)) (π / 2), curve 1 (Circle.exp (threeQuarters (exp (t * I))).re) =
      proj (threeQuarters (exp (t * I))) := fun t ht => Prod.ext rfl (by
    show (1 : Circle) = Circle.exp _
    rw [(mem_edges (hn t)).1 (by
      rw [exp_ofReal_mul_I_re]; exact Real.cos_nonneg_of_mem_Icc ht), Circle.exp_zero])
  have hb : ∀ t ∈ Icc π (3 * π / 2), curve 0 (Circle.exp (threeQuarters (exp (t * I))).im) =
      proj (threeQuarters (exp (t * I))) := fun t ht => Prod.ext (by
    show (1 : Circle) = Circle.exp _
    rw [(mem_edges (hn t)).2.1 (by
      rw [exp_ofReal_mul_I_re]
      exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith [ht.1]) (by linarith [ht.2])) (by
      rw [exp_ofReal_mul_I_im, ← neg_nonneg, ← Real.sin_sub_pi]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1]) (by linarith [ht.2])),
      Circle.exp_zero]) rfl
  have hc : ∀ (k : Fin 1), ∀ t ∈ Icc (π / 2) π, turn (chartVelocity
      (planeChart (threeQuarters (exp (t * I)))) (roundCurve k) (Circle.exp (3 * A t))) =
        exp ((2 * (3 * A t + π / 2) : ℝ) * I) := fun k t ht => by
    rw [chartVelocity_eq_of_lift isImmersedChart_proj (hasDerivAt_rotate (Circle.exp (3 * A t)))
      (by simpa using hσ t ht) (mem_univ _) (roundCurve_mul_exp k _), turn, norm_mul,
      Circle.norm_coe, norm_I, mul_one, ofReal_one, div_one, mul_pow, Circle.coe_exp, ← exp_nat_mul,
      I_sq, ← exp_pi_mul_I, ← exp_add]
    congr 1
    push_cast
    ring
  have hext : ∀ z ∈ closedBall (0 : ℂ) 1, diskExtension u z =
      SymmetricProductSpace.mk fun _ => proj (threeQuarters z) := fun z hz =>
    (dif_pos hz).trans (hu _)
  obtain ⟨Ψ, ϑa, ϑb, ϑc, Θx, Θy, Θv, k1, k2, k3, k4, k5, k6, k7, k8⟩ :=
    exists_turns_product (d := 1) (φ := fun z _ => planeChart (threeQuarters z))
      (P := fun z _ => proj (threeQuarters z)) (u := u) (a := curveA) (b := curveB)
      (c := roundCurve)
      (σa := fun t _ => Circle.exp (threeQuarters (exp (t * I))).re)
      (σb := fun t _ => Circle.exp (threeQuarters (exp (t * I))).im)
      (σc := fun t _ => Circle.exp (3 * A t))
      (La := fun _ _ => 0) (Lb := fun _ _ => π / 2) (Lc := fun t _ => 3 * A t + π / 2)
      (mx := fun _ => 0) (my := fun _ => -1) (mv := fun _ => 0)
      (fun _ => continuous_proj.comp_continuousOn continuousOn_threeQuarters) hext
      (fun z _ _ => isImmersedChart_proj.mem_maximalAtlas _ (mem_univ _))
      (fun z _ _ => (isImmersedChart_proj.mem_source (mem_univ _)).1)
      (fun z hz => Filter.eventually_all.2 fun _ =>
        isImmersedChart_proj.eventually_chart_eq (continuousOn_threeQuarters z hz)
          (mapsTo_univ _ _) hz)
      (fun z _ => Function.injective_of_subsingleton _)
      (isCurveFamily_curves 1) (isCurveFamily_curves 0) isCurveFamily_roundCurve 1 1 1
      (fun t ht _ => ha t ht) (fun t ht _ => congrArg proj (hσ t ht)) (fun t ht _ => hb t ht)
      (fun _ => continuousOn_const) (fun _ => (continuousOn_const.mul hAc).add continuousOn_const)
      (fun _ => continuousOn_const) 
      (fun t ht _ => (congrArg turn (chartVelocity_planeChart 1 (ha t ht))).trans (by simp [turn]))
      (fun t ht k => hc _ t ht)
      (fun t ht _ => (congrArg turn (chartVelocity_planeChart 0 (hb t ht))).trans (by
        rw [mul_div_cancel₀ _ two_ne_zero, exp_pi_mul_I]
        simp [turn]))
      (fun _ => by constructor <;> simp <;> linarith)
      (fun _ => by rw [hA1]; constructor <;> push_cast <;> linarith)
      (fun _ => by rw [hA0]; constructor <;> push_cast <;> linarith)
  have hcorner : ∀ z : ℂ, ∀ hz : z ∈ closedBall (0 : ℂ) 1, diskExtension u z = u ⟨z, hz⟩ :=
    fun z hz => dif_pos hz
  rw [hcorner _ (by simp), hW.1 _ rfl] at k5
  rw [hcorner _ (by simp), hW.2.1 _ rfl] at k6
  rw [hcorner _ (by simp), hW.2.2.1 _ rfl] at k7
  exact ⟨u, hW, rfl, Ψ, ϑa, ϑb, ϑc, Θx, Θy, Θv, k1, k2, k3, k4, k5, k6, k7, k8 ▸ by simp⟩

end FurtherNotions.StraightTriangles
