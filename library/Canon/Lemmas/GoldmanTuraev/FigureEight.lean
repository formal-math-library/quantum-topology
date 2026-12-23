/-
A figure eight with a hole in its right lobe.
-/
import Canon.GoldmanTuraev.PlanarSurface
import Canon.Lemmas.Goldman.Loops.FreeClass
import Canon.Lemmas.Goldman.Torus.Orientation
import Canon.Lemmas.Manifold.CircleVelocity
import Canon.Lemmas.Topology.CircleClass
import Canon.Topology.Surface.Curve.GoldmanBracket
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The figure eight

The curve `z ↦ (im z, im z · re z)` in a disc with one hole in its right lobe.  It is a generic
immersion with one crossing, at the parameters `1` and `-1`; there the velocities `(1, 1)` and
`(-1, 1)` form a positive basis.  The lobe that starts at `1` runs clockwise around the hole, the
other lobe is null homotopic.  A concentric round circle avoids the figure eight.
-/

open scoped Manifold ContDiff unitInterval
open Real Metric

noncomputable section

namespace GoldmanTuraev.FigureEight

open PlanarSurface

/-- The closed disc of radius `2` with the hole of centre `(7/10, 0)` and radius `1/10`, based at
`(-2, 0)`. -/
def surface : PlanarSurface 1 where
  centre := 0
  radius := 2
  holeCentre _ := !₂[7 / 10, 0]
  holeRadius _ := 1 / 10
  baseAngle := π
  radius_pos := two_pos
  holeRadius_pos _ := by norm_num
  subset_ball _ := closedBall_subset_ball' (by
    have h : dist (!₂[7 / 10, 0] : EuclideanSpace ℝ (Fin 2)) 0 = 7 / 10 := by
      rw [dist_zero_right, EuclideanSpace.norm_eq]
      simp [Fin.sum_univ_two, Real.sqrt_sq_eq_abs]
      norm_num
    rw [h]
    norm_num)
  disjoint i j h := absurd (Subsingleton.elim i j) h

/-- The distance of two points of the plane, squared. -/
theorem dist_sq (a b c d : ℝ) :
    dist (!₂[a, b] : EuclideanSpace ℝ (Fin 2)) !₂[c, d] ^ 2 = (a - c) ^ 2 + (b - d) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp [Real.dist_eq, sq_abs]

/-- Membership of the surface in coordinates. -/
theorem mem_carrier {a b : ℝ} :
    (!₂[a, b] : EuclideanSpace ℝ (Fin 2)) ∈ surface.carrier ↔
      a ^ 2 + b ^ 2 ≤ 4 ∧ (1 / 10) ^ 2 ≤ (a - 7 / 10) ^ 2 + b ^ 2 := by
  have h0 : (0 : EuclideanSpace ℝ (Fin 2)) = !₂[0, 0] := by ext i; fin_cases i <;> rfl
  have h1 := dist_sq a b 0 0
  have h2 := dist_sq a b (7 / 10) 0
  simp only [sub_zero] at h1 h2
  simp only [carrier, surface, Set.iUnion_const, Set.mem_sdiff, mem_closedBall, mem_ball, not_lt, h0]
  rw [← h1, ← h2]
  constructor
  · rintro ⟨ha, hb⟩
    exact ⟨(pow_le_pow_left₀ dist_nonneg ha 2).trans (by norm_num),
      pow_le_pow_left₀ (by norm_num) hb 2⟩
  · rintro ⟨ha, hb⟩
    exact ⟨(pow_le_pow_iff_left₀ dist_nonneg two_pos.le two_ne_zero).1 (ha.trans (by norm_num)),
      (pow_le_pow_iff_left₀ (by norm_num) dist_nonneg two_ne_zero).1 hb⟩

/-- Membership of the interior in coordinates. -/
theorem mem_openPart {a b : ℝ} :
    (!₂[a, b] : EuclideanSpace ℝ (Fin 2)) ∈ surface.openPart ↔
      a ^ 2 + b ^ 2 < 4 ∧ (1 / 10) ^ 2 < (a - 7 / 10) ^ 2 + b ^ 2 := by
  have h0 : (0 : EuclideanSpace ℝ (Fin 2)) = !₂[0, 0] := by ext i; fin_cases i <;> rfl
  have h1 := dist_sq a b 0 0
  have h2 := dist_sq a b (7 / 10) 0
  simp only [sub_zero] at h1 h2
  show _ ∈ ball _ _ \ ⋃ i, closedBall _ _ ↔ _
  simp only [surface, Set.iUnion_const, Set.mem_sdiff, mem_closedBall, mem_ball, not_le, h0]
  rw [← h1, ← h2]
  constructor
  · rintro ⟨ha, hb⟩
    exact ⟨(pow_lt_pow_left₀ ha dist_nonneg two_ne_zero).trans_le (by norm_num),
      pow_lt_pow_left₀ hb (by norm_num) two_ne_zero⟩
  · rintro ⟨ha, hb⟩
    exact ⟨(pow_lt_pow_iff_left₀ dist_nonneg two_pos.le two_ne_zero).1 (ha.trans_le (by norm_num)),
      (pow_lt_pow_iff_left₀ (by norm_num) dist_nonneg two_ne_zero).1 hb⟩

/-- The inclusion of the circle in the complex plane is smooth. -/
theorem contMDiff_coe : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (fun z : Circle => (z : ℂ)) :=
  haveI := Fact.mk Complex.finrank_real_complex
  contMDiff_coe_sphere

/-- A smooth curve of the plane with values in an open set is a smooth curve of the open set. -/
theorem contMDiff_corestrict {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 2))}
    {f : Circle → U} (h : ContMDiff (𝓡 1) (𝓡 2) ∞ fun z => (f z : EuclideanSpace ℝ (Fin 2))) :
    ContMDiff (𝓡 1) (𝓡 2) ∞ f := fun z => by
  have hc : Continuous f := Continuous.subtype_mk h.continuous fun z => (f z).2
  exact contMDiffAt_iff.2 ⟨hc.continuousAt, (contMDiffAt_iff.1 (h z)).2⟩

/-- The real part of a point of the circle given by its angle. -/
theorem exp_re (a : ℝ) : (Circle.exp a : ℂ).re = cos a := by
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]

/-- The imaginary part of a point of the circle given by its angle. -/
theorem exp_im (a : ℝ) : (Circle.exp a : ℂ).im = sin a := by
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]

/-- The point of the figure eight of a parameter. -/
def point (z : Circle) : EuclideanSpace ℝ (Fin 2) :=
  !₂[(z : ℂ).im, (z : ℂ).im * (z : ℂ).re]

/-- The figure eight lies in the interior. -/
theorem point_mem (z : Circle) : point z ∈ surface.openPart := by
  have h := Circle.normSq_coe z
  rw [Complex.normSq_apply] at h
  rw [point, mem_openPart]
  constructor
  · nlinarith [mul_self_nonneg (z : ℂ).re, mul_self_nonneg (z : ℂ).im]
  · by_contra hle
    push Not at hle
    have h1 : ((z : ℂ).im - 7 / 10) ^ 2 ≤ (1 / 10) ^ 2 := by
      nlinarith [mul_self_nonneg ((z : ℂ).im * (z : ℂ).re)]
    have h2 := abs_le_of_sq_le_sq' h1 (by norm_num)
    have h3 : 36 / 100 ≤ (z : ℂ).re * (z : ℂ).re := by nlinarith
    have h4 : 36 / 100 ≤ (z : ℂ).im * (z : ℂ).im := by nlinarith
    nlinarith [sq_nonneg ((z : ℂ).im - 7 / 10)]

/-- The figure eight as a smooth closed curve in the interior. -/
def eight : C^∞⟮𝓡 1, Circle; 𝓡 2, surface.openPart⟯ :=
  ⟨fun z => ⟨point z, point_mem z⟩, contMDiff_corestrict (by
    have h : ContDiff ℝ ∞ fun w : ℂ => (!₂[w.im, w.im * w.re] : EuclideanSpace ℝ (Fin 2)) := by
      refine contDiff_euclidean.2 fun i => ?_
      fin_cases i
      · exact Complex.imCLM.contDiff
      · exact Complex.imCLM.contDiff.mul Complex.reCLM.contDiff
    exact h.contMDiff.comp contMDiff_coe)⟩

theorem radius_circle_mem (z : Circle) :
    (!₂[3 / 2 * (z : ℂ).re, 3 / 2 * (z : ℂ).im] : EuclideanSpace ℝ (Fin 2)) ∈ surface.openPart := by
  have h := Circle.normSq_coe z
  rw [Complex.normSq_apply] at h
  rw [mem_openPart]
  constructor <;>
    nlinarith [mul_self_nonneg (z : ℂ).im, mul_self_nonneg ((z : ℂ).re - 1)]

/-- The round circle of radius `3/2` around the origin, counterclockwise. -/
def round : C^∞⟮𝓡 1, Circle; 𝓡 2, surface.openPart⟯ :=
  ⟨fun z => ⟨_, radius_circle_mem z⟩, contMDiff_corestrict (by
    have h : ContDiff ℝ ∞
        fun w : ℂ => (!₂[3 / 2 * w.re, 3 / 2 * w.im] : EuclideanSpace ℝ (Fin 2)) := by
      refine contDiff_euclidean.2 fun i => ?_
      fin_cases i
      · exact contDiff_const.mul Complex.reCLM.contDiff
      · exact contDiff_const.mul Complex.imCLM.contDiff
    exact h.contMDiff.comp contMDiff_coe)⟩

/-- The velocity of a curve in the interior is the derivative in the plane. -/
theorem circleVelocity_eq {n : ℕ} {P : PlanarSurface n} {α : C^∞⟮𝓡 1, Circle; 𝓡 2, P.openPart⟯}
    {s : Circle}
    {v : EuclideanSpace ℝ (Fin 2)}
    (h : HasDerivAt (fun u : ℝ => (α (s * Circle.exp u) : EuclideanSpace ℝ (Fin 2))) v 0) :
    Goldman.circleVelocity α s = v := by
  have hd : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 2) (fun u : ℝ => α (s * Circle.exp u)) 0 :=
    (α.contMDiff.comp (contMDiff_const.mul contMDiff_circleExp)).mdifferentiableAt (by simp)
  have e : mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (fun u : ℝ => α (s * Circle.exp u)) 0 =
      fderiv ℝ (fun u : ℝ => (α (s * Circle.exp u) : EuclideanSpace ℝ (Fin 2))) 0 := by
    rw [hd.mfderiv, modelWithCornersSelf_coe, Set.range_id, fderivWithin_univ]
    rfl
  show (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (fun u : ℝ => α (s * Circle.exp u)) 0 :
    ℝ → EuclideanSpace ℝ (Fin 2)) (1 : ℝ) = v
  rw [e]
  exact (congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) => L 1)
    h.hasFDerivAt.fderiv).trans (by simp)

/-- A plane curve given by coordinates has the coordinatewise derivative. -/
theorem hasDerivAt_pair {f g : ℝ → ℝ} {a b : ℝ} {t : ℝ} (hf : HasDerivAt f a t)
    (hg : HasDerivAt g b t) :
    HasDerivAt (fun u => (!₂[f u, g u] : EuclideanSpace ℝ (Fin 2))) !₂[a, b] t := by
  have h : HasDerivAt (fun u => ![f u, g u]) ![a, b] t :=
    hasDerivAt_pi.2 fun i => by fin_cases i <;> assumption
  exact ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 2 => ℝ).symm.toContinuousLinearMap.hasFDerivAt
    ).comp_hasDerivAt t h

/-- The velocity of the figure eight at the parameter of angle `a`. -/
theorem velocity_eight (a : ℝ) :
    Goldman.circleVelocity eight (Circle.exp a) = !₂[cos a, cos a ^ 2 - sin a ^ 2] := by
  refine circleVelocity_eq ?_
  have e : (fun u : ℝ => (eight (Circle.exp a * Circle.exp u) : EuclideanSpace ℝ (Fin 2))) =
      fun u => !₂[sin (a + u), sin (a + u) * cos (a + u)] := by
    funext u
    rw [← Circle.exp_add]
    show point (Circle.exp (a + u)) = _
    rw [point, exp_re, exp_im]
  rw [e]
  have hs : HasDerivAt (fun u => sin (a + u)) (cos a) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add a |>.sin
  have hc : HasDerivAt (fun u => cos (a + u)) (-sin a) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add a |>.cos
  refine hasDerivAt_pair hs ?_
  have h : HasDerivAt (fun u => sin (a + u) * cos (a + u))
      (cos a * cos (a + 0) + sin (a + 0) * -sin a) 0 := hs.mul hc
  rw [add_zero] at h
  exact h.congr_deriv (by ring)

/-- The velocity at the parameter `1`. -/
theorem velocity_one : Goldman.circleVelocity eight 1 = !₂[1, 1] := by
  simpa using velocity_eight 0

/-- The velocity at the parameter `-1`. -/
theorem velocity_neg_one : Goldman.circleVelocity eight (Circle.exp π) = !₂[-1, 1] := by
  simpa using velocity_eight π

/-- The velocity of the round circle at the parameter of angle `a`. -/
theorem velocity_round (a : ℝ) :
    Goldman.circleVelocity round (Circle.exp a) = !₂[-(3 / 2 * sin a), 3 / 2 * cos a] := by
  refine circleVelocity_eq ?_
  have e : (fun u : ℝ => (round (Circle.exp a * Circle.exp u) : EuclideanSpace ℝ (Fin 2))) =
      fun u => !₂[3 / 2 * cos (a + u), 3 / 2 * sin (a + u)] := by
    funext u
    rw [← Circle.exp_add]
    show !₂[3 / 2 * (Circle.exp (a + u) : ℂ).re, 3 / 2 * (Circle.exp (a + u) : ℂ).im] = _
    rw [exp_re, exp_im]
  rw [e]
  have hs : HasDerivAt (fun u => sin (a + u)) (cos a) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add a |>.sin
  have hc : HasDerivAt (fun u => cos (a + u)) (-sin a) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add a |>.cos
  refine hasDerivAt_pair ?_ (hs.const_mul (3 / 2))
  have h := hc.const_mul (3 / 2)
  rwa [mul_neg] at h

/-- The sign of a crossing in the interior is the sign of the determinant of the velocities. -/
theorem intersectionSign_eq {n : ℕ} (P : PlanarSurface n)
    (α β : C^∞⟮𝓡 1, Circle; 𝓡 2, P.openPart⟯) (s t : Circle) :
    Goldman.intersectionSign P.orientation α β s t =
      (SignType.sign (Goldman.circleVelocity α s 0 * Goldman.circleVelocity β t 1 -
        Goldman.circleVelocity α s 1 * Goldman.circleVelocity β t 0) : ℤ) := by
  set o := Manifold.Orientation.euclidean 2
  have hpos : 0 < Module.Ray.someVector (o.toFun (α s : EuclideanSpace ℝ (Fin 2)))
      (Goldman.Torus.pair (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1)) :=
    Goldman.Torus.orientation_pos (0 : Manifold.FlatTorus 2)
  show ((SignType.sign (Module.Ray.someVector (o.toFun (α s : EuclideanSpace ℝ (Fin 2)))
    (Goldman.Torus.pair (Goldman.circleVelocity α s) (Goldman.circleVelocity β t)) : ℝ) :
      SignType) : ℤ) = _
  refine congrArg (fun x : SignType => (x : ℤ))
    ((congrArg SignType.sign (Goldman.Torus.alternatingMap_pair _ _ _)).trans ?_)
  exact (sign_mul _ _).trans ((congrArg (_ * ·) (sign_pos hpos)).trans (mul_one _))

/-- The parameters of equal points of the figure eight. -/
theorem eq_or_crossing {z w : Circle} (h : eight z = eight w) :
    z = w ∨ z = 1 ∧ w = Circle.exp π ∨ z = Circle.exp π ∧ w = 1 := by
  have h' : point z = point w := congrArg Subtype.val h
  have h0 : (z : ℂ).im = (w : ℂ).im := by simpa [point] using congrArg (fun p => p 0) h'
  have h1 : (z : ℂ).im * (z : ℂ).re = (w : ℂ).im * (w : ℂ).re := by
    simpa [point] using congrArg (fun p => p 1) h'
  have hz := Circle.normSq_coe z
  have hw := Circle.normSq_coe w
  rw [Complex.normSq_apply] at hz hw
  by_cases hi : (z : ℂ).im = 0
  · have hpm : ∀ u : Circle, (u : ℂ).im = 0 → u = 1 ∨ u = Circle.exp π := by
      intro u hu
      have hn := Circle.normSq_coe u
      rw [Complex.normSq_apply, hu, mul_zero, add_zero] at hn
      rcases mul_self_eq_one_iff.1 hn with h | h
      · exact .inl (Circle.ext (Complex.ext (by simpa using h) (by simpa using hu)))
      · exact .inr (Circle.ext (Complex.ext (by simpa [Complex.exp_ofReal_mul_I_re] using h)
          (by simpa [Complex.exp_ofReal_mul_I_im] using hu)))
    rcases hpm z hi with rfl | rfl <;> rcases hpm w (h0 ▸ hi) with rfl | rfl <;> simp
  · refine .inl (Circle.ext (Complex.ext ?_ h0))
    rw [← h0] at h1
    exact mul_left_cancel₀ hi h1

/-- The two parameters of the crossing are different. -/
theorem one_ne_exp_pi : (1 : Circle) ≠ Circle.exp π := fun h => by
  have := congrArg (fun z : Circle => (z : ℂ).re) h
  norm_num [Complex.exp_ofReal_mul_I_re] at this

/-- The two parameters of the crossing have the same image. -/
theorem eight_crossing : eight 1 = eight (Circle.exp π) := by
  refine Subtype.ext ?_
  show point 1 = point (Circle.exp π)
  simp [point]

/-- The velocity is the differential at the unit tangent vector of the circle. -/
theorem mfderiv_circleExpVelocity {n : ℕ} {P : PlanarSurface n}
    (α : C^∞⟮𝓡 1, Circle; 𝓡 2, P.openPart⟯) (a : ℝ) :
    (show EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2) from
        mfderiv (𝓡 1) (𝓡 2) α (Circle.exp a)) (Manifold.circleExpVelocity a) =
      Goldman.circleVelocity α (Circle.exp a) := by
  set L : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderiv (𝓡 1) (𝓡 2) α (Circle.exp a) with hL
  have hc : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) (fun u : ℝ => Circle.exp a * Circle.exp u) 0 :=
    (contMDiff_const.mul contMDiff_circleExp).mdifferentiableAt (n := 1) one_ne_zero
  have hα : MDifferentiableAt (𝓡 1) (𝓡 2) α (Circle.exp a * Circle.exp 0) :=
    α.contMDiff.mdifferentiableAt (by simp)
  have h := mfderiv_comp_apply (I'' := 𝓡 2) (x := (0 : ℝ)) (g := α)
    (f := fun u : ℝ => Circle.exp a * Circle.exp u) hα hc (1 : ℝ)
  have h2 : (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (fun u : ℝ => Circle.exp a * Circle.exp u) 0 (1 : ℝ) :
      EuclideanSpace ℝ (Fin 1)) = Manifold.circleExpVelocity a := by
    have h3 := Manifold.mfderiv_circleExp_mul_circleExp a 1
    have e : (fun t : ℝ => Circle.exp a * Circle.exp (1 * t)) =
        fun t : ℝ => Circle.exp a * Circle.exp t := by simp only [one_mul]
    rw [e, one_smul] at h3
    exact h3
  have hmul : Circle.exp a * Circle.exp 0 = Circle.exp a := by simp
  rw [hmul] at h
  exact (congrArg L h2).symm.trans h.symm

/-- A nonzero velocity makes the differential injective. -/
theorem injective_mfderiv {n : ℕ} {P : PlanarSurface n} {α : C^∞⟮𝓡 1, Circle; 𝓡 2, P.openPart⟯}
    {a : ℝ}
    (h : Goldman.circleVelocity α (Circle.exp a) ≠ 0) :
    Function.Injective (mfderiv (𝓡 1) (𝓡 2) α (Circle.exp a)) ∧
      Goldman.circleVelocity α (Circle.exp a) ∈ LinearMap.range
        (show _ →L[ℝ] EuclideanSpace ℝ (Fin 2) from
          mfderiv (𝓡 1) (𝓡 2) α (Circle.exp a)).toLinearMap := by
  set L : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderiv (𝓡 1) (𝓡 2) α (Circle.exp a)
  have key : L (Manifold.circleExpVelocity a) = Goldman.circleVelocity α (Circle.exp a) :=
    mfderiv_circleExpVelocity α a
  refine ⟨?_, ⟨_, key⟩⟩
  show Function.Injective L
  refine (injective_iff_map_eq_zero L).2 fun x hx => ?_
  obtain ⟨c, rfl⟩ := exists_smul_eq_of_finrank_eq_one finrank_euclideanSpace_fin
    (Manifold.circleExpVelocity_ne_zero a) x
  rw [map_smul, key] at hx
  rw [(smul_eq_zero.1 hx).resolve_right h, zero_smul]

/-- The velocity of the figure eight does not vanish. -/
theorem velocity_ne_zero (a : ℝ) : Goldman.circleVelocity eight (Circle.exp a) ≠ 0 := by
  rw [velocity_eight]
  intro h
  have h0 : cos a = 0 := by simpa using congrArg (fun p => p 0) h
  have h1 : cos a ^ 2 - sin a ^ 2 = 0 := by simpa using congrArg (fun p => p 1) h
  nlinarith [sin_sq_add_cos_sq a]

/-- The figure eight is a generic immersion. -/
theorem eight_generic : IsGenericImmersion eight where
  contMDiff := eight.contMDiff
  injective_mfderiv x := by
    obtain ⟨a, rfl⟩ := Circle.exp_surjective x
    exact (injective_mfderiv (velocity_ne_zero a)).1
  encard_fiber_le p := by
    rcases Set.eq_empty_or_nonempty (eight ⁻¹' {p}) with h | ⟨z, hz⟩
    · simp [h]
    by_cases hzc : z = 1 ∨ z = Circle.exp π
    · refine (Set.encard_le_encard (t := {1, Circle.exp π}) fun w hw => ?_).trans
        (Set.encard_insert_le _ _ |>.trans (by norm_num))
      rcases eq_or_crossing (hw.trans hz.symm : eight w = eight z) with rfl | h | h
      · exact hzc
      · exact .inl h.1
      · exact .inr h.1
    · refine (Set.encard_le_encard (t := {z}) fun w hw => ?_).trans (by simp)
      rcases eq_or_crossing (hw.trans hz.symm : eight w = eight z) with rfl | h | h
      · rfl
      · exact absurd (.inr h.2) hzc
      · exact absurd (.inl h.2) hzc
  transverse x y hxy hf := by
    have hv : ∀ v, v = (!₂[1, 1] : EuclideanSpace ℝ (Fin 2)) ∨ v = !₂[-1, 1] →
        v ∈ LinearMap.range (show _ →L[ℝ] EuclideanSpace ℝ (Fin 2) from
          mfderiv (𝓡 1) (𝓡 2) eight x).toLinearMap ⊔
        LinearMap.range (show _ →L[ℝ] EuclideanSpace ℝ (Fin 2) from
          mfderiv (𝓡 1) (𝓡 2) eight y).toLinearMap := by
      have h0 := (injective_mfderiv (velocity_ne_zero 0)).2
      have h1 := (injective_mfderiv (velocity_ne_zero π)).2
      rw [velocity_eight] at h0 h1
      simp only [cos_zero, sin_zero, cos_pi, sin_pi] at h0 h1
      norm_num only at h0 h1
      rw [Circle.exp_zero] at h0
      rintro v (rfl | rfl) <;> rcases eq_or_crossing hf with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        first
          | exact absurd h hxy
          | exact Submodule.mem_sup_left h0
          | exact Submodule.mem_sup_right h0
          | exact Submodule.mem_sup_left h1
          | exact Submodule.mem_sup_right h1
    refine eq_top_iff.2 fun v _ => ?_
    have e : v = ((v 0 + v 1) / 2) • (!₂[1, 1] : EuclideanSpace ℝ (Fin 2)) +
        ((v 1 - v 0) / 2) • !₂[-1, 1] := by
      ext i
      fin_cases i <;> simp <;> ring
    rw [e]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (hv _ (.inl rfl)))
      (Submodule.smul_mem _ _ (hv _ (.inr rfl)))

/-- The segments from the right lobe to a clockwise circle around the hole avoid the hole. -/
theorem rightLobe_homotopy_mem (p : I × I) :
    (!₂[(1 - (p.1 : ℝ)) * sin (π * p.2) +
          (p.1 : ℝ) * (7 / 10 - 1 / 10 * cos (2 * π * p.2)),
        (1 - (p.1 : ℝ)) * (sin (π * p.2) * cos (π * p.2)) +
          (p.1 : ℝ) * (1 / 10 * sin (2 * π * p.2))] : EuclideanSpace ℝ (Fin 2)) ∈
      surface.carrier := by
  obtain ⟨⟨r, hr0, hr1⟩, ⟨t, ht0, ht1⟩⟩ := p
  dsimp only
  rw [mul_assoc 2 π t, cos_two_mul, sin_two_mul]
  have hs : 0 ≤ sin (π * t) :=
    sin_nonneg_of_nonneg_of_le_pi (by positivity) (mul_le_of_le_one_right pi_pos.le ht1)
  have hsc := sin_sq_add_cos_sq (π * t)
  set s := sin (π * t)
  set k := cos (π * t)
  have hs1 : s ≤ 1 := by nlinarith [sq_nonneg k]
  have hk : k ^ 2 = 1 - s ^ 2 := by linarith
  have hf : 1 / 10 ≤ -(2 * k ^ 2 - 1) * (s - 7 / 10) + 2 * s ^ 2 * k ^ 2 := by
    rw [hk]
    nlinarith [sq_nonneg (s - 5 / 6), mul_nonneg (pow_nonneg hs 3) (sub_nonneg.2 hs1)]
  set X := (1 - r) * s + r * (7 / 10 - 1 / 10 * (2 * k ^ 2 - 1)) - 7 / 10
  set Y := (1 - r) * (s * k) + r * (1 / 10 * (2 * s * k))
  have hunit : (2 * k ^ 2 - 1) ^ 2 + (2 * s * k) ^ 2 = 1 := by nlinarith
  have hproj : 1 / 10 ≤ -(2 * k ^ 2 - 1) * X + 2 * s * k * Y := by
    have e : -(2 * k ^ 2 - 1) * X + 2 * s * k * Y =
        (1 - r) * (-(2 * k ^ 2 - 1) * (s - 7 / 10) + 2 * s ^ 2 * k ^ 2) +
          r * (1 / 10 * ((2 * k ^ 2 - 1) ^ 2 + (2 * s * k) ^ 2)) := by
      simp only [X, Y]
      ring
    rw [e, hunit]
    nlinarith
  rw [mem_carrier]
  constructor
  · have h1 : -1 ≤ X + 7 / 10 ∧ X + 7 / 10 ≤ 1 := by
      have hk2 : k ^ 2 ≤ 1 := by nlinarith
      simp only [X, sub_add_cancel]
      constructor <;> nlinarith [sq_nonneg k]
    have h2 : -1 ≤ Y ∧ Y ≤ 1 := by
      have h3 : -1 ≤ s * k ∧ s * k ≤ 1 := by
        constructor <;> nlinarith [sq_nonneg (s + k), sq_nonneg (s - k)]
      simp only [Y]
      constructor <;> nlinarith
    have e : (1 - r) * s + r * (7 / 10 - 1 / 10 * (2 * k ^ 2 - 1)) = X + 7 / 10 := by
      simp only [X, sub_add_cancel]
    rw [e]
    nlinarith
  · have hcs : (-(2 * k ^ 2 - 1) * X + 2 * s * k * Y) ^ 2 ≤ X ^ 2 + Y ^ 2 := by
      have h := sq_nonneg (-(2 * k ^ 2 - 1) * Y - 2 * s * k * X)
      have e : (-(2 * k ^ 2 - 1) * X + 2 * s * k * Y) ^ 2 +
          (-(2 * k ^ 2 - 1) * Y - 2 * s * k * X) ^ 2 =
          ((2 * k ^ 2 - 1) ^ 2 + (2 * s * k) ^ 2) * (X ^ 2 + Y ^ 2) := by ring
      rw [hunit, one_mul] at e
      linarith
    exact (pow_le_pow_left₀ (by norm_num) hproj 2).trans hcs

/-- The homotopy from the right lobe to the circle around the hole. -/
def rightLobeHomotopy : C(I × I, surface.carrier) where
  toFun p := ⟨_, rightLobe_homotopy_mem p⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    fun_prop

/-- A closed curve that runs once along the right lobe from the crossing is in the class of the
hole. -/
theorem mk_rightLobe (c : C(Circle, surface.carrier))
    (hc : ∀ t : I, (c (Circle.exp (2 * π * t)) : EuclideanSpace ℝ (Fin 2)) =
      point (Circle.exp (π * t))) :
    Goldman.FreeLoopClass.mk c = surface.holeClass 0 := by
  obtain ⟨h, hh⟩ : ∃ h : C(Circle, surface.carrier),
      Goldman.FreeLoopClass.mk h = surface.holeClass 0 ∧
        ∀ z : Circle, (h z : EuclideanSpace ℝ (Fin 2)) =
          !₂[7 / 10, 0] + (1 / 10 : ℝ) • !₂[(z : ℂ).re, -(z : ℂ).im] :=
    ⟨_, rfl, fun z => rfl⟩
  rw [← hh.1]
  refine Quotient.sound (ContinuousMap.Homotopic.trans ?_ (g := h.comp
    ⟨fun z => z * Circle.exp π, by fun_prop⟩) ?_)
  · refine FundamentalGroup.homotopic_of_square rightLobeHomotopy
      (fun s => Subtype.ext (by simp [rightLobeHomotopy])) (fun t => Subtype.ext ?_)
      fun t => Subtype.ext ?_
    · rw [hc t]
      simp [rightLobeHomotopy, point, exp_re, exp_im, -Circle.coe_exp]
    · show (h (Circle.exp (2 * π * t) * Circle.exp π) : EuclideanSpace ℝ (Fin 2)) = _
      rw [hh.2, ← Circle.exp_add]
      simp [rightLobeHomotopy, exp_re, exp_im, -Circle.coe_exp]
      ext i
      fin_cases i <;> simp
      ring
  · refine ⟨{
      toFun := fun p => h (p.2 * Circle.exp (π * (1 - (p.1 : ℝ))))
      continuous_toFun := by fun_prop
      map_zero_left := fun z => by simp
      map_one_left := fun z => by simp }⟩

/-- The left half of the surface is convex. -/
theorem left_mem {a b : ℝ} (h : a ^ 2 + b ^ 2 ≤ 4) (ha : a ≤ 0) :
    (!₂[a, b] : EuclideanSpace ℝ (Fin 2)) ∈ surface.carrier :=
  mem_carrier.2 ⟨h, by nlinarith⟩

/-- The contraction of the left lobe to the base point. -/
def leftLobeHomotopy : C(I × I, surface.carrier) where
  toFun p := ⟨!₂[-((1 - (p.1 : ℝ)) * sin (π * p.2)) - 2 * (p.1 : ℝ),
      (1 - (p.1 : ℝ)) * (sin (π * p.2) * cos (π * p.2))], by
    obtain ⟨⟨r, hr0, hr1⟩, ⟨t, ht0, ht1⟩⟩ := p
    dsimp only
    have hs : 0 ≤ sin (π * t) :=
      sin_nonneg_of_nonneg_of_le_pi (by positivity) (mul_le_of_le_one_right pi_pos.le ht1)
    have hsc := sin_sq_add_cos_sq (π * t)
    refine left_mem ?_ (by nlinarith)
    set s := sin (π * t)
    set k := cos (π * t)
    have hs1 : s ≤ 1 := by nlinarith [sq_nonneg k]
    have h2 : (s * k) ^ 2 ≤ 1 := by nlinarith [mul_nonneg (sq_nonneg s) (sq_nonneg s)]
    nlinarith [mul_nonneg (sub_nonneg.2 hr1) hr0, sq_nonneg (1 - r), mul_le_mul_of_nonneg_left h2
      (sq_nonneg (1 - r)), mul_nonneg (mul_nonneg (sub_nonneg.2 hr1) hr0) (sub_nonneg.2 hs1),
      mul_le_mul_of_nonneg_left (show s ^ 2 ≤ 1 by nlinarith) (sq_nonneg (1 - r))]⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    fun_prop

/-- A closed curve that runs once along the left lobe is in the class of the constant loop. -/
theorem mk_leftLobe (c : C(Circle, surface.carrier))
    (hc : ∀ t : I, (c (Circle.exp (2 * π * t)) : EuclideanSpace ℝ (Fin 2)) =
      point (Circle.exp (π + π * t))) :
    Goldman.FreeLoopClass.mk c = surface.classOf 1 := by
  have h1 : surface.classOf 1 = Goldman.freeClassOf
      (Path.Homotopic.Quotient.mk (Path.refl surface.basePoint)) := rfl
  rw [h1, ← Goldman.mk_eq_freeClassOf (Path.refl surface.basePoint)
    (ContinuousMap.const Circle surface.basePoint) fun t => rfl]
  refine Quotient.sound (FundamentalGroup.homotopic_of_square leftLobeHomotopy
    (fun s => Subtype.ext (by simp [leftLobeHomotopy])) (fun t => Subtype.ext ?_)
    fun t => Subtype.ext ?_)
  · rw [hc t]
    simp [leftLobeHomotopy, point, exp_re, exp_im, -Circle.coe_exp]
  · show circlePoint (0 : EuclideanSpace ℝ (Fin 2)) 2 π =
      !₂[-((1 - ((1 : I) : ℝ)) * sin (π * t)) - 2 * ((1 : I) : ℝ),
        (1 - ((1 : I) : ℝ)) * (sin (π * t) * cos (π * t))]
    ext i
    fin_cases i <;> simp [circlePoint]

/-- A point of the surface, seen from the centre of the hole as a complex number. -/
def fromHole (x : surface.carrier) : ℂ :=
  ⟨(x : EuclideanSpace ℝ (Fin 2)) 0 - 7 / 10, (x : EuclideanSpace ℝ (Fin 2)) 1⟩

theorem fromHole_ne_zero (x : surface.carrier) : fromHole x ≠ 0 := by
  intro h
  have hx := x.2
  rw [show (x : EuclideanSpace ℝ (Fin 2)) = !₂[(x : EuclideanSpace ℝ (Fin 2)) 0,
    (x : EuclideanSpace ℝ (Fin 2)) 1] by ext i; fin_cases i <;> rfl, mem_carrier] at hx
  have h0 := congrArg Complex.re h
  have h1 := congrArg Complex.im h
  simp only [fromHole, Complex.zero_re, Complex.zero_im] at h0 h1
  rw [h0, h1] at hx
  norm_num at hx

/-- The projection of the surface from the centre of the hole to the circle. -/
def around : C(surface.carrier, Circle) where
  toFun x := ⟨‖fromHole x‖⁻¹ • fromHole x, by
    rw [Submonoid.unitSphere, ← SetLike.mem_coe]
    simp [inv_mul_cancel₀ (norm_ne_zero_iff.2 (fromHole_ne_zero x))]⟩
  continuous_toFun := by
    have hc : Continuous fromHole :=
      (Complex.equivRealProdCLM.symm.continuous : _).comp
        (Continuous.prodMk (by fun_prop) (by fun_prop) :
          Continuous fun x : surface.carrier =>
            ((x : EuclideanSpace ℝ (Fin 2)) 0 - 7 / 10, (x : EuclideanSpace ℝ (Fin 2)) 1))
    exact Continuous.subtype_mk
      ((Continuous.inv₀ hc.norm fun x => norm_ne_zero_iff.2 (fromHole_ne_zero x)).smul hc) _

/-- The number of turns around the hole of a free class. -/
def turns : Goldman.FreeLoopClass surface.carrier → Multiplicative ℤ :=
  Quotient.lift (fun c => Circle.fundamentalGroupEquiv _ (FundamentalGroup.map (around.comp c) _
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (Circle.loop 0 1)))))
    fun _ _ h => Circle.fundamentalGroupEquiv_map_eq_of_homotopic
      ((ContinuousMap.Homotopic.refl around).comp h) _ _

/-- The class of the hole is not the class of the constant loop. -/
theorem holeClass_ne_classOf_one : surface.holeClass 0 ≠ surface.classOf 1 := by
  intro h
  have h' := congrArg turns h
  have h1 : turns (surface.holeClass 0) = Multiplicative.ofAdd (-1) := by
    refine (Circle.fundamentalGroupEquiv_apply_eq_iff _ ⟨fun t => -(2 * π * t), by fun_prop⟩
      (fun t => ?_) (-1)).2 (by simp)
    refine Circle.ext ?_
    obtain ⟨q, hq⟩ : ∃ q : EuclideanSpace ℝ (Fin 2), q = !₂[7 / 10, 0] + (1 / 10 : ℝ) •
        !₂[(Circle.exp (0 + (1 : ℤ) * t * (2 * π)) : ℂ).re,
          -(Circle.exp (0 + (1 : ℤ) * t * (2 * π)) : ℂ).im] := ⟨_, rfl⟩
    have e : (⟨q 0 - 7 / 10, q 1⟩ : ℂ) = (1 / 10 : ℝ) • (Circle.exp (-(2 * π * t)) : ℂ) := by
      rw [hq]
      apply Complex.ext <;> simp [exp_re, exp_im, -Circle.coe_exp, mul_comm (t : ℝ)]
    subst hq
    refine Eq.trans ?_ (Eq.symm (congrArg (fun w : ℂ => ‖w‖⁻¹ • w) e))
    simp [-Circle.coe_exp, Circle.norm_coe]
  have h2 : turns (surface.classOf 1) = Multiplicative.ofAdd 0 := by
    have e : surface.classOf 1 =
        Goldman.FreeLoopClass.mk (ContinuousMap.const Circle surface.basePoint) :=
      (Goldman.mk_eq_freeClassOf (Path.refl surface.basePoint)
        (ContinuousMap.const Circle surface.basePoint) fun t => rfl).symm
    rw [e]
    exact (Circle.fundamentalGroupEquiv_apply_eq_iff _
      ⟨fun _ => Complex.arg (around surface.basePoint : ℂ), by fun_prop⟩
      (fun t => Circle.exp_arg _) 0).2 (by simp)
  rw [h1, h2] at h'
  exact absurd (congrArg Multiplicative.toAdd h') (by decide)

end GoldmanTuraev.FigureEight

end
