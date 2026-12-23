/-
The class of the figure eight and a clockwise circle in the same class.
-/
import Canon.Lemmas.GoldmanTuraev.FigureEight

/-!
# The class of the figure eight

The left lobe of the figure eight is null homotopic, so the whole curve is in the class of its right
lobe, the clockwise loop around the hole.  A clockwise round circle is in the same class; it is
embedded.

## Main results

* `GoldmanTuraev.FigureEight.mk_eight`
* `GoldmanTuraev.FigureEight.clockwise` with `mk_clockwise`, `clockwise_injective`,
  `clockwise_generic` and `velocity_clockwise`.
-/

open scoped Manifold ContDiff unitInterval
open Real

noncomputable section

namespace GoldmanTuraev.FigureEight

open PlanarSurface

/-- The figure eight is in the class of the clockwise loop around the hole. -/
theorem mk_eight (c : C(Circle, surface.carrier))
    (hc : ∀ z, (c z : EuclideanSpace ℝ (Fin 2)) = point z) :
    Goldman.FreeLoopClass.mk c = surface.holeClass 0 := by
  have h1 : c (Circle.exp π) = c 1 := Subtype.ext ((hc _).trans
    ((congrArg Subtype.val eight_crossing).symm.trans (hc 1).symm))
  let R : Path (c 1) (c 1) :=
    { toFun := fun t => c (Circle.exp (π * t))
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simpa using h1 }
  let L : Path (c 1) (c 1) :=
    { toFun := fun t => c (Circle.exp (π + π * t))
      continuous_toFun := by fun_prop
      source' := by simpa using h1
      target' := by simp [← two_mul] }
  have hR : Goldman.freeClassOf (Path.Homotopic.Quotient.mk R) = surface.holeClass 0 := by
    refine mk_rightLobe _ fun t => ?_
    rw [Goldman.circleMapOfLoop_exp]
    exact hc _
  have hL : Path.Homotopic.Quotient.mk L = Path.Homotopic.Quotient.refl (c 1) := by
    have h := mk_leftLobe (Goldman.circleMapOfLoop L) fun t => by
      rw [Goldman.circleMapOfLoop_exp]
      exact hc _
    obtain ⟨e, he⟩ := Goldman.exists_conj_of_freeClassOf_eq
      (a := Path.Homotopic.Quotient.refl surface.basePoint) (a' := Path.Homotopic.Quotient.mk L)
      h.symm
    rw [he, Path.Homotopic.Quotient.trans_refl, Path.Homotopic.Quotient.trans_symm]
  rw [Goldman.mk_eq_freeClassOf (R.trans L) c fun t => ?_, Path.Homotopic.Quotient.mk_trans, hL,
    Path.Homotopic.Quotient.trans_refl, hR]
  rw [Path.trans_apply]
  split_ifs with ht
  · show _ = c (Circle.exp (π * (2 * t)))
    ring_nf
  · show _ = c (Circle.exp (π + π * (2 * t - 1)))
    ring_nf

/-- The clockwise circle lies in the interior. -/
theorem clockwise_mem (z : Circle) :
    (!₂[3 / 2 * (z : ℂ).re, -(3 / 2 * (z : ℂ).im)] : EuclideanSpace ℝ (Fin 2)) ∈
      surface.openPart := by
  have h := Circle.normSq_coe z
  rw [Complex.normSq_apply] at h
  rw [mem_openPart]
  constructor <;>
    nlinarith [mul_self_nonneg (z : ℂ).im, mul_self_nonneg ((z : ℂ).re - 1)]

/-- The round circle of radius `3/2` around the origin, clockwise. -/
def clockwise : C^∞⟮𝓡 1, Circle; 𝓡 2, surface.openPart⟯ :=
  ⟨fun z => ⟨_, clockwise_mem z⟩, contMDiff_corestrict (by
    have h : ContDiff ℝ ∞
        fun w : ℂ => (!₂[3 / 2 * w.re, -(3 / 2 * w.im)] : EuclideanSpace ℝ (Fin 2)) := by
      refine contDiff_euclidean.2 fun i => ?_
      fin_cases i
      · exact contDiff_const.mul Complex.reCLM.contDiff
      · exact (contDiff_const.mul Complex.imCLM.contDiff).neg
    exact h.contMDiff.comp contMDiff_coe)⟩

/-- The velocity of the clockwise circle at the parameter of angle `a`. -/
theorem velocity_clockwise (a : ℝ) :
    Goldman.circleVelocity clockwise (Circle.exp a) =
      !₂[-(3 / 2 * sin a), -(3 / 2 * cos a)] := by
  refine circleVelocity_eq ?_
  have e : (fun u : ℝ => (clockwise (Circle.exp a * Circle.exp u) : EuclideanSpace ℝ (Fin 2))) =
      fun u => !₂[3 / 2 * cos (a + u), -(3 / 2 * sin (a + u))] := by
    funext u
    rw [← Circle.exp_add]
    show !₂[3 / 2 * (Circle.exp (a + u) : ℂ).re, -(3 / 2 * (Circle.exp (a + u) : ℂ).im)] = _
    rw [exp_re, exp_im]
  rw [e]
  have hs : HasDerivAt (fun u => sin (a + u)) (cos a) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add a |>.sin
  have hc : HasDerivAt (fun u => cos (a + u)) (-sin a) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add a |>.cos
  refine hasDerivAt_pair ?_ (hs.const_mul (3 / 2)).neg
  have h := hc.const_mul (3 / 2)
  rwa [mul_neg] at h

/-- The clockwise circle is embedded. -/
theorem clockwise_injective : Function.Injective clockwise := by
  intro z w h
  have h0 := congrArg (fun p : surface.openPart => (p : EuclideanSpace ℝ (Fin 2)) 0) h
  have h1 := congrArg (fun p : surface.openPart => (p : EuclideanSpace ℝ (Fin 2)) 1) h
  simp [clockwise] at h0 h1
  exact Circle.ext (Complex.ext h0 h1)

/-- The clockwise circle is a generic immersion. -/
theorem clockwise_generic : IsGenericImmersion clockwise where
  contMDiff := clockwise.contMDiff
  injective_mfderiv x := by
    obtain ⟨a, rfl⟩ := Circle.exp_surjective x
    refine (injective_mfderiv fun h => ?_).1
    rw [velocity_clockwise] at h
    have h0 : sin a = 0 := by simpa using congrArg (fun p => p 0) h
    have h1 : cos a = 0 := by simpa using congrArg (fun p => p 1) h
    nlinarith [sin_sq_add_cos_sq a]
  encard_fiber_le p := by
    refine (Set.encard_le_one_iff.2 fun z w hz hw => clockwise_injective ?_).trans (by norm_num)
    exact (Set.mem_singleton_iff.1 hz).trans (Set.mem_singleton_iff.1 hw).symm
  transverse x y hxy hf := absurd (clockwise_injective hf) hxy

/-- The circles between the clockwise circle and the boundary of the hole lie in the surface. -/
theorem clockwise_homotopy_mem (p : I × Circle) :
    (!₂[(1 - (p.1 : ℝ)) * (3 / 2 * (p.2 : ℂ).re) + (p.1 : ℝ) * (7 / 10 + 1 / 10 * (p.2 : ℂ).re),
        -((1 - (p.1 : ℝ)) * (3 / 2 * (p.2 : ℂ).im) + (p.1 : ℝ) * (1 / 10 * (p.2 : ℂ).im))] :
      EuclideanSpace ℝ (Fin 2)) ∈ surface.carrier := by
  obtain ⟨⟨r, hr0, hr1⟩, z⟩ := p
  have h := Circle.normSq_coe z
  rw [Complex.normSq_apply] at h
  dsimp only
  have hx : -1 ≤ (z : ℂ).re ∧ (z : ℂ).re ≤ 1 := by
    constructor <;> nlinarith [mul_self_nonneg (z : ℂ).im]
  rw [mem_carrier]
  constructor
  · nlinarith [mul_nonneg hr0 (sub_nonneg.2 hr1), mul_nonneg hr0 (sub_nonneg.2 hx.2)]
  · have hρ : 0 ≤ ((1 - r) * (3 / 2) + r * (1 / 10)) * (7 / 10 * (1 - r)) :=
      mul_nonneg (by linarith) (by linarith)
    have hd : 1 / 10 ≤ (1 - r) * (8 / 10) + r * (1 / 10) := by linarith
    have e : ((1 - r) * (3 / 2 * (z : ℂ).re) + r * (7 / 10 + 1 / 10 * (z : ℂ).re) - 7 / 10) ^ 2 +
        (-((1 - r) * (3 / 2 * (z : ℂ).im) + r * (1 / 10 * (z : ℂ).im))) ^ 2 =
        ((1 - r) * (8 / 10) + r * (1 / 10)) ^ 2 +
          2 * (((1 - r) * (3 / 2) + r * (1 / 10)) * (7 / 10 * (1 - r))) * (1 - (z : ℂ).re) := by
      linear_combination ((1 - r) * (3 / 2) + r * (1 / 10)) ^ 2 * h
    rw [e]
    nlinarith [mul_nonneg hρ (sub_nonneg.2 hx.2), pow_le_pow_left₀ (by norm_num) hd 2]

/-- The clockwise circle is in the class of the clockwise loop around the hole. -/
theorem mk_clockwise (c : C(Circle, surface.carrier))
    (hc : ∀ z, (c z : EuclideanSpace ℝ (Fin 2)) = clockwise z) :
    Goldman.FreeLoopClass.mk c = surface.holeClass 0 :=
  Quotient.sound ⟨{
    toFun := fun p => ⟨_, clockwise_homotopy_mem p⟩
    continuous_toFun := by
      refine Continuous.subtype_mk ?_ _
      fun_prop
    map_zero_left := fun z => Subtype.ext <| by
      rw [hc]
      ext i
      fin_cases i <;> simp [clockwise]
    map_one_left := fun z => Subtype.ext <| by
      show _ = (!₂[7 / 10, 0] : EuclideanSpace ℝ (Fin 2)) +
        (1 / 10 : ℝ) • !₂[(z : ℂ).re, -(z : ℂ).im]
      ext i
      fin_cases i <;> simp }⟩

end GoldmanTuraev.FigureEight

end
