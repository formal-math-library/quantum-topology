/-
The solid angle of a closed curve in Euclidean 3-space, cut off near infinity: a smooth map from
the complement of the curve to the unit circle that is constant far away.
-/
import Canon.Lemmas.Knot.SolidAngleDecay
import Canon.Lemmas.Knot.SolidAngleSmooth
import Canon.Lemmas.Knot.MeridianLinking
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The solid angle cut off near infinity

The solid angle under which a smooth closed curve `C` of period `2π` in Euclidean 3-space is seen
is a smooth map from the complement of `C` to the circle `ℝ / 4π` (`Knot.solidAngleAt`); far from
the curve it is the class of a small real number.  Multiplying this real number by a bump function
gives a map `u` from the complement of `C` to the unit circle of `ℂ` that is smooth, equals `1`
outside a ball, and equals `exp (i Ω / 2)` on any prescribed bounded set, `Ω` being the solid
angle.

Along the meridian of a tube around a knot the solid angle of the knot increases by `4π` or
`-4π`, the Gauss linking integral of the knot and the meridian.  So `u` winds once around the
circle along the meridian.

## Main results

* `Knot.exists_circle_map_solidAngle`: the cut-off solid angle.
* `Knot.Tube.exists_circle_map_winding_meridian`: for a tube around a knot in Euclidean 3-space
  there is such a map whose winding number along the meridian of the tube is `1` or `-1`.
-/

open Set Filter Topology
open scoped ContDiff Manifold

namespace Knot

/-- **The solid angle cut off near infinity.**  Let `C` be a smooth closed curve of period `2π`
in Euclidean 3-space and `Q` a bounded set.  There is a map `u` from the space to the unit circle
that is smooth on the complement of `C`, is `1` outside a ball, and on `Q` is the image of the
solid angle of `C` under the identification `θ ↦ exp (i θ / 2)` of `ℝ / 4π` with the circle. -/
theorem exists_circle_map_solidAngle {C : ℝ → EuclideanSpace ℝ (Fin 3)} (hC : ContDiff ℝ ∞ C)
    (hp : Function.Periodic C (2 * Real.pi)) {Q : Set (EuclideanSpace ℝ (Fin 3))}
    (hQ : Bornology.IsBounded Q) :
    ∃ (u : EuclideanSpace ℝ (Fin 3) → Circle) (R : ℝ),
      ContDiffOn ℝ ∞ (fun x => (u x : ℂ)) (range C)ᶜ ∧ (∀ x, R ≤ ‖x‖ → u x = 1) ∧
        ∀ x ∈ Q, u x = AddCircle.toCircle (solidAngleAt C x) := by
  have hC1 : ContDiff ℝ 1 C := hC.of_le (by norm_num)
  obtain ⟨R₀, hR₀⟩ := exists_forall_solidAngleAt_eq_coe_of_le_norm hC1 hp one_pos
  -- the curve and the set `Q` lie in a ball
  have hCb : Bornology.IsBounded (range C) := by
    rw [← hp.image_Icc Real.two_pi_pos 0]
    exact (isCompact_Icc.image hC.continuous).isBounded
  obtain ⟨R₁, hR₁⟩ := (hCb.union hQ).exists_norm_le
  set a : ℝ := max (max R₀ R₁) 0 + 1 with ha
  have ha0 : 0 < a := by positivity
  have haR₀ : R₀ < a := by
    have := le_max_left R₀ R₁
    have := le_max_left (max R₀ R₁) 0
    linarith
  have haR₁ : R₁ < a := by
    have := le_max_right R₀ R₁
    have := le_max_left (max R₀ R₁) 0
    linarith
  -- the bump function
  let χ : ContDiffBump (0 : EuclideanSpace ℝ (Fin 3)) :=
    ⟨a + 1, a + 2, by linarith, by linarith⟩
  have hχ1 : ∀ x : EuclideanSpace ℝ (Fin 3), ‖x‖ ≤ a + 1 → χ x = 1 := fun x hx =>
    χ.one_of_mem_closedBall (by simpa using hx)
  have hχ0 : ∀ x : EuclideanSpace ℝ (Fin 3), a + 2 ≤ ‖x‖ → χ x = 0 := fun x hx =>
    χ.zero_of_le_dist (by simpa using hx)
  -- the small real lift of the solid angle far away
  let s : EuclideanSpace ℝ (Fin 3) → ℝ := fun x =>
    if h : R₀ ≤ ‖x‖ then Classical.choose (hR₀ x h) else 0
  have hs : ∀ x : EuclideanSpace ℝ (Fin 3), R₀ ≤ ‖x‖ →
      |s x| < 1 ∧ (s x : AddCircle (4 * Real.pi)) = solidAngleAt C x := by
    intro x h
    simp only [s, dif_pos h]
    exact Classical.choose_spec (hR₀ x h)
  let u : EuclideanSpace ℝ (Fin 3) → Circle := fun x =>
    if ‖x‖ < a + 1 then AddCircle.toCircle (solidAngleAt C x) else Circle.exp (χ x * s x / 2)
  have h4 : (2 * Real.pi / (4 * Real.pi) : ℝ) = 1 / 2 := by
    have := Real.pi_pos
    field_simp
    ring
  -- far away the map is the exponential of the cut-off lift
  have hfar : ∀ x : EuclideanSpace ℝ (Fin 3), a < ‖x‖ → u x = Circle.exp (χ x * s x / 2) := by
    intro x hx
    by_cases h : ‖x‖ < a + 1
    · simp only [u, if_pos h]
      rw [← (hs x (by linarith)).2, AddCircle.toCircle_apply_mk, h4, hχ1 x h.le]
      congr 1
      ring
    · simp only [u, if_neg h]
  refine ⟨u, a + 2, ?_, fun x hx => ?_, fun x hx => ?_⟩
  · -- smoothness
    have hlift := hasSmoothLiftsOn_solidAngleAt hC hp
    intro x₀ hx₀
    apply ContDiffAt.contDiffWithinAt
    obtain ⟨U, hU, hxU, f, hf, hfΩ⟩ := hlift x₀ hx₀
    have hfat : ContDiffAt ℝ ∞ f x₀ := hf.contDiffAt (hU.mem_nhds hxU)
    by_cases hx : ‖x₀‖ < a + 1
    · -- near the curve the map is the exponential of a smooth lift
      have hev : (fun x => (u x : ℂ)) =ᶠ[𝓝 x₀] fun x => Complex.exp (((f x / 2 : ℝ) : ℂ) *
          Complex.I) := by
        have h1 : {x : EuclideanSpace ℝ (Fin 3) | ‖x‖ < a + 1} ∈ 𝓝 x₀ :=
          (isOpen_lt continuous_norm continuous_const).mem_nhds hx
        filter_upwards [hU.mem_nhds hxU, h1] with x hxU' hx'
        simp only [u]
        rw [if_pos hx', ← hfΩ x hxU', AddCircle.toCircle_apply_mk, h4, Circle.coe_exp]
        congr 2
        push_cast
        ring
      refine ContDiffAt.congr_of_eventuallyEq ?_ hev
      exact Complex.contDiff_exp.contDiffAt.comp x₀
        ((Complex.ofRealCLM.contDiff.contDiffAt.comp x₀ (hfat.div_const 2)).mul contDiffAt_const)
    · -- far away the lift `s` is a smooth lift shifted by a constant
      have hx₀a : a < ‖x₀‖ := by linarith [not_lt.1 hx]
      have hopen : {x : EuclideanSpace ℝ (Fin 3) | a < ‖x‖} ∈ 𝓝 x₀ :=
        (isOpen_lt continuous_const continuous_norm).mem_nhds hx₀a
      have hsx₀ := hs x₀ (by linarith)
      obtain ⟨m, hm⟩ : ∃ m : ℤ, f x₀ - s x₀ = m * (4 * Real.pi) := by
        have h1 : ((f x₀ - s x₀ : ℝ) : AddCircle (4 * Real.pi)) = 0 := by
          rw [AddCircle.coe_sub, hfΩ x₀ hxU, hsx₀.2, sub_self]
        obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff (4 * Real.pi)).1 h1
        exact ⟨m, by rw [← hm, zsmul_eq_mul]⟩
      have hsev : s =ᶠ[𝓝 x₀] fun x => f x - m * (4 * Real.pi) := by
        have hcont : ∀ᶠ x in 𝓝 x₀, |f x - f x₀| < 1 := by
          have := hfat.continuousAt.eventually (Metric.ball_mem_nhds (f x₀) one_pos)
          filter_upwards [this] with x hx'
          rwa [Real.dist_eq] at hx'
        filter_upwards [hU.mem_nhds hxU, hopen, hcont] with x hxU' hx' hfx
        have hsx := hs x (by have : a < ‖x‖ := hx'; linarith)
        obtain ⟨m', hm'⟩ : ∃ m' : ℤ, f x - s x = m' * (4 * Real.pi) := by
          have h1 : ((f x - s x : ℝ) : AddCircle (4 * Real.pi)) = 0 := by
            rw [AddCircle.coe_sub, hfΩ x hxU', hsx.2, sub_self]
          obtain ⟨m', hm'⟩ := (AddCircle.coe_eq_zero_iff (4 * Real.pi)).1 h1
          exact ⟨m', by rw [← hm', zsmul_eq_mul]⟩
        have hmm : m' = m := by
          have h1 : ((m' - m : ℤ) : ℝ) * (4 * Real.pi) = (f x - f x₀) - s x + s x₀ := by
            push_cast
            linarith
          have h2 : |((m' - m : ℤ) : ℝ) * (4 * Real.pi)| < 3 := by
            rw [h1]
            have e1 := abs_lt.1 hfx
            have e2 := abs_lt.1 hsx.1
            have e3 := abs_lt.1 hsx₀.1
            rw [abs_lt]
            constructor <;> linarith
          have h3 : (3 : ℝ) < 4 * Real.pi := by
            have := Real.pi_gt_three
            linarith
          by_contra hne
          have h4 : (1 : ℝ) ≤ |((m' - m : ℤ) : ℝ)| := by
            have : m' - m ≠ 0 := sub_ne_zero.2 hne
            exact_mod_cast Int.one_le_abs this
          rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 * Real.pi)] at h2
          nlinarith [abs_nonneg ((m' - m : ℤ) : ℝ)]
        rw [hmm] at hm'
        linarith
      have hev : (fun x => (u x : ℂ)) =ᶠ[𝓝 x₀] fun x =>
          Complex.exp (((χ x * (f x - m * (4 * Real.pi)) / 2 : ℝ) : ℂ) * Complex.I) := by
        filter_upwards [hopen, hsev] with x hx' hsx
        rw [hfar x hx', Circle.coe_exp, hsx]
      refine ContDiffAt.congr_of_eventuallyEq ?_ hev
      have hχs : ContDiffAt ℝ ∞ (fun x => χ x * (f x - m * (4 * Real.pi)) / 2) x₀ :=
        ((χ.contDiff (n := ⊤)).contDiffAt.mul (hfat.sub contDiffAt_const)).div_const 2
      exact Complex.contDiff_exp.contDiffAt.comp x₀
        ((Complex.ofRealCLM.contDiff.contDiffAt.comp x₀ hχs).mul contDiffAt_const)
  · rw [hfar x (by linarith), hχ0 x hx]
    simp
  · have hxa : ‖x‖ < a + 1 := by
      have := hR₁ x (Or.inr hx)
      linarith
    simp only [u, if_pos hxa]

namespace Tube

variable {k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}

/-- **A circle-valued map that winds once along the meridian.**  Let `T` be a tube around a knot
`k` in Euclidean 3-space.  There is a map `u` from the space to the unit circle that is smooth on
the complement of the knot and is `1` outside a ball, whose winding number along the meridian
`t ↦ T 0 (0, e^{2πit})` of the tube is `1` or `-1`: a continuous real function `Γ` on the unit
interval with `u = exp (i Γ)` along the meridian increases by `2π` or by `-2π`. -/
theorem exists_circle_map_winding_meridian (T : Tube k) :
    ∃ (u : EuclideanSpace ℝ (Fin 3) → Circle) (R : ℝ),
      ContDiffOn ℝ ∞ (fun x => (u x : ℂ)) (range (k 0))ᶜ ∧ (∀ x, R ≤ ‖x‖ → u x = 1) ∧
        ∃ Γ : C(unitInterval, ℝ),
          (∀ t : unitInterval, Circle.exp (Γ t) =
            u (T 0 (0, Complex.exp (2 * Real.pi * t * Complex.I)))) ∧
          (Γ 1 = Γ 0 + 2 * Real.pi ∨ Γ 1 = Γ 0 - 2 * Real.pi) := by
  have hC : ContDiff ℝ ∞ (k 0) := k.contDiff 0
  have hC1 : ContDiff ℝ 1 (k 0) := hC.of_le (by norm_num)
  have hp := k.periodic 0
  set γ : ℝ → EuclideanSpace ℝ (Fin 3) := T.meridian 0 0 with hγ
  have hγ1 : ContDiff ℝ 1 γ := ((T.meridian 0).contDiff 0).of_le (by norm_num)
  have hγv : ∀ v : ℝ, γ v = T 0 (0, Complex.exp (v * Complex.I)) := fun v => rfl
  have hne : ∀ u t, k 0 u ≠ γ t := fun u t h =>
    T.apply_mem_compl_range 0 0 (Complex.exp_ne_zero _) ⟨u, h⟩
  have hQ : Bornology.IsBounded (range γ) := by
    rw [← ((T.meridian 0).periodic 0).image_Icc Real.two_pi_pos 0]
    exact (isCompact_Icc.image hγ1.continuous).isBounded
  obtain ⟨u, R, hu, huR, huQ⟩ := exists_circle_map_solidAngle hC hp hQ
  obtain ⟨F, hF, hFΩ, hF2⟩ := exists_lift_solidAngleAt hC1 hp hγ1 hne
  obtain ⟨c, hc⟩ : ∃ c : ℝ, (c : AddCircle (4 * Real.pi)) = solidAngleAt (k 0) (γ 0) :=
    QuotientAddGroup.mk_surjective _
  have h4 : (2 * Real.pi / (4 * Real.pi) : ℝ) = 1 / 2 := by
    have := Real.pi_pos
    field_simp
    ring
  refine ⟨u, R, hu, huR, ⟨fun t => (F (2 * Real.pi * t) + c) / 2, by fun_prop⟩, fun t => ?_, ?_⟩
  · have h1 : T 0 (0, Complex.exp (2 * Real.pi * t * Complex.I)) = γ (2 * Real.pi * t) := by
      rw [hγv]
      push_cast
      rfl
    rw [h1, huQ _ (mem_range_self _)]
    have h2 : solidAngleAt (k 0) (γ (2 * Real.pi * t)) =
        ((F (2 * Real.pi * t) + c : ℝ) : AddCircle (4 * Real.pi)) := by
      rw [AddCircle.coe_add, hFΩ, hc]
      abel
    rw [h2, AddCircle.toCircle_apply_mk, h4]
    congr 1
    simp only [ContinuousMap.coe_mk]
    ring
  · have hlk : linkingIntegral (k 0) γ = 4 * Real.pi * Real.sign (T.coreFrameDet 0) :=
      T.linkingIntegral_meridian 0
    simp only [ContinuousMap.coe_mk, Set.Icc.coe_one, Set.Icc.coe_zero, mul_one, mul_zero]
    rcases Real.sign_apply_eq_of_ne_zero _ (T.coreFrameDet_ne_zero 0) with h | h
    · right
      rw [h] at hlk
      linarith
    · left
      rw [h] at hlk
      linarith

end Tube

end Knot
