/-
A transverse field of the standard handle in its slice.
-/
import Canon.Lemmas.Lasagna.Twist.Field
import Canon.Lemmas.Lasagna.Twist.Handle.Torus
import Mathlib.Analysis.Calculus.MeanValue

/-!
# The field in the slice

The tangent planes of a surface are killed by the equations which vanish on it.  On the standard
handle this puts them into the slice and into the kernel of the equation of the inverted torus, so
the image of a field that increases the equation of the torus is transverse and stays in the
slice, and `e₃` is independent of it.

## Main definitions and results

* `Lasagna.Surface.fderiv_frames_eq_zero`: tangent planes are killed by equations.
* `Lasagna.StandardHandle.rising`, `Lasagna.StandardHandle.sliceField`: the field.
* `Lasagna.StandardHandle.linearIndependent_sliceField`: it and `e₃` are off the surface.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter

noncomputable section

namespace Lasagna

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- **Equations kill the tangent planes.** -/
theorem Surface.fderiv_frames_eq_zero (S : Surface (𝓡 4) E4) {f : E4 → ℝ}
    {q : TangentBundle (𝓡 4) E4 × TangentBundle (𝓡 4) E4} (hq : q ∈ S.frames) {c : ℝ}
    (hf : DifferentiableAt ℝ f q.1.proj)
    (hzero : ∀ᶠ x in 𝓝 q.1.proj, x ∈ S.carrier → f x = c) :
    fderiv ℝ f q.1.proj (fibreVec q.1) = 0 ∧ fderiv ℝ f q.1.proj (fibreVec q.2) = 0 := by
  obtain ⟨X, _, _, _, _, _, oX, ι, ν, hι, -, -, -, -, -, hc, -, hfr, -⟩ :=
    S.exists_parametrization'
  rw [hfr] at hq
  obtain ⟨s, b, -, rfl⟩ := hq
  have hev : f ∘ ι =ᶠ[𝓝 s] fun _ => c :=
    (hι.continuous.continuousAt.eventually hzero).mono fun x hx => hx (hc ▸ mem_range_self x)
  have h : mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) (f ∘ ι) s = 0 := by
    rw [hev.mfderiv_eq]
    exact mfderiv_const
  rw [mfderiv_comp s hf.mdifferentiableAt ((hι s).mdifferentiableAt (by simp)),
    mfderiv_eq_fderiv] at h
  exact ⟨DFunLike.congr_fun h (b 0), DFunLike.congr_fun h (b 1)⟩

namespace StandardHandle

/-- The derivative of the bump is not negative. -/
theorem deriv_bump_nonneg (w : ℝ) : 0 ≤ deriv FoamCat.FlatSpotTorus.bump w :=
  FoamCat.FlatSpotTorus.monotone_bump.deriv_nonneg

/-- A field of the slice along which the equation of the torus increases. -/
def rising (y : E4) : E4 := !₂[(radial y - 4) * y 0, (radial y - 4) * y 1, y 2, 0]

theorem hasFDerivAt_radial (y : E4) :
    HasFDerivAt radial ((2 * y 0) • (EuclideanSpace.proj 0 : E4 →L[ℝ] ℝ) +
      (2 * y 1) • (EuclideanSpace.proj 1 : E4 →L[ℝ] ℝ)) y := by
  have h := fun i : Fin 4 => (EuclideanSpace.proj i : E4 →L[ℝ] ℝ).hasFDerivAt (x := y)
  refine (((h 0).pow 2).add ((h 1).pow 2)).congr_fderiv ?_
  ext v
  simp

theorem fderiv_torusEq (y v : E4) :
    fderiv ℝ torusEq y v = deriv FoamCat.FlatSpotTorus.bump ((radial y - 4) ^ 2) *
      (2 * (radial y - 4) * (2 * y 0 * v 0 + 2 * y 1 * v 1)) + 2 * y 2 * v 2 := by
  have h := (EuclideanSpace.proj 2 : E4 →L[ℝ] ℝ).hasFDerivAt (x := y)
  have hb := ((FoamCat.FlatSpotTorus.contDiff_bump.differentiable (by simp))
    ((radial y - 4) ^ 2)).hasDerivAt
  have key := ((hb.comp_hasFDerivAt y (((hasFDerivAt_radial y).sub_const 4).pow 2)).add
    (h.pow 2)).sub_const 1
  rw [(show HasFDerivAt torusEq _ y from key).fderiv]
  simp
  ring

/-- The equation increases along the field. -/
theorem fderiv_torusEq_rising_pos {y : E4} (hy : y ∈ torusSet) :
    0 < fderiv ℝ torusEq y (rising y) := by
  rw [fderiv_torusEq]
  have hd := deriv_bump_nonneg ((radial y - 4) ^ 2)
  have hr := radial_bounds hy
  have e : deriv FoamCat.FlatSpotTorus.bump ((radial y - 4) ^ 2) *
      (2 * (radial y - 4) * (2 * y 0 * rising y 0 + 2 * y 1 * rising y 1)) + 2 * y 2 * rising y 2 =
      4 * deriv FoamCat.FlatSpotTorus.bump ((radial y - 4) ^ 2) * (radial y - 4) ^ 2 * radial y +
        2 * y 2 ^ 2 := by
    simp [rising, radial]
    ring
  rw [e]
  rcases eq_or_ne (y 2) 0 with hz | hz
  · have h1 : 1 < (radial y - 4) ^ 2 := by
      obtain ⟨-, h2, h⟩ := mem_torusSet_iff.1 hy
      rw [hz] at h
      rcases h with h | ⟨h, -⟩
      · rw [← sq_abs, h]
        nlinarith [one_lt_halfWidth (z := 0) (by norm_num)]
      · norm_num at h
    obtain ⟨d, hd0, hdd⟩ := FoamCat.FlatSpotTorus.exists_hasDerivAt_bump h1
    rw [hdd.deriv, hz]
    have : 0 < radial y := by linarith
    positivity
  · have : 0 < y 2 ^ 2 := by positivity
    have : 0 < radial y := by linarith
    positivity

/-- The field on the handle. -/
def sliceField (z : E4) : E4 := fderiv ℝ invert (uninvert z) (rising (uninvert z))

theorem contDiffAt_sliceField {z : E4} (hz : z ≠ 0) : ContDiffAt ℝ ∞ sliceField z := by
  have hr : ContDiff ℝ ∞ rising := contDiff_euclidean.2 fun i => by
    have h := fun j => contDiff_coord j
    have hu : ContDiff ℝ ∞ fun y : E4 => radial y - 4 := contDiff_radial.sub contDiff_const
    fin_cases i
    · simpa [rising] using hu.mul (h 0)
    · simpa [rising] using hu.mul (h 1)
    · simpa [rising] using h 2
    · simpa [rising] using contDiff_const
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ invert) (uninvert z) :=
    (contDiffAt_invert (uninvert_ne_spot hz)).fderiv_right (by simp)
  exact (hd.comp z (contDiffAt_uninvert hz)).clm_apply
    (hr.contDiffAt.comp z (contDiffAt_uninvert hz))

theorem continuousOn_sliceField : ContinuousOn sliceField carrier := fun _ hz =>
  (contDiffAt_sliceField (mem_carrier_iff.1 hz).1).continuousAt.continuousWithinAt

/-- The differential of the inversion keeps the slice. -/
theorem fderiv_invert_three {y : E4} (hy : y ≠ spot) (h3 : y 3 = 0) (v : E4) :
    fderiv ℝ invert y v 3 = (10 * ‖y - spot‖ ^ 2)⁻¹ * v 3 := by
  have hc : DifferentiableAt ℝ (fun x : E4 => (10 * ‖x - spot‖ ^ 2)⁻¹) y := by
    have hn : ‖y - spot‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hy)
    exact ((contDiffAt_const.mul (((contDiffAt_id (n := (1 : ℕ∞))).sub
      contDiffAt_const).norm_sq ℝ)).inv
        (show (10 : ℝ) * ‖y - spot‖ ^ 2 ≠ 0 by positivity)).differentiableAt (by simp)
  have h : HasFDerivAt invert _ y := hc.hasFDerivAt.smul ((hasFDerivAt_id y).sub_const spot)
  rw [h.fderiv]
  simp [h3, spot]

theorem sliceField_three {z : E4} (hz : z ∈ carrier) : sliceField z 3 = 0 := by
  obtain ⟨h0, -, h⟩ := mem_carrier_iff.1 hz
  rw [sliceField, fderiv_invert_three (uninvert_ne_spot h0) h.1]
  simp [rising]

theorem fderiv_torusEq_uninvert_sliceField_pos {z : E4} (hz : z ∈ carrier) :
    0 < fderiv ℝ (torusEq ∘ uninvert) z (sliceField z) := by
  obtain ⟨h0, -, h⟩ := mem_carrier_iff.1 hz
  set y := uninvert z with hy
  have hys := uninvert_ne_spot h0
  have hev : (torusEq ∘ uninvert) ∘ invert =ᶠ[𝓝 y] torusEq := by
    filter_upwards [isOpen_ne.mem_nhds hys] with x hx
    simp [uninvert_invert hx]
  have hd : DifferentiableAt ℝ (torusEq ∘ uninvert) z :=
    ((contDiff_torusEq.contDiffAt).comp z (contDiffAt_uninvert h0)).differentiableAt (by simp)
  have e := fderiv_comp y (g := torusEq ∘ uninvert) (f := invert)
    (by rw [hy, invert_uninvert h0]; exact hd)
    ((contDiffAt_invert hys).differentiableAt (by simp))
  rw [hev.fderiv_eq, hy, invert_uninvert h0] at e
  refine (fderiv_torusEq_rising_pos h).trans_eq ?_
  rw [hy]
  exact DFunLike.congr_fun e (rising (uninvert z))

/-- A surface on the standard handle lies in the slice, in the kernel of the equation. -/
theorem frames_of_carrier {S : Surface (𝓡 4) E4} (hS : S.carrier = carrier)
    {q : TangentBundle (𝓡 4) E4 × TangentBundle (𝓡 4) E4} (hq : q ∈ S.frames) :
    (fibreVec q.1 3 = 0 ∧ fibreVec q.2 3 = 0) ∧
      fderiv ℝ (torusEq ∘ uninvert) q.1.proj (fibreVec q.1) = 0 ∧
      fderiv ℝ (torusEq ∘ uninvert) q.1.proj (fibreVec q.2) = 0 := by
  have hx : q.1.proj ∈ carrier := hS ▸ (S.proj_mem_carrier_of_mem_frames hq).1
  obtain ⟨h0, -, -⟩ := mem_carrier_iff.1 hx
  refine ⟨?_, S.fderiv_frames_eq_zero hq
    ((contDiff_torusEq.contDiffAt.comp _ (contDiffAt_uninvert h0)).differentiableAt (by simp))
    (c := 0) (Eventually.of_forall fun x hx' => (mem_carrier_iff.1 (hS ▸ hx')).2.2.2)⟩
  have h := S.fderiv_frames_eq_zero hq (f := fun x : E4 => x 3) (c := 0)
    ((contDiff_coord 3).contDiffAt.differentiableAt (by simp))
    (Eventually.of_forall fun x hx' => by
      obtain ⟨h0', -, h'⟩ := mem_carrier_iff.1 (hS ▸ hx')
      have e : uninvert x 3 = (10 * ‖x‖ ^ 2)⁻¹ * x 3 := by simp [uninvert, spot]
      have := h'.1
      rw [e, mul_eq_zero] at this
      exact this.resolve_left (by positivity))
  rw [(show HasFDerivAt (fun x : E4 => x 3) (EuclideanSpace.proj 3 : E4 →L[ℝ] ℝ) q.1.proj from
    (EuclideanSpace.proj 3 : E4 →L[ℝ] ℝ).hasFDerivAt).fderiv] at h
  exact h

/-- **The field and `e₃` are off the surface.** -/
theorem linearIndependent_sliceField {S : Surface (𝓡 4) E4} (hS : S.carrier = carrier)
    {q : TangentBundle (𝓡 4) E4 × TangentBundle (𝓡 4) E4} (hq : q ∈ S.frames) {x y : ℝ}
    (hxy : x • sliceField q.1.proj + y • EuclideanSpace.single (3 : Fin 4) (1 : ℝ) ∈
      Submodule.span ℝ ({fibreVec q.1, fibreVec q.2} : Set E4)) :
    x = 0 ∧ y = 0 := by
  have hx : q.1.proj ∈ carrier := hS ▸ (S.proj_mem_carrier_of_mem_frames hq).1
  obtain ⟨⟨ha, hb⟩, hfa, hfb⟩ := frames_of_carrier hS hq
  obtain ⟨a, b, e⟩ := Submodule.mem_span_pair.1 hxy
  have h3 := congrArg (fun v : E4 => v 3) e
  simp [ha, hb, sliceField_three hx] at h3
  subst h3
  have h := congrArg (fderiv ℝ (torusEq ∘ uninvert) q.1.proj) e
  simp [hfa, hfb] at h
  exact ⟨h.resolve_right (fderiv_torusEq_uninvert_sliceField_pos hx).ne', rfl⟩

theorem sliceField_notMem {S : Surface (𝓡 4) E4} (hS : S.carrier = carrier)
    {q : TangentBundle (𝓡 4) E4 × TangentBundle (𝓡 4) E4} (hq : q ∈ S.frames) :
    sliceField q.1.proj ∉ Submodule.span ℝ ({q.1.snd, q.2.snd} : Set E4) := fun h =>
  one_ne_zero (linearIndependent_sliceField hS hq (x := 1) (y := 0) (by
    simp only [one_smul, zero_smul, add_zero]
    exact h)).1

/-- The code of a multiple of `e₃` is off the real axis. -/
theorem im_code_ne_zero {S : Surface (𝓡 4) E4} (hS : S.carrier = carrier) {m v : E4 → E4}
    {g : E4 → ℂ} (hg : S.IsCode sliceField m v g)
    {q : TangentBundle (𝓡 4) E4 × TangentBundle (𝓡 4) E4} (hq : q ∈ S.frames) {k : ℝ} (hk : k ≠ 0)
    (hv : v q.1.proj = k • EuclideanSpace.single (3 : Fin 4) (1 : ℝ)) :
    (g q.1.proj).im ≠ 0 := fun him => by
  obtain ⟨a, b, e⟩ := hg q hq
  rw [him, zero_smul, add_zero, hv] at e
  refine hk (linearIndependent_sliceField hS hq (x := -(g q.1.proj).re) (y := k) ?_).2
  rw [e]
  refine Submodule.mem_span_pair.2 ⟨a, b, ?_⟩
  module

end StandardHandle

end Lasagna

end
