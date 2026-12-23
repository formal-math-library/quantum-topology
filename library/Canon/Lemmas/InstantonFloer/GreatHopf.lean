/-
Links with an arc in the 3-sphere from curves in `ℝ⁴`, and the Hopf link of two great circles
with a quarter of a great circle between them.
-/
import Canon.InstantonFloer.ArcLink
import Canon.Lemmas.InstantonFloer.UnitQuaternion
import Canon.Lemmas.Knot.StandardCurves
import Mathlib.Analysis.Complex.Basic

/-!
# The Hopf link of two great circles with an arc

* `SingularInstanton.ArcLink.ofSphereCurve`: a link with an arc in the 3-sphere from a link and
  a curve in `ℝ⁴` that lies on the unit sphere; the conditions on velocities are stated in `ℝ⁴`.
* `SingularInstanton.greatHopf`: the great circles `t ↦ (cos t, sin t, 0, 0)` and
  `t ↦ (0, 0, cos t, sin t)` with the arc `s ↦ (cos (π s / 2), 0, sin (π s / 2), 0)` from the
  point `(1, 0, 0, 0)` of the first to the point `(0, 0, 1, 0)` of the second.  As quaternions
  `x = z₁ + z₂ j` with complex numbers `z₁ = x₀ + x₁ i` and `z₂ = x₂ + x₃ i`, the circles are
  `z₂ = 0` and `z₁ = 0`.
* `SingularInstanton.coordOne`, `SingularInstanton.coordTwo`: the complex coordinates `z₁` and
  `z₂`, with their derivatives along the left-invariant frame, and the function
  `SingularInstanton.hopfFn = z₁ z₂`, which vanishes on the sphere exactly on the two circles.
* `SingularInstanton.SmoothOn.of_contDiffOn`: a function that is smooth near a subset of the
  sphere is smooth on it in the sense of `SingularInstanton.SmoothOn`.
-/

open scoped Manifold ContDiff Quaternion
open Metric

noncomputable section

namespace SingularInstanton

namespace ArcLink

variable {n : ℕ}

/-- The velocity in `ℝ⁴` of a curve on the 3-sphere is the image of its velocity on the sphere
under the differential of the inclusion. -/
theorem deriv_coe_eq_mfderiv {f : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hf : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ f) (t : ℝ) :
    deriv (fun s => (f s : EuclideanSpace ℝ (Fin 4))) t =
      (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
        (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) (f t) :
          EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 4))
        ((mfderiv 𝓘(ℝ, ℝ) (𝓡 3) f t : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)) (1 : ℝ)) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have h := Manifold.mfderiv_coe_sphere_comp (hf.mdifferentiableAt (by simp) : MDifferentiableAt
    𝓘(ℝ, ℝ) (𝓡 3) f t)
  rw [← fderiv_apply_one_eq_deriv, h]
  rfl

/-- The differential of the inclusion of the 3-sphere at two equal points takes the same
values. -/
theorem mfderiv_coe_congr_point {p q : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (h : p = q)
    (u : EuclideanSpace ℝ (Fin 3)) :
    (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
        (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) p :
          EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 4)) u =
      (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
        (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) q :
          EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 4)) u := by
  subst h
  rfl

/-- If two curves on the 3-sphere pass through the same point and the velocity of the first is
a multiple of the velocity of the second, as tangent vectors of the sphere, then the same holds
for their velocities in `ℝ⁴`. -/
theorem deriv_coe_eq_smul_of_mfderiv_eq_smul {f g : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hf : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ f) (hg : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ g) {s t : ℝ}
    (hst : f s = g t) {c : ℝ}
    (h : (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) f s : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)) (1 : ℝ) =
      c • (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) g t : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)) (1 : ℝ)) :
    deriv (fun u => (f u : EuclideanSpace ℝ (Fin 4))) s =
      c • deriv (fun u => (g u : EuclideanSpace ℝ (Fin 4))) t := by
  have e1 := deriv_coe_eq_mfderiv hf s
  have e2 := deriv_coe_eq_mfderiv hg t
  have e3 := congrArg (fun w : EuclideanSpace ℝ (Fin 3) =>
    (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) (f s) :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 4)) w) h
  have e4 := map_smul (mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      (Subtype.val : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 4)) (f s) :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 4)) c
    ((mfderiv 𝓘(ℝ, ℝ) (𝓡 3) g t : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)) (1 : ℝ))
  exact e1.trans (e3.trans (e4.trans (congrArg (fun w : EuclideanSpace ℝ (Fin 4) => c • w)
    ((mfderiv_coe_congr_point hst _).trans e2.symm))))

/-- A link with an arc in the 3-sphere from a link and a smooth curve `γ` in `ℝ⁴` that lies on
the unit sphere: on `[0, 1]` the curve has non-zero velocity and is injective, between its ends
it does not meet the link, and it starts and ends on two different components, where its velocity
in `ℝ⁴` is not a multiple of the velocity of the link. -/
def ofSphereCurve (L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (γ : ℝ → EuclideanSpace ℝ (Fin 4)) (hγ : ContDiff ℝ ∞ γ)
    (hmem : ∀ s, γ s ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hderiv : ∀ s ∈ Set.Icc (0 : ℝ) 1, deriv γ s ≠ 0) (hinj : Set.InjOn γ (Set.Icc 0 1))
    (hne : ∀ s ∈ Set.Ioo (0 : ℝ) 1, ∀ i t, γ s ≠ L i t)
    (hends : ∃ (i j : Fin n) (s t : ℝ), i ≠ j ∧ γ 0 = L i s ∧ γ 1 = L j t ∧
      (∀ c : ℝ, deriv γ 0 ≠ c • deriv (fun u => (L i u : EuclideanSpace ℝ (Fin 4))) s) ∧
      ∀ c : ℝ, deriv γ 1 ≠ c • deriv (fun u => (L j u : EuclideanSpace ℝ (Fin 4))) t) :
    ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n :=
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞
      (fun s => (⟨γ s, hmem s⟩ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :=
    Manifold.contMDiff_sphere_of_contDiff hγ hmem
  { link := L
    arc := fun s => ⟨γ s, hmem s⟩
    contMDiff_arc := hc
    mfderiv_arc_ne_zero := fun s hs =>
      Manifold.mfderiv_sphere_ne_zero_of_deriv_ne_zero (hc.mdifferentiableAt (by simp))
        (hderiv s hs)
    injOn_arc := fun s hs s' hs' h => hinj hs hs' (congrArg Subtype.val h)
    arc_ne_link := fun s hs i t h => hne s hs i t (congrArg Subtype.val h)
    exists_ends := by
      obtain ⟨i, j, s, t, hij, h0, h1, ht0, ht1⟩ := hends
      exact ⟨i, j, s, t, hij, Subtype.ext h0, Subtype.ext h1,
        fun c e => ht0 c (deriv_coe_eq_smul_of_mfderiv_eq_smul hc (L.contMDiff i)
          (Subtype.ext h0) e),
        fun c e => ht1 c (deriv_coe_eq_smul_of_mfderiv_eq_smul hc (L.contMDiff j)
          (Subtype.ext h1) e)⟩ }

end ArcLink

/-! ### Two great circles -/

/-- The two great circles `t ↦ (cos t, sin t, 0, 0)` and `t ↦ (0, 0, cos t, sin t)` of the
3-sphere. -/
def greatCircle (i : Fin 2) (t : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  if i = 0 then !₂[Real.cos t, Real.sin t, 0, 0] else !₂[0, 0, Real.cos t, Real.sin t]

/-- The first great circle is `t ↦ (cos t, sin t, 0, 0)`. -/
theorem greatCircle_zero (t : ℝ) : greatCircle 0 t = !₂[Real.cos t, Real.sin t, 0, 0] := rfl

/-- The second great circle is `t ↦ (0, 0, cos t, sin t)`. -/
theorem greatCircle_one (t : ℝ) : greatCircle 1 t = !₂[0, 0, Real.cos t, Real.sin t] := rfl

/-- The velocity of the first great circle. -/
theorem hasDerivAt_greatCircle_zero (t : ℝ) :
    HasDerivAt (greatCircle 0) (!₂[-Real.sin t, Real.cos t, 0, 0] : EuclideanSpace ℝ (Fin 4))
      t := by
  rw [Knot.hasDerivAt_euclidean_iff]
  intro i
  fin_cases i
  · exact Real.hasDerivAt_cos t
  · exact Real.hasDerivAt_sin t
  · exact hasDerivAt_const t (0 : ℝ)
  · exact hasDerivAt_const t (0 : ℝ)

/-- The velocity of the second great circle. -/
theorem hasDerivAt_greatCircle_one (t : ℝ) :
    HasDerivAt (greatCircle 1) (!₂[0, 0, -Real.sin t, Real.cos t] : EuclideanSpace ℝ (Fin 4))
      t := by
  rw [Knot.hasDerivAt_euclidean_iff]
  intro i
  fin_cases i
  · exact hasDerivAt_const t (0 : ℝ)
  · exact hasDerivAt_const t (0 : ℝ)
  · exact Real.hasDerivAt_cos t
  · exact Real.hasDerivAt_sin t

/-- The two great circles are smooth curves in `ℝ⁴`. -/
theorem contDiff_greatCircle (i : Fin 2) : ContDiff ℝ ∞ (greatCircle i) := by
  rw [contDiff_euclidean]
  intro j
  fin_cases i
  · fin_cases j
    · exact Real.contDiff_cos
    · exact Real.contDiff_sin
    · exact contDiff_const
    · exact contDiff_const
  · fin_cases j
    · exact contDiff_const
    · exact contDiff_const
    · exact Real.contDiff_cos
    · exact Real.contDiff_sin

/-- The two great circles lie on the unit sphere of `ℝ⁴`. -/
theorem greatCircle_mem_sphere (i : Fin 2) (t : ℝ) :
    greatCircle i t ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
  rw [mem_sphere_zero_iff_norm]
  have h : ‖greatCircle i t‖ ^ 2 = 1 ^ 2 := by
    rw [Knot.norm_sq_eq_sum_four]
    fin_cases i
    · show Real.cos t ^ 2 + Real.sin t ^ 2 + (0 : ℝ) ^ 2 + (0 : ℝ) ^ 2 = 1 ^ 2
      nlinarith [Real.sin_sq_add_cos_sq t]
    · show (0 : ℝ) ^ 2 + (0 : ℝ) ^ 2 + Real.cos t ^ 2 + Real.sin t ^ 2 = 1 ^ 2
      nlinarith [Real.sin_sq_add_cos_sq t]
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 h

/-- The two great circles have period `2π`. -/
theorem periodic_greatCircle (i : Fin 2) : Function.Periodic (greatCircle i) (2 * Real.pi) := by
  intro t
  simp only [greatCircle, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- The velocity of each of the two great circles is nowhere zero. -/
theorem deriv_greatCircle_ne_zero (i : Fin 2) (t : ℝ) : deriv (greatCircle i) t ≠ 0 := by
  intro h
  have hcs := Real.sin_sq_add_cos_sq t
  fin_cases i
  · have h' := (hasDerivAt_greatCircle_zero t).deriv.symm.trans h
    have h0 : -Real.sin t = 0 := congrArg (fun p : EuclideanSpace ℝ (Fin 4) => p 0) h'
    have h1 : Real.cos t = 0 := congrArg (fun p : EuclideanSpace ℝ (Fin 4) => p 1) h'
    nlinarith
  · have h' := (hasDerivAt_greatCircle_one t).deriv.symm.trans h
    have h0 : -Real.sin t = 0 := congrArg (fun p : EuclideanSpace ℝ (Fin 4) => p 2) h'
    have h1 : Real.cos t = 0 := congrArg (fun p : EuclideanSpace ℝ (Fin 4) => p 3) h'
    nlinarith

/-- The two great circles are disjoint, and each is injective modulo its period. -/
theorem greatCircle_injective (i j : Fin 2) (s t : ℝ) (h : greatCircle i s = greatCircle j t) :
    i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  have hs := Real.sin_sq_add_cos_sq s
  have ht := Real.sin_sq_add_cos_sq t
  fin_cases i <;> fin_cases j
  · have h0 : Real.cos s = Real.cos t := congrArg (fun p : EuclideanSpace ℝ (Fin 4) => p 0) h
    have h1 : Real.sin s = Real.sin t := congrArg (fun p : EuclideanSpace ℝ (Fin 4) => p 1) h
    exact ⟨rfl, Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq h0 h1⟩
  · have h0 : Real.cos s = 0 := congrArg (fun p : EuclideanSpace ℝ (Fin 4) => p 0) h
    have h1 : Real.sin s = 0 := congrArg (fun p : EuclideanSpace ℝ (Fin 4) => p 1) h
    nlinarith
  · have h0 : (0 : ℝ) = Real.cos t := congrArg (fun p : EuclideanSpace ℝ (Fin 4) => p 0) h
    have h1 : (0 : ℝ) = Real.sin t := congrArg (fun p : EuclideanSpace ℝ (Fin 4) => p 1) h
    nlinarith
  · have h0 : Real.cos s = Real.cos t := congrArg (fun p : EuclideanSpace ℝ (Fin 4) => p 2) h
    have h1 : Real.sin s = Real.sin t := congrArg (fun p : EuclideanSpace ℝ (Fin 4) => p 3) h
    exact ⟨rfl, Knot.exists_int_sub_eq_of_cos_eq_of_sin_eq h0 h1⟩

/-- The Hopf link of the two great circles `t ↦ (cos t, sin t, 0, 0)` and
`t ↦ (0, 0, cos t, sin t)` of the 3-sphere. -/
def greatLink : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2 :=
  Knot.Link.ofSphereCurve greatCircle contDiff_greatCircle greatCircle_mem_sphere
    periodic_greatCircle deriv_greatCircle_ne_zero greatCircle_injective

/-- The components of the link of the two great circles are the two great circles. -/
theorem greatLink_apply (i : Fin 2) (t : ℝ) :
    (greatLink i t : EuclideanSpace ℝ (Fin 4)) = greatCircle i t := rfl

/-! ### The arc -/

/-- A quarter of a great circle, `s ↦ (cos (π s / 2), 0, sin (π s / 2), 0)`, from the point
`(1, 0, 0, 0)` to the point `(0, 0, 1, 0)`. -/
def greatArc (s : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  !₂[Real.cos (Real.pi / 2 * s), 0, Real.sin (Real.pi / 2 * s), 0]

/-- The velocity of the arc. -/
theorem hasDerivAt_greatArc (s : ℝ) :
    HasDerivAt greatArc (!₂[-Real.sin (Real.pi / 2 * s) * (Real.pi / 2), 0,
      Real.cos (Real.pi / 2 * s) * (Real.pi / 2), 0] : EuclideanSpace ℝ (Fin 4)) s := by
  have hc : HasDerivAt (fun u : ℝ => Real.pi / 2 * u) (Real.pi / 2) s := by
    simpa using (hasDerivAt_id s).const_mul (Real.pi / 2)
  rw [Knot.hasDerivAt_euclidean_iff]
  intro i
  fin_cases i
  · exact (Real.hasDerivAt_cos _).comp s hc
  · exact hasDerivAt_const s (0 : ℝ)
  · exact (Real.hasDerivAt_sin _).comp s hc
  · exact hasDerivAt_const s (0 : ℝ)

/-- The arc `s ↦ (cos (π s / 2), 0, sin (π s / 2), 0)` is a smooth curve in `ℝ⁴`. -/
theorem contDiff_greatArc : ContDiff ℝ ∞ greatArc := by
  have hc : ContDiff ℝ ∞ fun u : ℝ => Real.pi / 2 * u := contDiff_const.mul contDiff_id
  rw [contDiff_euclidean]
  intro j
  fin_cases j
  · exact Real.contDiff_cos.comp hc
  · exact contDiff_const
  · exact Real.contDiff_sin.comp hc
  · exact contDiff_const

/-- The arc lies on the unit sphere of `ℝ⁴`. -/
theorem greatArc_mem_sphere (s : ℝ) : greatArc s ∈ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := by
  rw [mem_sphere_zero_iff_norm]
  have h : ‖greatArc s‖ ^ 2 = 1 ^ 2 := by
    rw [Knot.norm_sq_eq_sum_four]
    show Real.cos (Real.pi / 2 * s) ^ 2 + (0 : ℝ) ^ 2 + Real.sin (Real.pi / 2 * s) ^ 2 +
      (0 : ℝ) ^ 2 = 1 ^ 2
    nlinarith [Real.sin_sq_add_cos_sq (Real.pi / 2 * s)]
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 h

/-- The velocity of the arc is nowhere zero. -/
theorem deriv_greatArc_ne_zero (s : ℝ) : deriv greatArc s ≠ 0 := by
  intro h
  rw [(hasDerivAt_greatArc s).deriv] at h
  have h0 : -Real.sin (Real.pi / 2 * s) * (Real.pi / 2) = 0 :=
    congrArg (fun p : EuclideanSpace ℝ (Fin 4) => p 0) h
  have h2 : Real.cos (Real.pi / 2 * s) * (Real.pi / 2) = 0 :=
    congrArg (fun p : EuclideanSpace ℝ (Fin 4) => p 2) h
  have hpi : Real.pi / 2 ≠ 0 := (div_pos Real.pi_pos two_pos).ne'
  have h0' : Real.sin (Real.pi / 2 * s) = 0 := by
    rcases mul_eq_zero.1 h0 with h' | h'
    · linarith
    · exact absurd h' hpi
  have h2' : Real.cos (Real.pi / 2 * s) = 0 := by
    rcases mul_eq_zero.1 h2 with h' | h'
    · exact h'
    · exact absurd h' hpi
  nlinarith [Real.sin_sq_add_cos_sq (Real.pi / 2 * s)]

/-- For `s` in `[0, 1]` the angle `π s / 2` lies in `[0, π / 2]`. -/
theorem greatArc_angle_mem {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    Real.pi / 2 * s ∈ Set.Icc (0 : ℝ) (Real.pi / 2) := by
  have hpi := Real.pi_pos
  constructor
  · exact mul_nonneg (by linarith) hs.1
  · nlinarith [hs.2]

/-- The arc is injective on `[0, 1]`. -/
theorem injOn_greatArc : Set.InjOn greatArc (Set.Icc 0 1) := by
  intro s hs s' hs' h
  have h0 : Real.cos (Real.pi / 2 * s) = Real.cos (Real.pi / 2 * s') :=
    congrArg (fun p : EuclideanSpace ℝ (Fin 4) => p 0) h
  have hpi := Real.pi_pos
  have e := Real.injOn_cos ⟨(greatArc_angle_mem hs).1, by linarith [(greatArc_angle_mem hs).2]⟩
    ⟨(greatArc_angle_mem hs').1, by linarith [(greatArc_angle_mem hs').2]⟩ h0
  have hpi2 : Real.pi / 2 ≠ 0 := (div_pos Real.pi_pos two_pos).ne'
  exact mul_left_cancel₀ hpi2 e

/-- Between its ends the arc has positive first and third coordinates. -/
theorem greatArc_pos {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
    0 < Real.cos (Real.pi / 2 * s) ∧ 0 < Real.sin (Real.pi / 2 * s) := by
  have hpi := Real.pi_pos
  have h1 : 0 < Real.pi / 2 * s := mul_pos (by linarith) hs.1
  have h2 : Real.pi / 2 * s < Real.pi / 2 := by nlinarith [hs.2]
  exact ⟨Real.cos_pos_of_mem_Ioo ⟨by linarith, h2⟩, Real.sin_pos_of_pos_of_lt_pi h1 (by linarith)⟩

/-- Between its ends the arc does not meet the two great circles. -/
theorem greatArc_ne_greatCircle {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) (i : Fin 2) (t : ℝ) :
    greatArc s ≠ greatCircle i t := by
  intro h
  obtain ⟨hc, hsn⟩ := greatArc_pos hs
  fin_cases i
  · have h2 : Real.sin (Real.pi / 2 * s) = 0 :=
      congrArg (fun p : EuclideanSpace ℝ (Fin 4) => p 2) h
    linarith
  · have h0 : Real.cos (Real.pi / 2 * s) = 0 :=
      congrArg (fun p : EuclideanSpace ℝ (Fin 4) => p 0) h
    linarith

/-- The arc starts at the point `(1, 0, 0, 0)` of the first great circle. -/
theorem greatArc_zero : greatArc 0 = greatCircle 0 0 := by
  ext i
  fin_cases i <;> simp [greatArc, greatCircle]

/-- The arc ends at the point `(0, 0, 1, 0)` of the second great circle. -/
theorem greatArc_one : greatArc 1 = greatCircle 1 0 := by
  ext i
  fin_cases i <;> simp [greatArc, greatCircle]

/-- The Hopf link of the two great circles `z₂ = 0` and `z₁ = 0` of the 3-sphere with the
quarter of a great circle from `(1, 0, 0, 0)` to `(0, 0, 1, 0)` as its arc. -/
def greatHopf : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2 :=
  ArcLink.ofSphereCurve greatLink greatArc contDiff_greatArc greatArc_mem_sphere
    (fun s _ => deriv_greatArc_ne_zero s) injOn_greatArc
    (fun s hs i t h => greatArc_ne_greatCircle hs i t h)
    ⟨0, 1, 0, 0, by decide, greatArc_zero, greatArc_one, fun c h => by
      have e : deriv (fun u => (greatLink 0 u : EuclideanSpace ℝ (Fin 4))) 0 =
          !₂[-Real.sin 0, Real.cos 0, 0, 0] := (hasDerivAt_greatCircle_zero 0).deriv
      rw [(hasDerivAt_greatArc 0).deriv, e] at h
      have h2 : Real.cos (Real.pi / 2 * 0) * (Real.pi / 2) = c * 0 :=
        congrArg (fun p : EuclideanSpace ℝ (Fin 4) => p 2) h
      rw [mul_zero, Real.cos_zero, one_mul, mul_zero] at h2
      linarith [Real.pi_pos], fun c h => by
      have e : deriv (fun u => (greatLink 1 u : EuclideanSpace ℝ (Fin 4))) 0 =
          !₂[0, 0, -Real.sin 0, Real.cos 0] := (hasDerivAt_greatCircle_one 0).deriv
      rw [(hasDerivAt_greatArc 1).deriv, e] at h
      have h0 : -Real.sin (Real.pi / 2 * 1) * (Real.pi / 2) = c * 0 :=
        congrArg (fun p : EuclideanSpace ℝ (Fin 4) => p 0) h
      rw [mul_one, Real.sin_pi_div_two, mul_zero] at h0
      linarith [Real.pi_pos]⟩

/-- The link of the Hopf link with an arc is the link of the two great circles. -/
theorem greatHopf_link : greatHopf.link = greatLink := rfl

/-- The components of the Hopf link with an arc are the two great circles. -/
theorem greatHopf_link_apply (i : Fin 2) (t : ℝ) :
    (greatHopf.link i t : EuclideanSpace ℝ (Fin 4)) = greatCircle i t := rfl

/-- The arc of the Hopf link with an arc, as a curve in `ℝ⁴`. -/
theorem greatHopf_arcCoe (s : ℝ) : greatHopf.arcCoe s = greatArc s := rfl

/-! ### Complex coordinates -/

/-- The first complex coordinate `z₁ = x₀ + x₁ i` of the quaternion
`x = x₀ + x₁ i + x₂ j + x₃ k = z₁ + z₂ j`. -/
def coordOne : ℍ[ℝ] →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => ⟨x.re, x.imI⟩
      map_add' := fun x y => by apply Complex.ext <;> simp
      map_smul' := fun c x => by apply Complex.ext <;> simp }

/-- The second complex coordinate `z₂ = x₂ + x₃ i` of the quaternion
`x = x₀ + x₁ i + x₂ j + x₃ k = z₁ + z₂ j`. -/
def coordTwo : ℍ[ℝ] →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => ⟨x.imJ, x.imK⟩
      map_add' := fun x y => by apply Complex.ext <;> simp
      map_smul' := fun c x => by apply Complex.ext <;> simp }

/-- The first complex coordinate of a quaternion `x` is `x₀ + x₁ i`. -/
theorem coordOne_apply (x : ℍ[ℝ]) : coordOne x = ⟨x.re, x.imI⟩ := rfl

/-- The second complex coordinate of a quaternion `x` is `x₂ + x₃ i`. -/
theorem coordTwo_apply (x : ℍ[ℝ]) : coordTwo x = ⟨x.imJ, x.imK⟩ := rfl

/-- The norm of a quaternion in its complex coordinates. -/
theorem norm_sq_eq_coord (x : ℍ[ℝ]) : ‖x‖ ^ 2 = ‖coordOne x‖ ^ 2 + ‖coordTwo x‖ ^ 2 := by
  rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def', Complex.sq_norm,
    Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply, coordOne_apply, coordTwo_apply]
  ring

/-- Multiplication by `i` on the right: `(z₁, z₂) ↦ (i z₁, -i z₂)`. -/
theorem coord_mul_imUnit_zero (x : ℍ[ℝ]) :
    coordOne (x * imUnit 0) = Complex.I * coordOne x ∧
      coordTwo (x * imUnit 0) = -(Complex.I * coordTwo x) := by
  simp only [coordOne_apply, coordTwo_apply]
  rw [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
  refine ⟨Complex.ext ?_ ?_, Complex.ext ?_ ?_⟩
  · show x.re * 0 - x.imI * 1 - x.imJ * 0 - x.imK * 0 = _
    simp
  · show x.re * 1 + x.imI * 0 + x.imJ * 0 - x.imK * 0 = _
    simp
  · show x.re * 0 - x.imI * 0 + x.imJ * 0 + x.imK * 1 = _
    simp
  · show x.re * 0 + x.imI * 0 - x.imJ * 1 + x.imK * 0 = _
    simp

/-- Multiplication by `j` on the right: `(z₁, z₂) ↦ (-z₂, z₁)`. -/
theorem coord_mul_imUnit_one (x : ℍ[ℝ]) :
    coordOne (x * imUnit 1) = -coordTwo x ∧ coordTwo (x * imUnit 1) = coordOne x := by
  simp only [coordOne_apply, coordTwo_apply]
  rw [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
  refine ⟨Complex.ext ?_ ?_, Complex.ext ?_ ?_⟩
  · show x.re * 0 - x.imI * 0 - x.imJ * 1 - x.imK * 0 = _
    simp
  · show x.re * 0 + x.imI * 0 + x.imJ * 0 - x.imK * 1 = _
    simp
  · show x.re * 1 - x.imI * 0 + x.imJ * 0 + x.imK * 0 = _
    simp
  · show x.re * 0 + x.imI * 1 - x.imJ * 0 + x.imK * 0 = _
    simp

/-- Multiplication by `k` on the right: `(z₁, z₂) ↦ (i z₂, i z₁)`. -/
theorem coord_mul_imUnit_two (x : ℍ[ℝ]) :
    coordOne (x * imUnit 2) = Complex.I * coordTwo x ∧
      coordTwo (x * imUnit 2) = Complex.I * coordOne x := by
  simp only [coordOne_apply, coordTwo_apply]
  rw [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
  refine ⟨Complex.ext ?_ ?_, Complex.ext ?_ ?_⟩
  · show x.re * 0 - x.imI * 0 - x.imJ * 0 - x.imK * 1 = _
    simp
  · show x.re * 0 + x.imI * 0 + x.imJ * 1 - x.imK * 0 = _
    simp
  · show x.re * 0 - x.imI * 1 + x.imJ * 0 + x.imK * 0 = _
    simp
  · show x.re * 1 + x.imI * 0 - x.imJ * 0 + x.imK * 0 = _
    simp

/-- The function `ζ = z₁ z₂` on the quaternions; on the unit sphere it vanishes exactly on the
two great circles `z₂ = 0` and `z₁ = 0`. -/
def hopfFn (x : ℍ[ℝ]) : ℂ := coordOne x * coordTwo x

/-- The function `z₁ z₂` is differentiable, with derivative `z₁ dz₂ + z₂ dz₁`. -/
theorem hasFDerivAt_hopfFn (x : ℍ[ℝ]) :
    HasFDerivAt hopfFn (coordOne x • coordTwo + coordTwo x • coordOne) x :=
  coordOne.hasFDerivAt.mul coordTwo.hasFDerivAt

/-- The function `z₁ z₂` is smooth. -/
theorem contDiff_hopfFn : ContDiff ℝ ∞ hopfFn :=
  coordOne.contDiff.mul coordTwo.contDiff

/-- The derivative of `z₁ z₂` along the frame: `z₁ z₂(x u_a) + z₂ z₁(x u_a)`. -/
theorem frameDeriv_hopfFn (a : Fin 3) (x : ℍ[ℝ]) :
    frameDeriv a hopfFn x =
      coordOne x * coordTwo (x * imUnit a) + coordTwo x * coordOne (x * imUnit a) := by
  rw [frameDeriv_eq_of_hasFDerivAt a (hasFDerivAt_hopfFn x)]
  rfl

/-- The function `z₁ z₂` is constant along `e₁`, whose flow is `(z₁, z₂) ↦ (e^{is} z₁,
e^{-is} z₂)`. -/
theorem frameDeriv_hopfFn_zero (x : ℍ[ℝ]) : frameDeriv 0 hopfFn x = 0 := by
  rw [frameDeriv_hopfFn, (coord_mul_imUnit_zero x).1, (coord_mul_imUnit_zero x).2]
  ring

/-- The derivative of `z₁ z₂` along `e₂` is `z₁² - z₂²`. -/
theorem frameDeriv_hopfFn_one (x : ℍ[ℝ]) :
    frameDeriv 1 hopfFn x = coordOne x ^ 2 - coordTwo x ^ 2 := by
  rw [frameDeriv_hopfFn, (coord_mul_imUnit_one x).1, (coord_mul_imUnit_one x).2]
  ring

/-- The derivative of `z₁ z₂` along `e₃` is `i (z₁² + z₂²)`. -/
theorem frameDeriv_hopfFn_two (x : ℍ[ℝ]) :
    frameDeriv 2 hopfFn x = Complex.I * (coordOne x ^ 2 + coordTwo x ^ 2) := by
  rw [frameDeriv_hopfFn, (coord_mul_imUnit_two x).1, (coord_mul_imUnit_two x).2]
  ring

/-! ### The circles and the arc as quaternions -/

/-- On the first great circle the coordinate `z₁` is `cos t + i sin t`. -/
theorem coordOne_greatCircle_zero (t : ℝ) :
    coordOne (toQuaternion (greatCircle 0 t)) = ⟨Real.cos t, Real.sin t⟩ := rfl

/-- The coordinate `z₂` vanishes on the first great circle. -/
theorem coordTwo_greatCircle_zero (t : ℝ) : coordTwo (toQuaternion (greatCircle 0 t)) = 0 := rfl

/-- The coordinate `z₁` vanishes on the second great circle. -/
theorem coordOne_greatCircle_one (t : ℝ) : coordOne (toQuaternion (greatCircle 1 t)) = 0 := rfl

/-- On the second great circle the coordinate `z₂` is `cos t + i sin t`. -/
theorem coordTwo_greatCircle_one (t : ℝ) :
    coordTwo (toQuaternion (greatCircle 1 t)) = ⟨Real.cos t, Real.sin t⟩ := rfl

/-- On the arc the coordinate `z₁` is the real number `cos (π s / 2)`. -/
theorem coordOne_greatArc (s : ℝ) :
    coordOne (toQuaternion (greatArc s)) = ⟨Real.cos (Real.pi / 2 * s), 0⟩ := rfl

/-- On the arc the coordinate `z₂` is the real number `sin (π s / 2)`. -/
theorem coordTwo_greatArc (s : ℝ) :
    coordTwo (toQuaternion (greatArc s)) = ⟨Real.sin (Real.pi / 2 * s), 0⟩ := rfl

/-- A unit quaternion lies on the first great circle exactly when `z₂ = 0`. -/
theorem exists_eq_greatCircle_zero_iff {x : ℍ[ℝ]} (hx : ‖x‖ = 1) :
    (∃ t, x = toQuaternion (greatCircle 0 t)) ↔ coordTwo x = 0 := by
  constructor
  · rintro ⟨t, rfl⟩
    rfl
  · intro h
    have h1 : x.imJ = 0 := congrArg Complex.re h
    have h2 : x.imK = 0 := congrArg Complex.im h
    have hn : x.re ^ 2 + x.imI ^ 2 = 1 := by
      have e := norm_sq_eq_coord x
      rw [hx, h, norm_zero, Complex.sq_norm, Complex.normSq_apply, coordOne_apply] at e
      nlinarith
    obtain ⟨t, hc, hs⟩ := Knot.exists_cos_eq_sin_eq hn
    refine ⟨t, ?_⟩
    ext
    · exact hc.symm
    · exact hs.symm
    · exact h1
    · exact h2

/-- A unit quaternion lies on the second great circle exactly when `z₁ = 0`. -/
theorem exists_eq_greatCircle_one_iff {x : ℍ[ℝ]} (hx : ‖x‖ = 1) :
    (∃ t, x = toQuaternion (greatCircle 1 t)) ↔ coordOne x = 0 := by
  constructor
  · rintro ⟨t, rfl⟩
    rfl
  · intro h
    have h1 : x.re = 0 := congrArg Complex.re h
    have h2 : x.imI = 0 := congrArg Complex.im h
    have hn : x.imJ ^ 2 + x.imK ^ 2 = 1 := by
      have e := norm_sq_eq_coord x
      rw [hx, h, norm_zero, Complex.sq_norm, Complex.normSq_apply, coordTwo_apply] at e
      nlinarith
    obtain ⟨t, hc, hs⟩ := Knot.exists_cos_eq_sin_eq hn
    refine ⟨t, ?_⟩
    ext
    · exact h1
    · exact h2
    · exact hc.symm
    · exact hs.symm

/-- A unit quaternion lies on the link of `greatHopf` exactly when `z₁ z₂ = 0`. -/
theorem exists_eq_greatHopf_link_iff {x : ℍ[ℝ]} (hx : ‖x‖ = 1) :
    (∃ i t, x = toQuaternion (greatHopf.link i t)) ↔ hopfFn x = 0 := by
  rw [hopfFn, mul_eq_zero, ← exists_eq_greatCircle_one_iff hx,
    ← exists_eq_greatCircle_zero_iff hx]
  constructor
  · rintro ⟨i, t, h⟩
    fin_cases i
    · exact Or.inr ⟨t, h⟩
    · exact Or.inl ⟨t, h⟩
  · rintro (⟨t, h⟩ | ⟨t, h⟩)
    · exact ⟨1, t, h⟩
    · exact ⟨0, t, h⟩

/-- A unit quaternion `x` with `x₁ ≠ 0` on which `z₂` does not vanish lies in the complement of
the two circles and the arc. -/
theorem mem_complement_greatHopf {x : ℍ[ℝ]} (hx : ‖x‖ = 1) (h1 : x.imI ≠ 0)
    (h2 : coordTwo x ≠ 0) : x ∈ greatHopf.complement := by
  refine ⟨hx, ?_⟩
  rintro (⟨i, t, h⟩ | ⟨s, -, h⟩)
  · fin_cases i
    · exact h2 (h ▸ coordTwo_greatCircle_zero t)
    · exact h1 (h ▸ rfl)
  · exact h1 (h ▸ rfl)

/-- The unit quaternion `cos r i + sin r k`, at distance `r` from the circle `z₂ = 0`. -/
def nearPoint (r : ℝ) : ℍ[ℝ] := ⟨0, Real.cos r, 0, Real.sin r⟩

/-- The quaternion `cos r i + sin r k` has norm one. -/
theorem norm_nearPoint (r : ℝ) : ‖nearPoint r‖ = 1 := by
  have h : ‖nearPoint r‖ ^ 2 = 1 ^ 2 := by
    rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
    show (0 : ℝ) ^ 2 + Real.cos r ^ 2 + 0 ^ 2 + Real.sin r ^ 2 = 1 ^ 2
    nlinarith [Real.sin_sq_add_cos_sq r]
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 h

/-- At the point `cos r i + sin r k` the coordinate `z₂` has absolute value `sin r`, for
`sin r ≥ 0`. -/
theorem norm_coordTwo_nearPoint {r : ℝ} (hr : 0 ≤ Real.sin r) :
    ‖coordTwo (nearPoint r)‖ = Real.sin r := by
  have h : coordTwo (nearPoint r) = ⟨0, Real.sin r⟩ := rfl
  rw [h, Complex.norm_eq_sqrt_sq_add_sq]
  simp [Real.sqrt_sq hr]

/-- For `0 < r < π / 2` the point `cos r i + sin r k` lies in the complement of the two great
circles and the arc. -/
theorem nearPoint_mem_complement {r : ℝ} (h0 : 0 < r) (h1 : r < Real.pi / 2) :
    nearPoint r ∈ greatHopf.complement := by
  have hc : 0 < Real.cos r := Real.cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  have hs : 0 < Real.sin r := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith)
  refine mem_complement_greatHopf (norm_nearPoint r) hc.ne' fun h => ?_
  have h2 : Real.sin r = 0 := congrArg Complex.im h
  linarith

/-! ### Smooth functions on subsets of the sphere -/

/-- The radial retraction `x ↦ x / ‖x‖` is smooth away from the origin. -/
theorem contDiffOn_normalize : ContDiffOn ℝ ∞ (fun x : ℍ[ℝ] => ‖x‖⁻¹ • x) {x | x ≠ 0} := by
  intro x hx
  exact (((contDiffAt_norm ℝ hx).inv (norm_ne_zero_iff.2 hx)).smul contDiffAt_id).contDiffWithinAt

/-- A function that is smooth on a set `U` of quaternions is smooth, in the sense of
`SingularInstanton.SmoothOn`, on every subset of the unit sphere that lies in `U`. -/
theorem SmoothOn.of_contDiffOn {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℍ[ℝ] → F} {U V : Set ℍ[ℝ]} (hf : ContDiffOn ℝ ∞ f U) (hVU : V ⊆ U)
    (hV : V ⊆ sphere 0 1) : SmoothOn f V := by
  have h0 : {x : ℍ[ℝ] | ‖x‖⁻¹ • x ∈ V} ⊆ {x | x ≠ 0} := by
    intro x hx h
    have h1 : ‖‖x‖⁻¹ • x‖ = 1 := mem_sphere_zero_iff_norm.1 (hV hx)
    rw [h, smul_zero, norm_zero] at h1
    exact zero_ne_one h1
  exact hf.comp (contDiffOn_normalize.mono h0) fun x hx => hVU hx

/-- A smooth function on the quaternions is smooth on every subset of the unit sphere. -/
theorem SmoothOn.of_contDiff {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℍ[ℝ] → F} (hf : ContDiff ℝ ∞ f) {V : Set ℍ[ℝ]} (hV : V ⊆ sphere 0 1) : SmoothOn f V :=
  SmoothOn.of_contDiffOn hf.contDiffOn (Set.subset_univ V) hV

end SingularInstanton
