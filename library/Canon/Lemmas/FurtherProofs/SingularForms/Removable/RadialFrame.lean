/-
Frames with radial potentials near the boundary of a ball.
-/
import Canon.Lemmas.Analysis.Seeley.BallExtension
import Canon.Lemmas.FurtherProofs.SingularForms.Removable.BoundedForm
import Canon.Lemmas.FurtherProofs.SingularForms.SmoothFrame

/-!
# Radial frames

Let a connection have a frame with a smooth potential over a ball which touches the origin.  If the
covariant derivatives of its curvature are bounded, then it has another frame over the part of the
ball near the origin, in which the potential is smooth also at the origin and vanishes in the
directions of the rays.

## Main results

* `FurtherProofs.InstantonKnot.exists_isFrameChange_conj`: conjugation with a smooth function.
* `FurtherProofs.InstantonKnot.exists_isFrameChange_radial`: radial frames.
-/

open Set Metric Filter Topology Module Manifold
open FurtherProofs.PropertyP.Local (formCurvature gaugeForm gaugeForm_apply contDiffAt_gaugeForm)
open SingularInstanton (mul_star_of_norm_eq_one star_mul_of_norm_eq_one)
open scoped ContDiff Quaternion Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : E → ℍ[ℝ]} {x : E}
  {α : E → E →L[ℝ] ℍ[ℝ]} {U : Set E}

/-- Changes of frames on a vector space. -/
theorem isFrameChange_iff {β α : E →L[ℝ] ℍ[ℝ]} {c : E → automorphisms} :
    IsFrameChange (I := 𝓘(ℝ, E)) x β α c ↔ (∀ q, ContDiffAt ℝ ∞ (fun z => (c z).1 q) x) ∧
      ∀ q v, fderiv ℝ (fun z => (c z).1 q) x v = (c x).1 ⁅β v, q⁆ - ⁅α v, (c x).1 q⁆ :=
  ⟨fun h => ⟨fun q => (h.contMDiffAt q).contDiffAt, fun q v => by
    rw [← mfderiv_eq_fderiv]
    exact h.mfderiv_apply q v⟩, fun h => ⟨fun q => (h.1 q).contMDiffAt, fun q v => by
      rw [mfderiv_eq_fderiv]
      exact h.2 q v⟩⟩

/-- **Conjugation with a smooth function** is a change of frames. -/
theorem exists_isFrameChange_conj (hU : IsOpen U) (hu : ContDiffOn ℝ ∞ u U)
    (hu1 : ∀ z ∈ U, ‖u z‖ = 1) : ∃ c : E → automorphisms, ∀ z ∈ U,
      IsFrameChange (I := 𝓘(ℝ, E)) z (gaugeForm u α z : E →L[ℝ] ℍ[ℝ]) (α z) c := by
  have : StarModule ℝ ℍ[ℝ] := ⟨fun s q => by ext <;> simp⟩
  have h1 (w : ℍ[ℝ]) : ∃ g : automorphisms, ‖w‖ = 1 → ∀ q, g.1 q = w * q * star w := by
    by_cases hw : ‖w‖ = 1
    · have h2 := star_mul_of_norm_eq_one hw
      exact ⟨⟨LinearIsometry.toLinearIsometryEquiv
        ⟨(LinearMap.mulLeft ℝ w).comp (LinearMap.mulRight ℝ (star w)), fun q => by simp [hw]⟩ rfl,
        fun p q => by
          show w * (p * q * star w) = w * (p * star w) * (w * (q * star w))
          rw [mul_assoc w (p * star w), ← mul_assoc (p * star w), mul_assoc p (star w), h2, mul_one,
            mul_assoc p]⟩, fun _ q => (mul_assoc _ _ _).symm⟩
    · exact ⟨1, fun h => (hw h).elim⟩
  choose c hc using h1
  have hcu {z : E} (hz : z ∈ U) (q : ℍ[ℝ]) : (fun y => (c (u y)).1 q) =ᶠ[𝓝 z]
      fun y => u y * q * star (u y) :=
    eventually_of_mem (hU.mem_nhds hz) fun y hy => hc _ (hu1 y hy) q
  refine ⟨fun z => c (u z), fun z hz => isFrameChange_iff.2 ⟨fun q => ?_, fun q v => ?_⟩⟩
  · have h2 := hu.contDiffAt (hU.mem_nhds hz)
    exact ((h2.mul contDiffAt_const).mul ((starL' ℝ : ℍ[ℝ] ≃L[ℝ] ℍ[ℝ]).contDiff.contDiffAt.comp z
      h2)).congr_of_eventuallyEq (hcu hz q)
  · have h2 := ((hu.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
    have h3 : HasFDerivAt (fun y => star (u y)) _ z := h2.star
    have h4 : HasFDerivAt (fun y => u y * q * star (u y)) _ z := (h2.mul_const' q).mul' h3
    have h5 := mul_star_of_norm_eq_one (hu1 z hz)
    have h5' := star_mul_of_norm_eq_one (hu1 z hz)
    have h6 := DFunLike.congr_fun ((h2.mul' h3).unique ((hasFDerivAt_const (1 : ℍ[ℝ])
      z).congr_of_eventuallyEq (eventually_of_mem (hU.mem_nhds hz) fun y hy =>
        mul_star_of_norm_eq_one (hu1 y hy)))) v
    have h7 : (u z)⁻¹ = star (u z) := inv_eq_of_mul_eq_one_right h5
    rw [(hcu hz q).fderiv_eq, h4.fderiv, hc _ (hu1 z hz), hc _ (hu1 z hz), gaugeForm_apply, h7]
    have h8 (p : ℍ[ℝ]) : u z * (star (u z) * p) = p := by rw [← mul_assoc, h5, one_mul]
    have h9 : star (fderiv ℝ u z v) = -(star (u z) * (fderiv ℝ u z v * star (u z))) := by
      simp only [add_apply, smul_apply, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
        MulOpposite.unop_op, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        starL'_apply, zero_apply] at h6
      rw [← mul_neg, ← eq_neg_of_add_eq_zero_left h6, ← mul_assoc, h5', one_mul]
    simp only [add_apply, smul_apply, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
      MulOpposite.unop_op, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      starL'_apply, h9, Ring.lie_def, mul_add, add_mul, mul_sub, sub_mul, mul_assoc, h8, h5,
      mul_one, mul_neg]
    abel

/-- The imaginary part of a one-form gives the same connection. -/
theorem exists_imaginary (b : E → E →L[ℝ] ℍ[ℝ]) : ∃ b' : E → E →L[ℝ] ℍ[ℝ],
    (∀ x, ContDiffAt ℝ ∞ b x → ContDiffAt ℝ ∞ b' x) ∧
      ∀ x v, (b' x v).re = 0 ∧ (∀ q : ℍ[ℝ], ⁅b' x v, q⁆ = ⁅b x v, q⁆) ∧
        (b x v = 0 → b' x v = 0) := by
  set L : ℍ[ℝ] →L[ℝ] ℍ[ℝ] := .id ℝ ℍ[ℝ] - (innerSL ℝ (1 : ℍ[ℝ])).smulRight 1
  have hL (p : ℍ[ℝ]) : L p = p - p.re • 1 := by simp [L, Quaternion.inner_def]
  refine ⟨fun x => L.comp (b x), fun x h => contDiffAt_const.clm_comp h,
    fun x v => ⟨?_, fun q => ?_, fun h => ?_⟩⟩
  · rw [ContinuousLinearMap.comp_apply, hL]
    simp
  · rw [ContinuousLinearMap.comp_apply, hL, Ring.lie_def, Ring.lie_def, sub_mul, mul_sub,
      smul_one_mul, mul_smul_one, sub_sub_sub_cancel_right]
  · rw [ContinuousLinearMap.comp_apply, h, map_zero]

/-- Only the commutators with the potentials matter. -/
theorem IsFrameChange.congr_potential {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {x : M}
    {β β' α : TangentSpace I x →L[ℝ] ℍ[ℝ]} {r : M → automorphisms}
    (h : IsFrameChange x β α r) (hβ : ∀ X (q : ℍ[ℝ]), ⁅β' X, q⁆ = ⁅β X, q⁆) :
    IsFrameChange x β' α r :=
  ⟨h.contMDiffAt, fun q X => by rw [h.mfderiv_apply, hβ]⟩

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  {α b : X × ℂ → X × ℂ →L[ℝ] ℍ[ℝ]} {D : Set (X × ℂ)} {r : X × ℂ → automorphisms} {c : X × ℂ} {R : ℝ}

/-- **Frames near the boundary of a ball**, in which the potential is smooth at a point of the
boundary, and vanishes in the directions of the lines through the point. -/
theorem exists_isFrameChange_radial (h1 : ‖c.1‖ < R) (h2 : ‖c.2‖ = R)
    (hb : ContDiffOn ℝ ∞ b (ball c R)) (h0 : ∀ x ∈ ball c R, ∀ v, (b x v).re = 0)
    (hF : ∀ v w l, ∃ C, ∀ x ∈ ball c R,
      ‖iteratedCovDeriv b (fun y => formCurvature b y v w) l x‖ ≤ C)
    (hr : ∀ z ∈ ball c R, z ∈ D → IsFrameChange (I := 𝓘(ℝ, X × ℂ)) z (b z) (α z) r) :
    ∃ δ > 0, ∃ (s : X × ℂ → automorphisms) (B : X × ℂ → X × ℂ →L[ℝ] ℍ[ℝ]),
      ContDiffOn ℝ ∞ B (ball 0 δ) ∧ (∀ z ∈ ball (0 : X × ℂ) δ, B z z = 0 ∧ ∀ v, (B z v).re = 0) ∧
        ∀ z ∈ ball c R, z ∈ ball (0 : X × ℂ) δ → z ∈ D →
          IsFrameChange (I := 𝓘(ℝ, X × ℂ)) z (B z) (α z) s := by
  obtain ⟨u, hu, hu1, hb'⟩ := exists_gaugeForm_bounded hb h0 hF
  have h3 (z) (hz : z ∈ ball c R) : ContDiffAt ℝ ∞ (gaugeForm u b) z :=
    contDiffAt_gaugeForm (hu.contDiffAt (isOpen_ball.mem_nhds hz)) (norm_ne_zero_iff.1 (by
      rw [hu1 z hz]; exact one_ne_zero)) (hb.contDiffAt (isOpen_ball.mem_nhds hz))
  obtain ⟨g, O, hO, h0O, hg, hgu⟩ := SeeleyExtension.exists_contDiffOn_extension_ball
    (fun z hz => (h3 z hz).contDiffWithinAt) hb' (x := 0) (by simpa using h1) (by simpa using h2)
  obtain ⟨δ, hδ, hδO⟩ := Metric.isOpen_iff.1 hO _ h0O
  obtain ⟨b', hbs, hbb⟩ := exists_imaginary g
  have : StarModule ℝ ℍ[ℝ] := ⟨fun s a => by rw [star_trivial s]; exact Quaternion.star_smul s a⟩
  have hbs' (z) (hz : z ∈ ball (0 : X × ℂ) δ) : ContDiffAt ℝ ∞ b' z :=
    hbs z (hg.contDiffAt (hO.mem_nhds (hδO hz)))
  obtain ⟨w, hw, hwu, hwr⟩ := Gauge.RadialGauge.exists_unitary_radial
    (fun z hz => (hbs' z hz).contDiffWithinAt) fun z _ v => Quaternion.star_eq_neg.2 (hbb z v).1
  have hw1 (z) (hz : z ∈ ball (0 : X × ℂ) δ) : ‖w z‖ = 1 :=
    CStarRing.norm_of_mem_unitary (hwu z hz)
  obtain ⟨B, hBs, hB⟩ := exists_imaginary (gaugeForm w b')
  obtain ⟨c₁, hc₁⟩ := exists_isFrameChange_conj (α := b) isOpen_ball hu hu1
  obtain ⟨c₂, hc₂⟩ := exists_isFrameChange_conj (α := b') isOpen_ball hw hw1
  refine ⟨δ, hδ, fun z => r z * c₁ z * c₂ z, B, fun z hz => (hBs z ?_).contDiffWithinAt,
    fun z hz => ⟨(hB z z).2.2 ?_, fun v => (hB z v).1⟩, fun z hz hz' hzD => ?_⟩
  · exact contDiffAt_gaugeForm (hw.contDiffAt (isOpen_ball.mem_nhds hz)) (norm_ne_zero_iff.1 (by
      rw [hw1 z hz]; exact one_ne_zero)) (hbs' z hz)
  · rw [gaugeForm_apply, ← eq_inv_of_mul_eq_one_left (Unitary.mem_iff.1 (hwu z hz)).1]
    exact (hwr z hz).2
  · refine (((hr z hz hzD).mul (hc₁ z hz)).congr_potential (β' := b' z) fun v q => ?_).mul
      ((hc₂ z hz').congr_potential fun v q => (hB z v).2.1 q)
    exact ((hbb z v).2.1 q).trans
      (congrArg (fun L : X × ℂ →L[ℝ] ℍ[ℝ] => ⁅L v, q⁆) (hgu z (hδO hz') hz))

end FurtherProofs.InstantonKnot
