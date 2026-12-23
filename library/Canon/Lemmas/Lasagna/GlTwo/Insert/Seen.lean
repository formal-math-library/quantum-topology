/-
The directions that see the middle link, and the spheres of the parts.
-/
import Canon.Lemmas.Lasagna.GlTwo.Insert.Agree
import Canon.Lemmas.Lasagna.GlTwo.Insert.MiddleModel

/-!
# The middle link seen from the parts

Where the map of the inner diagram takes values in the surface outside the core, the direction is
in the cap, so core and cap hold a neighbourhood of that point.  The middle sphere is seen from the
two parts by the one diffeomorphism of the coordinates of the middle ball, and the trivial twist
fits it.

## Main results

* `InsertPlan.IsGood.eventually_isSeen`: core and cap near the surface.
* `InsertPlan.IsGood.coneDir_middle`, `InsertPlan.IsGood.output_inner`: the middle sphere.
* `InsertPlan.IsGood.fits_outer`, `InsertPlan.IsGood.fits_inner`: the twists fit.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric

noncomputable section

namespace Lasagna.GlTwo

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- Near a vector in the direction of a point of the cap the directions are in the cap. -/
theorem eventually_skyPoint_dir {X : Type*} [TopologicalSpace X] {f : X → E4} {a : X}
    (hf : ContinuousAt f a) {ε : ℝ} {x : R3} (hx : ‖x‖ < ε) (h0 : f a ≠ 0)
    (he : ‖f a‖⁻¹ • f a = (skyPoint x : E4)) :
    ∀ᶠ b in 𝓝 a, ∃ y : R3, ‖y‖ < ε ∧ ‖f b‖⁻¹ • f b = (skyPoint y : E4) := by
  have hm : ∀ y : R3, Knot.mirrorMap (Knot.mirrorMap y) = y := fun y => by
    simp only [Knot.mirrorMap_apply]
    ext j
    fin_cases j <;> simp
  set g : X → E4 := fun b => ‖f b‖⁻¹ • f b
  have hg : ContinuousAt g a := (hf.norm.inv₀ (norm_ne_zero_iff.2 h0)).smul hf
  have h3 : g a 3 ≠ 1 := by
    rw [show g a = (skyPoint x : E4) from he]
    exact Knot.apply_three_ne_one_of_ne_spherePole (Knot.stereoInv_ne_spherePole _)
  have hs : ContinuousAt (fun b => Knot.mirrorMap (Knot.stereoProj (g b))) a :=
    Knot.mirrorMap.continuous.continuousAt.comp
      ((Knot.contDiffOn_stereoProj.continuousOn.continuousAt
        ((isOpen_ne_fun (PiLp.continuous_apply 2 _ (3 : Fin 4)) continuous_const).mem_nhds h3)).comp
          hg)
  have hsa : Knot.mirrorMap (Knot.stereoProj (g a)) = x := by
    rw [show g a = (skyPoint x : E4) from he, skyPoint, Knot.stereoProj_stereoInv, hm]
  filter_upwards [hs.norm.eventually_lt_const
      (show ‖Knot.mirrorMap (Knot.stereoProj (g a))‖ < ε by rwa [hsa]), hf.eventually_ne h0,
    hg.eventually ((isOpen_ne_fun (PiLp.continuous_apply 2 _ (3 : Fin 4))
      continuous_const).mem_nhds h3)] with b hb hb0 hb3
  refine ⟨_, hb, ?_⟩
  have hn : ‖g b‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hb0)]
  set u : S3 := ⟨g b, mem_sphere_zero_iff_norm.2 hn⟩
  have hu : u ≠ Knot.spherePole := fun e => hb3 (by
    show (u : E4) 3 = 1
    rw [e, spherePole_eq_pole]
    simp [Pole.pole])
  rw [skyPoint, hm, Knot.stereoInv_stereoProj_of_ne_spherePole (y := u) hu]

variable {ι₁ ι₂ : Type} [Finite ι₁] [Finite ι₂] {L₁ : ι₁ → SphereLink} {L₂ : ι₂ → SphereLink}
  {K T : SphereLink} {D₁ : Lasagna.Diagram L₁ K}
  {D₂ : Lasagna.Diagram (fun i : Option ι₂ => i.elim K L₂) T}
  {D : Lasagna.Diagram (Sum.elim L₁ L₂) T}

namespace InsertPlan.IsGood

variable {S : InsertPlan D₁ D₂ D} {ρ ε : ℝ} (hS : S.IsGood ρ ε) (hρ : 0 < ρ)
include hS

include hρ in
/-- Off the core the inner map takes into the surface only directions of the cap. -/
theorem exists_skyPoint_of_innerMap_mem {w : R3 × ℝ} (hw : ρ ≤ ‖spaceToBall w‖)
    (hm : hS.innerMap w ∈ D₁.surface.carrier) :
    ∃ x : R3, ‖x‖ < ε ∧ ‖spaceToBall w‖⁻¹ • spaceToBall w = (skyPoint x : E4) := by
  set u := ‖spaceToBall w‖⁻¹ • spaceToBall w
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hρ.trans_le hw).ne']
  obtain ⟨r, hr, hr1, e, -⟩ := hS.shrink_off _ hw (norm_spaceToBall_le_one w)
  rw [(hS.innerMap_of_view hu hr hr1 (w := w) (by rw [view_inner, e])).2] at hm
  obtain ⟨x, hx, ex⟩ := hS.cap ⟨u, mem_sphere_zero_iff_norm.2 hu⟩
    ((coe_mem_carrier_iff D₁ _).1 hm)
  exact ⟨x, hx, congrArg Subtype.val ex⟩

include hρ in
/-- **Core and cap hold a neighbourhood of the points taken into the surface.** -/
theorem eventually_isSeen {w : R3 × ℝ} (hm : hS.innerMap w ∈ D₁.surface.carrier) :
    ∀ᶠ w' in 𝓝 w, IsSeen ρ ε w' := by
  have hc := contDiff_spaceToBall.continuous.continuousAt (x := w)
  rcases lt_or_ge ‖spaceToBall w‖ ρ with h | h
  · exact (hc.norm.eventually_lt_const h).mono fun _ h' => Or.inl h'
  · obtain ⟨x, hx, e⟩ := hS.exists_skyPoint_of_innerMap_mem hρ h hm
    filter_upwards [eventually_skyPoint_dir hc hx (norm_pos_iff.1 (hρ.trans_le h)) e] with w' hw'
    rcases lt_or_ge ‖spaceToBall w'‖ ρ with h' | h'
    exacts [Or.inl h', Or.inr ⟨h', Or.inr hw'⟩]

/-- The middle sphere seen in the directions at the cone point is that of the coordinates. -/
theorem coneDir_middle (p : ℝ) : S.outerFrame.coneDir none p = S.middle.sphereDiffeo 0 := by
  have hA : ∀ v : E4, S.outerFrame.coneLinear none p v = v := fun v => by
    show (S.outerFrame.coneLinear none p : E4 →L[ℝ] E4) v = v
    rw [BallFrame.coneLinear_coe, ← BallFrame.linearPart_chartMap, hS.linearPart_middle p]
    rfl
  refine Diffeomorph.ext fun x => congrArg (S.middle.sphereDiffeo 0) (Subtype.ext ?_)
  show (dirDiffeo (S.outerFrame.coneLinear none p) x : E4) = x
  rw [coe_dirDiffeo, hA, mem_sphere_zero_iff_norm.1 x.2, inv_one, one_smul]

/-- It is the outer sphere of the inner frame. -/
theorem output_inner (p : ℝ) : S.innerFrame.view.output p = S.middle.sphereDiffeo 0 :=
  Diffeomorph.ext fun x => Subtype.ext (by
    show S.middle.coord (0, (S.shrink.sphereDiffeo 0 x : E4)) = _
    rw [hS.shrink_sphere]
    rfl)

/-- The inner twists fit. -/
theorem fits_inner (j : ι₁) (p : ℝ) :
    (S.innerTwists j).Fits p (S.innerFrame.coneDir j p ⁻¹' (L₁ j).carrier) :=
  Twist.Fits.of_eq (hS.inner_fits j) rfl rfl

/-- The outer twists fit, the trivial one for a cap in the unit ball. -/
theorem fits_outer (hε : ε ≤ 1) (i : Option ι₂) (p : ℝ) :
    (S.outerTwists i).Fits p (S.outerFrame.coneDir i p ⁻¹' (i.elim K L₂).carrier) := by
  cases i with
  | none =>
    intro x hx
    rw [mem_preimage, hS.coneDir_middle] at hx
    obtain ⟨y, hy, rfl⟩ := hS.cap x hx
    show ((Twist.const (0 : R3) 1 one_pos : Twist ℝ).gamma p (skyPoint y) : E4) 3 < 0
    rw [Twist.gamma_const_zero_one]
    exact Twist.stereoInv_apply_three_neg (by rw [norm_mirrorMap]; exact hy.trans_le hε)
  | some i => exact Twist.Fits.of_eq (hS.outer_fits i) rfl rfl

/-- The pole of the inner frame is off the middle link. -/
theorem pole_inner (p : ℝ) : S.innerFrame.view.output p Pole.pole ∉ K.carrier := by
  rw [hS.output_inner p]
  exact hS.middle_pole

end InsertPlan.IsGood

end Lasagna.GlTwo

end
