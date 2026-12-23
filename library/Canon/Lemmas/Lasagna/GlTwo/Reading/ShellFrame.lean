/-
A frame of a shell that gathers the cobordism over the place of its inner ball.
-/
import Canon.Lemmas.Lasagna.GlTwo.Coned.AxialView
import Canon.Lemmas.Lasagna.GlTwo.Coned.ChainFrame
import Canon.Lemmas.Lasagna.GlTwo.Reading.Shell
import Canon.Lemmas.Lasagna.GlTwo.Reading.Untwisted

/-!
# A stretched frame of a shell

The ball stretched along its spheres by a similarity of factor `Λ`, all of it in the shell and
none of it near the centre, and the inner ball stretched alike give a frame of a shell.  Its
straightened view and collapse are those of the concentric ball, followed by the stretch; so for
large `Λ` the inner link is seen in a cap about the pole and the untwisted reading is explicit.

## Main definitions and results

* `Lasagna.GlTwo.ShellWidths`, `Lasagna.GlTwo.IsShellOver.exists_shellWidths`: a width of the
  collar and a radius of straightening that serve for every stretch.
* `IsShellOver.stretchedFrame`, `ShellWidths.setup`: the frame and its setup.
* `IsShellOver.exists_cap`: the cap.
* `ShellWidths.plainMap_eq`: the untwisted map.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric

noncomputable section

namespace Lasagna.GlTwo

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- A family of stages that rests near the radius `0` gives a smooth map. -/
theorem contDiff_sphereWise_of_rest {g : ℝ → S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3}
    (hg : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun q : ℝ × S3 => g q.1 q.2) {δ : ℝ}
    (hδ : 0 < δ) (h : ∀ ρ < δ, ∀ ξ, g ρ ξ = ξ) : ContDiff ℝ ∞ (sphereWise g) := by
  refine contDiff_iff_contDiffAt.2 fun z => ?_
  rcases eq_or_ne z 0 with rfl | hz
  · refine contDiffAt_id.congr_of_eventuallyEq (eventually_of_mem (ball_mem_nhds _ hδ)
      fun w hw => ?_)
    exact sphereWise_of_eq_id g (h ‖w‖ (mem_ball_zero_iff.1 hw))
  · have hs : ContMDiff (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
        fun q : (ℝ × ℝ) × S3 => (q.1.2, q.2) :=
      (contDiff_snd.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
    exact ((contDiffAt_sphereWise (P := ℝ) (G := fun _ => g) ((hg.comp hs).congr fun _ => rfl)
      (p := 0) hz).comp z ((contDiff_const (c := (0 : ℝ))).prodMk contDiff_id).contDiffAt :)

/-- The factor of the stretch at a radius of the ball. -/
def stretchFactor (r Λ ρ : ℝ) : ℝ := 1 + Real.smoothTransition (4 * ρ / r - 2) * (Λ - 1)

theorem contDiff_stretchFactor (r Λ : ℝ) : ContDiff ℝ ∞ (stretchFactor r Λ) :=
  contDiff_const.add ((Real.smoothTransition.contDiff.comp
    (((contDiff_const.mul contDiff_id).div_const r).sub contDiff_const)).mul contDiff_const)

/-- The stages of the stretch of the ball. -/
def stretchStage (r : ℝ) {Λ : ℝ} (hΛ : 0 < Λ) (ρ : ℝ) : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3 :=
  similarity 0 (stretchFactor r Λ ρ) (simScale_pos hΛ _)

variable {r Λ : ℝ} (hΛ : 0 < Λ)

theorem contMDiff_stretchStage (r : ℝ) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun q : ℝ × S3 => stretchStage r hΛ q.1 q.2 :=
  contMDiff_similarity_family (v := fun _ => 0) (s := stretchFactor r Λ) contDiff_const
    (contDiff_stretchFactor r Λ) fun _ => simScale_pos hΛ _

theorem contMDiff_stretchStage_symm (r : ℝ) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞
      fun q : ℝ × S3 => (stretchStage r hΛ q.1).symm q.2 :=
  contMDiff_similarity_family_symm (v := fun _ => 0) (s := stretchFactor r Λ) contDiff_const
    (contDiff_stretchFactor r Λ) fun _ => simScale_pos hΛ _

theorem stretchStage_of_le (hr : 0 < r) {ρ : ℝ} (h : ρ ≤ r / 2) (ξ : S3) :
    stretchStage r hΛ ρ ξ = ξ := by
  have e : stretchFactor r Λ ρ = 1 := by
    rw [stretchFactor, Real.smoothTransition.zero_of_nonpos
      (by rw [sub_nonpos, div_le_iff₀ hr]; linarith)]
    ring
  exact (congrArg (fun g : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3 => g ξ)
    (similarity_congr (v := 0) (hs' := one_pos) rfl e)).trans (simSphere_zero_one ξ one_pos rfl)

theorem stretchStage_of_ge (hr : 0 < r) {ρ : ℝ} (h : 3 * r / 4 ≤ ρ) (ξ : S3) :
    stretchStage r hΛ ρ ξ = similarity 0 Λ hΛ ξ := by
  have e : stretchFactor r Λ ρ = Λ := by
    rw [stretchFactor, Real.smoothTransition.one_of_one_le
      (by rw [le_sub_iff_add_le, le_div_iff₀ hr]; linarith)]
    ring
  exact congrArg (fun g => g ξ) (similarity_congr (v := 0) rfl e)

/-- The stretch of the ball. -/
def stretchMap (r : ℝ) {Λ : ℝ} (hΛ : 0 < Λ) : E4 → E4 := sphereWise (stretchStage r hΛ)

/-- The stretch undone. -/
def stretchBack (r : ℝ) {Λ : ℝ} (hΛ : 0 < Λ) : E4 → E4 :=
  sphereWise fun ρ => (stretchStage r hΛ ρ).symm

/-- The stretch of the inner ball. -/
def innerStretchMap (r : ℝ) {Λ : ℝ} (hΛ : 0 < Λ) : E4 → E4 :=
  sphereWise fun ρ => stretchStage r hΛ (r * ρ)

/-- The stretch of the inner ball undone. -/
def innerStretchBack (r : ℝ) {Λ : ℝ} (hΛ : 0 < Λ) : E4 → E4 :=
  sphereWise fun ρ => (stretchStage r hΛ (r * ρ)).symm

theorem contDiff_stretchMap (hr : 0 < r) : ContDiff ℝ ∞ (stretchMap r hΛ) :=
  contDiff_sphereWise_of_rest (contMDiff_stretchStage hΛ r) (half_pos hr)
    fun _ hρ => stretchStage_of_le hΛ hr hρ.le

theorem stretchStage_symm_of_le (hr : 0 < r) {ρ : ℝ} (h : ρ ≤ r / 2) (ξ : S3) :
    (stretchStage r hΛ ρ).symm ξ = ξ := by
  conv_lhs => rw [← stretchStage_of_le hΛ hr h ξ]
  exact Diffeomorph.symm_apply_apply _ _

theorem contDiff_stretchBack (hr : 0 < r) : ContDiff ℝ ∞ (stretchBack r hΛ) :=
  contDiff_sphereWise_of_rest (contMDiff_stretchStage_symm hΛ r) (half_pos hr)
    fun _ hρ => stretchStage_symm_of_le hΛ hr hρ.le

theorem contMDiff_mul_fst (r : ℝ) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ fun q : ℝ × S3 => (r * q.1, q.2) :=
  ((contDiff_const.mul contDiff_id).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd

theorem contDiff_innerStretchMap (hr : 0 < r) : ContDiff ℝ ∞ (innerStretchMap r hΛ) := by
  have hg : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞
      ((fun q : ℝ × S3 => stretchStage r hΛ q.1 q.2) ∘ fun q : ℝ × S3 => (r * q.1, q.2)) :=
    ContMDiff.comp (g := fun q : ℝ × S3 => stretchStage r hΛ q.1 q.2) (contMDiff_stretchStage hΛ r)
      (contMDiff_mul_fst r)
  exact contDiff_sphereWise_of_rest (g := fun ρ => stretchStage r hΛ (r * ρ)) hg
    (half_pos one_pos) fun ρ hρ => stretchStage_of_le hΛ hr
      (show r * ρ ≤ r / 2 by nlinarith [mul_le_mul_of_nonneg_left hρ.le hr.le])

theorem contDiff_innerStretchBack (hr : 0 < r) : ContDiff ℝ ∞ (innerStretchBack r hΛ) := by
  have hg : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞
      ((fun q : ℝ × S3 => (stretchStage r hΛ q.1).symm q.2) ∘
        fun q : ℝ × S3 => (r * q.1, q.2)) :=
    ContMDiff.comp (g := fun q : ℝ × S3 => (stretchStage r hΛ q.1).symm q.2)
      (contMDiff_stretchStage_symm hΛ r) (contMDiff_mul_fst r)
  exact contDiff_sphereWise_of_rest (g := fun ρ => (stretchStage r hΛ (r * ρ)).symm) hg
    (half_pos one_pos) fun ρ hρ => stretchStage_symm_of_le hΛ hr
      (show r * ρ ≤ r / 2 by nlinarith [mul_le_mul_of_nonneg_left hρ.le hr.le])

/-- The two stretches correspond under the scaling. -/
theorem stretchMap_smul (hr : 0 < r) (q : E4) :
    stretchMap r hΛ (r • q) = r • innerStretchMap r hΛ q := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp [stretchMap, innerStretchMap]
  · set ξ : S3 := Manifold.SphereCone.radial Pole.pole q
    have e : q = ‖q‖ • (ξ : E4) := (Manifold.SphereCone.norm_smul_radial Pole.pole hq).symm
    have hn : 0 < ‖q‖ := norm_pos_iff.2 hq
    rw [e, smul_smul, stretchMap, innerStretchMap, sphereWise_smul _ (mul_pos hr hn),
      sphereWise_smul _ hn, smul_smul]

/-- Outside the ball of three quarters the inner stretch is the similarity on directions. -/
theorem innerStretchMap_smul (hr : 0 < r) {t : ℝ} (ht : 3 / 4 ≤ t) (ξ : S3) :
    innerStretchMap r hΛ (t • (ξ : E4)) = t • (similarity 0 Λ hΛ ξ : E4) := by
  rw [innerStretchMap, sphereWise_smul _ (by linarith), stretchStage_of_ge hΛ hr (by nlinarith)]

/-- The stretch of the unit ball as a change. -/
def outerStretch (hr : 0 < r) : BallChange ℝ :=
  BallChange.ofMaps (fun x => stretchMap r hΛ x.2) (fun x => stretchBack r hΛ x.2) isOpen_univ
    isOpen_univ ((contDiff_stretchMap hΛ hr).comp contDiff_snd).contDiffOn
    ((contDiff_stretchBack hΛ hr).comp contDiff_snd).contDiffOn
    (fun x _ => ⟨mem_univ _, sphereWise_symm_apply (stretchStage r hΛ) x.2⟩)
    (fun x _ => ⟨mem_univ _, sphereWise_apply_symm (stretchStage r hΛ) x.2⟩)
    (fun _ y hy => ⟨mem_univ _, (norm_sphereWise _ y).trans_le hy⟩)
    (fun _ y hy => ⟨mem_univ _, (norm_sphereWise _ y).trans_le hy⟩) fun _ => by
      rw [show fderiv ℝ (fun y => stretchMap r hΛ y) 0 = fderiv ℝ (id : E4 → E4) 0 from
        Filter.EventuallyEq.fderiv_eq (eventually_of_mem (ball_mem_nhds _ (half_pos hr))
          fun w hw => sphereWise_of_eq_id _
            (stretchStage_of_le hΛ hr (mem_ball_zero_iff.1 hw).le)), fderiv_id]
      simp [ContinuousLinearMap.det]

variable {K T : SphereLink} {E : Lasagna.Diagram (fun _ : Unit => K) T} {L M : SpaceLink}
  {S : Knot.LinkCobordism L.2 M.2} (h : IsShellOver E r S)

include h in
theorem ballChart_apply {q : E4} (hq : ‖q‖ ≤ 1) :
    ballChart (E.ball ()) q = r • q ∧ q ∈ (ballChart (E.ball ())).source := by
  obtain ⟨he, hs, -⟩ := ballChart_spec (E.ball ())
  exact ⟨by rw [he]; exact h.ball_eq q (mem_closedBall_zero_iff.2 hq),
    hs (mem_closedBall_zero_iff.2 hq)⟩

include h in
theorem ballChart_symm_smul {q : E4} (hq : ‖q‖ ≤ 1) :
    r • q ∈ (ballChart (E.ball ())).target ∧ (ballChart (E.ball ())).symm (r • q) = q := by
  obtain ⟨e, hs⟩ := ballChart_apply h hq
  exact ⟨e ▸ (ballChart (E.ball ())).map_source hs, by
    rw [← e]; exact (ballChart (E.ball ())).left_inv hs⟩

/-- The stretch of the inner ball as a change, scaled into the ball. -/
def innerStretch : BallChange ℝ :=
  BallChange.ofMaps
    (fun x => (ballChart (E.ball ())).symm (r • innerStretchMap r hΛ x.2))
    (fun x => innerStretchBack r hΛ (r⁻¹ • ballChart (E.ball ()) x.2))
    (U := {x | r • innerStretchMap r hΛ x.2 ∈ (ballChart (E.ball ())).target})
    (V := {x | x.2 ∈ (ballChart (E.ball ())).source})
    ((ballChart (E.ball ())).open_target.preimage
      (((contDiff_innerStretchMap hΛ h.radius_pos).comp contDiff_snd).const_smul r).continuous)
    ((ballChart (E.ball ())).open_source.preimage continuous_snd)
    ((ballChart_spec (E.ball ())).2.2.2.1.comp
      (((contDiff_innerStretchMap hΛ h.radius_pos).comp contDiff_snd).const_smul r).contDiffOn
      fun _ hx => hx)
    ((contDiff_innerStretchBack hΛ h.radius_pos).comp_contDiffOn
      (((ballChart_spec (E.ball ())).2.2.1.comp contDiffOn_snd fun _ hx => hx).const_smul r⁻¹))
    (fun x hx => ⟨(ballChart (E.ball ())).map_target hx, by
      show innerStretchBack r hΛ (r⁻¹ • ballChart (E.ball ())
        ((ballChart (E.ball ())).symm (r • innerStretchMap r hΛ x.2))) = x.2
      rw [(ballChart (E.ball ())).right_inv hx, inv_smul_smul₀ h.radius_pos.ne']
      exact sphereWise_symm_apply (fun ρ => stretchStage r hΛ (r * ρ)) x.2⟩)
    (fun x hx => by
      have e : innerStretchMap r hΛ (innerStretchBack r hΛ (r⁻¹ • ballChart (E.ball ()) x.2)) =
          r⁻¹ • ballChart (E.ball ()) x.2 :=
        sphereWise_apply_symm (fun ρ => stretchStage r hΛ (r * ρ)) _
      refine ⟨?_, ?_⟩
      · show r • innerStretchMap r hΛ (innerStretchBack r hΛ (r⁻¹ • ballChart (E.ball ()) x.2)) ∈
          (ballChart (E.ball ())).target
        rw [e, smul_inv_smul₀ h.radius_pos.ne']
        exact (ballChart (E.ball ())).map_source hx
      · show (ballChart (E.ball ())).symm (r • innerStretchMap r hΛ (innerStretchBack r hΛ _)) = _
        rw [e, smul_inv_smul₀ h.radius_pos.ne', (ballChart (E.ball ())).left_inv hx])
    (fun _ y hy => by
      have hn : ‖innerStretchMap r hΛ y‖ ≤ 1 := (norm_sphereWise _ y).trans_le hy
      obtain ⟨h1, h2⟩ := ballChart_symm_smul h hn
      exact ⟨h1, by show ‖(ballChart (E.ball ())).symm _‖ ≤ 1; rwa [h2]⟩)
    (fun _ y hy => by
      obtain ⟨h1, h2⟩ := ballChart_apply h hy
      refine ⟨h2, ?_⟩
      show ‖innerStretchBack r hΛ (r⁻¹ • ballChart (E.ball ()) y)‖ ≤ 1
      rw [h1, inv_smul_smul₀ h.radius_pos.ne']
      exact (norm_sphereWise _ y).trans_le hy)
    fun _ => by
      rw [show fderiv ℝ (fun y => (ballChart (E.ball ())).symm (r • innerStretchMap r hΛ y)) 0 =
        fderiv ℝ (id : E4 → E4) 0 from Filter.EventuallyEq.fderiv_eq
          (eventually_of_mem (ball_mem_nhds _ (half_pos one_pos)) fun w hw => by
            have hw' := (mem_ball_zero_iff.1 hw).le
            show (ballChart (E.ball ())).symm (r • innerStretchMap r hΛ w) = w
            rw [show innerStretchMap r hΛ w = w from sphereWise_of_eq_id _
              (stretchStage_of_le hΛ h.radius_pos (by nlinarith [h.radius_pos]))]
            exact (ballChart_symm_smul h (by linarith)).2), fderiv_id]
      simp [ContinuousLinearMap.det]

namespace IsShellOver

/-- **The stretched frame.** -/
def stretchedFrame : BallFrame ℝ E :=
  frameOf E (outerStretch hΛ h.radius_pos) fun _ => innerStretch hΛ h

/-- Its coordinates are the inner stretch, scaled. -/
theorem coord_stretchedFrame (p : ℝ) {q : E4}
    (hq : r • innerStretchMap r hΛ q ∈ (ballChart (E.ball ())).target) :
    (h.stretchedFrame hΛ).coord () (p, q) = r • innerStretchMap r hΛ q ∧
      (p, q) ∈ ((h.stretchedFrame hΛ).chart ()).source := by
  refine ⟨?_, hq, mem_univ _, (ballChart (E.ball ())).map_target hq⟩
  rw [stretchedFrame, coord_frameOf, ← (ballChart_spec (E.ball ())).1]
  exact (ballChart (E.ball ())).right_inv hq

theorem middle_stretchedFrame (p : ℝ) : (h.stretchedFrame hΛ).middle () p = 0 := by
  have e : innerStretchMap r hΛ 0 = 0 := sphereWise_zero _
  show (h.stretchedFrame hΛ).coord () (p, 0) = 0
  rw [(h.coord_stretchedFrame hΛ p (by
    rw [e]; exact (ballChart_symm_smul h (by simp)).1)).1, e, smul_zero]

theorem place_stretchedFrame (p : ℝ) :
    (h.stretchedFrame hΛ).place () p = ((0 : R3), centreHeight) := by
  have e : (h.stretchedFrame hΛ).view.toFun (p, ((0 : R3), centreHeight)) = 0 := by
    show stretchMap r hΛ (spaceToBall _) = 0
    rw [spaceToBall_centre]
    exact sphereWise_zero _
  rw [BallFrame.place, middle_stretchedFrame, ← e]
  exact (h.stretchedFrame hΛ).view.place_apply' p _ centreHeight_neg

/-- The sphere of the inner ball is seen through the similarity. -/
theorem sphereCoord_stretchedFrame (p : ℝ) (y : S3) :
    (h.stretchedFrame hΛ).sphereCoord () p y = similarity 0 Λ hΛ y := by
  refine Subtype.ext ?_
  show (ballChart (E.ball ())).symm (r • innerStretchMap r hΛ (y : E4)) = _
  have e := innerStretchMap_smul hΛ h.radius_pos (t := 1) (by norm_num) y
  rw [one_smul, one_smul] at e
  rw [e]
  exact (ballChart_symm_smul h (norm_eq_of_mem_sphere _).le).2

/-- So is the outer sphere. -/
theorem output_stretchedFrame (p : ℝ) (y : S3) :
    (h.stretchedFrame hΛ).view.output p y = similarity 0 Λ hΛ y := by
  refine Subtype.ext ?_
  show stretchMap r hΛ (y : E4) = _
  conv_lhs => rw [← one_smul ℝ (y : E4)]
  rw [stretchMap, sphereWise_smul _ one_pos,
    stretchStage_of_ge hΛ h.radius_pos (by nlinarith [h.radius_lt, h.radius_pos]), one_smul]

include h in
/-- The inner link lies in the bounded part of space. -/
theorem exists_skyPoint_of_mem {y : S3} (hy : y ∈ K.carrier) :
    ∃ X : R3, ‖X‖ ≤ surfaceBound S ∧ skyPoint X = y := by
  have hm : (E.ball ()).sphereMap y ∈ E.surface.carrier := (sphereMap_mem_carrier_iff () y).2 hy
  rw [show (E.ball ()).sphereMap y = r • (y : E4) from
    h.ball_eq _ (sphere_subset_closedBall y.2), h.carrier_eq] at hm
  obtain ⟨⟨X, u⟩, hXu, e⟩ := hm
  have hw : (1 - u) * r + u = r := by
    have := congrArg (fun v => ‖v‖) e
    simpa [norm_smul, mem_sphere_zero_iff_norm.1 (skyPoint X).2,
      abs_of_pos (h.weight_pos hXu.2), abs_of_pos h.radius_pos,
      mem_sphere_zero_iff_norm.1 y.2] using this
  simp only [hw] at e
  exact ⟨X, (exists_surface_bound S).choose_spec.2 (X, u) hXu,
    Subtype.ext (smul_right_injective E4 h.radius_pos.ne' e)⟩

end IsShellOver

/-- A width of the collar and a radius of straightening for all the stretched frames of a shell. -/
structure ShellWidths (h : IsShellOver E r S) where
  /-- The width. -/
  width : ℝ
  /-- The radius. -/
  radius : ℝ
  /-- The width is positive. -/
  width_pos' : 0 < width
  /-- The wider ball stays inside. -/
  width_lt' : r * (1 + 2 * width) < 1
  /-- It is where the chart of the ball is. -/
  width_mem' : ∀ q : E4, ‖q‖ ≤ r * (1 + 2 * width) → q ∈ (ballChart (E.ball ())).target
  /-- The radius serves to straighten the scaled model. -/
  radius_isStraight' : IsStraightRadius (fun x : ℝ × E4 => viewChart r x.2)
    {x | ‖viewChart r x.2‖ < 1} fun _ => radius
  /-- It is at most `1`. -/
  radius_le_one' : radius ≤ 1
  /-- It keeps below height `0`. -/
  radius_le_depth' : radius ≤ -centreHeight

/-- **Such numbers exist.** -/
theorem IsShellOver.exists_shellWidths : Nonempty (ShellWidths h) := by
  have hr := h.radius_pos
  have hsub : closedBall (0 : E4) r ⊆ (ballChart (E.ball ())).target := fun q hq => by
    have := (ballChart_symm_smul h (q := r⁻¹ • q) (by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hr.le, inv_mul_le_iff₀ hr, mul_one]
      exact mem_closedBall_zero_iff.1 hq)).1
    rwa [smul_inv_smul₀ hr.ne'] at this
  obtain ⟨δ, hδ, hsub'⟩ := (isCompact_closedBall (0 : E4) r).exists_cthickening_subset_open
    (ballChart (E.ball ())).open_target hsub
  have hthick : ∀ q : E4, ‖q‖ ≤ r + δ → q ∈ (ballChart (E.ball ())).target := fun q hq => by
    refine hsub' ?_
    rw [cthickening_closedBall hδ.le hr.le, mem_closedBall_zero_iff]
    linarith
  obtain ⟨w, hw0, hwδ, hw1⟩ : ∃ w : ℝ, 0 < w ∧ r * (2 * w) ≤ δ ∧ r * (1 + 2 * w) < 1 := by
    refine ⟨min δ (1 - r) / (4 * r), ?_, ?_, ?_⟩
    · exact div_pos (lt_min hδ (sub_pos.2 h.radius_lt)) (by positivity)
    all_goals
      have e : r * (2 * (min δ (1 - r) / (4 * r))) = min δ (1 - r) / 2 := by
        field_simp
        ring
    · rw [e]; linarith [min_le_left δ (1 - r), lt_min hδ (sub_pos.2 h.radius_lt)]
    · rw [mul_add, mul_one, e]
      linarith [min_le_right δ (1 - r), h.radius_lt, lt_min hδ (sub_pos.2 h.radius_lt)]
  set G : ℝ × E4 → E4 := fun x => viewChart r x.2
  have hG : ContDiff ℝ ∞ G := (contDiff_viewChart r).comp contDiff_snd
  obtain ⟨ρ₀, hρ₀⟩ := exists_straightRadius (G := G) (O := {x | ‖viewChart r x.2‖ < 1})
    (isOpen_lt hG.continuous.norm continuous_const) (fun p => by simp [viewChart_zero])
    hG.contDiffOn (fun p => viewChart_zero r) fun p => by
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      obtain ⟨z, rfl⟩ := spaceTime.symm.surjective v
      rw [linearPart_viewChart, map_eq_zero_iff _ spaceTime.symm.injective, Prod.mk_eq_zero] at hv
      obtain ⟨h1, h2⟩ := hv
      have h1' : z.1 = 0 := by
        rcases smul_eq_zero.1 h1 with h3 | h3
        · exact absurd h3 (by positivity)
        · exact Knot.mirrorMap.map_eq_zero_iff.1 h3
      have h2' : z.2 = 0 := (mul_eq_zero.1 h2).resolve_left
        (neg_ne_zero.2 (div_pos centreRate_pos (by positivity)).ne')
      rw [show z = 0 from Prod.ext h1' h2', map_zero]
  set ρ := min (ρ₀ 0) (min 1 (-centreHeight))
  have hρ : 0 < ρ := lt_min (hρ₀.pos 0) (lt_min one_pos (neg_pos.2 centreHeight_neg))
  have hle : ρ ≤ ρ₀ 0 := min_le_left _ _
  have hlin : ∀ p, linearPart G p = linearPart G 0 := fun p => by
    refine ContinuousLinearMap.ext fun v => ?_
    obtain ⟨z, rfl⟩ := spaceTime.symm.surjective v
    rw [linearPart_viewChart, linearPart_viewChart]
  have hfd : ∀ p v w, fderiv ℝ G (p, v) (0, w) = fderiv ℝ (viewChart r) v w := fun p v w => by
    rw [show G = viewChart r ∘ Prod.snd from rfl,
      (HasFDerivAt.comp (p, v) ((contDiff_viewChart r).differentiable (by simp) v).hasFDerivAt
        (hasFDerivAt_snd (𝕜 := ℝ) (p := (p, v)))).fderiv]
    rfl
  refine ⟨⟨w, ρ, hw0, hw1, fun q hq => hthick q (by linarith [hq]), ⟨fun _ => hρ,
    contDiff_const, fun p v hv => hρ₀.mem 0 v (hv.trans hle),
    fun p v hv => ?_, fun p => ?_⟩, (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩⟩
  · rw [hlin p]
    exact hρ₀.small 0 v (hv.trans hle)
  · obtain ⟨m, hm, h1, h2⟩ := hρ₀.near 0
    refine ⟨m, hm, fun u => by rw [hlin p]; exact h1 u, fun v hv u => ?_⟩
    rw [hfd, hlin p, ← hfd 0]
    exact h2 v (hv.trans hle) u

namespace ShellWidths

variable {h} (W : ShellWidths h)

include W

/-- In the wider ball the coordinates of the frame are the inner stretch, scaled. -/
theorem coord_eq (p : ℝ) {q : E4} (hq : ‖q‖ ≤ 1 + 2 * W.width) :
    (h.stretchedFrame hΛ).coord () (p, q) = r • innerStretchMap r hΛ q ∧
      (p, q) ∈ ((h.stretchedFrame hΛ).chart ()).source :=
  h.coord_stretchedFrame hΛ p (W.width_mem' _ (by
    rw [norm_smul, Real.norm_of_nonneg h.radius_pos.le, innerStretchMap, norm_sphereWise]
    gcongr
    exact h.radius_pos.le))

/-- Round the place the coordinates see the scaled model. -/
theorem seen_eq (p : ℝ) (v : E4) (hv : ‖viewChart r v‖ ≤ 1 + 2 * W.width) :
    (h.stretchedFrame hΛ).seen () (p, v) =
        (p, (h.stretchedFrame hΛ).coord () (p, viewChart r v)) ∧
      (p, v) ∈ {x | (h.stretchedFrame hΛ).seen () x ∈ ((h.stretchedFrame hΛ).chart ()).target} ∧
      (h.stretchedFrame hΛ).chartMap () (p, v) = viewChart r v := by
  obtain ⟨he, hs⟩ := W.coord_eq hΛ p hv
  have e : (h.stretchedFrame hΛ).seen () (p, v) =
      (p, (h.stretchedFrame hΛ).coord () (p, viewChart r v)) := by
    rw [BallFrame.seen, he, ← stretchMap_smul hΛ h.radius_pos, viewChart,
      smul_inv_smul₀ h.radius_pos.ne', h.place_stretchedFrame hΛ]
    rfl
  refine ⟨e, ?_, ?_⟩
  · show (h.stretchedFrame hΛ).seen () (p, v) ∈ ((h.stretchedFrame hΛ).chart ()).target
    rw [e]
    exact (h.stretchedFrame hΛ).mem_target () hs
  · rw [BallFrame.chartMap, e, (h.stretchedFrame hΛ).coordInv_coord () hs]

theorem chartDom_eq : (h.stretchedFrame hΛ).chartDom () = {x : ℝ × E4 | ‖viewChart r x.2‖ < 1} := by
  have hw := W.width_pos'
  ext ⟨p, v⟩
  refine ⟨fun ⟨ht, hn⟩ => ?_, fun hn => ?_⟩
  · set q := (h.stretchedFrame hΛ).chartMap () (p, v)
    have hq : ‖q‖ ≤ 1 + 2 * W.width := by
      have : ‖q‖ < 1 := hn
      linarith
    have e := (h.stretchedFrame hΛ).coord_coordInv () (p := p) ht
    rw [show (h.stretchedFrame hΛ).coordInv () (p, _) = q from rfl, (W.coord_eq hΛ p hq).1,
      ← stretchMap_smul hΛ h.radius_pos, h.place_stretchedFrame hΛ] at e
    have e' : r • q = spaceToBall (((0 : R3), centreHeight) + spaceTime v) :=
      (bijective_sphereWise (stretchStage r hΛ)).injective e
    show ‖viewChart r v‖ < 1
    rw [viewChart, ← e', inv_smul_smul₀ h.radius_pos.ne']
    exact hn
  · change ‖viewChart r v‖ < 1 at hn
    obtain ⟨-, ht, hc⟩ := W.seen_eq hΛ p v (by linarith)
    exact ⟨ht, (show ‖(h.stretchedFrame hΛ).chartMap () (p, v)‖ < 1 by rwa [hc])⟩

theorem chartMap_eq {x : ℝ × E4} (hx : x ∈ (h.stretchedFrame hΛ).chartDom ()) :
    (h.stretchedFrame hΛ).chartMap () x = viewChart r x.2 := by
  obtain ⟨p, v⟩ := x
  rw [W.chartDom_eq hΛ] at hx
  exact (W.seen_eq hΛ p v (by linarith [W.width_pos', show ‖viewChart r v‖ < 1 from hx])).2.2

theorem eventually_chartMap {x : ℝ × E4} (hx : x ∈ (h.stretchedFrame hΛ).chartDom ()) :
    (h.stretchedFrame hΛ).chartMap () =ᶠ[𝓝 x] fun y => viewChart r y.2 :=
  eventually_of_mem (((h.stretchedFrame hΛ).isOpen_chartDom ()).mem_nhds hx)
    fun _ hy => W.chartMap_eq hΛ hy

theorem linearPart_eq (p : ℝ) :
    linearPart ((h.stretchedFrame hΛ).chartMap ()) p =
      linearPart (fun y : ℝ × E4 => viewChart r y.2) p := by
  rw [linearPart, linearPart,
    (W.eventually_chartMap hΛ ((h.stretchedFrame hΛ).mem_chartDom_zero () p)).fderiv_eq]

/-- **The setup of the stretched frame.** -/
def setup (Tw : Unit → Twist ℝ) : ConeSetup (h.stretchedFrame hΛ) Tw where
  width _ := W.width
  isWidth' :=
    { pos := fun _ => W.width_pos'
      contDiff := contDiff_const
      mem := fun _ p q hq => by
        obtain ⟨he, hs⟩ := W.coord_eq hΛ p hq
        refine ⟨hs, ?_⟩
        rw [he, norm_smul, Real.norm_of_nonneg h.radius_pos.le, innerStretchMap, norm_sphereWise]
        exact (mul_le_mul_of_nonneg_left hq h.radius_pos.le).trans_lt W.width_lt'
      apart := fun i j _ _ _ hij => absurd (Subsingleton.elim i j) hij }
  radius _ _ := W.radius
  isRadius' _ :=
    { pos := W.radius_isStraight'.pos
      contDiff := contDiff_const
      mem := fun p v hv => by rw [W.chartDom_eq hΛ]; exact W.radius_isStraight'.mem p v hv
      small := fun p v hv => by
        rw [W.linearPart_eq hΛ, W.chartMap_eq hΛ
          (by rw [W.chartDom_eq hΛ]; exact W.radius_isStraight'.mem p v hv)]
        exact W.radius_isStraight'.small p v hv
      near := fun p => by
        obtain ⟨m, hm, h1, h2⟩ := W.radius_isStraight'.near p
        refine ⟨m, hm, fun u => by rw [W.linearPart_eq hΛ]; exact h1 u, fun v hv u => ?_⟩
        rw [(W.eventually_chartMap hΛ (by
          rw [W.chartDom_eq hΛ]; exact W.radius_isStraight'.mem p v hv)).fderiv_eq,
          W.linearPart_eq hΛ]
        exact h2 v hv u }

theorem radius_pos : 0 < W.radius := W.radius_isStraight'.pos 0

/-- Where the blend is not yet the model, the view is below `1/4`. -/
theorem norm_viewVec_lt {z : R3 × ℝ} (hw : viewWeight W.radius z ≠ 1) :
    ‖viewVec r W.radius z‖ < 1 / 4 := by
  rw [← straight_viewChart r W.radius 0 z]
  refine W.radius_isStraight'.norm_straight_lt ?_
  by_contra hc
  exact hw (viewWeight_of_ge W.radius_pos (not_le.1 hc).le)

/-- The straightened view is at most `r⁻¹`. -/
theorem norm_viewVec_le (z : R3 × ℝ) : ‖viewVec r W.radius z‖ ≤ r⁻¹ := by
  by_cases hw : viewWeight W.radius z = 1
  · have e : viewVec r W.radius z = r⁻¹ • spaceToBall z := by
      rw [viewVec, spaceToBall_eq, ← map_smul spaceTime.symm, Prod.smul_mk, smul_smul, smul_eq_mul,
        viewSide, viewDown, hw]
      congr 2 <;> ring_nf
    rw [e, norm_smul, norm_inv, Real.norm_of_nonneg h.radius_pos.le]
    exact mul_le_of_le_one_right (inv_nonneg.2 h.radius_pos.le) (norm_spaceToBall_le_one z)
  · have h1 : (1 : ℝ) ≤ r⁻¹ := one_le_inv_iff₀.2 ⟨h.radius_pos, h.radius_lt.le⟩
    linarith [W.norm_viewVec_lt hw]

/-- **The untwisted map of the stretched frame**: the view pushed off the ball, then stretched. -/
theorem plainMap_eq (Tw : Unit → Twist ℝ) (p : ℝ) (z : R3 × ℝ)
    (hG : viewVec r W.radius z ≠ 0) {ξ : S3}
    (hξ : ‖viewVec r W.radius z‖⁻¹ • viewVec r W.radius z = (ξ : E4)) :
    (W.setup hΛ Tw).plainMap (p, z) =
      (r * pushProfile W.width ‖viewVec r W.radius z‖) • (similarity 0 Λ hΛ ξ : E4) := by
  set F := h.stretchedFrame hΛ
  set X := W.setup hΛ Tw
  set G := viewVec r W.radius z
  have hr := h.radius_pos
  have hn : 0 < ‖G‖ := norm_pos_iff.2 hG
  have hGξ : G = ‖G‖ • (ξ : E4) := by rw [← hξ, smul_inv_smul₀ hn.ne']
  have hoff : ConeSetup.offset F () (p, z) = spaceTime.symm (z - ((0 : R3), centreHeight)) := by
    rw [ConeSetup.offset, h.place_stretchedFrame hΛ]
  have hpush : ∀ q : E4, q = G → ‖q‖ < 1 + 2 * W.width →
      collapse F X.width (p, F.coord () (p, q)) =
        (r * pushProfile W.width ‖G‖) • (similarity 0 Λ hΛ ξ : E4) := by
    rintro q rfl hq
    rw [X.isWidth'.collapse_eq (X.isWidth'.coord_mem hq),
      F.coordInv_coord () (W.coord_eq hΛ p hq.le).2,
      show radialPush X.width (p, G) = pushProfile W.width ‖G‖ • (ξ : E4) by
        rw [radialPush, ← hξ, smul_smul]
        rfl,
      (W.coord_eq hΛ p (by
        rw [norm_smul, Real.norm_of_nonneg (zero_le_one.trans (one_le_pushProfile W.width_pos' _)),
          norm_eq_of_mem_sphere, mul_one]
        exact (pushProfile_le W.width_pos' _).trans
          (max_le (by linarith [W.width_pos']) hq.le))).1,
      innerStretchMap_smul hΛ hr (by linarith [one_le_pushProfile W.width_pos' ‖G‖]), smul_smul]
  by_cases hnear : ‖spaceTime.symm (z - ((0 : R3), centreHeight))‖ < W.radius
  · have hi : X.IsNear () (p, z) := by
      show ‖ConeSetup.offset F () (p, z)‖ < W.radius
      rwa [hoff]
    have hex : ∃ i, X.IsNear i (p, z) := ⟨(), hi⟩
    have e : straight (F.chartMap ()) (X.radius ()) (p, ConeSetup.offset F () (p, z)) = G := by
      rw [hoff, straight, W.linearPart_eq hΛ, W.chartMap_eq hΛ (x := (p, _))
        (by rw [W.chartDom_eq hΛ]; exact W.radius_isStraight'.mem p _ hnear.le)]
      exact straight_viewChart r W.radius p z
    have hs : ‖G‖ < 1 / 4 := by
      show ‖viewVec r W.radius z‖ < 1 / 4
      rw [← straight_viewChart r W.radius p z]
      exact W.radius_isStraight'.norm_straight_lt hnear.le
    rw [ConeSetup.plainMap, dif_pos hex]
    simp only [show hex.choose = () from Subsingleton.elim _ _]
    show collapse F X.width (p, F.coord () (p,
      straight (F.chartMap ()) (X.radius ()) (p, ConeSetup.offset F () (p, z)))) = _
    rw [e]
    exact hpush G rfl (by linarith [W.width_pos'])
  · have hw : viewWeight W.radius z = 1 := viewWeight_of_ge W.radius_pos (not_lt.1 hnear)
    have e : spaceToBall z = r • G := by
      show _ = r • viewVec r W.radius z
      rw [viewVec, spaceToBall_eq, ← map_smul spaceTime.symm, Prod.smul_mk, smul_smul, smul_eq_mul,
        viewSide, viewDown, hw]
      congr 2
      · congr 1
        field_simp
        ring
      · field_simp
        ring
    have ev : F.view.toFun (p, z) = r • innerStretchMap r hΛ G := by
      show stretchMap r hΛ (spaceToBall z) = _
      rw [e, stretchMap_smul hΛ hr]
    have hne : ¬ ∃ i, X.IsNear i (p, z) := fun ⟨i, hi⟩ => hnear (by
      have : ‖ConeSetup.offset F () (p, z)‖ < W.radius := hi
      rwa [hoff] at this)
    rw [ConeSetup.plainMap, dif_neg hne]
    by_cases hlt : ‖G‖ < 1 + 2 * W.width
    · rw [ev, ← (W.coord_eq hΛ p hlt.le).1]
      exact hpush G rfl hlt
    · have hout : ¬ ∃ i, (p, F.view.toFun (p, z)) ∈ collarDom F X.width i := by
        rintro ⟨⟨⟩, ht, hq⟩
        set q := F.coordInv () (p, F.view.toFun (p, z))
        have hq' : ‖q‖ < 1 + 2 * W.width := hq
        have h1 := F.coord_coordInv () (p := p) ht
        rw [show F.coordInv () (p, F.view.toFun (p, z)) = q from rfl, (W.coord_eq hΛ p hq'.le).1,
          ev] at h1
        exact hlt ((bijective_sphereWise _).injective
          (smul_right_injective E4 hr.ne' h1) ▸ hq')
      rw [collapse, dif_neg hout]
      show F.view.toFun (p, z) = _
      rw [ev, pushProfile_of_le W.width_pos' (by linarith [W.width_pos', not_lt.1 hlt]), mul_smul]
      congr 1
      conv_lhs => rw [hGξ]
      exact innerStretchMap_smul hΛ hr (by linarith [W.width_pos', not_lt.1 hlt]) ξ

end ShellWidths

namespace IsShellOver

/-- **For large stretches the inner link is seen in a cap about the pole.** -/
theorem exists_cap (hbig : surfaceBound S < Λ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ u, ∀ x ∈ (h.stretchedFrame hΛ).coneDir () u ⁻¹' K.carrier,
      δ ≤ (x : E4) 3 := by
  obtain ⟨W⟩ := h.exists_shellWidths
  set F := h.stretchedFrame hΛ
  have hr := h.radius_pos
  have hsc : ∀ u (y : S3), F.sphereCoord () u y = similarity 0 Λ hΛ y :=
    h.sphereCoord_stretchedFrame hΛ
  have hlin : ∀ u, F.coneLinear () u = F.coneLinear () 0 := fun u => by
    refine ContinuousLinearEquiv.coe_inj.1 ?_
    rw [F.coneLinear_coe, F.coneLinear_coe, ← F.linearPart_chartMap, ← F.linearPart_chartMap,
      W.linearPart_eq hΛ, W.linearPart_eq hΛ]
    refine ContinuousLinearMap.ext fun v => ?_
    obtain ⟨z, rfl⟩ := spaceTime.symm.surjective v
    rw [linearPart_viewChart, linearPart_viewChart]
  have hdir : ∀ u (x : S3), F.coneDir () u x = F.coneDir () 0 x := fun u x => by
    show F.sphereCoord () u (dirDiffeo (F.coneLinear () u) x) =
      F.sphereCoord () 0 (dirDiffeo (F.coneLinear () 0) x)
    rw [hlin u, hsc, hsc]
  have hpos : ∀ x : S3, F.coneDir () 0 x ∈ K.carrier → 0 < (x : E4) 3 := fun x hx => by
    obtain ⟨X, hX, e⟩ := h.exists_skyPoint_of_mem hx
    rw [show F.coneDir () 0 x = F.sphereCoord () 0 (dirDiffeo (F.coneLinear () 0) x) from rfl,
      hsc] at e
    have e' : dirDiffeo (F.coneLinear () 0) x = skyPoint (Λ⁻¹ • X) := by
      refine (similarity 0 Λ hΛ).injective ?_
      show similarity 0 Λ hΛ (dirDiffeo (F.coneLinear () 0) x) = similarity 0 Λ hΛ (skyPoint _)
      rw [← e, skyPoint, skyPoint, map_smul, similarity_stereoInv, sub_zero,
        smul_inv_smul₀ hΛ.ne']
    have hX1 : ‖Λ⁻¹ • X‖ < 1 := by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hΛ.le, inv_mul_lt_iff₀ hΛ, mul_one]
      linarith
    have e'' := congrArg (fun y : S3 => spaceTime (y : E4)) e'
    obtain ⟨z, hz⟩ := spaceTime.symm.surjective (x : E4)
    have hL : F.coneLinear () 0 (x : E4) = spaceTime.symm
        ((1 / (2 * r)) • Knot.mirrorMap z.1, -(centreRate / (2 * r)) * z.2) := by
      show (F.coneLinear () 0 : E4 →L[ℝ] E4) x = _
      rw [F.coneLinear_coe, ← F.linearPart_chartMap, W.linearPart_eq hΛ, ← hz,
        linearPart_viewChart]
    have hv : (‖F.coneLinear () 0 (x : E4)‖⁻¹ * (-(centreRate / (2 * r)) * z.2)) =
        (‖Λ⁻¹ • X‖ ^ 2 - 1) / (‖Λ⁻¹ • X‖ ^ 2 + 1) := by
      have := congrArg Prod.snd e''
      rw [coe_skyPoint_apply, show ((dirDiffeo (F.coneLinear () 0) x : S3) : E4) =
        ‖F.coneLinear () 0 (x : E4)‖⁻¹ • F.coneLinear () 0 (x : E4) from rfl] at this
      conv at this => lhs; arg 1; arg 2; arg 2; rw [hL]
      simpa using this
    have hneg : (‖Λ⁻¹ • X‖ ^ 2 - 1) / (‖Λ⁻¹ • X‖ ^ 2 + 1) < 0 :=
      div_neg_of_neg_of_pos (by nlinarith [norm_nonneg (Λ⁻¹ • X)]) (by positivity)
    have hk : 0 < centreRate / (2 * r) := div_pos centreRate_pos (by positivity)
    have hx3 : (x : E4) 3 = z.2 := by rw [← hz, spaceTime_symm_apply]; simp
    rw [hx3]
    by_contra hc
    have : 0 ≤ ‖F.coneLinear () 0 (x : E4)‖⁻¹ * (-(centreRate / (2 * r)) * z.2) :=
      mul_nonneg (inv_nonneg.2 (norm_nonneg _)) (by nlinarith [not_lt.1 hc])
    linarith
  have hcont : Continuous fun x : S3 => (x : E4) 3 :=
    (PiLp.continuous_apply 2 _ 3).comp continuous_subtype_val
  have hCl : IsCompact (F.coneDir () 0 ⁻¹' K.carrier) := by
    obtain ⟨n, Q, hQ⟩ := exists_link_carrier K
    exact ((hQ ▸ Q.isCompact_carrier).isClosed.preimage (F.coneDir () 0).continuous).isCompact
  rcases (F.coneDir () 0 ⁻¹' K.carrier).eq_empty_or_nonempty with he | hne
  · refine ⟨1, one_pos, le_rfl, fun u x hx => absurd
      (show x ∈ F.coneDir () 0 ⁻¹' K.carrier from ?_) (by rw [he]; simp)⟩
    show F.coneDir () 0 x ∈ K.carrier
    rw [← hdir u x]
    exact hx
  obtain ⟨x₀, hx₀, hmin⟩ := hCl.exists_isMinOn hne hcont.continuousOn
  refine ⟨min ((x₀ : E4) 3) 1, lt_min (hpos x₀ hx₀) one_pos, min_le_right _ _,
    fun u x hx => (min_le_left _ _).trans (hmin ?_)⟩
  show F.coneDir () 0 x ∈ K.carrier
  rw [← hdir u x]
  exact hx

end IsShellOver

end Lasagna.GlTwo

end
