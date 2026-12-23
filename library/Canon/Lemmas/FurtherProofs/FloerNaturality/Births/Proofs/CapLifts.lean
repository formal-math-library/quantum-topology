/-
A diffeomorphism between capped surfaces that matches the caps comes from the surfaces before
surgery.
-/
import Canon.Lemmas.Manifold.LocalHomeomorph
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.CutInduces

/-!
# Lifting diffeomorphisms between capped surfaces

Two surfaces are cut along circles and capped. A based diffeomorphism of the capped surfaces that
carries the caps of the one to the caps of the other, near their centres, is induced by a based
diffeomorphism of the old surfaces. The caps may be reflected and exchanged.

## Main results

* `FurtherProofs.FloerNaturality.Cut.exists_induces_of_discs`.
-/

noncomputable section

open Set Filter Function Canon Canon.SimpleClosedCurve
open scoped Manifold ContDiff Topology

namespace FurtherProofs.FloerNaturality.Cut

open BasedSurface

variable {F F' : BasedSurface} {K : Cut F} {K' : Cut F'} {σ τ ε : ℝ}
  {A : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}

open Classical in
variable (K K') in
/-- A map of the capped surfaces read on the old ones. On the circle the parameter is multiplied by
`σ`. -/
def capLift (σ : ℝ) (h : K.cap.surface.carrier → K'.cap.surface.carrier) (x : F) : F' :=
  if hx : x ∈ K.curve.range then K'.curve (σ * hx.choose) else K'.cap.invFun (h (K.cap.toFun x))

variable {h : K.cap.surface.carrier → K'.cap.surface.carrier}

/-- The lift off the circle. -/
theorem capLift_of_notMem {x : F} (hx : x ∉ K.curve.range) :
    capLift K K' σ h x = K'.cap.invFun (h (K.cap.toFun x)) :=
  dif_neg hx

/-- The lift on the circle. -/
theorem capLift_curve (hσ : σ = 1 ∨ σ = -1) (t : ℝ) :
    capLift K K' σ h (K.curve t) = K'.curve (σ * t) := by
  have hx : K.curve t ∈ K.curve.range := ⟨t, rfl⟩
  refine (dif_pos hx).trans ?_
  obtain ⟨m, hm⟩ := K.curve.injective_mod _ _ hx.choose_spec
  generalize hx.choose = s at hm
  rcases hσ with rfl | rfl
  · rw [hm, one_mul, one_mul]
    simpa using (K'.curve.periodic.int_mul m s).symm
  · rw [hm, neg_one_mul, neg_one_mul, neg_add, ← sub_eq_add_neg]
    simpa using (K'.curve.periodic.sub_int_mul_eq m (x := -s)).symm

/-- The lift in the band about the circle. -/
theorem capLift_band (hσ : σ = 1 ∨ σ = -1) (hτ : τ = 1 ∨ τ = -1)
    (hA : ∀ t r, A (turnPolar (t, r)) = turnPolar (σ * t, r))
    (hh : ∀ b v, ‖v‖ < ε → h (K.disc b v) = K'.disc (if τ = 1 then b else !b) (A v)) {q : ℝ × ℝ}
    (hq : |q.2| < ε) : capLift K K' σ h (K.cap.band q) = K'.cap.band (σ * q.1, τ * q.2) := by
  obtain ⟨t, s⟩ := q
  rcases eq_or_ne s 0 with rfl | h0
  · rw [K.cap.band_core, mul_zero, K'.cap.band_core]
    exact capLift_curve hσ t
  · have hs : τ * s ≠ 0 := mul_ne_zero (by rcases hτ with rfl | rfl <;> norm_num) h0
    have hd : decide (0 < τ * s) = if τ = 1 then decide (0 < s) else !decide (0 < s) := by
      rcases hτ with rfl | rfl
      · simp
      · rw [if_neg (by norm_num)]
        rcases h0.lt_or_gt with h | h
        · simp [h, h.le]
        · simp [h, h.le]
    have ha : |τ * s| = |s| := by rcases hτ with rfl | rfl <;> simp
    rw [capLift_of_notMem (K.band_notMem h0), K.toFun_band h0, hh _ _ (by simpa [norm_turnPolar] using hq), hA, ← hd]
    have h1 := K'.toFun_band (q := (σ * t, τ * s)) hs
    rw [ha] at h1
    rw [← h1, K'.cap.leftInvOn (K'.band_notMem hs)]

/-- The lift of a smooth map is smooth. -/
theorem contMDiff_capLift (hσ : σ = 1 ∨ σ = -1) (hτ : τ = 1 ∨ τ = -1)
    (hA : ∀ t r, A (turnPolar (t, r)) = turnPolar (σ * t, r)) (hε : 0 < ε)
    (hh : ∀ b v, ‖v‖ < ε → h (K.disc b v) = K'.disc (if τ = 1 then b else !b) (A v))
    (hc : MapsTo h K.cap.centresᶜ K'.cap.centresᶜ) (hs : ContMDiff (𝓡 2) (𝓡 2) ∞ h) :
    ContMDiff (𝓡 2) (𝓡 2) ∞ (capLift K K' σ h) := fun x => by
  by_cases hx : x ∈ K.curve.range
  · obtain ⟨t, rfl⟩ := hx
    rw [← K.cap.band_core]
    refine (K.cap.isAnnularBand_band.isLocalDiffeomorph (t, 0)).contMDiffAt_comp_iff.1 ?_
    have hm : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞
        (fun q : ℝ × ℝ => K'.cap.band (σ * q.1, τ * q.2)) (t, 0) :=
      K'.cap.isAnnularBand_band.contMDiff.contMDiffAt.comp _
        (ContDiff.contMDiff (by fun_prop) (t, 0))
    refine hm.congr_of_eventuallyEq ?_
    filter_upwards [(continuous_snd.abs.tendsto' (t, (0 : ℝ)) 0 (by simp)).eventually
      (gt_mem_nhds hε)] with q hq
    exact capLift_band hσ hτ hA hh hq
  · have hev : capLift K K' σ h =ᶠ[𝓝 x] K'.cap.invFun ∘ h ∘ K.cap.toFun :=
      eventually_of_mem (K.curve.isCompact_range.isClosed.isOpen_compl.mem_nhds hx)
        fun y hy => capLift_of_notMem hy
    exact (ContMDiffAt.comp (f := h ∘ K.cap.toFun) x
      (CutAndCap.contMDiffAt_invFun (hc (K.cap.mapsTo_toFun hx)))
      (hs.contMDiffAt.comp x (CutAndCap.contMDiffAt_toFun hx))).congr_of_eventuallyEq hev

/-- Inverse maps have inverse lifts. -/
theorem capLift_capLift (hσ : σ = 1 ∨ σ = -1) {h' : K'.cap.surface.carrier → K.cap.surface.carrier}
    (hc : MapsTo h K.cap.centresᶜ K'.cap.centresᶜ) (hi : ∀ y, h' (h y) = y) (x : F) :
    capLift K' K σ h' (capLift K K' σ h x) = x := by
  by_cases hx : x ∈ K.curve.range
  · obtain ⟨t, rfl⟩ := hx
    rw [capLift_curve hσ, capLift_curve hσ, ← mul_assoc,
      show σ * σ = 1 by rcases hσ with rfl | rfl <;> norm_num, one_mul]
  · have hx' := hc (K.cap.mapsTo_toFun hx)
    rw [capLift_of_notMem hx, capLift_of_notMem (K'.cap.mapsTo_invFun hx'), K'.cap.rightInvOn hx',
      hi, K.cap.leftInvOn hx]

/-- **Lifting a diffeomorphism between capped surfaces.** It carries the caps of the one to the caps
of the other near their centres, up to a reflection and an exchange of the two caps. -/
theorem exists_induces_of_discs (h : Diffeo K.base K'.base) (hσ : σ = 1 ∨ σ = -1)
    (hτ : τ = 1 ∨ τ = -1) (hA : ∀ t r, A (turnPolar (t, r)) = turnPolar (σ * t, r))
    (hh : ∀ b, ∀ᶠ v in 𝓝 0, h (K.disc b v) = K'.disc (if τ = 1 then b else !b) (A v)) :
    ∃ g : Diffeo F F', K.Induces K' g h ∧ ∃ ε > 0, ∀ q : ℝ × ℝ, |q.2| < ε →
      g (K.cap.band q) = K'.cap.band (σ * q.1, τ * q.2) := by
  obtain ⟨ε, hε, hε'⟩ := Metric.eventually_nhds_iff_ball.1 ((hh true).and (hh false))
  have h1 : ∀ b v, ‖v‖ < ε → h (K.disc b v) = K'.disc (if τ = 1 then b else !b) (A v) := by
    rintro (_ | _) v hv
    exacts [(hε' v (by simpa using hv)).2, (hε' v (by simpa using hv)).1]
  have hA' : ∀ v, ‖A v‖ = ‖v‖ ∧ A (A v) = v := fun v => by
    have hv := turnPolar_arg v
    rw [← hv, hA, hA, norm_turnPolar, norm_turnPolar, ← mul_assoc,
      show σ * σ = 1 by rcases hσ with rfl | rfl <;> norm_num, one_mul]
    exact ⟨rfl, rfl⟩
  have hs : ∀ b : Bool, (if τ = 1 then (if τ = 1 then b else !b) else !(if τ = 1 then b else !b)) =
      b := fun b => by
    by_cases h : τ = 1 <;> simp [h]
  have h2 : ∀ b v, ‖v‖ < ε → h.symm (K'.disc b v) = K.disc (if τ = 1 then b else !b) (A v) :=
    fun b v hv => by
      have := h1 (if τ = 1 then b else !b) (A v) ((hA' v).1.trans_lt hv)
      rw [hs, (hA' v).2] at this
      rw [← this]
      exact h.toDiffeomorph.symm_apply_apply _
  have h0 : A 0 = 0 := norm_eq_zero.1 ((hA' 0).1.trans norm_zero)
  have hc : MapsTo h K.cap.centresᶜ K'.cap.centresᶜ := fun y hy hy' => hy (by
    rw [← K'.range_disc_zero] at hy'
    obtain ⟨b, hb⟩ := hy'
    rw [← K.range_disc_zero]
    refine ⟨if τ = 1 then b else !b, h.toDiffeomorph.injective ?_⟩
    refine (h1 _ 0 (by simpa using hε)).trans ?_
    rw [hs, h0]
    exact hb)
  have hc' : MapsTo h.symm K'.cap.centresᶜ K.cap.centresᶜ := fun y hy hy' => hy (by
    rw [← K.range_disc_zero] at hy'
    obtain ⟨b, hb⟩ := hy'
    rw [← K'.range_disc_zero]
    refine ⟨if τ = 1 then b else !b, h.symm.toDiffeomorph.injective ?_⟩
    refine (h2 _ 0 (by simpa using hε)).trans ?_
    rw [hs, h0]
    exact hb)
  let Φ : F ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ F' :=
    { toFun := capLift K K' σ h
      invFun := capLift K' K σ h.symm
      left_inv := capLift_capLift hσ hc h.toDiffeomorph.symm_apply_apply
      right_inv := capLift_capLift hσ hc' h.toDiffeomorph.apply_symm_apply
      contMDiff_toFun := contMDiff_capLift hσ hτ hA hε h1 hc h.toDiffeomorph.contMDiff
      contMDiff_invFun := contMDiff_capLift hσ hτ hA hε h2 hc' h.symm.toDiffeomorph.contMDiff }
  have hx' := hc (K.cap.mapsTo_toFun K.notMem)
  have ho : PreservesOrientationAt F.surface.orientation F'.surface.orientation Φ F.point := by
    refine PreservesOrientationAt.congr ?_
      (eventually_of_mem (K.curve.isCompact_range.isClosed.isOpen_compl.mem_nhds K.notMem)
        fun y hy => capLift_of_notMem hy)
    exact PreservesOrientationAt.comp (f := h ∘ K.cap.toFun) (o' := K'.cap.surface.orientation)
      (CutAndCap.preservesOrientationAt_invFun hx')
      (PreservesOrientationAt.comp (h.isOrientationPreserving _)
        (K.cap.preservesOrientationAt _ K.notMem) (h.toDiffeomorph.contMDiff.mdifferentiableAt
          (by simp)) ((CutAndCap.contMDiffAt_toFun K.notMem).mdifferentiableAt (by simp)))
      ((CutAndCap.contMDiffAt_invFun hx').mdifferentiableAt (by simp))
      ((h.toDiffeomorph.contMDiff.contMDiffAt.comp _
        (CutAndCap.contMDiffAt_toFun K.notMem)).mdifferentiableAt (by simp))
  have hp : Φ F.point = F'.point := by
    refine (capLift_of_notMem K.notMem).trans ?_
    rw [show h (K.cap.toFun F.point) = K'.cap.toFun F'.point from h.map_point]
    exact K'.cap.leftInvOn K'.notMem
  obtain ⟨g, hg⟩ := BasedSurface.exists_diffeo Φ hp ho
  have hg' : ∀ x, g x = capLift K K' σ h x := fun x => congrArg (· x) hg
  refine ⟨g, ⟨?_, fun x hx => ?_⟩, ε, hε, fun q hq => ?_⟩
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
      exact ⟨σ * t, ((hg' _).trans (capLift_curve hσ t)).symm⟩
    · rintro _ ⟨t, rfl⟩
      refine ⟨K.curve (σ * t), ⟨_, rfl⟩, (hg' _).trans ((capLift_curve hσ _).trans ?_)⟩
      rw [← mul_assoc, show σ * σ = 1 by rcases hσ with rfl | rfl <;> norm_num, one_mul]
  · exact ((congrArg K'.cap.toFun ((hg' x).trans (capLift_of_notMem hx))).trans
      (K'.cap.rightInvOn (hc (K.cap.mapsTo_toFun hx)))).symm
  · exact (hg' _).trans (capLift_band hσ hτ hA h1 hq)

end FurtherProofs.FloerNaturality.Cut

end
