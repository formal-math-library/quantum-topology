import Canon.Lemmas.Links2.Proofs.FlatDisc.Disc
import Canon.Manifold.ImmersedSurface

/-!
# Normal framings and normal thickenings of a disc

A normal framing of an immersion of the smooth closed disc in a 4-manifold is a normal thickening of
the disc, read on the closed ball of the plane.

## Main results

* `Published2.Links.FlatDisc.isNormalThickening`
-/

open Metric Topology TopologicalFour Filter Set Manifold
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.FlatDisc

/-- A map to a subset of a plane with flattening charts is smooth within a set as soon as it is so
as a map to the plane. -/
theorem contMDiffWithinAt_of_comp_val {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {ι : Plane →L[ℝ] W} {π : W →L[ℝ] Plane} {S : Set V}
    (D : ∀ x : S, HalfPlaneChart ι π S x) {E H X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [TopologicalSpace X] [ChartedSpace H X]
    {f : X → S} {s : Set X} {x : X}
    (hf : ContMDiffWithinAt J 𝓘(ℝ, V) ∞ (Subtype.val ∘ f) s x) :
    letI := halfPlaneChartedSpace D
    ContMDiffWithinAt J (𝓡∂ 2) ∞ f s x := by
  let _ := halfPlaneChartedSpace D
  rw [contMDiffWithinAt_iff_target]
  have hc : ContinuousWithinAt f s x :=
    IsInducing.subtypeVal.continuousWithinAt_iff.2 hf.continuousWithinAt
  refine ⟨hc, ?_⟩
  have h : ContMDiffAt 𝓘(ℝ, V) 𝓘(ℝ, Plane) ∞ (fun q => π ((D (f x)).toFlat q)) (f x : V) :=
    ((D (f x)).contDiffOn_proj.contDiffAt
      ((D (f x)).toFlat.open_source.mem_nhds (D (f x)).mem_source)).contMDiffAt
  have h' := h.comp_contMDiffWithinAt x hf
  refine h'.congr_of_eventuallyEq ?_ ((D (f x)).chart_apply_val (D (f x)).mem_chart_source)
  filter_upwards [hc.eventually ((D (f x)).chart.open_source.mem_nhds (D (f x)).mem_chart_source)]
    with y hy using (D (f x)).chart_apply_val hy

/-- The retraction of the plane onto a closed ball. -/
def clamp {δ : ℝ} (hδ : 0 < δ) (v : Plane) : closedBall (0 : Plane) δ :=
  ⟨(δ / max δ ‖v‖) • v, by
    have h := lt_max_of_lt_left (b := δ) (c := ‖v‖) hδ
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div,
      div_le_iff₀ h]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) hδ.le⟩

theorem continuous_clamp {δ : ℝ} (hδ : 0 < δ) : Continuous (clamp hδ) :=
  ((continuous_const.div (continuous_const.max continuous_norm)
    fun _ => (lt_max_of_lt_left hδ).ne').smul continuous_id).subtype_mk _

theorem clamp_of_mem {δ : ℝ} (hδ : 0 < δ) {v : Plane} (hv : v ∈ closedBall (0 : Plane) δ) :
    clamp hδ v = ⟨v, hv⟩ := by
  refine Subtype.ext ?_
  change (δ / max δ ‖v‖) • v = v
  rw [max_eq_left (mem_closedBall_zero_iff.1 hv), div_self hδ.ne', one_smul]

/-- The retraction of the plane onto the closed disc. -/
def toDisc (x : Plane) : ClosedDisc :=
  disc (clamp one_pos x)

theorem toDisc_coe (x : closedBall (0 : Plane) 1) : toDisc x = disc x :=
  congrArg disc (clamp_of_mem one_pos x.2)

/-- The retraction is the identity on the disc. -/
theorem val_toDisc {x : Plane} (hx : x ∈ closedBall (0 : Plane) 1) :
    (toDisc x).val = toComplex x :=
  congrArg ClosedDisc.val (toDisc_coe ⟨x, hx⟩)

/-- The retraction is smooth on the closed ball, up to the circle. -/
theorem contMDiffOn_toDisc : ContMDiffOn (𝓡 2) (𝓡∂ 2) ∞ toDisc (closedBall 0 1) := fun x hx =>
  contMDiffWithinAt_of_comp_val unitCircleDomain.charts
    ((toComplex.contDiff.contMDiff x).contMDiffWithinAt.congr (fun _ hy => val_toDisc hy)
      (val_toDisc hx))

/-- The inclusion of the product of the closed disc and the plane in the product of two planes. -/
def incl (q : ClosedDisc × Plane) : Plane × Plane := (toComplex.symm q.1.val, q.2)

theorem incl_mem (q : ClosedDisc × Plane) : incl q ∈ closedBall (0 : Plane) 1 ×ˢ univ :=
  ⟨(disc.symm q.1).2, trivial⟩

theorem toDisc_incl (q : ClosedDisc × Plane) : toDisc (incl q).1 = q.1 :=
  (toDisc_coe (disc.symm q.1)).trans (disc.apply_symm_apply _)

theorem contMDiff_incl : ContMDiff ((𝓡∂ 2).prod (𝓡 2)) ((𝓡 2).prod (𝓡 2)) ∞ incl :=
  (toComplex.symm.contDiff.contMDiff.comp ClosedDisc.contMDiff_val).prodMap contMDiff_id

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]

/-- The differential of a map is onto when that of its restriction to the disc is. -/
theorem surjective_mfderivWithin {G : Plane × Plane → M}
    (hG : ContMDiffOn ((𝓡 2).prod (𝓡 2)) (𝓡∂ 4) ∞ G (closedBall 0 1 ×ˢ univ))
    (q : ClosedDisc × Plane)
    (h : Function.Surjective (mfderiv ((𝓡∂ 2).prod (𝓡 2)) (𝓡∂ 4) (G ∘ incl) q)) :
    Function.Surjective (mfderivWithin ((𝓡 2).prod (𝓡 2)) (𝓡∂ 4) G (closedBall 0 1 ×ˢ univ)
      (incl q)) := by
  have hi : MDifferentiableWithinAt ((𝓡∂ 2).prod (𝓡 2)) ((𝓡 2).prod (𝓡 2)) incl univ q :=
    (contMDiff_incl.mdifferentiable (by simp) q).mdifferentiableWithinAt
  have hG' : MDifferentiableWithinAt ((𝓡 2).prod (𝓡 2)) (𝓡∂ 4) G (closedBall 0 1 ×ˢ univ)
      (incl q) := hG.mdifferentiableOn (by simp) _ (incl_mem q)
  have e := mfderivWithin_comp q hG' hi (fun q _ => incl_mem q) (uniqueMDiffWithinAt_univ _)
  rw [mfderivWithin_univ] at e
  rw [e] at h
  exact fun y => ⟨_, (h y).choose_spec⟩

/-- A normal framing of a disc is a normal thickening of it. -/
theorem isNormalThickening [IsManifold (𝓡∂ 4) ∞ M] {f : ClosedDisc → M} {F : ClosedDisc × Plane → M}
    (hF : IsNormalFraming (𝓡∂ 2) (𝓡∂ 4) f F) {g : Plane → M}
    (hg : ∀ x : closedBall (0 : Plane) 1, g x = f (disc x)) :
    IsNormalThickening g (fun p => F (toDisc p.1, p.2)) := by
  have hs : ContMDiffOn ((𝓡 2).prod (𝓡 2)) (𝓡∂ 4) ∞ (fun p : Plane × Plane => F (toDisc p.1, p.2))
      (closedBall 0 1 ×ˢ univ) :=
    hF.1.comp_contMDiffOn (contMDiffOn_toDisc.prodMap contMDiffOn_id)
  refine ⟨hs, fun x hx v => ?_, fun x hx => ?_, fun x hx v => ?_⟩
  · have hq : incl (disc ⟨x, hx⟩, v) = (x, v) :=
      Prod.ext (congrArg Subtype.val (disc.symm_apply_apply ⟨x, hx⟩)) rfl
    have h := surjective_mfderivWithin hs (disc ⟨x, hx⟩, v) (by
      rw [show (fun p : Plane × Plane => F (toDisc p.1, p.2)) ∘ incl = F from
        funext fun q => congrArg (fun y => F (y, q.2)) (toDisc_incl q)]
      exact (hF.2.1 _).2)
    rw [hq] at h
    let L : Plane × Plane →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) :=
      (mfderivWithin ((𝓡 2).prod (𝓡 2)) (𝓡∂ 4) (fun p : Plane × Plane => F (toDisc p.1, p.2))
        (closedBall 0 1 ×ˢ univ) (x, v)).toLinearMap
    exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L) (by simp)).2 h, h⟩
  · exact (congrArg (fun y => F (y, 0)) (toDisc_coe ⟨x, hx⟩)).trans
      ((hF.2.2.1 _).trans (hg ⟨x, hx⟩).symm)
  · refine (hF.2.2.2 (toDisc x, v)).trans ((ClosedDisc.isBoundaryPoint_iff _).trans ?_)
    rw [toDisc_coe ⟨x, hx⟩, norm_val_disc, mem_sphere_zero_iff_norm]

end Published2.Links.FlatDisc
