/-
The orientation of the closed four-manifold of a triangle of surgeries.
-/
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Orientation.ModelChange
import Canon.Lemmas.Manifold.Orientation.ProdMap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Triangle.Level
import Canon.Lemmas.FurtherProofs.InstantonKnot.Triangle.PlaneOrientation
import Canon.Lemmas.Surface.TorusOrientation

/-!
# The orientation of the closed four-manifold of a triangle of surgeries

The closed four-manifold of a tube has an orientation which over each of the three arcs is the
product of the orientations of the circle and of the filling.  In the projective plane it is the
opposite of the complex orientation.

## Main results

* `FurtherProofs.InstantonKnot.Circuit.exists_orientation`: the orientation.
* `FurtherProofs.InstantonKnot.Circuit.preservesAt_levelMap`: the orientation over the arcs.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter
open Kirby (ProjectivePlane)

noncomputable section

namespace FurtherProofs.InstantonKnot.Circuit

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {τ : Circle × ℂ → Y} (hτ : IsTube τ)

include hτ in
theorem contMDiffAt_angle_tube {p : ProjectivePlane} (hp : p ∈ (chart 0).source) :
    ContMDiffAt (𝓡 4) ((𝓡 1).prod (𝓡 3)) ∞ (fun p => (angle p, τ (tube 0 p))) p := by
  have h := (chart 0).contMDiffOn_toFun.contMDiffAt ((chart 0).open_source.mem_nhds hp)
  exact (((contMDiff_id.prodMap hτ.isLocalDiffeomorph.contMDiff) _).comp p h).congr_of_eventuallyEq
    (Eventually.of_forall fun p => congrArg (Prod.map id τ) (chart_apply 0 p).symm)

variable [IsManifold (𝓡 3) ∞ Y] {o : Manifold.Orientation (𝓡 3) Y}

section

variable (hτo : windOrientation.Preserves o (τ ∘ torusWind))
include hτ hτo

/-- Near the first line the plane is the product of the circle and of the solid torus, with the
opposite of the complex orientation. -/
theorem preservesAt_angle_tube {p : ProjectivePlane} (hp : p ∈ (chart 0).source) :
    (-Kirby.ProjectivePlane.orientation).PreservesAt (Surface.circleOrientation.prod o)
      (fun p => (angle p, τ (tube 0 p))) p := by
  obtain ⟨s, hs⟩ := Circle.exp_surjective (chart 0 p).1
  obtain ⟨t, ht⟩ := Circle.exp_surjective (chart 0 p).2.1
  have h1 : Prod.map Circle.exp torusWind (s, (t, (chart 0 p).2.2)) = chart 0 p :=
    Prod.ext hs (Prod.ext ht rfl)
  have h2 : wrap (s, (t, (chart 0 p).2.2)) = p := (congrArg _ h1).trans ((chart 0).left_inv hp)
  have h3 : (chart 0 p).2.2 ≠ 0 ∨ Circle.exp s ∈ arc 0 :=
    hs ▸ (chart_target 0).le ((chart 0).map_source hp)
  have h4 := hτ.isLocalDiffeomorph.contMDiff.comp isLocalDiffeomorph_torusWind.contMDiff
  have h5 : wrapOrientation.PreservesAt (Surface.circleOrientation.prod o)
      ((fun p => (angle p, τ (tube 0 p))) ∘ wrap) (s, (t, (chart 0 p).2.2)) := by
    refine (Orientation.PreservesAt.prodMap (Surface.preserves_circleExp s)
      (hτo (t, (chart 0 p).2.2)) (isLocalDiffeomorph_circleExp.contMDiff.mdifferentiableAt
        (n := ∞) (by simp)) (h4.mdifferentiableAt (by simp))).congr_of_eventuallyEq ?_
    filter_upwards [((chart 0).open_target.preimage (isLocalDiffeomorph_circleExp.prodMap
      isLocalDiffeomorph_torusWind).contMDiff.continuous).mem_nhds (h1 ▸ (chart 0).map_source hp :)]
      with q hq
    exact congrArg (Prod.map id τ) ((chart_apply 0 _).symm.trans ((chart 0).right_inv hq)).symm
  have h6 := (preservesAt_wrap h3).of_comp_right h5
    (h2.symm ▸ (contMDiffAt_angle_tube hτ hp).mdifferentiableAt (by simp))
    ((isLocalDiffeomorphAt_wrap h3).contMDiffAt.mdifferentiableAt (by simp))
  rwa [h2] at h6

/-- **The closed manifold has an orientation** which is the opposite of the complex one in the plane
and the product one off the tube. -/
theorem exists_orientation [T2Space Y] : ∃ oC : Manifold.Orientation (𝓡 4) (Circuit hτ),
    ((-Kirby.ProjectivePlane.orientation).restrictOpens planePart).Preserves oC (plane hτ) ∧
      (Surface.circleOrientation.prod (o.restrictOpens hτ.exterior)).Preserves oC (outer hτ) := by
  obtain ⟨hU, -, hσ, hD⟩ := gluing_spec hτ
  obtain ⟨o', ho', -⟩ := Orientation.existsUnique_preserves_diffeomorph (n := ∞) (by simp)
    (Surface.circleOrientation.prod (o.restrictOpens hτ.exterior)) (toOuter hτ)
  have h0 : ContMDiff ((𝓡 1).prod (𝓡 3)) ((𝓡 1).prod (𝓡 3)) ∞
      (Prod.map id Subtype.val : Circle × hτ.exterior → Circle × Y) :=
    contMDiff_id.prodMap contMDiff_subtype_val
  have hσ' (x) (hx : x ∈ (gluing hτ).U) : ((-Kirby.ProjectivePlane.orientation).restrictOpens
      planePart).PreservesAt o' (gluing hτ).σ x := by
    obtain ⟨q, rfl⟩ := hU.le hx
    have h1 : (toPlane q : ProjectivePlane) ∈ (chart 0).source :=
      (chart 0).map_target (mem_target_of_mem_overlap q.2 0)
    have h2 := Orientation.PreservesAt.comp (preservesAt_angle_tube hτ hτo h1)
      ((-Kirby.ProjectivePlane.orientation).restrictOpens_preserves planePart (toPlane q))
      ((contMDiffAt_angle_tube hτ h1).mdifferentiableAt (by simp))
      (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp))
    have h3 := Orientation.PreservesAt.comp (x := (gluing hτ).σ (toPlane q))
      (Orientation.PreservesAt.prodMap (Surface.circleOrientation.preservesAt_id _)
        (o.restrictOpens_preserves hτ.exterior _) mdifferentiableAt_id
        (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp)))
      (Orientation.Preserves.diffeomorph_symm ho' _) (h0.mdifferentiableAt (by simp))
      ((toOuter hτ).symm.contMDiff.mdifferentiableAt (by simp))
    refine Orientation.PreservesAt.of_comp_left h3 (h2.congr_of_eventuallyEq ?_)
      ((h0.comp (toOuter hτ).symm.contMDiff).mdifferentiableAt (by simp))
      ((hD.1 _ hx).mdifferentiableAt (by simp))
    filter_upwards [(gluing hτ).U.isOpen.mem_nhds hx] with p hp
    obtain ⟨q', rfl⟩ := hU.le hp
    simp only [Function.comp_apply, hσ, overlapToOuter, (toOuter hτ).symm_apply_apply]
    exact congrArg (Prod.map id τ) (apply_toPlane q')
  obtain ⟨oC, h1, h2⟩ := OpenGluing.exists_orientation ⟨fun x hx => (hD.1 x hx).of_le (by simp),
    fun x hx => (hD.2 x hx).of_le (by simp)⟩ _ o' hσ'
  exact ⟨oC, h1, fun x => Orientation.PreservesAt.comp (h2 _) (ho' x)
    ((OpenGluing.isLocalDiffeomorphAt_inr hD _).contMDiffAt.mdifferentiableAt (by simp))
    ((toOuter hτ).contMDiff.mdifferentiableAt (by simp))⟩

end

variable [T2Space Y] {Y' : Type} [TopologicalSpace Y'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y']
  [IsManifold (𝓡 3) ∞ Y'] {k : Fin 3} {ψ : PartialDiffeomorph (𝓡 3) (𝓡 3) Y Y' ∞}
  {τ' : Circle × ℂ → Y'} {o' : Manifold.Orientation (𝓡 3) Y'}
  {oC : Manifold.Orientation (𝓡 4) (Circuit hτ)}

variable (hC : (Surface.circleOrientation.prod (o.restrictOpens hτ.exterior)).Preserves oC
    (outer hτ)) (h : IsFilling k τ ψ τ') (hψ : ∀ y ∈ hτ.exterior, o.PreservesAt o' ψ y)
include hC h hψ

/-- **Off the cores the orientation is the product one.** -/
theorem preservesAt_levelMap_outer (y : Circle × hτ.exterior) :
    oC.PreservesAt (Surface.circleOrientation.prod o') (levelMap hτ ψ τ' k) (outer hτ y) := by
  have hy := ψ.contMDiffOn_toFun.contMDiffAt (ψ.open_source.mem_nhds (h.source_eq.ge y.2.2))
  have h3 := hy.comp y.2 contMDiff_subtype_val.contMDiffAt
  have h4 := Orientation.PreservesAt.prodMap (p := y) (Surface.circleOrientation.preservesAt_id _)
    (Orientation.PreservesAt.comp (hψ _ y.2.2) (o.restrictOpens_preserves hτ.exterior y.2)
      (hy.mdifferentiableAt (by simp)) (contMDiff_subtype_val.mdifferentiableAt (n := ∞)
        (by simp))) mdifferentiableAt_id (h3.mdifferentiableAt (by simp))
  refine (hC y).of_comp_right (h4.congr_of_eventuallyEq (g := levelMap hτ ψ τ' k ∘ outer hτ)
    (Eventually.of_forall fun y => (levelMap_outer hτ h y).symm)) ?_
      ((isLocalDiffeomorph_outer hτ).contMDiff.mdifferentiableAt (by simp))
  exact ((isLocalDiffeomorph_outer hτ y).contMDiffAt_comp_iff.1 ((contMDiffAt_id.prodMap'
    h3).congr_of_eventuallyEq (Eventually.of_forall fun y =>
      levelMap_outer hτ h y))).mdifferentiableAt (n := ∞) (by simp)

/-- **Over the arcs the orientation is the product one.** -/
theorem preservesAt_levelMap {x : Circuit hτ} (hx : height hτ x ∈ arc k) :
    oC.PreservesAt (Surface.circleOrientation.prod o') (levelMap hτ ψ τ' k) x := by
  obtain ⟨Φ, hΦ, hΦs, hΦt⟩ := exists_level hτ h
  have h1 := preservesAt_levelMap_outer hτ hC h hψ
  obtain ⟨p, rfl⟩ | ⟨y, rfl⟩ := exists_plane_or_outer hτ x
  · have h3 (p : planePart) (hp : (tube 0 (p : ProjectivePlane)).2 ≠ 0) :
        oC.PreservesAt (Surface.circleOrientation.prod o') (levelMap hτ ψ τ' k) (plane hτ p) := by
      rw [show plane hτ p = outer hτ (angle p, ⟨_, hτ.tube_mem_exterior_iff.2 hp⟩) from
        (plane_eq_outer_iff hτ).2 ⟨hp, rfl, rfl⟩]
      exact h1 _
    refine Orientation.preservesAt_of_mem_closure_of_isLocalDiffeomorphAt (n := ∞) (by simp)
      (funext hΦ ▸ Φ.isLocalDiffeomorphAt _ _ _ (hΦs.ge hx)) ?_
    by_cases hp : (tube 0 (p : ProjectivePlane)).2 ≠ 0
    · exact subset_closure (h3 p hp)
    have h4 (p : planePart) :
        (tube k (p : ProjectivePlane)).2 = 0 ↔ (tube 0 (p : ProjectivePlane)).2 = 0 := by
      rw [← norm_eq_zero, norm_tube, ← norm_tube 0, norm_eq_zero]
    let f (u : ℂ) : Circle × Y' := (angle p, τ' ((tube k (p : ProjectivePlane)).1, u))
    have h5 (u : ℂ) : f u ∈ Φ.target := hΦt.ge ⟨hx, trivial⟩
    have h6 : f 0 = Φ (plane hτ p) := by
      rw [hΦ, levelMap_plane]
      exact congrArg (fun u => (angle p, τ' ((tube k (p : ProjectivePlane)).1, u)))
        ((h4 p).2 (not_not.1 hp)).symm
    have h7 : Continuous f := continuous_const.prodMk
      (h.right.isLocalDiffeomorph.contMDiff.continuous.comp (Continuous.prodMk_right _))
    have h8 : Tendsto (fun u => Φ.symm (f u)) (𝓝 0) (𝓝 (Φ.symm (f 0))) :=
      ((Φ.contMDiffOn_invFun.continuousOn.continuousAt
        (Φ.open_target.mem_nhds (h5 0))).comp h7.continuousAt).tendsto
    rw [show Φ.symm (f 0) = plane hτ p from (congrArg _ h6).trans (Φ.left_inv (hΦs.ge hx))] at h8
    refine mem_closure_of_tendsto (h8.mono_left nhdsWithin_le_nhds)
      (eventually_mem_nhdsWithin.mono fun u (hu : u ∈ {0}ᶜ) => ?_)
    obtain ⟨p', hp'⟩ | ⟨y, hy⟩ := exists_plane_or_outer hτ (Φ.symm (f u))
    · have h9 : levelMap hτ ψ τ' k (plane hτ p') = f u :=
        (congrArg _ hp').trans ((hΦ _).symm.trans (Φ.right_inv (h5 u)))
      have h10 := congrArg Prod.snd (h.right.injective (congrArg Prod.snd h9))
      exact hp' ▸ h3 p' fun h11 => hu (h10.symm.trans ((h4 p').2 h11))
    · exact hy ▸ h1 y
  · exact h1 y

end FurtherProofs.InstantonKnot.Circuit
