/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.WallArcBox

/-!
# Webs that are raised in front of a wall

A web is moved by a vertical shear along a function of the distance from a wall, which is zero at
the wall.  Its picture in front of the wall is read off from that of the old web.

## Main definitions

* `FurtherTheorems.SLnInjective.lowering`: the opposite of this function.

## Main results

* `FurtherTheorems.SLnInjective.mem_heightShear_halfCurve_iff`: arcs that are moved by a shear.
* `FurtherTheorems.SLnInjective.mem_frames_raised_iff`: the picture of the raised web.
-/

open scoped Manifold ContDiff Topology
open Set Function Real Skein Skein.WebPicture Skein.FramedWeb Surface

noncomputable section

namespace FurtherTheorems.SLnInjective

/-- A smooth function of the distance from the wall. -/
theorem contMDiff_comp_dist {H : ℝ → ℝ} (hH : ContDiff ℝ ∞ H) :
    ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ fun x : EuclideanHalfSpace 2 => H (x.1 0) :=
  (hH.comp (contDiff_euclidean.1 contDiff_id 0)).contMDiff.comp (HalfPlanes.contMDiff_incl 2)

/-- **An arc in front of a wall that is moved by a shear** along a function of the distance. -/
theorem mem_heightShear_halfCurve_iff {X Y Z H : ℝ → ℝ} (hX : ContDiff ℝ ∞ X) (hY : ContDiff ℝ ∞ Y)
    (hZ : ContDiff ℝ ∞ Z) (hH : ContDiff ℝ ∞ H) {t₀ t₁ : ℝ} (h01 : t₀ < t₁)
    (hX0 : ∀ t ∈ Icc t₀ t₁, 0 ≤ X t) {b : Bool}
    {z : TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ)} :
    tangentPairMap (J' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (heightShear (contMDiff_comp_dist hH)) z ∈
        oriented b (framedPoints (halfCurve X Y fun t => Z t + H (X t)) (Icc t₀ t₁)) ↔
      z ∈ oriented b (framedPoints (halfCurve X Y Z) (Icc t₀ t₁)) := by
  have hd : ∀ {f : ℝ → ℝ}, ContDiff ℝ ∞ f → ∀ t, HasDerivAt f (deriv f t) t := fun hf t =>
    (hf.differentiable (by simp) t).hasDerivAt
  have hZH : ContDiff ℝ ∞ fun t => Z t + H (X t) := hZ.add (hH.comp hX)
  have hG : ∀ {F : ℝ → ℝ}, ContDiff ℝ ∞ F →
      IsUpCoords (portCoords 1 (fun _ y => y) (fun h => h) fun s _ => F s) := fun {F} hF =>
    isUpCoords_portCoords one_pos contDiff_snd (fun _ y => by simp)
      ⟨contDiff_id, fun h => by simp⟩ (hF.comp contDiff_fst)
  rw [mem_oriented_halfCurve_iff (hd hX) (hd hY) (hd hZH) h01 hX0,
    mem_oriented_halfCurve_iff (hd hX) (hd hY) (hd hZ) h01 hX0]
  refine exists_congr fun t => and_congr_right fun ht => ?_
  have h2 : HasDerivAt (portCoords 1 (fun _ y => y) (fun h => h) (fun _ _ => 0) ∘
      fun t => (!₂[X t, Y t], Z t + H (X t)))
        !₂[deriv X t, deriv Y t, deriv (fun t => Z t + H (X t)) t] t := by
    refine (EuclideanSurface.hasDerivAt_vec3 (hd hX t) (hd hY t) (hd hZH t)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => ?_)
    simp [portCoords]
  have h3 : (portCoords 1 (fun _ y => y) (fun h => h) (fun _ _ => 0) ∘
      fun t => (!₂[X t, Y t], Z t + H (X t))) = portCoords 1 (fun _ y => y) (fun h => h)
        (fun s _ => -H s) ∘ fun t => (!₂[X t, Y t], Z t) := by
    funext t
    simp [portCoords]
  rw [← (hG contDiff_const).mem_upRay_iff (hasDerivAt_modelVec (hd hX t) (hd hY t) (hd hZH t))
      (hX0 t ht) h2,
    ← (hG hH.neg).mem_upRay_iff (hasDerivAt_modelVec (hd hX t) (hd hY t) (hd hZ t))
      (hX0 t ht) (h3 ▸ h2)]
  have h4 : (fun p : EuclideanHalfSpace 2 × ℝ => portCoords 1 (fun _ y => y)
      (fun h => h) (fun _ _ => 0) (p.1.1, p.2)) ∘ heightShear (contMDiff_comp_dist hH) =
        fun p => portCoords 1 (fun _ y => y) (fun h => h) (fun s _ => -H s) (p.1.1, p.2) := by
    funext p
    simp [portCoords]
  rw [← tangentPairMap_comp_apply
    (hasMFDerivAt_comp_coe (hG contDiff_const).contDiff _).mdifferentiableAt
    ((heightShear _).mdifferentiable (by simp) _), h4]
  exact iff_of_eq (congrArg (fun q => _ ∈ upRay q _) (congrFun h3 t))

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {ψ : EuclideanHalfSpace 2 → S} {φ : ℝ → ℝ} {u : S → ℝ} {μ ν : ℝ}

/-- The opposite of the function of the distance along which webs are raised: they stay at the wall
and are raised by `1` from the distance `1 / 2` on. -/
def lowering (x : ℝ) : ℝ :=
  -smoothTransition (4 * x - 1)

/-- This function is smooth. -/
theorem contDiff_lowering : ContDiff ℝ ∞ lowering :=
  (smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).neg

/-- A point which is lowered and raised again. -/
theorem heightShear_prodMap_lowering (hμ : ∀ h ∈ Icc (-3 : ℝ) 21, φ h = μ * h + ν)
    (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ u)
    (hu₁ : ∀ x : EuclideanHalfSpace 2, x.1 0 < 48 → u (ψ x) = smoothTransition (4 * x.1 0 - 1))
    {p : EuclideanHalfSpace 2 × ℝ} (hp : p.1.1 0 < 48) (hp' : p.2 ∈ Icc (-2) 21) :
    heightShear (contMDiff_mul_const hu μ)
      (Prod.map ψ φ (heightShear (contMDiff_comp_dist contDiff_lowering) p)) = Prod.map ψ φ p := by
  have h1 := smoothTransition.nonneg (4 * p.1.1 0 - 1)
  have h2 := smoothTransition.le_one (4 * p.1.1 0 - 1)
  refine Prod.ext rfl ?_
  show φ (p.2 + lowering (p.1.1 0)) + μ * u (ψ p.1) = φ p.2
  rw [hu₁ _ hp, lowering, hμ _ ⟨by linarith [hp'.1], by linarith [hp'.2]⟩,
    hμ _ ⟨by linarith [hp'.1], hp'.2⟩]
  ring

/-- **The picture of a raised web**, from that of the web. -/
theorem mem_frames_raised_iff [IsManifold (𝓡∂ 2) ∞ S] {n : ℕ} {W W' : FramedWeb (𝓡∂ 2) S n}
    (hψ : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ ψ) (hφ : ContDiff ℝ ∞ φ)
    (hμ : ∀ h ∈ Icc (-3 : ℝ) 21, φ h = μ * h + ν) (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ u)
    (hu₁ : ∀ x : EuclideanHalfSpace 2, x.1 0 < 48 → u (ψ x) = smoothTransition (4 * x.1 0 - 1))
    (hW : W'.frames = tangentPairMap (heightShear (contMDiff_mul_const hu μ)) '' W.frames)
    {z : TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ)} (hz : z.1.1.1 0 < 48)
    (hz' : z.1.2 ∈ Ioo (-2) 21) :
    tangentPairMap (J' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (Prod.map ψ φ) z ∈ W'.frames ↔
      tangentPairMap (J' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (Prod.map ψ φ)
        (tangentPairMap (J' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ))
          (heightShear (contMDiff_comp_dist contDiff_lowering)) z) ∈ W.frames := by
  have h1 : Prod.map ψ φ =ᶠ[𝓝 z.1] heightShear (contMDiff_mul_const hu μ) ∘ Prod.map ψ φ ∘
      heightShear (contMDiff_comp_dist contDiff_lowering) := by
    have h2 : Continuous fun p : EuclideanHalfSpace 2 × ℝ => p.1.1 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
        (continuous_subtype_val.comp continuous_fst)
    filter_upwards [h2.continuousAt.eventually_lt_const hz,
      continuous_snd.continuousAt.eventually_mem (isOpen_Ioo.mem_nhds hz')] with p hp hp'
    exact (heightShear_prodMap_lowering hμ hu hu₁ hp (Ioo_subset_Icc_self hp')).symm
  have h3 : MDifferentiable ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (Prod.map ψ φ) :=
    (hψ.prodMap hφ.contMDiff).mdifferentiable (by simp)
  have h4 : MDifferentiable ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
      (heightShear (contMDiff_comp_dist contDiff_lowering)) :=
    (heightShear _).mdifferentiable (by simp)
  rw [tangentPairMap_congr h1, tangentPairMap_comp_apply
    ((heightShear _).mdifferentiable (by simp) _) ((h3 _).comp z.1 (h4 _)), hW,
    (injective_tangentPairMap_heightShear _).mem_set_image, tangentPairMap_comp_apply (h3 _) (h4 _)]

end FurtherTheorems.SLnInjective
