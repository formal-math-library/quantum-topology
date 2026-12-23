/-
Planar pictures moved by motions of the plane, as ambient diffeomorphisms of the sphere.
-/
import Canon.Lemmas.Lasagna.SphereSquare.Cut.EndLink
import Canon.Lemmas.Lasagna.SphereSquare.Position.Implant
import Canon.Lemmas.Lasagna.Twist.Winding.Levels
import Canon.Lemmas.Lasagna.Twist.Winding.Slab
import Canon.Lemmas.Manifold.SmoothIsotopyRefl
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Moving a picture

A motion of the picture plane with support off the bystanders is the trace of a diffeomorphism
of the sphere which is isotopic to the identity, fixes the links outside the chart vector by
vector and carries a planar level to any level with the same signs after the motion.

## Main results

* `Lasagna.Winding.exists_diffeomorph_of_family`: the diffeomorphism of a family in a chart.
* `Lasagna.SphereLink.IsPlanarLevel.exists_moved`: the moved picture.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric Module
open Lasagna.LevelSheet (Slice)

noncomputable section

namespace Lasagna

/-- The sphere. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

local instance : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

namespace Winding

/-- **The diffeomorphism of a family in a chart.**  It is isotopic to the identity, reads as the
end of the family in the chart and is the identity near each point outside. -/
theorem exists_diffeomorph_of_family {q : Slice → S3} {V : Set Slice} (hV : IsOpen V)
    (hq : ContMDiffOn 𝓘(ℝ, Slice) (𝓡 3) ∞ q V) (hinj : InjOn q V)
    (himm : ∀ p ∈ V, Injective (mfderiv 𝓘(ℝ, Slice) (𝓡 3) q p)) {Θ : ℝ → Slice → Slice}
    (hΘ : Manifold.IsSupportedFamily V Θ) :
    ∃ d : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3,
      Manifold.IsSmoothlyIsotopicRefl d ∧
      (∀ p ∈ V, d (q p) = q (Θ 1 p)) ∧ ∀ y ∉ q '' V, (d : S3 → S3) =ᶠ[𝓝 y] id := by
  obtain ⟨-, -, -, C, hC, hCV, hid⟩ := id hΘ
  obtain ⟨Θ', hΘ', hinv⟩ := hΘ.exists_inverse
  obtain ⟨U, hU, hCU, hUV, hUc⟩ := exists_open_between_and_isCompact_closure hC hV hCV
  have hΘU : Manifold.IsSupportedFamily U Θ :=
    ⟨hΘ.1, hΘ.2.1, hΘ.2.2.1, C, hC, hCU, hid⟩
  have hloc : ∀ p ∈ V, IsLocalDiffeomorphAt 𝓘(ℝ, Slice) (𝓡 3) ∞ q p := fun p hp => by
    let L : Slice →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) :=
      (mfderiv 𝓘(ℝ, Slice) (𝓡 3) q p).toLinearMap
    have hrank : finrank ℝ Slice = finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
      simp [Complex.finrank_real_complex]
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint ?_ ⟨himm p hp,
        (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L) hrank).1 (himm p hp)⟩
    filter_upwards [hV.mem_nhds hp] with y hy using hq.contMDiffAt (hV.mem_nhds hy)
  obtain ⟨ψ, hψ, hoff, hon⟩ := hΘU.exists_isFixingIsotopy hU
    (fun p hp => hloc p (hUV (subset_closure hp))) (hinj.mono (subset_closure.trans hUV))
    fun p _ => BoundarylessManifold.isInteriorPoint
  have hsub : U ⊆ V := subset_closure.trans hUV
  refine ⟨ψ 1, .of_family hψ.contMDiff hψ.apply_zero fun _ => rfl, fun p hp => ?_,
    fun y hy => ?_⟩
  · by_cases hpU : p ∈ U
    · exact hon 1 p hpU
    · rw [hoff 1 (q p) ?_, hΘU.eq_of_notMem 1 hpU]
      rintro ⟨z, hz, e⟩
      exact hpU (hinj (hsub hz) hp e ▸ hz)
  · have hcl : IsClosed (q '' closure U) :=
      (hUc.image_of_continuousOn (hq.continuousOn.mono hUV)).isClosed
    filter_upwards [hcl.isOpen_compl.mem_nhds fun h => hy (image_mono hUV h)] with z hz
    exact hoff 1 z fun h => hz (image_mono subset_closure h)

end Winding

namespace SphereLink

/-- A diffeomorphism which is the identity near each point outside a set does not change the
vectors of a link there. -/
theorem mem_iff_of_eventuallyEq {K K' : SphereLink} {d : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3}
    (h : K.IsMappedTo d K') {v : TangentBundle (𝓡 3) S3} (hv : (d : S3 → S3) =ᶠ[𝓝 v.proj] id) :
    (v ∈ K.tangents ↔ v ∈ K'.tangents) ∧ (v ∈ K.framing ↔ v ∈ K'.framing) := by
  have hfix : tangentMap (𝓡 3) (𝓡 3) d v = v := by
    refine Bundle.TotalSpace.ext hv.self_of_nhds (heq_of_eq ?_)
    show mfderiv (𝓡 3) (𝓡 3) d v.proj v.2 = v.2
    rw [hv.mfderiv_eq, mfderiv_id]
    rfl
  have key : ∀ {S S' : Set (TangentBundle (𝓡 3) S3)},
      tangentMap (𝓡 3) (𝓡 3) d '' S = S' → (v ∈ S ↔ v ∈ S') := fun {S S'} e => by
    rw [← e]
    refine ⟨fun hS => ⟨v, hS, hfix⟩, ?_⟩
    rintro ⟨w, hw, he⟩
    have := congrArg (tangentMap (𝓡 3) (𝓡 3) d.symm) (he.trans hfix.symm)
    rw [tangentMap_symm_tangentMap, tangentMap_symm_tangentMap] at this
    exact this ▸ hw
  exact ⟨key h.1, key h.2⟩

/-- **The moved picture.**  A motion of the plane off the complement of the chart carries the
level of `f` to the level of every function with the same signs after the motion, by a
diffeomorphism isotopic to the identity which fixes all vectors outside the chart. -/
theorem IsPlanarLevel.exists_moved {q : Slice → S3} {V : Set Slice} {K : SphereLink} {f h : ℂ → ℝ}
    (hK : K.IsPlanarLevel q V f) (hV : IsOpen V) (hq : ContMDiffOn 𝓘(ℝ, Slice) (𝓡 3) ∞ q V)
    (hinj : InjOn q V) (himm : ∀ p ∈ V, Injective (mfderiv 𝓘(ℝ, Slice) (𝓡 3) q p))
    {O : Set ℂ} {θ : ℝ → ℂ → ℂ} (hθ : Manifold.IsSupportedFamily O θ)
    (hO : ∀ w ∈ O, ((w, 0) : Slice) ∈ V) (hf : Differentiable ℝ f) (hh : Differentiable ℝ h)
    (hdh : ∀ w, ((w, 0) : Slice) ∈ V → h w = 0 → fderiv ℝ h w ≠ 0)
    (hs : ∀ w, Real.sign (h (θ 1 w)) = Real.sign (f w)) :
    ∃ (d : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3) (K' : SphereLink),
      Manifold.IsSmoothlyIsotopicRefl d ∧
      K.IsMappedTo d K' ∧ K'.IsPlanarLevel q V h ∧
      (∀ y ∉ q '' V, (d : S3 → S3) =ᶠ[𝓝 y] id) := by
  obtain ⟨Θ, hΘ, -, δ, hδ, hnear⟩ := Winding.exists_isSupportedFamily_slab hθ
    hV.isClosed_compl fun w hw => not_not.2 (hO w hw)
  rw [compl_compl] at hΘ
  obtain ⟨θ', hθ', hinvθ⟩ := hθ.exists_inverse
  obtain ⟨Θ', hΘ', hinvΘ⟩ := hΘ.exists_inverse
  obtain ⟨d, hdo, hdq, hdoff⟩ := Winding.exists_diffeomorph_of_family hV hq hinj himm hΘ
  obtain ⟨K', hK'⟩ := K.exists_isMappedTo d
  have hlev := hK.map hV hq hK' (Φ := Θ 1) (Φ' := Θ' 1) (φ := θ 1) (φ' := θ' 1)
    ((hΘ.contDiff 1).differentiable (by simp)) (hinvΘ 1) (hΘ.mapsTo 1) (hΘ'.mapsTo 1) hdq
    (hinvθ 1) ((hθ.contDiff 1).differentiable (by simp))
    ((hθ'.contDiff 1).differentiable (by simp)) (hθ.det_fderiv_pos 1)
    (fun w => hnear 1 w 0 (by simpa using hδ))
    (fun w v => Winding.fderiv_slab hδ ((hθ.contDiff 1).differentiable (by simp)) (hnear 1) w v)
    hf
  refine ⟨d, K', hdo, hK', hlev.congr hV hinj
    (hf.comp ((hθ'.contDiff 1).differentiable (by simp))) hh (fun w _ => ?_) hdh, hdoff⟩
  rw [comp_apply, ← hs, (hinvθ 1 w).2]

end SphereLink

end Lasagna

end
