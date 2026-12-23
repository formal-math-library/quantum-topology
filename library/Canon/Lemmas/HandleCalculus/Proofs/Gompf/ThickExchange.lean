/-
Exchanges of thicker tubes.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Frames.Link
import Canon.Lemmas.SimplyConnectedFour.Proofs.Stabilisation.System

/-!
# Exchanges of thicker tubes

If a thinner copy of a circle tube is exchanged with a sphere tube, so is the tube itself, by the
same map: the sphere tube is continued along the meridians.

## Main results

* `HandleCalculus.Wall.IsExchange.exists_of_thin`
-/

open Set Function Filter Topology Metric
open Manifold.CircleSurgery (circleVector norm_circleVector)
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Wall

variable {Z M : ClosedFour} {T : CircleModel → Z.carrier} {G : SphereModel → M.carrier}
  {h : Z.carrier → M.carrier} {r : ℝ}

/-- **Exchanges of thicker tubes.** -/
theorem IsExchange.exists_of_thin (e : IsExchange Z M (thinCircle r T) G h) (hT : IsCircleTube Z T)
    (hr : 0 < r) : ∃ F, IsExchange Z M T F h := by
  have hG := e.sphereTube
  have hcore := circleCore_thinCircle T hr
  have hX : Injective fun p : {p : CircleModel // p.1 ≠ 0} => exchangeModel p.1 := by
    rintro ⟨⟨a, θ⟩, ha⟩ ⟨⟨b, η⟩, hb⟩ hab
    have h1 : thinCircle r T (a, θ) = thinCircle r T (b, η) := e.injOn
      (mt e.circleTube.mem_core_iff.1 ha) (mt e.circleTube.mem_core_iff.1 hb)
      ((e.map_tube a ha θ).trans ((congrArg G hab).trans (e.map_tube b hb η).symm))
    exact Subtype.ext (e.circleTube.injective h1)
  have hex : ∀ q : SphereModel, ∃ y : M.carrier, (∀ s, q = (s, 0) → y = G q) ∧
      ∀ p : CircleModel, p.1 ≠ 0 → exchangeModel p = q → y = h (T p) := fun q => by
    by_cases hq : q.2 = 0
    · refine ⟨G q, fun _ _ => rfl, fun p hp hpq => absurd hq ?_⟩
      rw [← hpq]
      exact smul_ne_zero (norm_ne_zero_iff.2 hp) (norm_ne_zero_iff.1 (by
        rw [norm_circleVector]; exact one_ne_zero))
    · obtain ⟨a, ha, θ, hq'⟩ := exists_meridian_coords hq
      refine ⟨h (T (a, θ)), fun s hs => absurd (congrArg Prod.snd hs) hq, fun p hp hpq => ?_⟩
      exact congrArg (h ∘ T) (congrArg Subtype.val (@hX ⟨(a, θ), ha⟩ ⟨p, hp⟩ (hq'.trans hpq.symm)))
  choose F hF₀ hF₁ using hex
  have hFX : ∀ p : CircleModel, p.1 ≠ 0 → F (exchangeModel p) = h (T p) := fun p hp =>
    hF₁ _ p hp rfl
  have hFG : ∀ q : SphereModel, F (q.1, squash r q.2) = G q := fun q => by
    by_cases hq : q.2 = 0
    · rw [hq, squash_zero, hF₀ (q.1, 0) q.1 rfl, ← hq]
    · obtain ⟨a, ha, θ, rfl⟩ := exists_meridian_coords hq
      have h1 := SimplyConnectedFour.meridian_squash hr ha θ
      rw [← h1]
      exact (hFX (squash r a, θ) (mt (squash_eq_zero_iff hr).1 ha)).trans (e.map_tube a ha θ)
  have hF0 : ∀ s, F (s, 0) = G (s, 0) := fun s => by
    have h1 := hFG (s, 0)
    rwa [squash_zero] at h1
  have hcoreF : sphereCore F = sphereCore G := by
    ext y
    constructor <;> rintro ⟨⟨s, w⟩, hw : w = 0, rfl⟩ <;> subst hw
    · exact ⟨(s, 0), rfl, (hF0 s).symm⟩
    · exact ⟨(s, 0), rfl, hF0 s⟩
  have hcoreT : ∀ p : CircleModel, p.1 ≠ 0 → T p ∉ circleCore T := fun p hp hc =>
    hp (hT.mem_core_iff.1 hc)
  rw [← hcore] at hcoreT
  -- the exchange of the models is a positive local diffeomorphism off the core
  have hmodel : ∀ p : CircleModel, p.1 ≠ 0 →
      IsLocalDiffeomorphAt ((𝓡 3).prod (𝓡 1)) ((𝓡 2).prod (𝓡 2)) ∞ exchangeModel p ∧
        modelOrientation.PreservesAt sphereModelOrientation exchangeModel p := fun p hp => by
    have hne : ∀ᶠ q : CircleModel in 𝓝 p, q.1 ≠ 0 :=
      (isOpen_ne.preimage continuous_fst).mem_nhds hp
    have hp' : thinCircle r T p ∉ circleCore (thinCircle r T) := fun hc =>
      hp (e.circleTube.mem_core_iff.1 hc)
    have h1 : h ∘ thinCircle r T =ᶠ[𝓝 p] G ∘ exchangeModel :=
      hne.mono fun q hq => e.map_tube q.1 hq q.2
    have h2 := (e.circleTube.isLocalDiffeomorph p).comp _ _ (e.isLocalDiffeomorphAt _ hp')
    have h3 := Manifold.isLocalDiffeomorphAt_of_comp_left hG.injective
      (hG.isLocalDiffeomorph (exchangeModel p))
      (Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq h2 h1)
    have h4 := (e.preservesAt _ hp').comp (e.circleTube.preserves p)
      ((e.isLocalDiffeomorphAt _ hp').contMDiffAt.mdifferentiableAt (by simp))
      (e.circleTube.isLocalDiffeomorph.contMDiff.mdifferentiableAt (by simp))
    exact ⟨h3, Manifold.Orientation.PreservesAt.of_comp_left (hG.preserves _)
      (h4.congr_of_eventuallyEq h1) (hG.isLocalDiffeomorph.contMDiff.mdifferentiableAt (by simp))
      (h3.contMDiffAt.mdifferentiableAt (by simp))⟩
  have hF : ∀ q, IsLocalDiffeomorphAt ((𝓡 2).prod (𝓡 2)) (𝓡∂ 4) ∞ F q ∧
      sphereModelOrientation.PreservesAt M.orientation F q := fun q => by
    by_cases hq : q.2 = 0
    · have hs := isLocalDiffeomorph_squash (E := EuclideanSpace ℝ (Fin 2)) hr q.2
      have h1 : IsLocalDiffeomorphAt ((𝓡 2).prod (𝓡 2)) ((𝓡 2).prod (𝓡 2)) ∞
          (Prod.map id (squash r) : SphereModel → SphereModel) q :=
        ((Diffeomorph.refl (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
          ∞).isLocalDiffeomorph q.1).prodMap hs
      have h2 : sphereModelOrientation.PreservesAt sphereModelOrientation
          (Prod.map id (squash r) : SphereModel → SphereModel) q :=
        Manifold.Orientation.PreservesAt.prodMap
          ((Manifold.sphereOrientation 2).preservesAt_id q.1) (preserves_squash hr q.2)
          mdifferentiableAt_id (hs.contMDiffAt.mdifferentiableAt (by simp))
      have h3 : F ∘ Prod.map id (squash r) =ᶠ[𝓝 q] G := Eventually.of_forall hFG
      have h4 := Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq h1 (hG.isLocalDiffeomorph q) h3
      have h5 := Manifold.Orientation.PreservesAt.of_comp_right h2
        ((hG.preserves q).congr_of_eventuallyEq h3.symm)
        (h4.contMDiffAt.mdifferentiableAt (by simp)) (h1.contMDiffAt.mdifferentiableAt (by simp))
      have hqq : Prod.map id (squash r) q = q := Prod.ext rfl (by simp [hq, squash_zero])
      rw [hqq] at h4 h5
      exact ⟨h4, h5⟩
    · obtain ⟨a, ha, θ, hqa⟩ := exists_meridian_coords hq
      change exchangeModel (a, θ) = q at hqa
      subst hqa
      obtain ⟨h1, h2⟩ := hmodel (a, θ) ha
      have hne : ∀ᶠ q : CircleModel in 𝓝 (a, θ), q.1 ≠ 0 :=
        (isOpen_ne.preimage continuous_fst).mem_nhds ha
      have h3 : F ∘ exchangeModel =ᶠ[𝓝 (a, θ)] h ∘ T := hne.mono fun q hq => hFX q hq
      have h4 := e.isLocalDiffeomorphAt _ (hcoreT (a, θ) ha)
      have h5 := Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq h1
        ((hT.isLocalDiffeomorph (a, θ)).comp _ _ h4) h3
      exact ⟨h5, Manifold.Orientation.PreservesAt.of_comp_right h2
        (((e.preservesAt _ (hcoreT (a, θ) ha)).comp (hT.preserves _)
          (h4.contMDiffAt.mdifferentiableAt (by simp))
          (hT.isLocalDiffeomorph.contMDiff.mdifferentiableAt (by simp))).congr_of_eventuallyEq
            h3.symm) (h5.contMDiffAt.mdifferentiableAt (by simp))
        (h1.contMDiffAt.mdifferentiableAt (by simp))⟩
  have hoff : ∀ q : SphereModel, q.2 ≠ 0 → F q ∉ sphereCore G := fun q hq => by
    obtain ⟨a, ha, θ, rfl⟩ := exists_meridian_coords hq
    exact (hFX (a, θ) ha).symm ▸ e.apply_notMem (hcoreT (a, θ) ha)
  have hFi : Injective F := by
    rintro ⟨s, w⟩ ⟨s', w'⟩ hqq
    by_cases hw : w = 0 <;> by_cases hw' : w' = 0
    · subst hw hw'
      rw [hF0, hF0] at hqq
      exact hG.injective hqq
    · subst hw
      exact absurd ⟨(s, 0), rfl, (hF0 s).symm.trans hqq⟩ (hoff (s', w') hw')
    · subst hw'
      exact absurd ⟨(s', 0), rfl, (hF0 s').symm.trans hqq.symm⟩ (hoff (s, w) hw)
    · obtain ⟨a, ha, θ, haθ⟩ := exists_meridian_coords (q := (s, w)) hw
      obtain ⟨b, hb, η, hbη⟩ := exists_meridian_coords (q := (s', w')) hw'
      rw [← haθ, ← hbη] at hqq ⊢
      have h1 := hT.injective (e.injOn (hcoreT (a, θ) ha) (hcoreT (b, η) hb)
        ((hFX (a, θ) ha).symm.trans (hqq.trans (hFX (b, η) hb))))
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h1
      rfl
  exact ⟨F, hT, ⟨fun q => (hF q).1, hFi, fun q => (hF q).2⟩, hcore ▸ e.isLocalDiffeomorphAt,
    hcore ▸ e.preservesAt, hcore ▸ e.injOn, by rw [hcoreF, ← hcore, e.image_eq],
    fun a ha θ => (hFX (a, θ) ha).symm⟩

end HandleCalculus.Wall
