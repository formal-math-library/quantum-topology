/-
Exchanges of rescaled tubes.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Whitney.Basic

/-!
# Rescaled tubes

Multiplied in their normal spaces by one positive factor the tubes of an exchange are exchanged
by the same map.  With this a thin copy of a pushed tube is a pushed tube of a smaller radius.

## Main results

* `HandleCalculus.Wall.IsExchange.rescale`: the rescaled tubes.
* `HandleCalculus.Wall.IsExchange.eventually_exists_rescaled`: all thinner tubes are exchanged.
* `HandleCalculus.Wall.IsPushed.of_le`: thinner pushed tubes.
-/

open Set Function Filter Topology Metric Manifold
open Manifold.CircleSurgery (circleVector)
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Wall

/-- Two radial maps and a scaling compose to a radial map. -/
theorem squash_squash_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a b k : ℝ}
    (hb : 0 < b) (hk : 0 < k) (h : (1 + b ^ 2) * k ^ 2 = 1) (x : E) :
    squash a (squash b (k • x)) = squash (a * b * k) x := by
  have hk' : ‖k • x‖ = k * ‖x‖ := by rw [norm_smul, Real.norm_of_nonneg hk.le]
  have hA : (0 : ℝ) < 1 + ‖k • x‖ ^ 2 := by positivity
  have hsq : 1 + ‖squash b (k • x)‖ ^ 2 = (1 + ‖x‖ ^ 2) / (1 + ‖k • x‖ ^ 2) := by
    rw [norm_squash hb, mul_pow, div_pow, Real.sq_sqrt hA.le, hk']
    field_simp
    linear_combination ‖x‖ ^ 2 * h
  show (a / √(1 + ‖squash b (k • x)‖ ^ 2)) • squash b (k • x) = squash (a * b * k) x
  rw [hsq, Real.sqrt_div' _ hA.le]
  simp only [squash, smul_smul]
  congr 1
  field_simp

/-- Scaling by a positive factor preserves the orientation of Euclidean space. -/
private theorem preserves_smul {n : ℕ} {c : ℝ} (hc : 0 < c) :
    (Manifold.Orientation.euclidean n).Preserves (Manifold.Orientation.euclidean n)
      (fun x : EuclideanSpace ℝ (Fin n) => c • x) := by
  refine Manifold.Orientation.preserves_of_connected
    (ContinuousLinearEquiv.smulLeft (Units.mk0 c hc.ne') :
      EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)).toDiffeomorph.isLocalDiffeomorph
    (x₀ := 0) (Manifold.Orientation.euclidean_preservesAt_iff_det_pos.2 ?_)
  have he : (fun j => fderiv ℝ (fun x : EuclideanSpace ℝ (Fin n) => c • x) 0
      (EuclideanSpace.single j (1 : ℝ))) =
      fun j => c • (EuclideanSpace.basisFun (Fin n) ℝ).toBasis j := funext fun j => by
    rw [show (fun x : EuclideanSpace ℝ (Fin n) => c • x) =
      ⇑(c • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) from rfl,
      ContinuousLinearMap.fderiv]
    simp
  rw [he, AlternatingMap.map_smul_univ, Module.Basis.det_self, smul_eq_mul, mul_one]
  exact Finset.prod_pos fun _ _ => hc

/-- Scaling by a nonzero factor is a local diffeomorphism. -/
private theorem isLocalDiffeomorph_smul {n : ℕ} {c : ℝ} (hc : c ≠ 0) :
    IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞
      (fun x : EuclideanSpace ℝ (Fin n) => c • x) :=
  (ContinuousLinearEquiv.smulLeft (Units.mk0 c hc) :
    EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)).toDiffeomorph.isLocalDiffeomorph

variable {Z M : ClosedFour} {T : CircleModel → Z.carrier} {F : SphereModel → M.carrier}
  {h : Z.carrier → M.carrier}

/-- The rescaled circle tube is a circle tube. -/
private theorem IsCircleTube.rescale (hT : IsCircleTube Z T) {c : ℝ} (hc : 0 < c) :
    IsCircleTube Z fun p => T (c • p.1, p.2) := by
  have hs := isLocalDiffeomorph_smul (n := 3) hc.ne'
  refine ⟨fun p => IsLocalDiffeomorphAt.comp (g := T) (f := Prod.map (c • ·) id) _ _
    ((hs p.1).prodMap ((Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph p.2))
    (hT.isLocalDiffeomorph _), fun p q hpq => ?_, fun p => ?_⟩
  · have h := hT.injective hpq
    exact Prod.ext (smul_right_injective _ hc.ne' (Prod.ext_iff.1 h).1) (Prod.ext_iff.1 h).2
  · exact Manifold.Orientation.PreservesAt.comp (hT.preserves _)
      (Manifold.Orientation.PreservesAt.prodMap (preserves_smul hc p.1)
        (Surface.circleOrientation.preservesAt_id p.2)
        ((hs p.1).contMDiffAt.mdifferentiableAt (by simp)) mdifferentiableAt_id)
      (hT.isLocalDiffeomorph.contMDiff.mdifferentiableAt (by simp))
      (((hs p.1).prodMap ((Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph
        p.2)).contMDiffAt.mdifferentiableAt (by simp))

/-- The rescaled sphere tube is a sphere tube. -/
private theorem IsSphereTube.rescale (hF : IsSphereTube M F) {c : ℝ} (hc : 0 < c) :
    IsSphereTube M fun q => F (q.1, c • q.2) := by
  have hs := isLocalDiffeomorph_smul (n := 2) hc.ne'
  refine ⟨fun p => IsLocalDiffeomorphAt.comp (g := F) (f := Prod.map id (c • ·)) _ _
    (((Diffeomorph.refl (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∞).isLocalDiffeomorph
      p.1).prodMap (hs p.2)) (hF.isLocalDiffeomorph _), fun p q hpq => ?_, fun p => ?_⟩
  · have h := hF.injective hpq
    exact Prod.ext (Prod.ext_iff.1 h).1 (smul_right_injective _ hc.ne' (Prod.ext_iff.1 h).2)
  · exact Manifold.Orientation.PreservesAt.comp (hF.preserves _)
      (Manifold.Orientation.PreservesAt.prodMap
        ((Manifold.sphereOrientation 2).preservesAt_id p.1) (preserves_smul hc p.2)
        mdifferentiableAt_id ((hs p.2).contMDiffAt.mdifferentiableAt (by simp)))
      (hF.isLocalDiffeomorph.contMDiff.mdifferentiableAt (by simp))
      ((((Diffeomorph.refl (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
        ∞).isLocalDiffeomorph p.1).prodMap (hs p.2)).contMDiffAt.mdifferentiableAt (by simp))

/-- **Rescaled tubes are exchanged by the same map.** -/
theorem IsExchange.rescale (e : IsExchange Z M T F h) {c : ℝ} (hc : 0 < c) :
    IsExchange Z M (fun p => T (c • p.1, p.2)) (fun q => F (q.1, c • q.2)) h := by
  have hT : circleCore (fun p : CircleModel => T (c • p.1, p.2)) = circleCore T := by
    ext z
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(c • p.1, p.2), by simp [show p.1 = 0 from hp], rfl⟩
    · rintro ⟨⟨a, θ⟩, rfl : a = 0, rfl⟩
      exact ⟨((0 : EuclideanSpace ℝ (Fin 3)), θ), rfl, by simp⟩
  have hF : sphereCore (fun q : SphereModel => F (q.1, c • q.2)) = sphereCore F := by
    ext z
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨(q.1, c • q.2), by simp [show q.2 = 0 from hq], rfl⟩
    · rintro ⟨⟨s, v⟩, rfl : v = 0, rfl⟩
      exact ⟨(s, (0 : EuclideanSpace ℝ (Fin 2))), rfl, by simp⟩
  refine ⟨e.circleTube.rescale hc, e.sphereTube.rescale hc,
    fun z hz => e.isLocalDiffeomorphAt z (hT ▸ hz), fun z hz => e.preservesAt z (hT ▸ hz),
    hT ▸ e.injOn, by rw [hT, hF, e.image_eq], fun a ha θ => ?_⟩
  rw [e.map_tube _ (smul_ne_zero hc.ne' ha) θ, norm_smul, Real.norm_of_nonneg hc.le, smul_smul,
    Manifold.CircleSurgery.retraction_smul hc ha]

/-- The factor by which thinner tubes are rescaled. -/
def thinFactor (s : ℝ) : ℝ := (√(1 + s ^ 2))⁻¹

/-- The factor is positive. -/
theorem thinFactor_pos (s : ℝ) : 0 < thinFactor s :=
  inv_pos.2 (Real.sqrt_pos.2 (by positivity))

/-- The factor squared. -/
theorem sq_thinFactor (s : ℝ) : (1 + s ^ 2) * thinFactor s ^ 2 = 1 := by
  rw [thinFactor, inv_pow, Real.sq_sqrt (by positivity), mul_inv_cancel₀ (by positivity)]

/-- A tube in the ball of radius `s`, rescaled. -/
def rescaledTube {X : Type*} (s : ℝ) (T : CircleModel → X) (p : CircleModel) : X :=
  T (squash s (thinFactor s • p.1), p.2)

/-- **An exchange along a thin tube gives one along all thinner rescaled ones.** -/
theorem IsExchange.eventually_exists_rescaled {r : ℝ} (hr : 0 < r) {U : CircleModel → Z.carrier}
    (e : IsExchange Z M (thinCircle r U) F h) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∃ F', IsExchange Z M (rescaledTube s U) F' h := by
  filter_upwards [self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds hr)] with s (hs : 0 < s) hsr
  have hd : 0 < r ^ 2 - s ^ 2 := by nlinarith
  let δ := s / √(r ^ 2 - s ^ 2)
  have hδ : 0 < δ := div_pos hs (Real.sqrt_pos.2 hd)
  have he := ((e.thin hδ).rescale (thinFactor_pos δ)).rescale (thinFactor_pos s)
  have hval : r * δ * thinFactor δ = s := by
    have h1 : √(1 + δ ^ 2) = r / √(r ^ 2 - s ^ 2) := by
      rw [show 1 + δ ^ 2 = r ^ 2 / (r ^ 2 - s ^ 2) by
        simp only [δ, div_pow, Real.sq_sqrt hd.le]
        field_simp
        ring, Real.sqrt_div' _ hd.le, Real.sqrt_sq hr.le]
    rw [thinFactor, h1, inv_div]
    simp only [δ]
    field_simp
  have heq : (fun p : CircleModel =>
      (fun p : CircleModel => thinCircle δ (thinCircle r U) (thinFactor δ • p.1, p.2))
        (thinFactor s • p.1, p.2)) = rescaledTube s U := funext fun p => by
    simp only [thinCircle, rescaledTube]
    rw [squash_squash_smul hδ (thinFactor_pos δ) (sq_thinFactor δ), hval]
  exact ⟨_, heq ▸ he⟩

/-- A rescaled thin pushed tube is a pushed tube of a smaller radius. -/
theorem rescaledTube_pushedTube {X : Type*} (Θ : ℂ × ℂ → X) (ρ : Circle → ℝ) {r s : ℝ}
    (hs : 0 < s) (τ : ℂ ≃ₗᵢ[ℝ] ℂ) :
    rescaledTube s (Θ ∘ pushedTube ρ r τ) = Θ ∘ pushedTube ρ (r * s * thinFactor s) τ :=
  funext fun p => by
    simp only [rescaledTube, comp_apply, pushedTube]
    rw [squash_squash_smul hs (thinFactor_pos s) (sq_thinFactor s)]

/-- **Thinner pushed tubes are pushed.** -/
theorem IsPushed.of_le {ρ : Circle → ℝ} {r r' : ℝ} {τ : ℂ ≃ₗᵢ[ℝ] ℂ} {N : Set (ℂ × ℂ)}
    (hP : IsPushed ρ r τ N) (hr' : 0 < r') (hle : r' ≤ r) : IsPushed ρ r' τ N := by
  refine ⟨hP.contMDiff, hr', fun θ => hle.trans_lt (hP.radius_lt θ), hP.mem_interior, ?_,
    hP.between_subset⟩
  rintro _ ⟨p, rfl⟩
  have hy : squash r' p.1 ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) r :=
    mem_ball_zero_iff.2 ((norm_squash_lt hr' p.1).trans_le hle)
  rw [← OpenPartialHomeomorph.univBall_target (0 : EuclideanSpace ℝ (Fin 3)) hP.pos] at hy
  have hback := (OpenPartialHomeomorph.univBall (0 : EuclideanSpace ℝ (Fin 3)) r).right_inv hy
  rw [univBall_eq_squash hP.pos] at hback
  refine hP.range_subset ⟨((OpenPartialHomeomorph.univBall (0 : EuclideanSpace ℝ (Fin 3)) r).symm
    (squash r' p.1), p.2), ?_⟩
  simp only [pushedTube, hback]

end HandleCalculus.Wall
