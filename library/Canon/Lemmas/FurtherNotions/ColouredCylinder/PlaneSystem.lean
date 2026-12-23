/-
Disjoint planes round finitely many points of a surface.
-/
import Canon.Bordism.Basic
import Canon.Lemmas.Manifold.BallChart
import Canon.Lemmas.Manifold.MovePoints
import Canon.Lemmas.Manifold.Orientation.Inversion

/-!
# Planes round marked points

Round finitely many points of a connected closed surface there are disjoint embedded planes which
all preserve one orientation of the plane.

## Main definitions

* `FurtherNotions.ColouredCylinder.PlaneSystem S M`: such planes.

## Main results

* `FurtherNotions.ColouredCylinder.nonempty_planeSystem`
-/

open scoped Manifold ContDiff Topology
open BordismB Manifold Set Filter Metric

noncomputable section

namespace FurtherNotions.ColouredCylinder

/-- Disjoint planes round the points of `M`, which preserve one orientation of the plane. -/
structure PlaneSystem (S : ClosedOrientedManifold 2) (M : Set S.carrier) where
  /-- The plane round a point. -/
  disc : S.carrier → EuclideanSpace ℝ (Fin 2) → S.carrier
  /-- The orientation of the plane. -/
  orient : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2))
    (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))))
  isLocalDiffeomorph_disc : ∀ p, IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (disc p)
  injective_disc : ∀ p, Function.Injective (disc p)
  preserves_disc : ∀ p, (Manifold.Orientation.ofModel (𝓡 2) orient).Preserves S.orientation (disc p)
  disc_zero : ∀ {p}, p ∈ M → disc p 0 = p
  eq_of_disc_eq : ∀ p ∈ M, ∀ q ∈ M, ∀ v w, disc p v = disc q w → p = q

/-- **Planes round finitely many points** of a connected closed surface. -/
theorem nonempty_planeSystem (S : ClosedOrientedManifold 2) [ConnectedSpace S.carrier]
    {M : Set S.carrier} (hM : M.Finite) : Nonempty (PlaneSystem S M) := by
  obtain ⟨p₀⟩ := (inferInstance : Nonempty S.carrier)
  obtain ⟨i, hi, hii, hi0⟩ := exists_ballChart (E := EuclideanSpace ℝ (Fin 2)) p₀
  have hpush : ∀ p : S.carrier, ∃ Φ : S.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.carrier,
      S.orientation.Preserves S.orientation Φ ∧ Φ p₀ = p := fun p => by
    obtain ⟨Φ, h, -, ho, -⟩ := exists_diffeomorph_apply_eq_of_isPreconnected (I := 𝓡 2)
      isOpen_univ isPreconnected_univ (fun _ _ => BoundarylessManifold.isInteriorPoint)
      (mem_univ p₀) (mem_univ p)
    exact ⟨Φ, ho _, h⟩
  choose Φ hΦ hΦp using hpush
  -- disjoint neighbourhoods, and a radius that keeps the discs in them
  obtain ⟨U, hU, hUd⟩ := hM.t2_separation
  have hev : ∀ᶠ v in 𝓝 (0 : EuclideanSpace ℝ (Fin 2)), ∀ p ∈ M, Φ p (i v) ∈ U p := by
    refine (eventually_all_finite hM).2 fun p hp => ?_
    have hc : ContinuousAt (fun v => Φ p (i v)) 0 :=
      ((Φ p).continuous.comp hi.contMDiff.continuous).continuousAt
    refine hc.preimage_mem_nhds ((hU p).2.mem_nhds ?_)
    rw [hi0, hΦp]
    exact (hU p).1
  obtain ⟨ε, hε, hεU⟩ := Metric.eventually_nhds_iff_ball.1 hev
  let s : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    OpenPartialHomeomorph.univBall 0 ε
  have hs : ∀ v, s v ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) ε := fun v => by
    have := (OpenPartialHomeomorph.univBall (0 : EuclideanSpace ℝ (Fin 2)) ε).map_source
      (x := v) (by simp)
    rwa [OpenPartialHomeomorph.univBall_target _ hε] at this
  have hd : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ (i ∘ s) := fun v =>
    IsLocalDiffeomorphAt.comp _ _
      ((partialDiffeomorphUnivBall (0 : EuclideanSpace ℝ (Fin 2)) hε).isLocalDiffeomorphAt
        _ _ ∞ (by simp [partialDiffeomorphUnivBall])) (hi _)
  obtain ⟨ν, hν⟩ := Manifold.Orientation.exists_ofModel_preserves (by simp) hd S.orientation
  refine ⟨⟨fun p v => Φ p (i (s v)), ν,
    fun p v => IsLocalDiffeomorphAt.comp (𝓡 2) S.carrier (hd v) ((Φ p).isLocalDiffeomorph _),
    fun p v w e => ?_, fun p v => (hΦ p _).comp (hν v) ((Φ p).contMDiff.mdifferentiable (by simp) _)
      (hd.contMDiff.mdifferentiable (by simp) v), fun {p} _ => ?_, fun p hp q hq v w e => ?_⟩⟩
  · exact (OpenPartialHomeomorph.univBall (0 : EuclideanSpace ℝ (Fin 2)) ε).injOn (by simp)
      (by simp) (hii ((Φ p).injective e))
  · rw [show s 0 = 0 from OpenPartialHomeomorph.univBall_apply_zero _ _, hi0, hΦp]
  · by_contra hpq
    exact Set.disjoint_left.1 (hUd hp hq hpq) (hεU _ (hs v) p hp) (e ▸ hεU _ (hs w) q hq)

end FurtherNotions.ColouredCylinder
