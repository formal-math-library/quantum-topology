/-
Hosts of the changes in a ball of a cube which lie in a part of another host.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.Neck.CubeHost
import Canon.Lemmas.FurtherProofs.SingularCube.Neck.InnerTongue

/-!
# Hosts in a part of a place

The place of the changes of a crossing has an open part which contains the ball and the core of the
solid torus.  For each turn of the ball there is a place in this part.

## Main result

* `FurtherProofs.SingularCube.SaddleCube.Realization.exists_isHost_subset`
-/

open Function Manifold Metric Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace FurtherProofs.SingularCube

open InstantonKnot (MetricFrame)
open Orbifold

/-- The unit sphere of 4-space. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- Frames are positive for one orientation only. -/
private theorem eq_of_isOriented {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n}
    {o o' : Manifold.Orientation I M} (h : T.IsOriented o) (h' : T.IsOriented o') : o = o' := by
  obtain ⟨_, h⟩ := h
  obtain ⟨_, h'⟩ := h'
  have key {v : _root_.Orientation ℝ E (Fin (Module.finrank ℝ E))}
      {e : Fin (Module.finrank ℝ E) → E} (hv : frameSign v e = 1) :
      ∃ b : Module.Basis _ ℝ E, ⇑b = e ∧ b.orientation = v := by
    by_contra h1
    rw [frameSign, if_neg h1] at hv
    norm_num at hv
  refine Manifold.Orientation.ext fun x => ?_
  obtain ⟨b, hb, hb'⟩ := key (h x)
  obtain ⟨b', hc, hc'⟩ := key (h' x)
  exact hb'.symm.trans ((congrArg _ (DFunLike.coe_injective (hb.trans hc.symm))).trans hc')

variable {N n : ℕ} {X : SaddleCube N} {k : Fin N} {ε₀ m₀ : ℝ} {c₀ : ZMod 3} {Ψ₀ : Circle × ℂ → S3}
  {ρ₀ : EuclideanSpace ℝ (Fin 3) → ℝ} {O : Set (Circle × ℂ)}

/-- **Hosts in a part of a place**, for the turned ball. -/
theorem SaddleCube.Realization.exists_isHost_subset (R : X.Realization n) (hm₀ : 1 ≤ m₀)
    (hΨ₀ : ∀ v, IsHost (R.slice v).bundle sphereFrame (R.equations.cone v) (R.homeo v) ε₀ m₀ Ψ₀)
    (hρ₀ : IsTongueEnd (X.ball k ∘ Knot.saddleTurn c₀) ε₀ m₀ Ψ₀ ρ₀) (hO : IsOpen O)
    (hO' : IsPreconnected O) (hO₀ : {x | x.2 = 0} ⊆ O) (hO₁ : tonguePoint ε₀ '' closedBall 0 1 ⊆ O)
    (c : ZMod 3) {m : ℝ} (hm : 5 ≤ m) :
    ∃ ε₁ > 0, ∀ ε, 0 < ε → ε ≤ ε₁ → ∃ Ψ ρ,
      (∀ v, IsHost (R.slice v).bundle sphereFrame (R.equations.cone v) (R.homeo v) ε m Ψ) ∧
        IsTongueEnd (X.ball k ∘ Knot.saddleTurn c) ε m Ψ ρ ∧ range Ψ ⊆ Ψ₀ '' O := by
  have ho : sphereFrame.IsOriented (sphereOrientation 3) :=
    ⟨finrank_euclideanSpace_fin, frameSign_quatFrame _⟩
  have hΨo : (Orientation.euclidean 3).Preserves (sphereOrientation 3)
      fun p => Ψ₀ (tonguePoint 1 p) := by
    obtain ⟨o, ho', h⟩ := (hΨ₀ 0).exists_orientation
    rwa [← eq_of_isOriented ho' ho]
  have h0 (p : EuclideanSpace ℝ (Fin 3)) : (tonguePoint ε₀ p).2 ≠ 0 :=
    neg_ne_zero.2 (Complex.exp_ne_zero _)
  have hc₀ : Continuous (tonguePoint ε₀) :=
    (contMDiff_tonguePoint.continuous.comp (continuous_const_smul ε₀)).congr (tonguePoint_smul ε₀)
  have hΨΓ : ∀ᶠ x in 𝓝ˢ {x | x.2 = 0}, Ψ₀ x ∈ ⋃ v, (X.link v).link.carrier → x.2 = 0 := by
    have h1 : IsOpen (Prod.snd ⁻¹' Metric.ball (0 : ℂ) 1 \ tonguePoint ε₀ '' closedBall 0 m₀) :=
      (isOpen_ball.preimage continuous_snd).sdiff ((isCompact_closedBall 0 m₀).image hc₀).isClosed
    filter_upwards [h1.mem_nhdsSet.2 fun x (hx : x.2 = 0) => ⟨mem_ball_zero_iff.2 (by simp [hx]), by
      rintro ⟨p, -, rfl⟩
      exact h0 p hx⟩] with x h2 h3
    obtain ⟨v, hv⟩ := mem_iUnion.1 h3
    exact ((hΨ₀ v).eq_zero_or (.inl (mem_ball_zero_iff.1 h2.1).le) hv).resolve_right h2.2
  -- the bundles are made of functions and forms near the ball
  choose A hA hΨA hAF using fun v => (hΨ₀ v).exists_agreesAlong
  have hB₀ {p : EuclideanSpace ℝ (Fin 3)} (hp : ‖p‖ ≤ 1) :
      Ψ₀ (tonguePoint ε₀ p) = X.ball k (Knot.saddleTurn c₀ p) := by
    have h := hρ₀.eventually_eq.self_of_nhdsSet p (mem_closedBall_zero_iff.2 (hp.trans hm₀))
    rwa [hρ₀.eq_one hp, one_smul] at h
  have hB := (X.isOrientedBall k).comp_saddleTurn c
  have hBc : X.ball k ∘ Knot.saddleTurn c '' closedBall 0 1 =
      (fun p => Ψ₀ (tonguePoint ε₀ p)) '' closedBall 0 1 := by
    rw [X.image_ball_saddleTurn, ← X.image_ball_saddleTurn k c₀]
    exact image_congr fun p hp => (hB₀ (mem_closedBall_zero_iff.1 hp)).symm
  obtain ⟨s, hs, hs', ε₁, hε₁, H⟩ := exists_isTongueEnd_subset (sphereOrientation 3)
    (isClosed_iUnion_of_finite fun v => (X.link v).link.isClosed_carrier)
    (c := fun i : Σ v, Fin (X.size v) => (X.link i.1).link i.2) (D := fun _ => univ)
    (fun _ => isOpen_univ) (fun i => ((X.link i.1).link.contMDiff i.2).contMDiffOn)
    X.iUnion_carrier_subset (hΨ₀ 0).isLocalDiffeomorph (hΨ₀ 0).injective hΨo hΨΓ hO hO' hO₀
    (Skein.isLocalDiffeomorph_of_preserves hB.1 hB.2.1) (X.injOn_ball_saddleTurn k c) hB.2.1
    (by
      rw [hBc]
      rintro _ ⟨p, hp, rfl⟩
      exact mem_image_of_mem Ψ₀ ⟨hO₁ (mem_image_of_mem _ hp), h0 p⟩)
    (W := ⋂ v, (R.homeo v).symm ⁻¹' A v)
    (isOpen_iInter_of_finite fun v => (hA v).preimage (R.homeo v).symm.continuous)
    (by
      rw [hBc]
      rintro _ ⟨p, hp, rfl⟩
      exact mem_iInter.2 fun v => hΨA v p ((mem_closedBall_zero_iff.1 hp).trans hm₀))
    (fun _ => SaddleCube.sq_le_of_ball_mem) hm
  refine ⟨ε₁, hε₁, fun ε hε hε' => ?_⟩
  obtain ⟨Ψ, ρ, hΨ, hΨi, hΨo, hΨO, hΨs, hρ, hρW, hΨΓ⟩ := H ε hε hε'
  refine ⟨Ψ, ρ, fun v => (hΨ₀ v).of_mul hΨ hΨi ⟨_, ho, hΨo⟩ hs hs' hΨs
    (fun x hx h => hΨΓ x hx (mem_iUnion.2 ⟨v, h⟩)) (hA v) (hAF v) fun p hp => ?_, hρ, hΨO⟩
  rw [hρ.eventually_eq.self_of_nhdsSet p (mem_closedBall_zero_iff.2 hp)]
  exact mem_iInter.1 (hρW p) v

end FurtherProofs.SingularCube
