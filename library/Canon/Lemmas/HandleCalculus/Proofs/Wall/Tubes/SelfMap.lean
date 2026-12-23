/-
Maps of a four-manifold which bring a circle back to itself.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Tubes.Shrink
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Tubes.Twist

/-!
# Bringing a circle back

An ambient isotopy which ends fixing the core of a circle tube pointwise may be changed, without
moving its last map away from the homotopy class relative to the core, so that a thin tube comes
back as itself or as its twist.  In the second case the surgery is also one along the twist.

## Main results

* `HandleCalculus.Wall.IsCircleTube.exists_selfMap`: the two cases.
* `HandleCalculus.Wall.IsExchange.map_source`: an exchange read after such a map.
-/

open Set Function Filter Topology Metric Manifold
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Wall

variable {Z M : ClosedFour} {T : CircleModel → Z.carrier} {F : SphereModel → M.carrier}
  {h : Z.carrier → M.carrier}

/-- The turn commutes with the radial maps. -/
theorem squash_axialTwist (r : ℝ) (z : Circle) (x : EuclideanSpace ℝ (Fin 3)) :
    squash r (axialTwist z x) = axialTwist z (squash r x) := by
  simp only [squash, map_smul, axialTwist_apply, BordismB.norm_axialRotation]

/-- Thinning commutes with twisting. -/
theorem thinCircle_twist (r : ℝ) (T : CircleModel → Z.carrier) :
    thinCircle r (linearTube T axialTwist) = linearTube (thinCircle r T) axialTwist :=
  funext fun p => congrArg T (Prod.ext (squash_axialTwist r p.2 p.1).symm rfl)

/-- A positive diffeomorphism of the source carries an exchange to one along the image tube, with
the same sphere tube. -/
theorem IsExchange.map_source (e : IsExchange Z M T F h)
    (φ : Z.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ Z.carrier) (hφ : Z.orientation.Preserves Z.orientation φ) :
    IsExchange Z M (φ ∘ T) F (h ∘ φ.symm) :=
  e.map φ hφ (Diffeomorph.refl (𝓡∂ 4) M.carrier ∞) fun y => M.orientation.preservesAt_id y

/-- **Bringing a circle back.**  If the last map of an ambient isotopy fixes the core of a tube
pointwise, some isotopy has a last map homotopic to it relative to the core which carries a thin
tube to itself or to its twist. -/
theorem IsCircleTube.exists_selfMap (hT : IsCircleTube Z T)
    {Φ : ℝ → Z.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ Z.carrier} (hΦ : IsAmbientIsotopy Z univ Φ)
    (hcore : ∀ θ, Φ 1 (T (0, θ)) = T (0, θ)) :
    ∃ (Ψ : ℝ → Z.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ Z.carrier) (r : ℝ), IsAmbientIsotopy Z univ Ψ ∧ 0 < r ∧
      ContinuousMap.HomotopicRel (⟨Φ 1, (Φ 1).continuous⟩ : C(Z.carrier, Z.carrier))
        ⟨Ψ 1, (Ψ 1).continuous⟩ (circleCore T) ∧
      ((∀ p, Ψ 1 (thinCircle r T p) = thinCircle r T p) ∨
        ∀ p, Ψ 1 (thinCircle r T p) = thinCircle r (linearTube T axialTwist) p) := by
  have hT' : IsCircleTube Z (Φ 1 ∘ T) :=
    ⟨fun p => IsLocalDiffeomorphAt.comp _ _ (hT.isLocalDiffeomorph p) ((Φ 1).isLocalDiffeomorph _),
      (Φ 1).injective.comp hT.injective, fun p =>
        Manifold.Orientation.PreservesAt.comp (hΦ.preserves 1 _) (hT.preserves p)
          ((Φ 1).mdifferentiable (by simp) _)
          (hT.isLocalDiffeomorph.contMDiff.mdifferentiableAt (by simp))⟩
  obtain ⟨Ψ, ε, hΨ, hfix, hε, hend⟩ :=
    hT.exists_isotopy_or_twist hT' hcore isOpen_univ (subset_univ _)
  refine ⟨_, ε, hΦ.trans hΨ, hε, ⟨⟨⟨⟨fun x => Ψ (x.1 : ℝ) (Φ 1 x.2),
    hΨ.contMDiff.continuous.comp (f := fun x : unitInterval × Z.carrier => ((x.1 : ℝ), Φ 1 x.2))
      (by have := (Φ 1).continuous; fun_prop)⟩, fun x => ?_, fun x => ?_⟩, fun t x hx => ?_⟩⟩, ?_⟩
  · simp [hΨ.zero]
  · simp
  · obtain ⟨⟨a, θ⟩, rfl : a = 0, rfl⟩ := hx
    show Ψ (t : ℝ) (Φ 1 (T (0, θ))) = Φ 1 (T (0, θ))
    rw [hcore, hfix]
  · have hle : ∀ p : CircleModel, ‖(squash ε p.1, p.2).1‖ ≤ ε := fun p =>
      (norm_squash_lt hε p.1).le
    exact hend.imp (fun h p => h _ (hle p)) fun h p => h _ (hle p)

end HandleCalculus.Wall
