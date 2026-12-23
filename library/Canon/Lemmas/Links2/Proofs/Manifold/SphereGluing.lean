import Canon.Lemmas.Links2.Proofs.Manifold.ConnectedSum
import Canon.Other.Proofs.Lemmas.FiniteType.YClasses.SumSurgery
import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.SplitSum
import Canon.Other.Proofs.Lemmas.Manifold.ConnectedSum.Glued
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.PointStraightening
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.KirbyTheorem

/-!
# Gluing two three-manifolds along a sphere

`Canon.SphereGluingData.IsGlued` glues pieces along the boundary spheres of pairs of topological
discs.  Two connected pieces glued along one sphere give exactly their oriented connected sums in
the official sense of `Manifold3.IsConnectedSum`, whichever discs are taken: topological discs in a
connected three-manifold correspond under homeomorphisms, and closed three-manifolds with an
orientation-preserving homeomorphism have an orientation-preserving diffeomorphism.

## Main results

* `Published2.Links.SphereGluing.isGlued_iff_isConnectedSum`: the two notions agree.
-/

noncomputable section

open Set Metric Function Topology
open scoped Manifold ContDiff

namespace Published2.Links.SphereGluing

open Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {ι : Type} {D : SphereGluingData ι Unit} {N : ClosedOrientedManifold 3}

/-- A connected sum of connected manifolds is connected. -/
theorem connectedSpace_of_isOrientedConnectedSum {P Q : ClosedOrientedManifold 3}
    (h : IsOrientedConnectedSum P.orientation Q.orientation N.orientation) :
    ConnectedSpace N.carrier := by
  obtain ⟨_, _, i₁, i₂, ψ₁, ψ₂, h⟩ := h
  set u : E := EuclideanSpace.single 0 1
  have hu : ‖u‖ = 1 := by simp [u]
  have hu0 : (1 / 2 : ℝ) • u ≠ 0 := smul_ne_zero (by norm_num) (norm_ne_zero_iff.1 (by simp [hu]))
  let p : puncturedAt (𝓡 3) (i₁ 0) :=
    ⟨i₁ ((1 / 2 : ℝ) • u), fun e => hu0 (h.disc₁.isOpenEmbedding.injective e)⟩
  let q : puncturedAt (𝓡 3) (i₂ 0) :=
    ⟨i₂ ((1 / 2 : ℝ) • u), fun e => hu0 (h.disc₂.isOpenEmbedding.injective e)⟩
  have hpq : ψ₁ p = ψ₂ q := (h.eq_iff p q).2
    ⟨u, mem_sphere_zero_iff_norm.2 hu, 1 / 2, ⟨by norm_num, by norm_num⟩, rfl, by norm_num [q]⟩
  have := pathConnectedSpace_puncturedAt (i₁ 0) ⟨p, p.2⟩
  have := pathConnectedSpace_puncturedAt (i₂ 0) ⟨q, q.2⟩
  have h₁ := isConnected_range h.isOpenEmbedding₁.continuous
  have h₂ := isConnected_range h.isOpenEmbedding₂.continuous
  exact connectedSpace_iff_univ.2 (h.cover ▸
    h₁.union ⟨_, mem_range_self p, hpq ▸ mem_range_self q⟩ h₂)

/-- Two connected pieces glued along one sphere give all their connected sums. -/
theorem isGlued_of_isOrientedConnectedSum (hD : Bijective (D.piece ()))
    (h : IsOrientedConnectedSum (D.part (D.piece () true)).orientation
      (D.part (D.piece () false)).orientation N.orientation) : D.IsGlued N := by
  obtain ⟨_, _, i₁, i₂, ψ₁, ψ₂, h⟩ := h
  -- the discs of the connected sum at half the scale
  let c : E ≃L[ℝ] E := ContinuousLinearEquiv.smulLeft (Units.mk0 (1 / 2 : ℝ) (by norm_num))
  have hc : IsOrientationPreserving (standardOrientation 3) (standardOrientation 3)
      c.toDiffeomorph := fun v => by
    have hd : differential (𝓡 3) (𝓡 3) c.toDiffeomorph v = (c : E →L[ℝ] E) :=
      PuncturedSum.differential_linear (c : E →L[ℝ] E) v
    rw [hd]
    refine (preservesOrientation_self_iff_det_pos _ (euclideanOrientation 3)).2 ?_
    rw [show (c : E →L[ℝ] E).toLinearMap = (1 / 2 : ℝ) • (LinearMap.id : E →ₗ[ℝ] E) from rfl,
      LinearMap.det_smul, LinearMap.det_id]
    positivity
  have hi := h.disc₁.comp_diffeomorph c.toDiffeomorph hc
  have hj := h.disc₂.comp_diffeomorph c.toDiffeomorph hc
  have top : ∀ {X : ClosedOrientedManifold 3} {o : ManifoldOrientation (𝓡 3) X.carrier}
      {g : E → X.carrier}, IsOrientedDisc o g →
      IsTopologicallyOrientationPreserving (standardOrientation 3) o g := fun hg =>
    isTopologicallyOrientationPreserving_of_mdifferentiable
      (hg.isLocalDiffeomorph.contMDiff.mdifferentiable (by simp)) hg.preservesOrientationAt
  have hG := h.isGlued_pair hi.isOpenEmbedding hj.isOpenEmbedding (top hi) (top hj)
    (fun v => congrArg i₁ (by simp [c, smul_smul])) fun v => congrArg i₂ (by simp [c, smul_smul])
  -- the discs of the data correspond to them
  obtain ⟨e₁, ho₁, he₁⟩ := exists_homeomorph_eqOn_discs Smoothing.handleStraightens_zero
    (D.part (D.piece () true)).orientation (fun _ : Unit => i₁ ∘ c) (fun _ => D.disc () true)
    (fun _ => hi.isOpenEmbedding) (fun _ => D.isOpenEmbedding () true)
    (fun _ => .inl ⟨top hi, D.orientation_true ()⟩) (fun _ _ h => absurd rfl h)
    fun _ _ h => absurd rfl h
  obtain ⟨e₂, ho₂, he₂⟩ := exists_homeomorph_eqOn_discs Smoothing.handleStraightens_zero
    (D.part (D.piece () false)).orientation (fun _ : Unit => i₂ ∘ c) (fun _ => D.disc () false)
    (fun _ => hj.isOpenEmbedding) (fun _ => D.isOpenEmbedding () false)
    (fun _ => .inr ⟨top hj, D.orientation_false ()⟩) (fun _ _ h => absurd rfl h)
    fun _ _ h => absurd rfl h
  let S := SphereGluingData.pair _ _ _ _ hi.isOpenEmbedding hj.isOpenEmbedding (top hi) (top hj)
  let e : ∀ b, (S.part b).carrier ≃ₜ (D.part (D.piece () b)).carrier
    | true => e₁
    | false => e₂
  obtain ⟨q, f, -, -, hf⟩ := hG.extend (D := D) hD.1 e (fun | true => ho₁ | false => ho₂)
    fun
      | _, true, v, hv => congrArg (Sigma.mk (β := fun a => (D.part a).carrier) _)
          (he₁ () (mem_closedBall_zero_iff.2 hv))
      | _, false, v, hv => congrArg (Sigma.mk (β := fun a => (D.part a).carrier) _)
          (he₂ () (mem_closedBall_zero_iff.2 hv))
  exact hf.isGlued none fun
    | none => rfl
    | some a => absurd (hD.2 a.1) a.2

/-- **Gluing along one sphere is the connected sum**: whatever the two discs, a closed oriented
manifold is glued from two connected pieces along one sphere exactly when it is an oriented
connected sum of the pieces in the official sense. -/
theorem isGlued_iff_isConnectedSum (hD : Bijective (D.piece ()))
    [ConnectedSpace (D.part (D.piece () true)).carrier]
    [ConnectedSpace (D.part (D.piece () false)).carrier] :
    D.IsGlued N ↔ Manifold3.IsConnectedSum
      (Manifold.Orientation.ofOther (D.part (D.piece () true)).orientation)
      (Manifold.Orientation.ofOther (D.part (D.piece () false)).orientation)
      (Manifold.Orientation.ofOther N.orientation) := by
  refine ⟨fun h => ?_, fun h => isGlued_of_isOrientedConnectedSum hD
    ((ConnectedSum.isOrientedConnectedSum_iff (by norm_num) _ _ _).2
      ⟨inferInstance, inferInstance, h⟩)⟩
  have := Finite.of_surjective _ hD.2
  obtain ⟨X, hX⟩ := exists_isOrientedConnectedSum_closed (M := D.part (D.piece () true))
    (X := D.part (D.piece () false))
  have := connectedSpace_of_isOrientedConnectedSum hX
  obtain ⟨f, hf⟩ := (h.areOrientedHomeomorphic
    (isGlued_of_isOrientedConnectedSum hD hX)).exists_diffeomorph
  obtain ⟨-, -, i₁, i₂, ψ₁, ψ₂, h'⟩ := hX
  have hg := hf.symm_diffeomorph
  have hd := f.symm.contMDiff.mdifferentiable (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  refine ((ConnectedSum.isOrientedConnectedSum_iff (by norm_num) _ _ _).1
    ⟨inferInstance, inferInstance, i₁, i₂, f.symm ∘ ψ₁, f.symm ∘ ψ₂, h'.disc₁, h'.disc₂,
      fun p => (h'.isLocalDiffeomorph₁ p).comp (hg := f.symm.isLocalDiffeomorph _),
      fun p => (h'.isLocalDiffeomorph₂ p).comp (hg := f.symm.isLocalDiffeomorph _),
      f.symm.injective.comp h'.injective₁, f.symm.injective.comp h'.injective₂,
      hg.comp h'.orientation₁ hd (h'.isLocalDiffeomorph₁.contMDiff.mdifferentiable (by simp)),
      hg.comp h'.orientation₂ hd (h'.isLocalDiffeomorph₂.contMDiff.mdifferentiable (by simp)),
      ?_, fun p q => f.symm.injective.eq_iff.trans (h'.eq_iff p q)⟩).2.2
  rw [range_comp, range_comp, ← image_union, h'.cover, image_univ]
  exact f.symm.surjective.range_eq

end Published2.Links.SphereGluing

end
