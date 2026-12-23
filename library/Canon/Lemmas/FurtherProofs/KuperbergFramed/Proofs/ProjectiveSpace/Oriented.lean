/-
Oriented real projective spaces are diffeomorphic, and so are oriented 3-spheres.
-/
import Canon.Lemmas.Manifold.Orientation.Basic
import Canon.Lemmas.Manifold3.LensSpace.Chirality
import Canon.Topology.ThreeManifold.SmoothUniqueness.Proofs

/-!
# Oriented real projective spaces and spheres

The lens spaces `L(1, 1)` and `L(2, 1)` have orientation reversing diffeomorphisms, and their smooth
structures are unique. So two oriented smooth manifolds which are homeomorphic to one of them are
diffeomorphic, by a diffeomorphism which preserves the orientations.

## Main results

* `FurtherProofs.KuperbergFramed.ProjectiveSpace.exists_diffeomorph_preserves`: manifolds which
  are homeomorphic to `L(2, 1)`.
* `FurtherProofs.KuperbergFramed.ProjectiveSpace.exists_diffeomorph_sphere`: manifolds which are
  homeomorphic to `L(1, 1)`.
-/

open Set Metric Manifold3
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.KuperbergFramed.ProjectiveSpace

variable {M M' : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [TopologicalSpace M']
  [T2Space M'] [CompactSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M']
  [IsManifold (𝓡 3) ∞ M']

/-- The sphere covers every oriented manifold which is homeomorphic to `L(1, 1)` or `L(2, 1)`, and
the projection preserves the orientation. -/
theorem exists_projection_preserves (o : Manifold.Orientation (𝓡 3) M) {p : ℕ} (hp : 0 < p)
    (hp2 : 1 ≡ -1 [ZMOD p]) (e : M ≃ₜ LensSpace p 1) :
    ∃ π : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M,
      IsLensSpaceProjection (𝓡 3) p 1 (π ∘ coordSphere) ∧
        (Manifold.sphereOrientation 3).Preserves o π := by
  have := finrank_real_complexPlane_eq_three_add_one
  obtain ⟨cs, hM, hloc⟩ := LensSpace.exists_chartedSpace_isManifold_smooth p hp 1
    isCoprime_one_right
  let _ := cs
  have := hM
  have h : IsLensSpaceProjection (𝓡 3) p 1 (LensSpace.mk p 1) :=
    ⟨hloc, isQuotientMap_quotient_mk'.surjective, fun _ _ => Iff.rfl⟩
  have : T2Space (LensSpace p 1) := e.t2Space
  have : CompactSpace (LensSpace p 1) := e.compactSpace
  have : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact
    (EuclideanSpace ℝ (Fin 3)) M
  have : SecondCountableTopology (LensSpace p 1) := ChartedSpace.secondCountable_of_sigmaCompact
    (EuclideanSpace ℝ (Fin 3)) (LensSpace p 1)
  obtain ⟨Φ⟩ := munkresWhitehead_nonempty_diffeomorph_proved e.symm
  have h1 := h.comp_diffeomorph Φ
  obtain ⟨o₁, ho₁⟩ := h1.exists_orientation
  have h2 : ((Φ ∘ LensSpace.mk p 1) ∘ coordSphere.symm) ∘ coordSphere = Φ ∘ LensSpace.mk p 1 :=
    funext fun x => congrArg (Φ ∘ LensSpace.mk p 1) (coordSphere.symm_apply_apply x)
  rw [← h2] at h1
  have : ConnectedSpace M := h1.connectedSpace
  rcases Manifold.Orientation.eq_or_eq_neg o o₁ with rfl | rfl
  · exact ⟨_, h1, ho₁⟩
  · exact exists_projection_neg h1 ho₁ hp2

/-- **Oriented real projective spaces are diffeomorphic**, with their orientations. -/
theorem exists_diffeomorph_preserves (o : Manifold.Orientation (𝓡 3) M)
    (o' : Manifold.Orientation (𝓡 3) M') (e : M ≃ₜ LensSpace 2 1) (e' : M' ≃ₜ LensSpace 2 1) :
    ∃ Φ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M', o.Preserves o' Φ := by
  obtain ⟨π, h, ho⟩ := exists_projection_preserves o two_pos (by decide) e
  obtain ⟨π', h', ho'⟩ := exists_projection_preserves o' two_pos (by decide) e'
  obtain ⟨Φ, hΦ⟩ := h.exists_diffeomorph h'
  refine ⟨Φ, fun q => ?_⟩
  obtain ⟨x, rfl⟩ : ∃ x, π x = q := by
    obtain ⟨x, hx⟩ := h.2.1 q
    exact ⟨_, hx⟩
  have hd := isLocalDiffeomorph_of_comp_coordSphere h
  refine (ho x).of_comp_right ?_ (Φ.contMDiff.mdifferentiableAt (by simp))
    ((hd x).mdifferentiableAt (by simp))
  have e1 : Φ ∘ π = π' := funext fun y => by
    obtain ⟨z, rfl⟩ : ∃ z, coordSphere z = y := coordSphere.surjective y
    exact hΦ z
  rw [e1]
  exact ho' x

/-- **Oriented 3-spheres are diffeomorphic**, with their orientations. -/
theorem exists_diffeomorph_sphere (o : Manifold.Orientation (𝓡 3) M) (e : M ≃ₜ LensSpace 1 1) :
    ∃ Φ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      o.Preserves (Manifold.sphereOrientation 3) Φ := by
  obtain ⟨π, h, ho⟩ := exists_projection_preserves o one_pos (Int.modEq_one) e
  have hinj : Function.Injective π := fun x y hxy => by
    obtain ⟨x, rfl⟩ := coordSphere.surjective x
    obtain ⟨y, rfl⟩ := coordSphere.surjective y
    exact congrArg coordSphere
      (LensSpace.mk_injective_of_exp_eq_one (by simp) 1 ((h.2.2 x y).1 hxy))
  have hsurj : Function.Surjective π := Function.Surjective.of_comp h.2.1
  let Ψ := (isLocalDiffeomorph_of_comp_coordSphere h).diffeomorphOfBijective ⟨hinj, hsurj⟩
  exact ⟨Ψ.symm, Manifold.Orientation.Preserves.diffeomorph_symm (f := Ψ) ho⟩

end FurtherProofs.KuperbergFramed.ProjectiveSpace

end
