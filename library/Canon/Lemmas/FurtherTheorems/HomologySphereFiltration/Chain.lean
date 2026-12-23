/-
Chains of surgeries between closed 3-manifolds, read in the punctured manifolds.
-/
import Canon.FiniteTypeFoundations.CylinderLie.YFiltration
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.DiscCube
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.SurgeryCylinder
import Canon.Lemmas.FurtherTheorems.HomologySphereFiltration.SpherePuncture
import Canon.Lemmas.FurtherTheorems.HomologySphereFiltration.SurgeryStep
import Canon.Lemmas.FurtherTheorems.HomologySphereFiltration.TreeSteps

/-!
# From closed manifolds to cubes

A chain of surgeries along tree claspers between connected closed 3-manifolds gives a chain of
surgeries between the punctured manifolds.

## Main results

* `FurtherTheorems.HomologySphereFiltration.ykEquivalent_puncture`.
* `FurtherTheorems.HomologySphereFiltration.ykEquivalent_identity`: the case of the three-sphere.
* `FurtherTheorems.HomologySphereFiltration.exists_mem_yTerm`: the punctured manifold as an element of
  the Y-filtration of the homology cylinders over the disc.
-/

open Set Topology Manifold Manifold3 Metric
open scoped ContDiff

noncomputable section

namespace FurtherTheorems.HomologySphereFiltration

open FiniteTypeFoundations

/-- **Equivalent closed manifolds have equivalent punctured manifolds.** -/
theorem ykEquivalent_puncture {k : ℕ} {M N : OrientedManifold.{0} (𝓡 3)} (h : YdEquivalent k M N)
    [CompactSpace M.carrier] [ConnectedSpace M.carrier] [CompactSpace N.carrier]
    [ConnectedSpace N.carrier] {i : Space → M.carrier} {i' : Space → N.carrier}
    (hi : IsReversedBall M.orientation i) (hi' : IsReversedBall N.orientation i') :
    YkEquivalent k (Quot.mk _ hi.puncture) (Quot.mk _ hi'.puncture) := by
  have key : ∀ {M N : OrientedManifold.{0} (𝓡 3)}, YdEquivalent k M N →
      ∀ (_ : CompactSpace M.carrier) (_ : ConnectedSpace M.carrier) (_ : CompactSpace N.carrier)
        (_ : ConnectedSpace N.carrier) (i : Space → M.carrier) (i' : Space → N.carrier)
        (hi : IsReversedBall M.orientation i) (hi' : IsReversedBall N.orientation i'),
        YkEquivalent k (Quot.mk _ hi.puncture) (Quot.mk _ hi'.puncture) := by
    intro M N h
    induction h with
    | rel M N h =>
      intro _ _ _ _ i i' hi hi'
      rcases h with h | ⟨φ, hφ⟩
      · obtain ⟨G, hT, hA, hn, hS⟩ := isTreeSurgery_iff.1 h
        obtain ⟨j, j', hj, hj', hG⟩ := exists_isYkSurgery_puncture hT.1 hA hS
        exact .rel _ _ ⟨_, _, Quot.sound (hj.equivalent_puncture hi),
          Quot.sound (hj'.equivalent_puncture hi'), hn ▸ hG⟩
      · have hj : IsReversedBall N.orientation (φ ∘ i) :=
          { contMDiff := φ.contMDiff.comp hi.contMDiff
            injective := φ.injective.comp hi.injective
            reverses := fun x => (hφ (i x)).neg.comp (hi.reverses x)
              (φ.contMDiff.mdifferentiableAt (by simp))
              (hi.contMDiff.mdifferentiableAt (by simp)) }
        have h1 := hi.equivalent_puncture_of_homeomorph hj φ.toHomeomorph fun _ _ => rfl
        exact Quot.sound (h1.trans (hj.equivalent_puncture hi')) ▸ .refl _
    | refl M =>
      intro _ _ _ _ i i' hi hi'
      exact Quot.sound (hi.equivalent_puncture hi') ▸ .refl _
    | symm M N _ ih => exact fun h1 h2 h3 h4 i i' hi hi' => .symm _ _ (ih h3 h4 h1 h2 i' i hi' hi)
    | trans M N P hMN _ ih ih' =>
      intro h1 h2 h3 h4 i i' hi hi'
      have h5 := (compactSpace_iff_of_ydEquivalent hMN).1 h1
      have h6 := (connectedSpace_iff_of_ydEquivalent hMN).1 h2
      obtain ⟨j, hj, -⟩ := exists_isReversedBall N.orientation isOpen_univ univ_nonempty
      exact .trans _ _ _ (ih h1 h2 h5 h6 i j hi hj) (ih' h5 h6 h3 h4 j i' hj hi')
  exact key h inferInstance inferInstance inferInstance inferInstance i i' hi hi'

/-- **Manifolds equivalent to the sphere**: the punctured manifold is equivalent to the cylinder
over the disc. -/
theorem ykEquivalent_identity {k : ℕ} {M : OrientedManifold.{0} (𝓡 3)}
    (h : YdEquivalent k M ⟨sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, sphereOrientation 3⟩)
    [CompactSpace M.carrier] [ConnectedSpace M.carrier] {i : Space → M.carrier}
    (hi : IsReversedBall M.orientation i) :
    YkEquivalent k (Quot.mk _ hi.puncture) (Quot.mk _ (Cobordism.identity 0)) := by
  obtain ⟨j, hj, -⟩ := exists_isReversedBall (sphereOrientation 3) isOpen_univ univ_nonempty
  have := ykEquivalent_puncture h hi hj
  rwa [← Quot.sound (equivalent_cube_puncture_sphere hj),
    ← Quot.sound identity_zero_equivalent_cube] at this

/-- A manifold equivalent to the sphere, punctured, is a homology cylinder over the disc, in the
same term of the Y-filtration. -/
theorem exists_mem_yTerm {k : ℕ} {M : OrientedManifold.{0} (𝓡 3)}
    (h : YdEquivalent k M ⟨sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, sphereOrientation 3⟩)
    [CompactSpace M.carrier] [ConnectedSpace M.carrier] {i : Space → M.carrier}
    (hi : IsReversedBall M.orientation i) :
    ∃ hc : hi.puncture.IsHomologyCylinder,
      CylinderLie.Cylinder.mk hi.puncture hc ∈ CylinderLie.yTerm 0 k :=
  have h1 := ykEquivalent_identity h hi
  have h2 : YkEquivalent k (Quot.mk _ (Cobordism.identity 0)) (Quot.mk _ hi.puncture) :=
    .symm _ _ h1
  ⟨h2.isHomologyCylinder (Cobordism.firstHomologyMap_identity_ends 0), h1⟩

end FurtherTheorems.HomologySphereFiltration

end
