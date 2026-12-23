/-
Distances in hyperbolic 3-space and distances of developed hyperbolic structures.
-/
import Canon.Bridge.Proofs.Hyperbolic.Completion
import Canon.Lemmas.Checks.Hyperbolic.MetricCompleteness

/-!
# Distances in hyperbolic 3-space and in hyperbolic 3-manifolds

The two models of the upper half-space carry the same distance. A possibly incomplete hyperbolic
structure on `Γ \ H³` is given in both by a developing map `H³ → H³` and its holonomy, and its
distance is the infimum of the lengths of the developed paths: over the lifts from a point to the
translates of another, or over the lifts of the paths in the quotient. The two distances agree, and
every structure of one kind comes from one of the other.

## Main results

* `Published3.Links.HyperbolicDistance.hyperbolicDist_eq`
* `Published3.Links.HyperbolicDistance.exists_hyperbolicEDist_eq_pathEDist`
* `Published3.Links.HyperbolicDistance.exists_pathEDist_eq_hyperbolicEDist`
-/

open Hyperbolic

namespace Published3.Links.HyperbolicDistance

/-- The distance of two points of hyperbolic 3-space is the same in both models. -/
theorem hyperbolicDist_eq (p q : Canon.UpperHalfSpace3) :
    Canon.UpperHalfSpace3.hyperbolicDist p q =
      UpperHalfSpace.hyperbolicDist (.mk p.base p.height p.height_pos)
        (.mk q.base q.height q.height_pos) :=
  UpperHalfSpace.toOther.isometry.dist_eq (.mk p.base p.height p.height_pos)
    (.mk q.base q.height q.height_pos)

/-- The path distance of a developing pair for the group `Γ` is the distance of a developing pair
on the manifold `Γ \ H³` with the same developing map. -/
theorem exists_hyperbolicEDist_eq_pathEDist
    {Γ : Subgroup (Canon.UpperHalfSpace3 ≃ᵢ Canon.UpperHalfSpace3)}
    (D : Canon.HyperbolicDevelopingPair Γ) :
    ∃ (S : CompleteStructure (MulAction.orbitRel.Quotient Γ Canon.UpperHalfSpace3))
      (P : DevelopingPair S.universalCovering.homeomorph),
      (∀ p, S.proj p = Quotient.mk (MulAction.orbitRel Γ _) (UpperHalfSpace.toOther p)) ∧
      (∀ p, UpperHalfSpace.toOther (P.dev p) = D.developingMap (UpperHalfSpace.toOther p)) ∧
      ∀ p q, P.hyperbolicEDist (S.proj p) (S.proj q) =
        D.pathEDist (UpperHalfSpace.toOther p) (UpperHalfSpace.toOther q) := by
  obtain ⟨Δ, hfree, hpd, rfl⟩ :
      ∃ Δ : Subgroup (Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace),
        (∀ g ∈ Δ, ∀ p, g p = p → g = 1) ∧ (∀ c r,
          {g | g ∈ Δ ∧ (g '' Metric.closedBall c r ∩ Metric.closedBall c r).Nonempty}.Finite) ∧
        otherGroup Δ = Γ :=
    (CompleteStructure.exists_otherGroup_eq D.isUniformizingGroup).elim fun S h =>
      ⟨S.Γ, S.free, S.properlyDiscontinuous, h⟩
  let S : CompleteStructure (MulAction.orbitRel.Quotient (otherGroup Δ) Canon.UpperHalfSpace3) :=
    ⟨Δ, hfree, hpd, (otherQuotientHomeomorph Δ).symm⟩
  exact ⟨S, DevelopingPair.ofOther S D, fun _ => rfl,
    fun _ => UpperHalfSpace.toOther.apply_symm_apply _,
    DevelopingPair.hyperbolicEDist_ofOther S D⟩

/-- The distance of a developing pair whose universal cover is hyperbolic 3-space is the path
distance of a developing pair for the corresponding group, with the same developing map and
holonomy. -/
theorem exists_pathEDist_eq_hyperbolicEDist {X : Type*} [TopologicalSpace X]
    (S : CompleteStructure X) (P : DevelopingPair S.universalCovering.homeomorph) :
    ∃ D : Canon.HyperbolicDevelopingPair (otherGroup S.Γ),
      (∀ p, D.developingMap (UpperHalfSpace.toOther p) = UpperHalfSpace.toOther (P.dev p)) ∧
      (∀ γ p, D.holonomy (otherGroupEquiv S.Γ γ) (UpperHalfSpace.toOther p) =
        UpperHalfSpace.toOther (P.hol γ p)) ∧
      ∀ p q, D.pathEDist (UpperHalfSpace.toOther p) (UpperHalfSpace.toOther q) =
        P.hyperbolicEDist (S.proj p) (S.proj q) := by
  let D : Canon.HyperbolicDevelopingPair (otherGroup S.Γ) :=
    { developingMap := fun q => UpperHalfSpace.toOther (P.dev (UpperHalfSpace.toOther.symm q))
      holonomy := (isometryGroupEquiv.toMonoidHom.comp P.hol).comp
        (otherGroupEquiv S.Γ).symm.toMonoidHom
      isUniformizingGroup := CompleteStructure.isUniformizingGroup
        { S with homeomorph := (otherQuotientHomeomorph S.Γ).symm }
      isLocalHomeomorph := (UpperHalfSpace.toOther.toHomeomorph.isLocalHomeomorph.comp
        (Checks.MetricCompleteness.isLocalHomeomorph_dev P)).comp
          UpperHalfSpace.toOther.symm.toHomeomorph.isLocalHomeomorph
      map_smul := fun δ q => by
        obtain ⟨γ, rfl⟩ := (otherGroupEquiv S.Γ).surjective δ
        obtain ⟨p, rfl⟩ := UpperHalfSpace.toOther.surjective q
        show UpperHalfSpace.toOther (P.dev (UpperHalfSpace.toOther.symm
          (otherGroupEquiv S.Γ γ • UpperHalfSpace.toOther p))) =
            isometryGroupEquiv (P.hol ((otherGroupEquiv S.Γ).symm (otherGroupEquiv S.Γ γ)))
              (UpperHalfSpace.toOther (P.dev (UpperHalfSpace.toOther.symm _)))
        rw [otherGroupEquiv_smul, IsometryEquiv.symm_apply_apply, IsometryEquiv.symm_apply_apply,
          MulEquiv.symm_apply_apply, isometryGroupEquiv_apply]
        exact congrArg _ (P.dev_apply γ p) }
  have hdev : (DevelopingPair.ofOther S D).dev = P.dev := funext fun p => by
    rw [DevelopingPair.ofOther_dev]
    simp [D]
  refine ⟨D, fun p => by simp [D], fun γ p => ?_, fun p q => ?_⟩
  · show isometryGroupEquiv (P.hol ((otherGroupEquiv S.Γ).symm (otherGroupEquiv S.Γ γ))) _ = _
    rw [MulEquiv.symm_apply_apply, isometryGroupEquiv_apply]
  · rw [← DevelopingPair.hyperbolicEDist_ofOther, DevelopingPair.hyperbolicEDist, hdev]
    rfl

end Published3.Links.HyperbolicDistance
