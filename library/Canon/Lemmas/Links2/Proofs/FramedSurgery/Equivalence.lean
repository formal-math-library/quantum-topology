/-
Surgery equivalence of closed oriented 3-manifolds in the proofs and officially.
-/
import Canon.Lemmas.Links2.Proofs.FramedSurgery.Result
import Canon.Other.Proofs.Lemmas.Manifold.SolidTorus.TubeOrientation
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Equivalence.FramedSurgery
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Equivalence.PositiveTubes
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SeifertTubeExists
import Canon.Published2.FramedSurgery

/-!
# Surgery equivalence

In the proofs two closed oriented 3-manifolds are surgery equivalent when the complements of the
cores of some disjoint open tubes in them are identified, preserving orientation and exchanging the
two circle factors of the punctured tubes.  Officially the second is the result of Dehn surgery on
the first along a tubular neighbourhood of a link, with coefficient `0 / 1` on every component.  The
two relations agree.

## Main results

* `Published2.Links.FramedSurgery.isFramedSurgeryGluing_onSolidTorus`: an exchange along tubes that
  preserve orientation is surgery on a framed link.
* `Published2.Links.FramedSurgery.isSurgeryEquivalent_iff`: the comparison.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff Real
open Canon.Link (onSolidTorus tubeCover)

namespace Published2.Links.FramedSurgery

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {N : Type*} [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] {n : ℕ}
  {o : Canon.ManifoldOrientation (𝓡 3) M} {o' : Canon.ManifoldOrientation (𝓡 3) N}
  {τ : Fin n → ℝ × ℂ → M} {σ : Fin n → ℝ × ℂ → N} {ψ : M → N}

/-- A positive tube of period one is an oriented tube on the circle. -/
theorem isOrientedTube_onSolidTorus (h : Canon.IsTubeSystem τ) {i : Fin n}
    (hp : ∀ p, Canon.PreservesOrientationAt Canon.SolidTorus.coverManifoldOrientation o (τ i) p) :
    Canon.IsOrientedTube o (Canon.coreCircle (onSolidTorus (τ i))) (onSolidTorus (τ i)) := by
  have hl := h.isLocalDiffeomorph_onSolidTorus i
  refine .of_preservesOrientationAt (.of_continuous_injective_isOpenMap hl.contMDiff.continuous
    (h.injective_onSolidTorus i) hl.isOpenMap) hl rfl fun v => ?_
  have hd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ × ℂ) Canon.UnknotTube.splitEquiv v :=
    (Canon.UnknotTube.splitEquiv :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℂ).differentiableAt.mdifferentiableAt
  have hs : Canon.PreservesOrientationAt (Canon.standardOrientation 3)
      Canon.SolidTorus.coverManifoldOrientation Canon.UnknotTube.splitEquiv v := by
    unfold Canon.PreservesOrientationAt
    rw [show Canon.differential (𝓡 3) 𝓘(ℝ, ℝ × ℂ) Canon.UnknotTube.splitEquiv v = _ from
      ((Canon.UnknotTube.splitEquiv :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℂ).hasFDerivAt.hasMFDerivAt).mfderiv]
    exact Canon.SolidTorus.preservesOrientation_splitEquiv
  have hc := Canon.SolidTorus.contMDiff_cover.mdifferentiableAt (by simp)
    (x := Canon.UnknotTube.splitEquiv v)
  have hv : Canon.PreservesOrientationAt (Canon.standardOrientation 3) Canon.SolidTorus.orientation
      Canon.solidTorusCoord v :=
    Canon.PreservesOrientationAt.comp (o' := Canon.SolidTorus.coverManifoldOrientation)
      (g := Canon.SolidTorus.cover) (f := Canon.UnknotTube.splitEquiv)
      (Canon.SolidTorus.preserves_orientation_cover (Canon.UnknotTube.splitEquiv v)) hs hc hd
  exact Canon.PreservesOrientationAt.comp (g := onSolidTorus (τ i)) (f := Canon.solidTorusCoord)
    (h.isOrientationPreserving_onSolidTorus hp _) hv ((hl _).mdifferentiableAt (by simp))
    (hc.comp v hd)

/-- The cores of tubes of period one, read on the circle. -/
theorem iUnion_coreCircle_onSolidTorus {X : Type*} {κ : Fin n → ℝ × ℂ → X}
    (hκ : ∀ i t z, κ i (t + 1, z) = κ i (t, z)) :
    (⋃ i, Canon.coreCircle (onSolidTorus (κ i))) = Canon.tubeCores κ := by
  refine iUnion_congr fun i => Subset.antisymm ?_ ?_
  · rintro _ ⟨z, rfl⟩
    exact ⟨_, rfl⟩
  · rintro _ ⟨t, rfl⟩
    exact ⟨_, Canon.Link.onSolidTorus_tubeCover (hκ i) (t, 0)⟩

/-- An exchange along positive tubes of period one is surgery on the framed link which they form. -/
theorem isFramedSurgeryGluing_onSolidTorus (h : Canon.IsSurgeryExchange o o' τ σ ψ)
    (hp : ∀ i p, Canon.PreservesOrientationAt Canon.SolidTorus.coverManifoldOrientation o (τ i) p) :
    Canon.IsFramedSurgeryGluing o o' (fun i => onSolidTorus (τ i)) (fun i => onSolidTorus (σ i))
      ψ where
  link := by
    refine ⟨fun i => isOrientedTube_onSolidTorus h.source_tubes (hp i), fun i j hij =>
      disjoint_left.2 ?_, inferInstance⟩
    rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
    exact hij (h.source_tubes.eq_imp _ _ _ _ hq).1.symm
  newTube_isOpenEmbedding i := .of_continuous_injective_isOpenMap
    (h.target_tubes.isLocalDiffeomorph_onSolidTorus i).contMDiff.continuous
    (h.target_tubes.injective_onSolidTorus i)
    (h.target_tubes.isLocalDiffeomorph_onSolidTorus i).isOpenMap
  newTube_isLocalDiffeomorph := h.target_tubes.isLocalDiffeomorph_onSolidTorus
  newTube_disjoint i j hij := by
    refine disjoint_left.2 ?_
    rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
    exact hij (h.target_tubes.eq_imp _ _ _ _ hq).1.symm
  contMDiffOn := by
    rw [iUnion_coreCircle_onSolidTorus h.source_tubes.periodic]
    exact fun x hx => (h.isLocalDiffeomorphAt x hx).contMDiffAt.contMDiffWithinAt
  injOn := by
    rw [iUnion_coreCircle_onSolidTorus h.source_tubes.periodic]
    exact h.injOn
  image_compl := by
    rw [iUnion_coreCircle_onSolidTorus h.source_tubes.periodic,
      iUnion_coreCircle_onSolidTorus h.target_tubes.periodic]
    exact h.image_compl
  orientation x hx := h.preservesOrientation x fun hm => by
    rw [← iUnion_coreCircle_onSolidTorus h.source_tubes.periodic] at hm
    exact (mem_iUnion.1 hm).elim hx
  gluing i z x hx := by
    have e := h.exchange i (Complex.arg (Circle.exp x.arg) / (2 * π)) (Complex.arg z / (2 * π)) ‖x‖
      (norm_pos_iff.2 hx)
    rw [Canon.Link.unitPoint_arg, Canon.Link.unitPoint_arg, Circle.coe_exp,
      Complex.norm_mul_exp_arg_mul_I] at e
    exact e.symm
  nhds_le_map p _ hp := absurd hp (Canon.not_isBoundaryPoint p)

/-- Two closed oriented 3-manifolds are surgery equivalent in the sense of the proofs exactly when
they are so officially. -/
theorem isSurgeryEquivalent_iff {M N : Canon.ClosedOrientedManifold 3} :
    Canon.IsSurgeryEquivalent M N ↔
      Published2.FramedSurgery.IsSurgeryEquivalent (Manifold.Orientation.ofOther M.orientation)
        (Manifold.Orientation.ofOther N.orientation) := by
  constructor
  · rintro ⟨n, τ, σ, ψ, h⟩
    obtain ⟨τ', σ', h', hp, -⟩ := h.exists_positive
    have g := isFramedSurgeryGluing_onSolidTorus h' hp
    obtain ⟨c, e, L, T, hT, hS⟩ := (isFramedSurgery_iff_isTubeSurgery
      (oM := Manifold.Orientation.ofOther M.orientation)
      (oN := Manifold.Orientation.ofOther N.orientation) g.link).1 ⟨_, _, g⟩
    exact ⟨c, L, T, hS⟩
  · rintro ⟨n, L, T, h⟩
    obtain ⟨σ, ψ, g⟩ := (isFramedSurgery_iff_isTubeSurgery
      (T.isFramedLinkTubes_circleTube h.2.1)).2 ⟨n, Equiv.refl _, L, T, fun j =>
        funext fun p => (T.circleTube_exp j p.1 p.2).symm, h⟩
    exact ⟨n, _, _, ψ, g.isSurgeryExchange⟩

end Published2.Links.FramedSurgery
