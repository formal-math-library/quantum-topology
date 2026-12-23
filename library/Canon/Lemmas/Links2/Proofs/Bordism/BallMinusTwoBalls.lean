/-
The ball with two balls removed, in the proofs and officially.
-/
import Canon.Bordism.Relabel
import Canon.Bridge.Proofs.Manifold.SphereOrientation
import Canon.Lemmas.Bordism.EuclideanDomain
import Canon.Lemmas.Links2.Proofs.Bordism.Cylinder
import Canon.Other.Proofs.Lemmas.TQFT.NonSemisimple.PantsDomain
import Canon.Published2.Bordism.BallMinusTwoBalls

/-!
# The ball with two balls removed

The proofs use the round pants `Canon.RoundPants.bordism`: the ball of radius four in `ℝ³` without
the open unit balls about `(∓2, 0, 0)`, as a bordism from two spheres to one.  Shrunk by the factor
four it is the official ball with two balls removed in dimension three, with the same
parametrisations of the three spheres.  The collars differ, and bordisms that agree up to the
collars are equivalent.

## Main definition

* `Published2.Links.Bordism.officialPants`: the round pants as an official bordism.

## Main result

* `Published2.Links.Bordism.ballMinusTwoBalls_equiv_officialPants`: the two are equivalent.
-/

open scoped Manifold ContDiff
open Set BordismB

noncomputable section

namespace Published2.Links.Bordism

open BordismB.ClosedOrientedManifold (ofOther)
open Canon.SphereCurves (sphere₂)

/-- The round sphere of the proofs has the official orientation. -/
theorem orientation_ofOther_sphere₂ :
    (ofOther sphere₂).orientation = (ClosedOrientedManifold.sphere 2).orientation :=
  (congrArg Manifold.Orientation.ofOther (Manifold.toOther_sphereOrientation 2)).symm

/-- The identity of the round sphere. -/
def outerRefl :
    (ofOther sphere₂).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ (ClosedOrientedManifold.sphere 2).carrier :=
  Diffeomorph.refl (𝓡 2) _ ∞

/-- The identity of the round sphere preserves the orientations. -/
theorem preserves_outerRefl :
    (ofOther sphere₂).orientation.Preserves (ClosedOrientedManifold.sphere 2).orientation
      outerRefl := by
  rw [orientation_ofOther_sphere₂]
  exact Manifold.Orientation.preserves_diffeomorph_refl _

/-- The identity of two round spheres. -/
def spheresRefl :
    ((ClosedOrientedManifold.sphere 2).sum
      (ClosedOrientedManifold.sphere 2)).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
        (ofOther (sphere₂.disjointUnion sphere₂)).carrier :=
  Diffeomorph.refl (𝓡 2) _ ∞

/-- The identity of two round spheres preserves the orientations. -/
theorem preserves_spheresRefl :
    ((ClosedOrientedManifold.sphere 2).sum
      (ClosedOrientedManifold.sphere 2)).orientation.Preserves
        (ofOther (sphere₂.disjointUnion sphere₂)).orientation spheresRefl := by
  have h : (ofOther (sphere₂.disjointUnion sphere₂)).orientation =
      (ofOther sphere₂).orientation.sum (ofOther sphere₂).orientation :=
    Manifold.Orientation.otherEquiv.injective
      (ClosedOrientedManifold.toOther_sum_orientation (ofOther sphere₂) (ofOther sphere₂)).symm
  rw [h, orientation_ofOther_sphere₂]
  exact Manifold.Orientation.preserves_diffeomorph_refl _

/-- The round pants of the proofs as an official bordism between the official spheres. -/
def officialPants :
    BordismB ((ClosedOrientedManifold.sphere 2).sum (ClosedOrientedManifold.sphere 2))
      (ClosedOrientedManifold.sphere 2) :=
  ((official Canon.RoundPants.bordism).relabelIn spheresRefl preserves_spheresRefl).relabelOut
    outerRefl preserves_outerRefl

/-- The points of the round pants, shrunk by the factor four. -/
def pantsPoint (x : officialPants.carrier) : EuclideanSpace ℝ (Fin 3) :=
  0 + (1 / 4 : ℝ) •
    Canon.RoundPants.domain.val ((officialPoint Canon.RoundPants.bordism).symm x)

theorem pantsPoint_officialPoint (x : Canon.RoundPants.domain.Space) :
    pantsPoint (officialPoint Canon.RoundPants.bordism x) =
      0 + (1 / 4 : ℝ) • Canon.RoundPants.domain.val x :=
  congrArg (fun y => 0 + (1 / 4 : ℝ) • Canon.RoundPants.domain.val y)
    ((officialPoint Canon.RoundPants.bordism).symm_apply_apply x)

theorem leftCentre_eq : Canon.RoundPants.leftCentre =
    (4 : ℝ) • (EuclideanSpace.single 0 (-(1 / 2)) : EuclideanSpace ℝ (Fin 3)) := by
  ext i
  fin_cases i <;> norm_num

theorem rightCentre_eq : Canon.RoundPants.rightCentre =
    (4 : ℝ) • (EuclideanSpace.single 0 (1 / 2) : EuclideanSpace ℝ (Fin 3)) := by
  ext i
  fin_cases i <;> norm_num

/-- A collar of the round pants starts at the sphere, shrunk by the factor four. -/
theorem smul_halfCollar_zero (c : EuclideanSpace ℝ (Fin 3)) (σ a : ℝ)
    (z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    0 + (1 / 4 : ℝ) • Canon.Manifold.RadialCollar.halfCollar ((4 : ℝ) • c) σ a
      (z, Manifold.halfLineMk 0) = c + (a / 4) • (z : EuclideanSpace ℝ (Fin 3)) := by
  have h : Canon.Manifold.halfLineCoord (Manifold.halfLineMk 0) = 0 := by
    simp [Canon.Manifold.halfLineCoord, Manifold.halfLineMk]
  rw [Canon.Manifold.RadialCollar.halfCollar, Prod.map_apply, h, id,
    Canon.Manifold.RadialCollar.collarMap_zero, zero_add, smul_add, smul_smul, smul_smul]
  norm_num
  ring_nf

/-- The official ball with two balls removed is the round pants, shrunk by the factor four. -/
theorem smul_mem_iff (u : EuclideanSpace ℝ (Fin 3)) :
    0 + (1 / 4 : ℝ) • u ∈ (Metric.closedBall 0 1 \
      (Metric.ball (EuclideanSpace.single 0 (-(1 / 2))) (1 / 4) ∪
        Metric.ball (EuclideanSpace.single 0 (1 / 2)) (1 / 4)) : Set (EuclideanSpace ℝ (Fin 3))) ↔
      u ∈ Canon.RoundPants.region := by
  have h : ∀ a : EuclideanSpace ℝ (Fin 3),
      ‖0 + (1 / 4 : ℝ) • u - a‖ = 1 / 4 * ‖u - (4 : ℝ) • a‖ := fun a => by
    rw [show 0 + (1 / 4 : ℝ) • u - a = (1 / 4 : ℝ) • (u - (4 : ℝ) • a) by
      rw [smul_sub, smul_smul, zero_add]
      norm_num, norm_smul]
    norm_num
  have h0 := h 0
  rw [smul_zero, sub_zero, sub_zero] at h0
  rw [Canon.RoundPants.mem_region, leftCentre_eq, rightCentre_eq, mem_sdiff, mem_union,
    Metric.mem_closedBall, Metric.mem_ball, Metric.mem_ball, dist_zero_right, dist_eq_norm,
    dist_eq_norm, h, h, h0, not_or, not_lt, not_lt]
  refine and_congr ⟨fun h => by linarith, fun h => by linarith⟩
    (and_congr ⟨fun h => by linarith, fun h => by linarith⟩
      ⟨fun h => by linarith, fun h => by linarith⟩)

/-- The round pants have the defining properties of the official ball with two balls removed. -/
theorem isStandardBallMinusTwoBalls_officialPants :
    IsStandardBallMinusTwoBalls officialPants pantsPoint := by
  obtain ⟨hl, hi, ho⟩ := Manifold.homothety_translate_spec (0 : EuclideanSpace ℝ (Fin 3))
    (by norm_num : (0 : ℝ) < 1 / 4)
  refine ⟨⟨?_, ?_, ?_, fun x => ?_⟩, ?_, fun z => ?_, fun z => ?_, fun z => ?_⟩
  · exact hi.comp (Canon.RoundPants.domain.val_injective.comp (Equiv.injective _))
  · exact hl.contMDiff.comp (Canon.RoundPants.domain.contMDiff_val.comp
      (officialDiffeomorph Canon.RoundPants.bordism).symm.contMDiff)
  · intro E _ _ H _ J X _ _ f x hf
    have h1 : Canon.RoundPants.domain.val ∘
        ((officialPoint Canon.RoundPants.bordism).symm ∘ f) =
        (fun v => (4 : ℝ) • v) ∘ (pantsPoint ∘ f) := funext fun y => by
      show _ = (4 : ℝ) • (0 + (1 / 4 : ℝ) • _)
      rw [zero_add, smul_smul, show (4 : ℝ) * (1 / 4) = 1 by norm_num, one_smul]
      rfl
    have h2 : ContMDiffAt J (𝓡 3) ∞ (Canon.RoundPants.domain.val ∘
        ((officialPoint Canon.RoundPants.bordism).symm ∘ f)) x := by
      rw [h1]
      exact (contDiff_id.const_smul (4 : ℝ)).contMDiff.contMDiffAt.comp x hf
    exact (officialDiffeomorph Canon.RoundPants.bordism).contMDiff.contMDiffAt.comp x
      (Canon.RoundPants.domain.contMDiffWithinAt_of_val (s := univ) h2)
  · have h1 : (Manifold.Orientation.ofOther Canon.RoundPants.domain.orientation).Preserves
        (Manifold.Orientation.euclidean 3) Canon.RoundPants.domain.val := by
      rw [← Manifold.Orientation.preserves_toOther_iff, Manifold.Orientation.toOther_euclidean]
      exact Canon.RoundPants.domain.isOrientationPreserving_val
    have h2 := preserves_officialDiffeomorph_symm Canon.RoundPants.bordism x
    rw [signed_of_even even_two] at h2
    have hv := Canon.RoundPants.domain.contMDiff_val.comp
      (officialDiffeomorph Canon.RoundPants.bordism).symm.contMDiff
    exact (ho _).comp ((h1 _).comp h2
      (Canon.RoundPants.domain.contMDiff_val.mdifferentiable (by simp) _)
      ((officialDiffeomorph Canon.RoundPants.bordism).symm.mdifferentiable (by simp) _))
      (hl.mdifferentiable (by simp) _) (hv.mdifferentiable (by simp) _)
  · ext v
    constructor
    · rintro ⟨x, rfl⟩
      exact (smul_mem_iff _).2 (Canon.RoundPants.domain.val_mem _)
    · intro hv
      have h4 : 0 + (1 / 4 : ℝ) • ((4 : ℝ) • v) = v := by
        rw [zero_add, smul_smul]
        norm_num
      rw [← h4, smul_mem_iff] at hv
      obtain ⟨y, hy⟩ := (Canon.RoundPants.domain.range_val ▸ hv :
        (4 : ℝ) • v ∈ range Canon.RoundPants.domain.val)
      exact ⟨officialPoint Canon.RoundPants.bordism y,
        (pantsPoint_officialPoint y).trans (by rw [hy, h4])⟩
  · refine (pantsPoint_officialPoint
      (Canon.RoundPants.domain.collar (Sum.inl (Sum.inl z), Manifold.halfLineMk 0))).trans ?_
    rw [Canon.RoundPants.val_collar_left (z, Manifold.halfLineMk 0), leftCentre_eq,
      smul_halfCollar_zero]
  · refine (pantsPoint_officialPoint
      (Canon.RoundPants.domain.collar (Sum.inl (Sum.inr z), Manifold.halfLineMk 0))).trans ?_
    rw [Canon.RoundPants.val_collar_right (z, Manifold.halfLineMk 0), rightCentre_eq,
      smul_halfCollar_zero]
  · refine (pantsPoint_officialPoint
      (Canon.RoundPants.domain.collar (Sum.inr z, Manifold.halfLineMk 0))).trans ?_
    have h := smul_halfCollar_zero 0 (-1 / 4) 4 z
    rw [smul_zero] at h
    rw [Canon.RoundPants.val_collar_out (z, Manifold.halfLineMk 0), h, zero_add,
      div_self four_ne_zero, one_smul]

/-- **The round pants of the proofs are the official ball with two balls removed**, in dimension
three: the bordisms are equivalent. -/
theorem ballMinusTwoBalls_equiv_officialPants :
    (Published2.Bordism.ballMinusTwoBalls 2).Equiv officialPants := by
  have h := isStandardBallMinusTwoBalls_officialPants
  have h' := Classical.choose_spec (Classical.choose_spec
    (HandleCalculus.exists_standardBallMinusTwoBalls (m := 2) NeZero.one_le))
  refine Equiv.of_isSmoothDomain_euclidean ⟨h'.1.1, h'.1.2.1, h'.1.2.2.1⟩
    ⟨h.1.1, h.1.2.1, h.1.2.2.1⟩ h'.1.2.2.2 h.1.2.2.2 (h'.2.1.trans h.2.1.symm) (fun x => ?_)
    fun z => (h'.2.2.2.2 z).trans (h.2.2.2.2 z).symm
  rcases x with z | z
  · exact (h'.2.2.1 z).trans (h.2.2.1 z).symm
  · exact (h'.2.2.2.1 z).trans (h.2.2.2.1 z).symm

end Published2.Links.Bordism
