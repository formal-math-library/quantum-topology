/-
The body without holes, from the criterion for diffeomorphisms of space.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Extension.Model.Step
import Canon.Lemmas.HandleCalculus.Proofs.Extension.Model.Punctured
import Canon.Lemmas.HandleCalculus.Proofs.Gamma4.Criterion
import Canon.Lemmas.Manifold3.GenusBound.SpunDomainDouble

/-!
# The body without holes

An orientation-preserving diffeomorphism of its boundary is isotopic to the identity by the
criterion for diffeomorphisms of space, so extends; a reflection of the fibre extends and
reverses orientations.

## Main results

* `HandleCalculus.IsRound.extends_of_criterion`
-/

open Set Function Topology Manifold Manifold.SpunDomain
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus

variable {f : Plane → ℝ}

/-- A reflection of the fibre extends over a spun body and reverses the orientation of its
boundary. -/
theorem SpunBody.exists_extends_reversing (h : IsDefining f) :
    ∃ ψ : h.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ h.Carrier, Extends (SpunBody.incl h) ψ ∧
      Canon.IsOrientationReversing (SpunBody.boundaryOrientation h)
        (SpunBody.boundaryOrientation h) ψ := by
  let R := Manifold3.GenusBound.flipMap
  have hR := Manifold3.GenusBound.flipMap_flipMap
  let A : Ambient ≃ₘ⟮𝓘(ℝ, Ambient), 𝓘(ℝ, Ambient)⟯ Ambient :=
    { toFun := R
      invFun := R
      left_inv := hR
      right_inv := hR
      contMDiff_toFun := R.contDiff.contMDiff
      contMDiff_invFun := R.contDiff.contMDiff }
  obtain ⟨ψ, hψ, hψe⟩ := SpunBody.extends_of_ambient h A
    (Manifold3.GenusBound.spinFun_flipMap f)
  refine ⟨ψ, hψe, (h.orientation.reverses_toOther_iff h.orientation ψ).2 fun x => ?_⟩
  refine Orientation.preservesAt_neg_ofTransverse_of_det_neg _ _ _ _ _ _ _ _ _
    (ψ.mdifferentiable (by simp) x) R hψ ?_ (by rw [Manifold3.GenusBound.det_flipMap]; norm_num)
  simp only [IsDefining.normal, hψ x]
  rfl

/-- **The body without holes.** If every orientation-preserving diffeomorphism of space which
keeps the unit ball is equivalent to the identity as a marking, every diffeomorphism of the
boundary of the body without holes extends over it. -/
theorem IsRound.extends_of_criterion
    (H : ∀ k : (ℂ × ℝ) ≃ₘ[ℝ] (ℂ × ℝ), Gamma4.IsPositive k →
      k '' Gamma4.unitBall = Gamma4.unitBall →
      Gamma4.MarkingEquiv k (Diffeomorph.refl 𝓘(ℝ, ℂ × ℝ) (ℂ × ℝ) ∞))
    {c : Fin 0 → Plane} {r : ℝ} (h : IsRound c r)
    (φ : h.isDefining.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ h.isDefining.Carrier) :
    Extends (SpunBody.incl h.isDefining) φ := by
  set o := SpunBody.boundaryOrientation h.isDefining
  have : IsManifold (𝓡 3) 1 h.isDefining.Carrier := IsManifold.of_le (n := ∞) (by simp)
  have : PreconnectedSpace h.isDefining.Carrier := h.preconnectedSpace_carrier
  obtain ⟨p⟩ : Nonempty h.isDefining.Carrier := h.nonempty_carrier
  have : ConnectedSpace h.isDefining.Carrier := { toNonempty := ⟨p⟩ }
  obtain ⟨ι, hι, hιi, hιr⟩ := h.exists_punctured p
  have key : ∀ θ : h.isDefining.Carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ h.isDefining.Carrier,
      Canon.IsOrientationPreserving o o θ → Extends (SpunBody.incl h.isDefining) θ :=
    fun θ hθ => (SpunBody.isBoundaryMap_incl h.isDefining).extends_of_isotopic
      (Gamma4.isIsotopicToIdIn_of_space_add_point H o hι hιi hιr θ hθ)
  have hb : ∀ y, Bijective (Canon.differential (𝓡 3) (𝓡 3) φ y) := fun y =>
    Canon.bijective_differential (φ.isLocalDiffeomorph y) (by simp)
  rcases Canon.preservesOrientationAt_or_neg (o := o) (o' := o) (hb p) with hp | hp
  · exact key φ fun y => Canon.PreservesOrientationAt.of_isPreconnected isPreconnected_univ
      (fun w _ => φ.contMDiff.contMDiffAt.of_le (by simp)) (fun w _ => hb w) (mem_univ p) hp
      (mem_univ y)
  · have hφ : Canon.IsOrientationPreserving o (-o) φ := fun y =>
      Canon.PreservesOrientationAt.of_isPreconnected isPreconnected_univ
        (fun w _ => φ.contMDiff.contMDiffAt.of_le (by simp)) (fun w _ => hb w) (mem_univ p) hp
        (mem_univ y)
    obtain ⟨ψ, hψe, hψ⟩ := SpunBody.exists_extends_reversing h.isDefining
    have hψ' : Canon.IsOrientationPreserving (-o) o ψ := fun y => by
      have := Canon.preservesOrientationAt_neg_neg_iff.2 (hψ y)
      rwa [neg_neg] at this
    exact (key (φ.trans ψ) (hψ'.comp hφ (ψ.contMDiff.mdifferentiable (by simp))
      (φ.contMDiff.mdifferentiable (by simp)))).of_trans_right hψe

end HandleCalculus
