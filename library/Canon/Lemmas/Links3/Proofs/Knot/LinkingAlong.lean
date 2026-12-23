import Canon.Lemmas.Links3.Proofs.Knot.CurveSolidAngle
import Canon.Other.Proofs.Lemmas.KnotPolynomial.SeifertPairing.Winding
import Canon.Published3.Knot.LinkingAlong

/-!
# Linking numbers with a closed curve as a homomorphism

Some proofs use the homomorphism `Canon.GaussIntegral.linkingWith` that counts how the loops of a
space, mapped to the complement of a closed curve of period one, link the curve. It is the official
homomorphism `Published3.linkingHomAlong` of the same curve run with period `2π`.
-/

open Real

namespace Published3.Links.LinkingAlong

variable {γ : ℝ → EuclideanSpace ℝ (Fin 3)} {X : Type*} [TopologicalSpace X]

/-- A closed curve of period one, run with period `2π`. -/
theorem periodic_comp (hp : Function.Periodic γ 1) :
    Function.Periodic (fun t => γ ((2 * π)⁻¹ * t)) (2 * π) := fun t => by
  simp only [mul_add, inv_mul_cancel₀ two_pi_pos.ne', hp _]

/-- A map that misses a curve of period one, as a map to the complement of the curve run with period
`2π`. -/
def toComplement (f : C(X, EuclideanSpace ℝ (Fin 3))) (hf : ∀ y s, γ s ≠ f y) :
    C(X, ↥(Set.range fun t => γ ((2 * π)⁻¹ * t))ᶜ) :=
  ⟨fun y => ⟨f y, fun ⟨_, h⟩ => hf y _ h⟩, f.continuous.subtype_mk _⟩

/-- **The linking homomorphism.** The homomorphism of the proofs for a closed curve of period one is
the official one for the same curve run with period `2π`. -/
theorem linkingWith_eq (hγ : ContDiff ℝ 1 γ) (hp : Function.Periodic γ 1)
    (f : C(X, EuclideanSpace ℝ (Fin 3))) (hf : ∀ y s, γ s ≠ f y) (x : X) :
    Canon.GaussIntegral.linkingWith hγ hp f hf x =
      (linkingHomAlong (hγ.comp (contDiff_const.mul contDiff_id)) (periodic_comp hp)
        (toComplement f hf) x).toAdditiveLeft := by
  have : Fact ((0 : ℝ) < 4 * π) := ⟨by positivity⟩
  refine congrArg MonoidHom.toAdditiveLeft (congrArg Abelianization.lift ?_)
  refine MonoidHom.ext fun g => ?_
  obtain ⟨p, rfl⟩ : ∃ p : Path x x, g = FundamentalGroup.fromPath (.mk p) :=
    (Path.Homotopic.Quotient.mk_surjective g.toPath).imp fun _ h =>
      congrArg FundamentalGroup.fromPath h.symm
  -- a lift of the solid angle along the loop
  let q := p.map (Canon.GaussIntegral.angleAlong hγ hp f hf).continuous
  let e : ((↑) : ℝ → AddCircle (1 : ℝ)) ⁻¹' {Canon.GaussIntegral.angleAlong hγ hp f hf x} :=
    ⟨_, (QuotientAddGroup.mk_surjective _).choose_spec⟩
  have cov := AddCircle.isCoveringMap_coe (1 : ℝ)
  let θ := cov.liftPath q.toContinuousMap e (q.source.trans e.2.symm)
  have hθ : ∀ t, ((θ t : ℝ) : AddCircle (1 : ℝ)) = q t := congrFun (cov.liftPath_lifts _ _ _)
  have h₁ := Canon.turns_eq e q θ hθ (cov.liftPath_zero _ _ _)
  -- it lifts the official solid angle up to the factor `4π`
  have hK : ContDiff ℝ 1 fun t => γ ((2 * π)⁻¹ * t) := hγ.comp (contDiff_const.mul contDiff_id)
  have hΓ : ∀ t, ((θ t * (1⁻¹ * (4 * π)) : ℝ) : AddCircle (4 * π)) =
      Knot.solidAngleMap hK (periodic_comp hp) (toComplement f hf (p t)) := fun t => by
    have h := (hθ t).trans ((gaussSolidAngle_eq_solidAngle hγ hp (f (p t))).trans
      (SolidAngle.solidAngle_eq hK (periodic_comp hp) _))
    rw [← AddCircle.equivAddCircle_symm_apply_mk (4 * π) 1 (by positivity) one_ne_zero, h]
    exact AddEquiv.symm_apply_apply _ _
  refine Eq.symm ((AddCircle.fundamentalGroupEquiv_apply_eq_iff (4 * π)
    ((p.map (toComplement f hf).continuous).map
      (Knot.solidAngleMap hK (periodic_comp hp)).continuous)
    ⟨fun t => θ t * (1⁻¹ * (4 * π)), by fun_prop⟩ hΓ _).2 ?_)
  refine Eq.trans ?_ (congrArg (fun k => θ 0 * (1⁻¹ * (4 * π)) + k * (4 * π)) h₁.symm)
  change θ 1 * (1⁻¹ * (4 * π)) = _
  ring

end Published3.Links.LinkingAlong
