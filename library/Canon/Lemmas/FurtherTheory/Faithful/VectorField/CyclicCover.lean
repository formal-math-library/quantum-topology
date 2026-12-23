/-
Independence at the partners of a point of a cyclic covering.
-/
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.Cover
import Canon.Lemmas.FurtherTheory.Faithful.VectorField.Independence

/-!
# Cyclic coverings of a closed surface

A character `ε` of the group of a closed surface gives a covering with the group `ker ε`, and the
elements outside the kernel are its deck transformations.

## Main results

* `FurtherTheory.Faithful.exists_countable_of_character`: independence of the values of one-forms at
  the partners of most points of the covering.
-/

open Complex Set Filter Topology
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open LowDimensionalTopology.TwistedHodge QuantumRep.SUn StableMappingClass.Moduli
open scoped MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

variable {Γ : Type*} [Group Γ] {ι : Γ →* SL(2, ℝ)} {ε : Γ →* Circle} {t : Γ}

/-- A form with trivial phases on a subgroup is a differential of the covering. -/
theorem exists_differentials_comp_subtype {ψ : ℂ → ℂ} (hψ : ψ ∈ phaseForms ι ε) :
    ∃ ω : differentials (ι.comp ε.ker.subtype), EqOn ω.1 ψ upperHalfPlaneSet := by
  refine ⟨⟨ψ, hψ.1, fun γ z hz => ?_, hψ.2.2⟩, fun _ _ => rfl⟩
  have h1 := hψ.2.1 γ z hz
  rw [deriv_moebius_eq _ hz, MonoidHom.mem_ker.1 γ.2, Circle.coe_one, one_mul] at h1
  change ψ (moebius (ι γ) z) = automorphyFactor (ι γ) z ^ 2 * ψ z
  rw [← h1, mul_left_comm, mul_inv_cancel₀ (pow_ne_zero 2 (automorphyFactor_ne_zero _ hz)), mul_one]

/-- An element outside the group of the covering gives a deck transformation. -/
theorem isDeck_comp_subtype (hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι γ) z = z → γ = 1)
    (ht : ε t ≠ 1) : IsDeck (ι.comp ε.ker.subtype) (MulAut.conjNormal t) (ι t) where
  mul_eq γ := by
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, ← map_mul, ← map_mul, Subgroup.subtype_apply,
      Subgroup.subtype_apply, MulAut.conjNormal_apply, inv_mul_cancel_right]
  not_exists z hz := fun ⟨γ, hγ⟩ => ht (by
    have h1 := hfree (t⁻¹ * γ) z hz (by
      rw [map_mul, moebius_mul _ _ hz, map_inv]
      exact (congrArg _ hγ).trans (moebius_inv_moebius _ hz))
    rw [inv_mul_eq_one.1 h1]
    exact γ.2)

/-- **Independence for a cyclic covering**: the covering belongs to the kernel of the character `ε`,
the deck transformation to the element `t`. -/
theorem exists_countable_of_character [Countable Γ] (h : IsProperCocompact ι)
    (hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι γ) z = z → γ = 1) {ω₀ ω₁ : differentials ι}
    (hω : LinearIndependent ℂ ![ω₀, ω₁]) [ε.ker.FiniteIndex] (ht : ε t ≠ 1) {F : ε.ker →* Circle}
    (hF : F ≠ 1) (hF2 : ∀ τ : ε.ker, τ = t * t → F τ = 1 ∧
      (∀ γ, F γ * F (MulAut.conjNormal t γ) = 1) ∧
      ∃ a, (∀ ψ : ε.ker →* Circle, ψ (MulAut.conjNormal t a) = ψ a) ∧ F a ≠ 1) :
    ∃ B : Set ℂ, B.Countable ∧ ∀ x ∈ upperHalfPlaneSet, x ∉ B → ∀ R : Set ℂ, x ∈ R →
      (∀ y ∈ R, y ∈ upperHalfPlaneSet ∧ IsPartner (ι.comp ε.ker.subtype) (ι t) x y) →
      ∃ S : Finset ℂ, ↑S ⊆ R ∧
        (∀ y ∈ R, ∃ z ∈ S, ∃ γ, moebius (ι.comp ε.ker.subtype γ) z = y) ∧
        ∀ c : ℂ → ℂ, (∀ ψ ∈ phaseForms (ι.comp ε.ker.subtype) F, ∑ z ∈ S, c z * ψ z = 0) →
          ∀ z ∈ S, c z = 0 := by
  obtain ⟨ψ, hψ, z, hz, hψz⟩ := exists_mem_phaseForms_ne_zero h hfree
    (countable_setOf_not_isGeneral hω 1) (F := ε) fun h0 => ht (by rw [h0, MonoidHom.one_apply])
  obtain ⟨θ, hθ⟩ := exists_differentials_comp_subtype hψ
  have hω₀ : ω₀ ≠ 0 := hω.ne_zero 0
  let θ₀ : differentials (ι.comp ε.ker.subtype) := ⟨ω₀.1, ω₀.2.1, fun γ => ω₀.2.2.1 γ, ω₀.2.2.2⟩
  refine (isDeck_comp_subtype hfree ht).exists_countable (ω₀ := θ₀) (ω₁ := θ) (η := ε t)
    (isProperCocompact_comp_subtype h _) (fun γ z hz hγ => Subtype.ext (hfree γ z hz hγ))
    (fun z hz => ?_) (fun z hz => ?_) (fun h1 => ht (Circle.ext h1)) (fun h0 => hω₀ ?_)
    (fun h0 => hψz ?_) hF fun h1 => ?_
  · rw [one_mul]
    exact differentials_moebius_mul_deriv ω₀ t hz
  · rw [hθ hz, hθ (moebius_mem _ hz)]
    exact hψ.2.1 t z hz
  · exact Subtype.ext congr($h0.1)
  · rw [← hθ hz, h0]
    rfl
  · have hτ : t * t ∈ ε.ker := by
      rw [MonoidHom.mem_ker, map_mul, ← sq]
      exact Circle.ext (by rw [Circle.coe_pow, h1, Circle.coe_one])
    obtain ⟨h2, h3, a, h4, h5⟩ := hF2 ⟨_, hτ⟩ rfl
    exact ⟨⟨_, hτ⟩, a, (map_mul ι t t).symm, h2, h3, h4, h5⟩

end FurtherTheory.Faithful
