/-
The centre and the Azumaya locus of the moduli algebra in terms of its simple fibres.
-/
import Canon.Lemmas.FurtherTheorems.PuncturedSurface.FrobeniusBasis
import Canon.Lemmas.FurtherTheorems.PuncturedSurface.SimplePoint
import Canon.Lemmas.ShortProofs.GoodLocus.ClassicalFiniteType

/-!
# The centre of the moduli algebra

The moduli algebra is a finite projective module over `O(G ^ (2 g))`, so that this is its centre
as soon as one of its fibres is simple, and its Azumaya locus consists of the points of
`G ^ (2 g)` with a simple fibre.

* `FurtherTheorems.PuncturedSurface.exists_frobenius_algEquiv_center`.
-/

open QuantumGroup ChainFactorization ChainFactorization.ClassicalCharacterVariety

noncomputable section

namespace FurtherTheorems.PuncturedSurface

/-- An algebra with a finite dual basis is a finite projective module. -/
theorem finite_and_projective_of_dualBasis {Z A : Type*} [CommRing Z] [Ring A] [Algebra Z A]
    {κ : Type*} [Fintype κ] (ψ : κ → A →ₗ[Z] Z) (c : κ → A) (h : ∀ a, ∑ i, ψ i a • c i = a) :
    Module.Finite Z A ∧ Module.Projective Z A := by
  have hs : Fintype.linearCombination Z c ∘ₗ LinearMap.pi ψ = LinearMap.id :=
    LinearMap.ext fun a => (Fintype.linearCombination_apply _ _ _).trans (h a)
  exact ⟨Module.Finite.of_surjective _ (LinearMap.surjective_of_comp_eq_id _ _ hs),
    Module.Projective.of_split _ _ hs⟩

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {q : ℂˣ} {D : RibbonDatum G ℂ q} {g : ℕ}
  {Fr : FramedRing (ClassicalFunctions G) g →ₐ[ℂ] moduliAlgebra D g}

/-- **The centre and the Azumaya locus of the moduli algebra**, if one fibre is simple: the
Frobenius is an isomorphism with the centre, over which the algebra is finite, and the Azumaya
locus consists of the points with a simple fibre. -/
theorem exists_frobenius_algEquiv_center (hD : D.qRoot ^ orderOf q = 1)
    (hFr : IsFrobeniusMap D g Fr) {x₀ : FramedRing (ClassicalFunctions G) g →ₐ[ℂ] ℂ}
    (h₀ : IsSimplePoint Fr x₀) :
    ∃ F : FramedRing (ClassicalFunctions G) g ≃ₐ[ℂ] Subalgebra.center ℂ (moduliAlgebra D g),
      (∀ z, (F z : moduliAlgebra D g) = Fr z) ∧
      Module.Finite (Subalgebra.center ℂ (moduliAlgebra D g)) (moduliAlgebra D g) ∧
      ∀ m : MaximalSpectrum (Subalgebra.center ℂ (moduliAlgebra D g)),
        ∃ x : FramedRing (ClassicalFunctions G) g →ₐ[ℂ] ℂ, (∀ z, F z ∈ m.asIdeal ↔ x z = 0) ∧
          (m ∈ Algebra.azumayaLocus ℂ (moduliAlgebra D g) ↔ IsSimplePoint Fr x) := by
  have := ShortProofs.GoodLocus.isDomain_classicalFunctions G
  have := ShortProofs.GoodLocus.finiteType_classicalFunctions G
  have := isDomain_framedRing (ClassicalFunctions G) g
  have := finiteType_framedRing (ClassicalFunctions G) g
  have hZ : ∀ z a, Fr z * a = a * Fr z := fun z a => (Subalgebra.mem_center_iff.1
    (transparentSubalgebra_le_center hFr.1 (RibbonDatum.bicharacter_nsmul_left hD)
      (range_le_transparentSubalgebra hFr ⟨z, rfl⟩)) a).symm
  let _ : Algebra (FramedRing (ClassicalFunctions G) g) (moduliAlgebra D g) :=
    Fr.toRingHom.toAlgebra' hZ
  have : IsScalarTower ℂ (FramedRing (ClassicalFunctions G) g) (moduliAlgebra D g) :=
    IsScalarTower.of_algebraMap_eq fun c => (Fr.commutes c).symm
  obtain ⟨κ, _, ψ, c, hψ, hc⟩ := exists_frobenius_dualBasis hD hFr
  obtain ⟨_, _⟩ := finite_and_projective_of_dualBasis (fun i =>
    { toFun := ψ i, map_add' := map_add (ψ i), map_smul' := hψ i }) c hc
  exact exists_algEquiv_center_of_isSimplePoint
    (ShortProofs.CharacterVariety.Model.injective_of_isFrobeniusMap hFr) h₀

end FurtherTheorems.PuncturedSurface

end
