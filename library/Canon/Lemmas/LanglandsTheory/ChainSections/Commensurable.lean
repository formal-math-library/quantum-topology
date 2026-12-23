import Canon.Lemmas.LanglandsSpectral.HK.DiscStages
import Canon.Lemmas.LanglandsSpectral.HK.RelativeDet.Line

/-!
# The adjoint lattices of two nodes are commensurable

For a connected reductive group in characteristic zero, the adjoint lattices of two nodes whose
inputs differ only at some labels have the agreeing pairs as a common sublattice.  It contains each
lattice times a power of the ideal of the points, so both quotients are finite over the base, and
over an integral base they have one rank.  The relative determinant of the two lattices may be
computed with any smaller sublattice of this kind.

## Main results

* `LanglandsTheory.ChainSections.exists_pow_smul_top_le_map_agreeing`
* `LanglandsTheory.ChainSections.finite_quotient_map_agreeing`
* `LanglandsTheory.ChainSections.finrank_quotient_map_agreeing`
* `LanglandsTheory.ChainSections.bijective_atStage_agreeing`
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra
open LanglandsStatement LanglandsStatement.RankedDet LanglandsSpectral
open Module (finrank)

namespace LanglandsTheory.ChainSections

section Stages

/-- The rank of a projective module over an integral domain is its rank at any point. -/
theorem finrank_eq_of_rankAtStalk {R N : Type*} [CommRing R] [IsDomain R] [AddCommGroup N]
    [Module R N] [Module.Finite R N] [Module.Projective R N] {r : ℕ}
    (h : ∀ p, Module.rankAtStalk (R := R) N p = r) : finrank R N = r := by
  rw [← Ideal.finrank_fiber_eq_finrank (⊥ : Ideal R), Ideal.finrank_fiber_eq_rankAtStalk]
  exact h _

/-- The corank of the image of a larger submodule, on which the map is injective. -/
theorem finrank_quotient_map {R B P N : Type*} [CommRing R] [IsDomain R] [CommRing B] [Algebra R B]
    [AddCommGroup P] [Module B P] [Module R P] [IsScalarTower R B P] [AddCommGroup N] [Module B N]
    [Module R N] [IsScalarTower R B N] {K Γ : Submodule B P} {f : P →ₗ[B] N}
    (hf : ∀ p ∈ Γ, f p = 0 → p = 0) (hK : K ≤ Γ) [Module.Finite R (N ⧸ K.map f)] :
    finrank R (N ⧸ Γ.map f) =
      finrank R (N ⧸ K.map f) - finrank R (Γ ⧸ K.comap Γ.subtype) := by
  let g : Γ →ₗ[B] N ⧸ K.map f := (K.map f).mkQ ∘ₗ f ∘ₗ Γ.subtype
  have hg : LinearMap.ker g = K.comap Γ.subtype := by
    ext p
    refine ⟨fun hp => ?_, fun hp => (Submodule.Quotient.mk_eq_zero _).2 ⟨p, hp, rfl⟩⟩
    obtain ⟨q, hq, e⟩ := (Submodule.Quotient.mk_eq_zero _).1 hp
    have h0 := hf (q - p) (sub_mem (hK hq) p.2) ((map_sub _ _ _).trans (sub_eq_zero.2 e))
    exact Submodule.mem_comap.2 (show (p : P) ∈ K from sub_eq_zero.1 h0 ▸ hq)
  have hr : LinearMap.range g = (Γ.map f).map (K.map f).mkQ := by
    rw [LinearMap.range_comp, LinearMap.range_comp, Submodule.range_subtype]
  have e := (Submodule.quotientQuotientEquivQuotient _ _
    (Submodule.map_mono (f := f) hK)).restrictScalars R
  rw [← e.finrank_eq, Submodule.finrank_quotient, ← hr, ← hg,
    (g.quotKerEquivRange.restrictScalars R).finrank_eq]

/-- A quotient by a larger submodule is finite. -/
theorem finite_quotient_of_le {R B N : Type*} [CommRing R] [CommRing B] [Algebra R B]
    [AddCommGroup N] [Module B N] [Module R N] [IsScalarTower R B N] {K Γ : Submodule B N}
    (h : Module.Finite R (N ⧸ K)) (hK : K ≤ Γ) : Module.Finite R (N ⧸ Γ) :=
  let f : (N ⧸ K) →ₗ[R] N ⧸ Γ := (Submodule.factor hK).restrictScalars R
  Module.Finite.of_surjective f (Submodule.factor_surjective hK)

variable {R B N₀ N₁ : Type u} [CommRing R] [CommRing B] [Algebra R B] [AddCommGroup N₀]
  [Module B N₀] [Module R N₀] [IsScalarTower R B N₀] [AddCommGroup N₁] [Module B N₁] [Module R N₁]
  [IsScalarTower R B N₁] {J : Ideal B} {K Γ : Submodule B (N₀ × N₁)} {r : ℕ}

/-- Where a stage exists, both lattices times a power of the ideal lie in the agreeing pairs. -/
theorem exists_pow_smul_top_le_of_isStage (h : IsStage R J Γ K r) :
    ∃ N : ℕ, (J ^ N • ⊤ : Submodule B N₀) ≤ Γ.map (LinearMap.fst B N₀ N₁) ∧
      (J ^ N • ⊤ : Submodule B N₁) ≤ Γ.map (LinearMap.snd B N₀ N₁) :=
  let ⟨hle, _, _, N, h₀, h₁⟩ := h
  ⟨N, h₀.trans (Submodule.map_mono hle), h₁.trans (Submodule.map_mono hle)⟩

/-- Where a stage exists, both quotients by the agreeing pairs are finite. -/
theorem finite_quotient_of_isStage (h : IsStage R J Γ K r) :
    Module.Finite R (N₀ ⧸ Γ.map (LinearMap.fst B N₀ N₁)) ∧
      Module.Finite R (N₁ ⧸ Γ.map (LinearMap.snd B N₀ N₁)) :=
  let ⟨hle, ⟨h₀, _⟩, ⟨h₁, _⟩, _⟩ := h
  ⟨finite_quotient_of_le h₀ (Submodule.map_mono hle),
    finite_quotient_of_le h₁ (Submodule.map_mono hle)⟩

/-- Where a stage exists over an integral domain, both quotients by the agreeing pairs have one
rank, if each member of a pair determines the other. -/
theorem finrank_quotient_of_isStage [IsDomain R] (h₀ : ∀ p ∈ Γ, p.1 = 0 → p = 0)
    (h₁ : ∀ p ∈ Γ, p.2 = 0 → p = 0) (h : IsStage R J Γ K r) :
    finrank R (N₀ ⧸ Γ.map (LinearMap.fst B N₀ N₁)) =
      finrank R (N₁ ⧸ Γ.map (LinearMap.snd B N₀ N₁)) := by
  obtain ⟨hle, ⟨_, _, r₀⟩, ⟨_, _, r₁⟩, -⟩ := h
  rw [finrank_quotient_map h₀ hle, finrank_quotient_map h₁ hle, finrank_eq_of_rankAtStalk r₀,
    finrank_eq_of_rankAtStalk r₁]

end Stages

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (A : ChainPoint.{u, w} X (hopfGroup k H)) {L : Set (FactorisationOperation.Label A.operation)}
  {n n' : ChainNode A.operation} (h : ChainNode.AgreesOff n n' L)

include hH

/-- **The lattices are commensurable**: each of them times some power of the ideal of the points
lies in the agreeing pairs. -/
theorem exists_pow_smul_top_le_map_agreeing : ∃ N : ℕ,
    (A.graphsSumIdeal L ^ N • ⊤ : Submodule _ (A.SectionsOn L n)) ≤
        (A.agreeing h).map (LinearMap.fst _ _ _) ∧
      (A.graphsSumIdeal L ^ N • ⊤ : Submodule _ (A.SectionsOn L n')) ≤
        (A.agreeing h).map (LinearMap.snd _ _ _) :=
  let ⟨e, he⟩ := exists_isStage_agreeing hH A h
  exists_pow_smul_top_le_of_isStage (he e le_rfl).1

/-- The quotients of both lattices by the agreeing pairs are finite over the base. -/
theorem finite_quotient_map_agreeing :
    Module.Finite A.algebra (A.SectionsOn L n ⧸ (A.agreeing h).map (LinearMap.fst _ _ _)) ∧
      Module.Finite A.algebra (A.SectionsOn L n' ⧸ (A.agreeing h).map (LinearMap.snd _ _ _)) :=
  let ⟨e, he⟩ := exists_isStage_agreeing hH A h
  finite_quotient_of_isStage (he e le_rfl).1

/-- Over an integral base the agreeing pairs have one corank in both lattices. -/
theorem finrank_quotient_map_agreeing [IsDomain A.algebra] :
    finrank A.algebra (A.SectionsOn L n ⧸ (A.agreeing h).map (LinearMap.fst _ _ _)) =
      finrank A.algebra (A.SectionsOn L n' ⧸ (A.agreeing h).map (LinearMap.snd _ _ _)) :=
  let ⟨e, he⟩ := exists_isStage_agreeing hH A h
  let ⟨h₀, h₁⟩ := eq_zero_of_mem_agreeing hH A h
  finrank_quotient_of_isStage h₀ h₁ (he e le_rfl).1

set_option linter.unusedSectionVars false in
/-- **Independence of the sublattice**: an element of the relative determinant of the lattices is
any map between the top exterior powers of their quotients by any one common sublattice. -/
theorem bijective_atStage_agreeing
    (s : Stage A.algebra (A.graphsSumIdeal L) (A.agreeing h)) :
    Function.Bijective (atStage A.algebra (A.graphsSumIdeal L) (A.agreeing h) s) := by
  refine bijective_atStage ?_ ?_ ?_ s
  exacts [(eq_zero_of_mem_agreeing hH A h).1, (eq_zero_of_mem_agreeing hH A h).2,
    exists_stage_le_agreeing hH A h]

end LanglandsTheory.ChainSections

end
