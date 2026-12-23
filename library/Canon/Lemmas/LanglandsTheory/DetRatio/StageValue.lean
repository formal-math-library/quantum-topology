import Canon.Lemmas.LanglandsSpectral.HK.RunLattices

/-!
# Elements of the relative determinant of a run at one stage

For a connected reductive group in characteristic zero an element of the relative determinant of a
run is determined by its map at any one stage of one rank, which may be any map of the top exterior
powers of the quotients.

## Main results

* `LanglandsTheory.exists_stageValueEquiv`, `LanglandsTheory.eq_of_family_apply_eq`
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra
open LanglandsStatement LanglandsStatement.RankedDet LanglandsStatement.ChainPoint LanglandsSpectral
open scoped ExteriorAlgebra

namespace LanglandsTheory

section Lattices

variable {R A N₀ N₁ : Type u} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup N₀] [Module A N₀]
  [Module R N₀] [IsScalarTower R A N₀] [AddCommGroup N₁] [Module A N₁] [Module R N₁]
  [IsScalarTower R A N₁] {J J' : Ideal A} {Γ : Submodule A (N₀ × N₁)} (hJ : ∃ a, J ^ a ≤ J')

/-- A relative determinant whose lattices hold stages is the module of the maps at one stage. -/
theorem exists_rankedEquiv (h₀ : ∀ p ∈ Γ, p.1 = 0 → p = 0) (h₁ : ∀ p ∈ Γ, p.2 = 0 → p = 0)
    (hdir : ∀ s t : Stage R J' Γ, ∃ u : Stage R J' Γ, u.1.1 ≤ s.1.1 ∧ u.1.1 ≤ t.1.1)
    (hcof : ∀ L : RelativeDet.CommonLattice R J Γ, ∃ s : Stage R J' Γ, s.1.1 ≤ L.pairs)
    (s : Stage R J' Γ) :
    ∃ e : relativeDetLine R J Γ ≃ₗ[R] (⋀[R]^s.1.2 (N₀ ⧸ s.1.1.map (LinearMap.fst A N₀ N₁)) →ₗ[R]
      ⋀[R]^s.1.2 (N₁ ⧸ s.1.1.map (LinearMap.snd A N₀ N₁))),
      ∀ ω, e ω = RelativeDet.ranked hJ ω.1 s :=
  ⟨(LinearEquiv.ofBijective _ (RelativeDet.bijective_toRanked hJ h₀ h₁ hdir hcof ⟨s⟩)).trans
    (LinearEquiv.ofBijective _ (bijective_atStage h₀ h₁ hdir s)), fun _ => rfl⟩

end Lattices

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (B : ChainPoint.{u, w} X (hopfGroup k H)) {D : RootSet B.operation}
  (s : Stage B.algebra (B.graphsSumIdeal D.labels) (B.agreeing D.agreesOff_before_after))

include hH in
/-- **The relative determinant of a run is the module of the maps at one stage.** -/
theorem exists_stageValueEquiv :
    ∃ e : B.RunDet D ≃ₗ[B.algebra]
      (⋀[B.algebra]^s.1.2
        (B.SectionsOn D.labels D.before ⧸ s.1.1.map (LinearMap.fst _ _ _)) →ₗ[B.algebra]
        ⋀[B.algebra]^s.1.2 (B.SectionsOn D.labels D.after ⧸ s.1.1.map (LinearMap.snd _ _ _))),
      ∀ ω, e ω = RunDet.family ω s :=
  exists_rankedEquiv (GraphUnion.exists_graphsUnionIdeal_pow_le B _)
    (eq_zero_of_mem_agreeing hH B _).1
    (eq_zero_of_mem_agreeing hH B _).2 (exists_stage_le_agreeing hH B _)
      (exists_stage_le_lattice hH B _)
    s

variable {B s} in
include hH in
/-- An element of the relative determinant of a run is determined by its map at one stage. -/
theorem eq_of_family_apply_eq {ω ω' : B.RunDet D} (h : RunDet.family ω s = RunDet.family ω' s) :
    ω = ω' := by
  obtain ⟨e, he⟩ := exists_stageValueEquiv hH B s
  exact e.injective ((he ω).trans (h.trans (he ω').symm))

end LanglandsTheory
