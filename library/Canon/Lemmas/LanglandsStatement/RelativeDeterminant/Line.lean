import Canon.Lemmas.LanglandsStatement.RelativeDeterminant.SameQuotients
import Mathlib.LinearAlgebra.Contraction
import Mathlib.RingTheory.PicardGroup

/-!
# The relative determinant is a line

## Main results

* `LanglandsStatement.RelativeDet.invertible_relativeDetLine`
* `LanglandsStatement.RelativeDet.exists_isExtensionOf`
-/

noncomputable section

universe u

open scoped TensorProduct

namespace LanglandsStatement.RelativeDet

variable {R : Type u} [CommRing R] {A : Type u} [CommRing A] [Algebra R A] {N₀ N₁ : Type u}
  [AddCommGroup N₀] [Module A N₀] [Module R N₀] [IsScalarTower R A N₀] [AddCommGroup N₁]
  [Module A N₁] [Module R N₁] [IsScalarTower R A N₁] {J : Ideal A} {Γ : Submodule A (N₀ × N₁)}
  (h₀ : ∀ p ∈ Γ, p.1 = 0 → p = 0) (h₁ : ∀ p ∈ Γ, p.2 = 0 → p = 0)
  (hdir : ∀ L M : CommonLattice R J Γ, ∃ K : CommonLattice R J Γ,
    K.pairs ≤ L.pairs ∧ K.pairs ≤ M.pairs)

include h₀ h₁ hdir in
/-- **The relative determinant is a line.** -/
theorem invertible_relativeDetLine (L : CommonLattice R J Γ) :
    Module.Invertible R (relativeDetLine R J Γ) := by
  have := L.2.2.1.1
  have := L.2.2.1.2.1
  have := L.2.2.2.1
  have := L.2.2.2.2.1
  exact Module.Invertible.congr (dualTensorHomEquiv R _ _ ≪≫ₗ
    (LinearEquiv.ofBijective _ (bijective_valueAt h₀ h₁ hdir L)).symm)

variable {B : Type u} [CommRing B] [Algebra R B] {P₀ P₁ : Type u} [AddCommGroup P₀] [Module B P₀]
  [Module R P₀] [IsScalarTower R B P₀] [AddCommGroup P₁] [Module B P₁] [Module R P₁]
  [IsScalarTower R B P₁] {JB : Ideal B} {ΓB : Submodule B (P₀ × P₁)} {π₀ : P₀ →ₗ[R] N₀}
  {π₁ : P₁ →ₗ[R] N₁} (h₀' : ∀ p ∈ ΓB, p.1 = 0 → p = 0) (h₁' : ∀ p ∈ ΓB, p.2 = 0 → p = 0)
  (hdir' : ∀ L M : CommonLattice R JB ΓB, ∃ K : CommonLattice R JB ΓB,
    K.pairs ≤ L.pairs ∧ K.pairs ≤ M.pairs)
  (hπ : ∀ p ∈ ΓB, (π₀ p.1, π₁ p.2) ∈ Γ)
  (hpre : ∀ L : CommonLattice R J Γ, ∃ K : CommonLattice R JB ΓB, K.IsImage π₀ π₁ L ∧
    ∀ p ∈ ΓB, (π₀ p.1, π₁ p.2) ∈ L.pairs → p ∈ K.pairs)

/-- A semilinear map over the identity whose values span, between lines, is inverted by a linear
one. -/
theorem exists_equiv_of_span {X Y : Type u} [AddCommMonoid X] [Module R X] [AddCommMonoid Y]
    [Module R Y] [Module.Invertible R X] [Module.Invertible R Y] (p : Y →ₗ[R] X)
    (hp : Submodule.span R (Set.range p) = ⊤) : ∃ e : X ≃ₗ[R] Y, ∀ ω, p (e ω) = ω := by
  have hps : Function.Surjective p := by
    rw [← LinearMap.range_eq_top, ← hp, ← LinearMap.coe_range, Submodule.span_eq]
  let e := LinearEquiv.ofBijective p (Module.Invertible.bijective_of_surjective hps)
  exact ⟨e.symm, e.apply_symm_apply⟩

include h₀ h₁ hdir h₀' h₁' hpre in
/-- What is carried for one lattice that comes from the larger disc is carried for all. -/
theorem exists_carriesImages {K₀ : CommonLattice R JB ΓB} {L₀ : CommonLattice R J Γ}
    (hK₀ : K₀.IsImage π₀ π₁ L₀) (hK₀' : ∀ p ∈ ΓB, (π₀ p.1, π₁ p.2) ∈ L₀.pairs → p ∈ K₀.pairs)
    (L : CommonLattice R J Γ) : ∃ K : CommonLattice R JB ΓB, K.IsImage π₀ π₁ L ∧
      (∀ p ∈ ΓB, (π₀ p.1, π₁ p.2) ∈ L.pairs → p ∈ K.pairs) ∧ ∀ η ω, IsCompatible η →
        IsCompatible ω → CarriesImages π₀ π₁ η K₀ ω L₀ → CarriesImages π₀ π₁ η K ω L := by
  obtain ⟨K, hK, hK'⟩ := hpre L
  obtain ⟨M, hML, hM₀⟩ := hdir L L₀
  obtain ⟨T, hT, -⟩ := hpre M
  refine ⟨K, hK, hK', fun η ω hη hω h => ?_⟩
  rw [carriesImages_iff_of_le h₀' h₁' h₀ h₁ hη hω hK hT
    (fun p hp => hK' p (T.2.1 hp) (hML (hT.1 p hp))) hML]
  exact (carriesImages_iff_of_le h₀' h₁' h₀ h₁ hη hω hK₀ hT
    (fun p hp => hK₀' p (T.2.1 hp) (hM₀ (hT.1 p hp))) hM₀).1 h

include h₀ h₁ hdir h₀' h₁' hdir' hπ hpre in
/-- **The relative determinant of two lattices on a smaller disc is the one on a larger disc**, when
every common lattice on the smaller disc comes from one with the same quotients. -/
theorem exists_isExtensionOf (L₀ : CommonLattice R J Γ) :
    ∃ e : relativeDetLine R J Γ ≃ₗ[R] relativeDetLine R JB ΓB, IsExtensionOf π₀ π₁ e :=
  have := invertible_relativeDetLine h₀ h₁ hdir L₀
  (hpre L₀).elim fun K₀ hK₀ =>
  have := invertible_relativeDetLine h₀' h₁' hdir' K₀
  (exists_lineMap h₀' h₁' h₀ h₁ hdir' hdir hK₀.1).elim fun p hp =>
  (exists_equiv_of_span p hp.1).elim fun e he => ⟨e, isExtensionOf_iff.2 ⟨hπ, fun L =>
    (exists_carriesImages h₀ h₁ hdir h₀' h₁' hpre hK₀.1 hK₀.2 L).elim fun K hK => ⟨K, hK.1, hK.2.1,
      fun ω => hK.2.2 (e ω).1 ω.1 (e ω).2 ω.2 ((hp.2 _ _).2 (he ω).symm)⟩⟩⟩

end LanglandsStatement.RelativeDet
