import Canon.Lemmas.LanglandsSpectral.HK.RelativeDet.Line
import Canon.Lemmas.LanglandsSpectral.HK.RootLines.TopPowerHom
import Canon.Lemmas.LanglandsSpectral.HK.RunLattices
import Canon.Lemmas.LanglandsSpectral.HK.Segal.RatioMaps

/-!
# The relative determinant of a run is a line

For a connected reductive group in characteristic zero the relative determinant of a run is, at
any one stage, the module of maps between the top exterior powers of the two quotients, so it is
invertible.

## Main results

* `LanglandsSpectral.invertible_rankedDetLine`
* `LanglandsSpectral.invertible_runDet_chainPoint`
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra
open LanglandsStatement LanglandsStatement.RankedDet
open scoped ExteriorAlgebra

namespace LanglandsSpectral

/-- The relative determinant is invertible when its stages are directed and some exists. -/
theorem invertible_rankedDetLine {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
    {N₀ N₁ : Type u} [AddCommGroup N₀] [Module A N₀] [Module R N₀] [IsScalarTower R A N₀]
    [AddCommGroup N₁] [Module A N₁] [Module R N₁] [IsScalarTower R A N₁] {J : Ideal A}
    {Γ : Submodule A (N₀ × N₁)} (hΓ₀ : ∀ p ∈ Γ, p.1 = 0 → p = 0)
    (hΓ₁ : ∀ p ∈ Γ, p.2 = 0 → p = 0)
    (hdir : ∀ s t : Stage R J Γ, ∃ u : Stage R J Γ, u.1.1 ≤ s.1.1 ∧ u.1.1 ≤ t.1.1)
    (s : Stage R J Γ) : Module.Invertible R (rankedDetLine R J Γ) := by
  obtain ⟨⟨_, _, r₀⟩, ⟨_, _, r₁⟩, -⟩ := s.2.2
  have := invertible_topPower r₀
  have := invertible_topPower r₁
  have := invertible_linearMap (R := R)
    (M := ⋀[R]^s.1.2 (N₀ ⧸ s.1.1.map (LinearMap.fst A N₀ N₁)))
    (M' := ⋀[R]^s.1.2 (N₁ ⧸ s.1.1.map (LinearMap.snd A N₀ N₁)))
  exact Module.Invertible.congr
    (LinearEquiv.ofBijective _ (bijective_atStage hΓ₀ hΓ₁ hdir s)).symm

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

include hH in
/-- **The relative determinant of a run is invertible.** -/
theorem invertible_runDet_chainPoint (P : ChainPoint.{u, w} X (hopfGroup k H))
    (D : RootSet P.operation) :
    Module.Invertible P.algebra (P.RunDet D) :=
  invertible_detLine hH P D.agreesOff_before_after

end LanglandsSpectral
