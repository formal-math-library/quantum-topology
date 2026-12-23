/-
The fibres of the quantised quiver algebra over the big cell from its representations.
-/
import Canon.Lemmas.FurtherTheory.QuiverAzumaya.Azumaya
import Canon.Lemmas.FurtherTheory.QuiverAzumaya.CornerPoint
import Canon.Lemmas.FurtherTheory.QuiverAzumaya.FamilyHom
import Canon.Lemmas.FurtherTheory.QuiverAzumaya.Fibre
import Canon.Lemmas.FurtherTheory.QuiverAzumaya.FrobeniusInjective

/-!
# The fibres over the big cell

If the representations of the quantised quiver algebra over the big cell have dimension at least
`ℓ ^ (Σ_e d_s d_t)`, then it maps onto the matrices of this size over every point of the big cell.
-/

noncomputable section

namespace FurtherTheory.QuiverAzumaya

open QuantumGroup SourceTargetQuiver ShortProofs.QuiverFinite

variable {Q : SourceTargetQuiver.{0, 0}} [DecidableEq Q.I₀] [LinearOrder Q.I₁] [Fintype Q.I₁]
  {d : Q.I₀ → ℕ} {q : ℂˣ} {ℓ : ℕ} (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ) (hq : IsPrimitiveRoot (q : ℂ) ℓ)
  (hc : ∀ (z : FramedCoordinateRing ℂ Q d) (a : DetLocalizedQuantumQuiverAlgebra q Q d),
    frobeniusEmbedding Q d hℓ hℓ1 hq z * a = a * frobeniusEmbedding Q d hℓ hℓ1 hq z)

/-- **Large representations over the big cell give matrix algebras there.** -/
theorem hasMatrixFibres_of_hasLargeModules (h : HasLargeModules ℓ q Q d) :
    HasMatrixFibres hℓ hℓ1 hq hc := by
  let := (frobeniusEmbedding Q d hℓ hℓ1 hq).toRingHom.toAlgebra' hc
  intro x hx
  obtain ⟨a, ha⟩ := exists_span_frobeniusEmbedding hℓ hℓ1 hq hc
  have : IsScalarTower ℂ (FramedCoordinateRing ℂ Q d) (DetLocalizedQuantumQuiverAlgebra q Q d) :=
    .of_algebraMap_eq fun c => ((frobeniusEmbedding Q d hℓ hℓ1 hq).commutes c).symm
  have : FaithfulSMul (FramedCoordinateRing ℂ Q d) (DetLocalizedQuantumQuiverAlgebra q Q d) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (frobeniusEmbedding_injective hℓ hℓ1 hq)
  refine (hasMatrixPoint_iff_forall_le ha (card_exponents ℓ) x).2 fun r ρ hr hρ => ?_
  have : NeZero r := ⟨hr⟩
  let π := (Matrix.toLinAlgEquiv' (R := ℂ) (n := Fin r)).toAlgHom.comp ρ
  have hπ : ∀ z, π (frobeniusEmbedding Q d hℓ hℓ1 hq z) = algebraMap ℂ _ (x z) := fun z =>
    (congrArg Matrix.toLinAlgEquiv' (hρ z)).trans (Matrix.toLinAlgEquiv'.commutes (x z))
  simpa using h.le_finrank π fun v => (hasCorners_momentMap_iff hℓ hℓ1 hq hπ v).2 (hx v)

end FurtherTheory.QuiverAzumaya

end
