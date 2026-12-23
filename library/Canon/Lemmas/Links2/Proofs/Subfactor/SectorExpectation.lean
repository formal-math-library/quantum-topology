/-
The conditional expectation of an algebraic model of a subfactor is the official one.
-/
import Canon.Lemmas.Links2.Proofs.Subfactor.TraceExpectation
import Canon.Lemmas.Subfactor.SectorModel.Basis
import Canon.Lemmas.Subfactor.TowerOfTracialData

/-!
# The conditional expectation of an algebraic model of a subfactor

An algebraic model of the subfactor of a fusion category gives a von Neumann algebra on the
Hilbert space of its trace and a smaller one. The map `Subfactor.SectorModel.expN` between them is
the official conditional expectation that preserves the trace.

## Main results

* `Published2.Links.SectorExpectation.isTraceExpectation_iff_expN`
-/

open CategoryTheory Subfactor

universe w v₁ u₁ v v'

namespace Published2.Links.SectorExpectation

variable {D : Type u₁} [Category.{v₁} D] [Preadditive D] [Linear ℂ D] [MonoidalCategory D]
  {a : D} [MonObj a] {dim : D → ℝ} (S : SectorModel.{v₁, u₁, v, v'} D a dim)
  {K : Type w} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  (T : TracialData K) (π : S.R₀ ≃⋆ₐ[ℂ] T.alg)

/-- **The conditional expectation onto the small von Neumann algebra of an algebraic model of a
subfactor is the official one**: a map is a trace-preserving conditional expectation of the von
Neumann algebra of the tracial data onto the small one exactly when it agrees there with
`Subfactor.SectorModel.expN`. -/
theorem isTraceExpectation_iff_expN {E : (T.Space →L[ℂ] T.Space) → (T.Space →L[ℂ] T.Space)} :
    IsTraceExpectation T.vecTr (S.vnN T π).toStarSubalgebra T.vnAlg.toStarSubalgebra E ↔
      Set.EqOn E (S.expN T π) T.vnAlg :=
  TraceExpectation.isTraceExpectation_iff_traceExpectation (tr := T.vecTr) T.isTrace_vnAlg
    (TracialData.subAlg_le_vnAlg _)

end Published2.Links.SectorExpectation
