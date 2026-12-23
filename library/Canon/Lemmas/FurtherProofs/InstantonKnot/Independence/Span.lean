/-
The summands of sutured instanton homology span it.
-/
import Canon.Lemmas.GaugeAnalysis.KnotSummands
import Canon.Lemmas.FurtherProofs.InstantonKnot.Independence.Official

/-!
# The summands of instanton knot homology span it

The operator of a connected surface on which the bundle is odd has only even integers as
eigenvalues.  So the summands of instanton knot homology span it when the bundle is odd on the
capped Seifert surface.  By the independence of the closure they always do.

## Main results

* `InstantonKnot.Marked.topEigenspace_le_iSup`: odd surfaces.
* `InstantonKnot.suturedHomology_le_iSup_khi`: all data, if one span.
-/

open scoped Manifold ContDiff
open Set Module InstantonFloer.Admissible
open FurtherProofs.PropertyP (IsCircleMap)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {L : Laws}

/-- The summands for the grading by an odd connected surface span the top summand. -/
theorem Marked.topEigenspace_le_iSup (L : Laws) {A : Marked} {g : ℕ}
    (hg : IsOddSurface A.curve A.grading g) {a : FloerData A.orientation A.curve}
    (d : OrientationData a) (n : ℤ) :
    topEigenspace (d.muOfMap A.surface) d.muPoint n ≤
      ⨆ i : ℤ, doubledEigenPart (topEigenspace (d.muOfMap A.surface) d.muPoint n)
          (d.muOfMap A.grading) i := by
  have := finiteDimensional_homology d
  have hs : IsCircleMap A.surface := ⟨A.contMDiff_surface, A.norm_surface⟩
  have hS : ∀ x ∈ topEigenspace (d.muOfMap A.surface) d.muPoint n,
      d.muOfMap A.grading x ∈ topEigenspace (d.muOfMap A.surface) d.muPoint n := fun x hx =>
    ⟨End.mapsTo_maxGenEigenspace_of_comm (L.commute_mu d hs hg.toIsCircleMap) _ hx.1,
      End.mapsTo_maxGenEigenspace_of_comm (L.commute_muPoint d hg.toIsCircleMap).symm _ hx.2⟩
  refine (Submodule.eq_iSup_inf_genEigenspace ⊤ hS
    (End.iSup_maxGenEigenspace_eq_top (d.muOfMap A.grading))).le.trans (iSup_le fun z => ?_)
  by_cases h : End.maxGenEigenspace (d.muOfMap A.grading) z ⊓ End.maxGenEigenspace d.muPoint 2 = ⊥
  · refine (le_inf inf_le_right (inf_le_left.trans inf_le_right)).trans (h.le.trans bot_le)
  · obtain ⟨k, -, rfl⟩ := L.exists_eq_two_mul hg d h
    exact le_iSup (fun i : ℤ => doubledEigenPart (topEigenspace (d.muOfMap A.surface) d.muPoint n)
      (d.muOfMap A.grading) i) k

/-- The dimension of a sum of independent subspaces is determined by the subspaces. -/
theorem finrank_iSup_eq {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {p : ℤ → Submodule ℂ V} {q : ℤ → Submodule ℂ W} (hp : iSupIndep p) (hq : iSupIndep q)
    (e : ∀ i, Nonempty (↥(p i) ≃ₗ[ℂ] ↥(q i))) :
    Module.finrank ℂ ↥(⨆ i, p i) = Module.finrank ℂ ↥(⨆ i, q i) := by
  rw [Submodule.iSup_eq_range_dfinsupp_lsum, Submodule.iSup_eq_range_dfinsupp_lsum,
    ← (LinearEquiv.ofInjective _ hp.dfinsupp_lsum_injective).finrank_eq,
    ← (LinearEquiv.ofInjective _ hq.dfinsupp_lsum_injective).finrank_eq]
  exact (DFinsupp.mapRange.linearEquiv fun i => (e i).some).finrank_eq

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- **The summands span instanton knot homology** for all data if they do for one, since the groups
and the summands do not depend on the data. -/
theorem suturedHomology_le_iSup_khi {D D' : KnotData K}
    (e : ∀ i, Nonempty (↥(D.khi i) ≃ₗ[ℂ] ↥(D'.khi i)))
    (e' : Nonempty (↥D.knotHomology ≃ₗ[ℂ] ↥D'.knotHomology))
    [FiniteDimensional ℂ ↥D.knotHomology]
    (h : D'.knotHomology ≤ ⨆ i, D'.khi i) :
    D.knotHomology ≤ ⨆ i, D.khi i := by
  have h' := finrank_iSup_eq (GaugeAnalysis.iSupIndep_khi D) (GaugeAnalysis.iSupIndep_khi D') e
  exact (Submodule.eq_of_le_of_finrank_eq (GaugeAnalysis.iSup_khi_le D) (h'.trans
    ((LinearEquiv.ofEq _ _ (le_antisymm (GaugeAnalysis.iSup_khi_le D') h)).finrank_eq.trans
      e'.some.finrank_eq.symm))).ge

end FurtherProofs.InstantonKnot
