/-
Multiples of isomorphisms of sectors.
-/
import Canon.FieldTheoryResults.ConformalNets.VacuumFusion
import Canon.Lemmas.FieldTheoryResults.ConformalNets.TrivialOperations

/-!
# Multiples of isomorphisms of sectors

An isomorphism of nonzero sectors differs from its other multiples. The fusion of the vacuum sectors
of the trivial net is not zero.

## Main results

* `FurtherNotions.ConformalNets.eq_one_of_smulHom_eq`: a nonzero isomorphism differs from its multiples.
* `FurtherNotions.ConformalNets.exists_ne_zero_fusedVacuum`: a fused vacuum sector that is not zero.
-/

open CategoryTheory ConformalNet VonNeumannAlgebra FieldTheoryResults.ConformalNets
open TrivialOperations (smulHom)

noncomputable section

namespace FurtherNotions.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

/-- An isomorphism of sectors and a multiple of it agree only for the factor `1`. -/
theorem eq_one_of_smulHom_eq {X Y : SectorObj} (e : X ≅ Y) (hY : ∃ v : Y.sector.sector.space, v ≠ 0)
    {z : ℂ} (h : smulHom z e.hom = e.hom) : z = 1 := by
  obtain ⟨v, hv⟩ := hY
  have h1 := DFunLike.congr_fun (congrArg SectorHom.toCLM h) (SectorHom.toCLM e.inv v)
  have h2 : z • v = v := by
    have h3 := Operations.toCLM_hom_inv e v
    exact ((congrArg (z • ·) h3).symm.trans h1).trans h3
  exact sub_eq_zero.1 ((smul_eq_zero.1 (by rw [sub_smul, one_smul, h2, sub_self] :
    (z - 1) • v = 0)).resolve_right hv)

/-- At the trivial net the vacuum sector of a fused defect is nonzero. -/
theorem exists_ne_zero_fusedVacuum {O : Operations} (Ω : VacuumFusion O) :
    ∃ v : (O.vacuum (O.comp Line.defect Line.defect)).sector.space, v ≠ 0 := by
  obtain ⟨v, hv⟩ := TrivialOperations.exists_ne_zero_whiskerRight O
  obtain ⟨W, -⟩ := (Ω.isPositiveUnitary Line.defect Line.defect).2.1
  exact ⟨W v, fun h => hv (W.injective (h.trans (map_zero W).symm))⟩

end FurtherNotions.ConformalNets

end
