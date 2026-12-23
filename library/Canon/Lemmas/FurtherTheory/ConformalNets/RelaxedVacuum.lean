/-
The relaxed morphisms between vacuum sectors.
-/
import Canon.Lemmas.FurtherNotions.ConformalNets.MiddleThird
import Canon.FieldTheoryResults.ConformalNets.ThreeCategory.Interchange

/-!
# Relaxed morphisms between vacuum sectors

A morphism of sectors with linearity relaxed around a defect point is known explicitly between
vacuum sectors: it is a morphism of vacuum sectors followed by one element of the third of the half
circle around that point.

## Main results

* `FurtherTheory.ConformalNets.isUpperRelaxedMap_vacuum_iff`: the upper defect point.
* `FurtherTheory.ConformalNets.isLowerRelaxedMap_vacuum_iff`: the lower defect point.
-/

open CategoryTheory ConformalNet
open FieldTheoryResults.ConformalNets FurtherNotions.ConformalNets

noncomputable section

namespace FurtherTheory.ConformalNets

variable (O : Operations) {X Y : DefectObj} (δ : X ⟶ Y)
  (T : (O.vacuum X.defect).sector.space →L[ℂ] (O.vacuum Y.defect).sector.space)

/-- **The morphisms of `CN^∼` between vacuum sectors.** For an isomorphism `δ` of defects the maps
`H₀(D) → H₀(D')` relaxed over `δ` around the upper point are the `b ∘ H₀(δ)`, each for exactly one
element `b` of the algebra of the middle third around that point, the interval `[1, 2]` of the
source. -/
theorem isUpperRelaxedMap_vacuum_iff :
    IsUpperRelaxedMap δ.iso (O.vacuum X.defect).sector (O.vacuum Y.defect).sector T ↔
      ∃! b, T = (O.vacuum Y.defect).sector.upper _ isUpper_middleThird b ∘L
        (O.vacuumFunctor.map δ).toCLM := by
  have h : SectorObj.lowerFunctor.map (O.vacuumFunctor.map δ) = δ :=
    (O.exists_vacuumHom δ).choose_spec.2.1
  let i := O.vacuumFunctor.mapIso (asIso δ)
  refine linear_lower_iff δ.iso ⟨O.standard _, O.vacuumIso _, O.isBimoduleUnitary_vacuumIso _⟩
    Y.src.isConformal Y.tgt.isConformal Y.defect.isDefect (U' := i.inv.toCLM)
    (congrArg SectorHom.toCLM i.inv_hom_id) (congrArg SectorHom.toCLM i.hom_inv_id) T fun x => ?_
  exact ((O.vacuumFunctor.map δ).comm_lower _ _ x).trans (congrArg (fun ε : X ⟶ Y =>
    (O.vacuum Y.defect).sector.lower _ _ (ε.iso.hom _ x) ∘L (O.vacuumFunctor.map δ).toCLM) h)

/-- **The morphisms of `CN_∼` between vacuum sectors.** For an isomorphism `δ` of defects the maps
`H₀(D) → H₀(D')` relaxed over `δ` around the lower point are the `b ∘ H₀(δ)`, each for exactly one
element `b` of the algebra of the middle third around that point, the interval `[4, 5]` of the
source. -/
theorem isLowerRelaxedMap_vacuum_iff :
    IsLowerRelaxedMap δ.iso (O.vacuum X.defect).sector (O.vacuum Y.defect).sector T ↔
      ∃! b, T = (O.vacuum Y.defect).sector.lower _ isLower_middleThird_reverse b ∘L
        (O.vacuumFunctor.map δ).toCLM := by
  have h : SectorObj.upperFunctor.map (O.vacuumFunctor.map δ) = δ :=
    (O.exists_vacuumHom δ).choose_spec.1
  let i := O.vacuumFunctor.mapIso (asIso δ)
  refine linear_upper_iff δ.iso ⟨O.standard _, O.vacuumIso _, O.isBimoduleUnitary_vacuumIso _⟩
    Y.src.isConformal Y.tgt.isConformal Y.defect.isDefect (U' := i.inv.toCLM)
    (congrArg SectorHom.toCLM i.inv_hom_id) (congrArg SectorHom.toCLM i.hom_inv_id) T fun x => ?_
  exact ((O.vacuumFunctor.map δ).comm_upper _ _ x).trans (congrArg (fun ε : X ⟶ Y =>
    (O.vacuum Y.defect).sector.upper _ _ (ε.iso.hom _ x) ∘L (O.vacuumFunctor.map δ).toCLM) h)

end FurtherTheory.ConformalNets

end
