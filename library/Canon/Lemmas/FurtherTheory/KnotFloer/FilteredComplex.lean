/-
Two ways to say that a property holds of the knot complex of a diagram.
-/
import Canon.KnotFloer.MappingConeHomology
import Canon.Lemmas.FurtherTheory.KnotFloer.KnotComplexLaws
import Canon.Lemmas.FurtherTheory.KnotFloer.Triples

/-!
# Properties of the knot complex, asked of knot complexes

That the complex of a generic path is a knot complex with a property may be said of knot complexes
instead: one of them is that of the path, and every one that is has the property.  The proofs of the
surgery formulas use the second form.

## Main results

* `FurtherTheory.holdsForKnotComplex_iff`: the two forms agree.
-/

open KnotFloer

namespace FurtherTheory

/-- A property holds of the knot complex exactly when `D` and `z` are a diagram of `K` and, for a
generic path, some knot complex is `CFK^∞(K)` and every one that is has the property. -/
theorem holdsForKnotComplex_iff {K D z P} : KnotFloer.HoldsForKnotComplex K D z P ↔
    IsSecondBasepoint K D z ∧ SurgeryFormula.HoldsForKnotComplex K D z P := by
  refine and_congr_right fun _ => ?_
  constructor <;> rintro ⟨U, hU, hc, S, hS, hd, hP⟩ <;>
    refine ⟨U, hU, hc, S, hS, hd, fun J hJS => ?_⟩
  · obtain ⟨⟨M, A, h⟩, hJ⟩ := hP J hJS
    obtain ⟨C, rfl, hC, -⟩ := hJ M A h
    obtain ⟨rfl, hδ⟩ := (SurgeryCone.hasTriples_iff J.2.1 h C).1 hC
    refine ⟨⟨C, _, _, hδ ▸ h⟩, ?_⟩
    rintro C ⟨pieces, filtration, h⟩
    obtain rfl := funext h.piece_eq
    obtain rfl := funext h.level_eq
    have h' := h.differential_eq ▸ h
    obtain ⟨C', hM, hC, hP⟩ := hJ _ _ h'
    obtain ⟨hA, hδ⟩ := (SurgeryCone.hasTriples_iff J.2.1 h' C').1 hC
    have hδ' := hδ.trans h.differential_eq.symm
    obtain rfl : C' = C := by
      cases C; cases C'; cases hM; cases hA; cases hδ'; rfl
    exact hP
  · obtain ⟨⟨C₀, pieces, filtration, h₀⟩, hJ⟩ := hP J hJS
    obtain rfl := funext h₀.piece_eq
    obtain rfl := funext h₀.level_eq
    refine ⟨⟨_, _, h₀.differential_eq ▸ h₀⟩, fun M A h => ?_⟩
    obtain ⟨C, rfl, hA, hδ⟩ := SurgeryCone.exists_knotComplex_of_isKnotFilteredComplex h₀ h
    exact ⟨C, rfl, (SurgeryCone.hasTriples_iff J.2.1 h C).2 ⟨hA, hδ⟩, hJ C ⟨_, _, hA ▸ hδ ▸ h⟩⟩

end FurtherTheory
