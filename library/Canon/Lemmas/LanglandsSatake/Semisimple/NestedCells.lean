/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.InvariantAlong.SatakeAbelian
import Canon.Lemmas.LanglandsSatake.Semisimple.NonNestedCells
import Canon.Lemmas.LanglandsSatake.Semisimple.Transfer
import Canon.Lemmas.LanglandsStatement.Satake.BoundaryBound

/-!
# Extensions in the Satake category

A cell in the closure of another is below it in the dominance order, so extensions at a level of
`IC_m` by `IC_l` split when `l` and `m` are not comparable, as when they differ by no sum of
coroots, and so do extensions of such objects in the Satake category.

## Main results

* `LanglandsSatake.dominanceLE_of_schubertCell_subset`: nested cells are comparable.
* `LanglandsSatake.exists_retraction_of_not_comparable`: incomparable cocharacters at a level.
* `LanglandsSatake.exists_retraction_systems_of_not_comparable`: the same in the category.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits DerivedGeometry ClassicalLanglands
  LanglandsStatement

namespace LanglandsSatake

attribute [local instance] MatrixRealisation.smooth_latticeAmbient

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hG : HopfAlgebra.IsReductive k H)
  (P : HopfAlgebra.BorelTorus k H X) (ρ : MatrixRealisation k H)

include hG

/-- A cell in the closure of another is below it. -/
theorem dominanceLE_of_schubertCell_subset {N : ℕ} {l m : X →+ ℤ} (hl : P.IsDominant l)
    (hm : P.IsDominant m) (hbl : ρ.IsBounded N (P.loopPoint l))
    (hbm : ρ.IsBounded N (P.loopPoint m))
    (h : ρ.schubertCell P N l ⊆ closure (ρ.schubertCell P N m)) : P.DominanceLE l m := by
  obtain ⟨s, hs, hcov⟩ := ρ.exists_finset_schubertVariety_eq hG P hm
    ((ρ.schubertPoints_nonempty_iff P).2 hbm)
  obtain ⟨x, hx⟩ := (ρ.isIrreducible_schubertCell hG P hl hbl).nonempty
  obtain ⟨ν, hν, hxν⟩ :=
    Set.mem_iUnion₂.1 (hcov.subset ((ρ.closure_schubertCell hG P hm).subset (h hx)))
  obtain ⟨hνd, hνm⟩ := (hs ν).1 hν
  by_contra hlm
  exact Set.disjoint_left.1
    (ρ.disjoint_schubertCell hG P hl hνd fun e => hlm (e.symm ▸ hνm)) hx hxν

/-- **Extensions at a level between incomparable cocharacters split.** -/
theorem exists_retraction_of_not_comparable {N : ℕ} {l m : X →+ ℤ} (hl : P.IsDominant l)
    (hm : P.IsDominant m) (hlm : ¬ P.DominanceLE l m) (hml : ¬ P.DominanceLE m l)
    {A M B : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient N k))}
    {i : A ⟶ M} {q : M ⟶ B} {w : i ≫ q = 0} (hS : (ShortComplex.mk i q w).ShortExact)
    (hM : isQuasicoherentDModule (ρ.latticeAmbient N k) M)
    (hA : ρ.IsIntersectionCohomology P N l A) (hB : ρ.IsIntersectionCohomology P N m B) :
    ∃ r : M ⟶ A, i ≫ r = 𝟙 A :=
  exists_retraction_of_cells_not_nested hG P ρ hl hm
    (fun h => hlm (dominanceLE_of_schubertCell_subset hG P ρ hl hm hA.1 hB.1 h))
    (fun h => hml (dominanceLE_of_schubertCell_subset hG P ρ hm hl hB.1 hA.1 h)) hS hM hA hB

/-- **Extensions in the category between incomparable cocharacters split.** -/
theorem exists_retraction_systems_of_not_comparable
    {A E B : ρ.SatakeCategory P} {i : A ⟶ E} {q : E ⟶ B} {w : i ≫ q = 0}
    (hS : (ShortComplex.mk i q w).ShortExact) {l m : X →+ ℤ}
    (hl : P.IsDominant l) (hm : P.IsDominant m) (hlm : ¬ P.DominanceLE l m)
    (hml : ¬ P.DominanceLE m l) (hA : ρ.IsIntersectionCohomologySystem P l A)
    (hB : ρ.IsIntersectionCohomologySystem P m B) :
    ∃ r : E ⟶ A, i ≫ r = 𝟙 A :=
  exists_retraction_of_levels hG (fun hS' hM hA' hB' =>
    exists_retraction_of_not_comparable hG P ρ hl hm hlm hml hS' hM.1.1.1 hA' hB') hA hB hS

end LanglandsSatake

end
