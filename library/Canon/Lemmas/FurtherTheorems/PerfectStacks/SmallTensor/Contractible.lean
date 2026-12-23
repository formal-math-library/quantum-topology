import Canon.Lemmas.InfinityCat.ContractibleCompactlyGenerated
import Canon.Lemmas.InfinityCat.InitialValuedSections
import Canon.Lemmas.InfinityCat.ZeroStableCategory
import Canon.Lemmas.FurtherTheorems.PerfectStacks.SmallTensor.Objects

/-!
# The zero stable infinity-category

A contractible infinity-category is stable, idempotent complete and equivalent to a point, however
many objects it has.

## Main results

* `FurtherTheorems.PerfectStacks.isSmallStable_of_contractible`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat

namespace FurtherTheorems.PerfectStacks

/-- A map to the point is a trivial fibration if the map to the unit is one. -/
theorem trivialFibrations_stdSimplex_zero {C : SSet.{u}} (hC : trivialFibrations (toUnit C)) :
    trivialFibrations (stdSimplex.isTerminalObj₀.from C) := fun A B i hi => by
  have := hC i hi
  refine ⟨fun {f g} _ => ?_⟩
  have sq' : CommSq f i (toUnit _) (toUnit B) := ⟨toUnit_unique _ _⟩
  exact ⟨⟨⟨sq'.lift, sq'.fac_left, stdSimplex.isTerminalObj₀.hom_ext _ _⟩⟩⟩

/-- **A contractible infinity-category is an object of `st`.** -/
theorem isSmallStable_of_contractible {C : SSet.{u}} (hC : trivialFibrations (toUnit C))
    (x : C _⦋0⦌) : IsSmallStable.{w} C := by
  have h : trivialFibrations (toUnit (Δ[0] : SSet.{u})) := by
    have : IsIso (toUnit (Δ[0] : SSet.{u})) :=
      ⟨⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _,
        toUnit_unique _ _⟩⟩
    exact MorphismProperty.rlp_of_isIso _ _
  have := ChainColimit.quasicategory_stdSimplex.{u} 0
  have := (isCompactlyGenerated_of_contractible.{u} hC x).1
  refine IsSmallStable.of_isEquivalence (X := Δ[0]) (F := SSet.const x)
    ⟨isStableCategory_of_isTerminal stdSimplex.isTerminalObj₀, fun p => ?_, Δ[0],
      fun _ => Countable.toSmall _, 𝟙 _, isEquivalence_of_isIso _⟩
    (isEquivalence_of_contractible (trivialFibrations_stdSimplex_zero h)
      (trivialFibrations_stdSimplex_zero hC) (stdSimplex.obj₀Equiv.symm 0) _)
  exact (isCompactlyGenerated_of_contractible.{u} h (stdSimplex.obj₀Equiv.symm 0)).2.1 idemShape
    (fun _ => inferInstance) p

end FurtherTheorems.PerfectStacks
