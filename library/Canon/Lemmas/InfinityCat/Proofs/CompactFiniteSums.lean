import Canon.InfinityFoundations.StableHomotopyCategory
import Canon.Lemmas.InfinityCat.LeftClasses.Compact
import Canon.Lemmas.InfinityCat.LeftClasses.TriangulatedInputs
import Canon.Lemmas.InfinityCat.Proofs.StableGeneration

/-!
# Compact objects of a stable infinity-category with coproducts

In a cocomplete stable quasicategory whose homotopy category is triangulated an object is compact
exactly when, in the homotopy category, every map from it to a coproduct factors through finitely
many summands.  No generators are needed: every object of a triangulated category lifts along
morphisms.

See more: Lurie, *Higher algebra*, Proposition 1.4.4.1.

## Main results

* `InfinityCat.isCardinalCompact_iff_factorsFiniteSums_of_isCocomplete`: the statement.
-/

universe w u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated SSet Simplicial
  CategoryTheory.Triangulated.CompactThick

namespace InfinityCat

variable {C : SSet.{u}} [UnivLE.{w, u}] [Small.{w} (ULift.{u} ℕ)] [HasShift (hoFunctor.obj C) ℤ]
  [HasZeroObject (hoFunctor.obj C)] [Preadditive (hoFunctor.obj C)]
  [∀ n : ℤ, (shiftFunctor (hoFunctor.obj C) n).Additive] [Pretriangulated (hoFunctor.obj C)]

/-- In a cocomplete stable quasicategory with triangulated homotopy category, compactness is
compactness in the homotopy category. -/
theorem isCardinalCompact_iff_factorsFiniteSums_of_isCocomplete (hC : IsStableCategory C)
    (hcoc : SSet.IsCocomplete.{w} C) (x : C _⦋0⦌) :
    SSet.IsCardinalCompact.{w} Cardinal.aleph0 x ↔
      factorsFiniteSums.{w} (hoFunctor.obj C) (hoObj x) := by
  have := hC.quasicategory
  let : Preadditive ((truncation 2).obj C).HomotopyCategory :=
    inferInstanceAs (Preadditive (hoFunctor.obj C))
  have : HasZeroObject ((truncation 2).obj C).HomotopyCategory :=
    inferInstanceAs (HasZeroObject (hoFunctor.obj C))
  refine ⟨fun hx => StableGeneration.factorsFiniteSums_of_isCardinalCompact hcoc hx, fun hx => ?_⟩
  refine isCardinalCompact_aleph0_of_meetsFinitely hC hcoc
    (LeftClass.meetsFinitely_of_factorsFiniteSums (D := ((truncation 2).obj C).HomotopyCategory) hx)
    ?_
  exact LeftClass.liftsAlong_of_isEquivalence (D := hoFunctor.obj C) (T := hoFunctor.obj C)
    (𝟭 (hoFunctor.obj C)) (hoObj x)

end InfinityCat
