import Canon.Lemmas.LanglandsStatement.PerverseCrystal.AffineTStructure
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.CrystalMaps
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.LineSimple

/-!
# Simple perverse crystals on the line

A perverse crystal on the line is one whose module has homology in degree `-1` alone.  The delta
crystal and `O[-1]` are of this kind, and both are simple.

## Main results

* `LanglandsStatement.isSimplePerverse_of_values`: the delta crystal of the line is simple.
* `LanglandsStatement.isSimplePerverse_freeSheaf`: so is `O[-1]`.
-/

universe u

open CategoryTheory Limits Pretriangulated Simplicial Opposite SSet InfinityCat SatakeTheory

noncomputable section

namespace LanglandsStatement

open DerivedGeometry ClassicalPrestack Prestack

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {n : ℕ}

/-- A map that is not zero from a crystal on the line with homology in degree `-1` alone to a
coconnective crystal is not zero on the values. -/
theorem crystalModule_map_ne_zero
    {F Y : (QCoh (affineSpacePrestack k 1).deRham : SSet.{u + 1}) _⦋0⦌}
    (h : ∀ m, ValueVanishes _ F (affineSpaceChart k 1) m ↔ m ≠ -1)
    (hY : Y ∈ perverseCoconnective (affineSpacePrestack k 1))
    {q : (stableObj _ F : StableCrystals k 1) ⟶ stableObj _ Y} (hq : q ≠ 0) :
    (crystalModule k 1).map q ≠ 0 := by
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map
    (hC := (SheafSuspensions.qcoh_stable_colimits (affineSpacePrestack k 1).deRham).1)
    (hD := FurtherNotions.PerfectModules.isStableCategory_moduleCategory (polynomialDGAlgebra k 1))
    (preservesSmallColimits_affineSpaceValue k 1)
  exact fun h' => hq (hom_ext_of_chart (a := -1) (fun m hm => (h m).2 (by omega))
    (fun l hl => mem_perverseCoconnective_line_iff.1 hY l (by omega))
    (h'.trans ((crystalModule k 1).map_zero _ _).symm))

/-- A crystal on the line with homology in degree `-1` alone is a simple perverse crystal if its
maps to coconnective crystals are injective on the homology of the values or zero on the values. -/
theorem isSimplePerverse_of_injective
    {F : (QCoh (affineSpacePrestack k 1).deRham : SSet.{u + 1}) _⦋0⦌}
    (h : ∀ m, ValueVanishes _ F (affineSpaceChart k 1) m ↔ m ≠ -1)
    (hinj : ∀ Y ∈ perverseCoconnective (affineSpacePrestack k 1),
      ∀ q : (stableObj _ F : StableCrystals k 1) ⟶ stableObj _ Y, (crystalModule k 1).map q ≠ 0 →
        ∀ g : (stableUnit (polynomialDGAlgebra k 1))⟦(-1 : ℤ)⟧ ⟶ _,
          g ≫ (crystalModule k 1).map q = 0 → g = 0) :
    IsSimplePerverse (affineSpacePrestack k 1) F := by
  have hF := isPerverse_affineSpace_iff (n := 1).2 fun m => (h m).2
  refine isSimpleIn_coconnectiveHeart _ _ (preservesSmallColimits_affineSpaceValue k 1)
    (stableUnit (polynomialDGAlgebra k 1)) coconnectiveAt_line_iff hF ?_ fun m hm q hq =>
      hinj m hm q (crystalModule_map_ne_zero h hm hq)
  by_contra! h'
  exact (h (-1)).1 ((valueVanishes_affineSpaceChart_iff F (-1)).2 h') rfl

/-- **The delta crystal of the line is a simple perverse crystal.** -/
theorem isSimplePerverse_of_values
    {F : (QCoh (affineSpacePrestack k 1).deRham : SSet.{u + 1}) _⦋0⦌}
    (h₁ : ∀ y, Ideal.span (Set.range fun i => affineSpaceCoordinate i (classicalPointAt y)) = ⊤ →
      ∀ m a, ((tupleOf (sectionValue _ F y)).obj a).toDGModule.HomologyVanishes m)
    (h₂ : ∀ y, (∀ i, affineSpaceCoordinate i (classicalPointAt y) = 0) →
      Nonempty (hoObj ((underlyingEvaluation _ y).app _ F) ≅
        hoObj ((underlyingEvaluation _ y).app _ (structureSheaf _))))
    (h₃ : ∀ m, ValueVanishes _ F (affineSpaceChart k 1) m ↔ m ≠ -1) :
    IsSimplePerverse (affineSpacePrestack k 1) F :=
  isSimplePerverse_of_injective h₃ fun _ hY _ hq _ hg => eq_zero_of_values h₁ h₂ h₃ hY hq hg

/-- **The shift `O[-1]` of the structure crystal of the line is a simple perverse crystal.** -/
theorem isSimplePerverse_freeSheaf :
    IsSimplePerverse (affineSpacePrestack k 1)
      (freeSheaf (affineSpacePrestack k 1).deRham (-1)) := by
  have hc := (LanglandsTheory.isChart_affineSpaceChart (k := k) 1).1
  have := hc.isDomain
  obtain ⟨i⟩ := nonempty_unit_iso_freeSheaf k 1 (-1)
  exact isSimplePerverse_of_injective (homologyVanishes_freeSheaf_iff _ (-1) hc.discrete)
    fun _ _ _ hq _ hg => eq_zero_of_unit_iso i hq hg

end LanglandsStatement
