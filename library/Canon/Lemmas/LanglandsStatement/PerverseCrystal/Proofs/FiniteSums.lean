import Canon.Lemmas.LanglandsTheory.Kashiwara.Proofs.ZeroValues
import Canon.Lemmas.LanglandsStatement.PerverseCrystal.GroundSimple
import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.LocusBounds

/-!
# Finite direct sums of crystals

Finite families of crystals have a direct sum.  Its values have no homology in a degree where those
of the summands have none, so bounds at smooth charts and supports pass to direct sums.

## Main results

* `LanglandsStatement.exists_isBilimit`: finite direct sums.
* `LanglandsStatement.hasChartBound_of_isBilimit`: bounds at smooth charts.
* `LanglandsStatement.mem_zeroCrystals_of_isBilimit`: supports.
-/

universe u w

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat DerivedGeometry SatakeTheory
open LanglandsTheory.Kashiwara (zeroCrystals)

noncomputable section

/-- There are no morphisms but zero to the image of an object if its identity is a sum of morphisms
through objects with this property. -/
theorem CategoryTheory.Preadditive.forall_eq_zero_of_sum_eq_id {D T : Type*} [Category* D]
    [Category* T] [Preadditive D] [Preadditive T] (E : D ⥤ T) [E.Additive] {J : Type*} [Fintype J]
    {N : D} {M : J → D} {p : ∀ j, N ⟶ M j} {i : ∀ j, M j ⟶ N} (h : ∑ j, p j ≫ i j = 𝟙 N) {U : T}
    (hM : ∀ j, ∀ g : U ⟶ E.obj (M j), g = 0) (g : U ⟶ E.obj N) : g = 0 := by
  rw [← Category.comp_id g, ← E.map_id, ← h, E.map_sum, Preadditive.comp_sum]
  exact Finset.sum_eq_zero fun j _ => by
    rw [E.map_comp, ← Category.assoc, hM j (g ≫ E.map (p j)), zero_comp]

namespace LanglandsStatement

/-- Finite families in a stable infinity-category have a direct sum. -/
theorem exists_isBilimit {C : SSet.{u}} {hC : IsStableCategory C} {J : Type w} [Finite J]
    (M : J → StableHomotopy hC) : ∃ b : Bicone M, Nonempty b.IsBilimit :=
  have : HasFiniteBiproducts (StableHomotopy hC) := hasFiniteBiproducts_hoFunctor hC
  ⟨biproduct.bicone M, ⟨biproduct.isBilimit M⟩⟩

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {P : ClassicalPrestack k} {J : Type w}
  [Finite J] {M : J → StableHomotopy (Prestack.isStableCategory_qcoh P.deRham)} {b : Bicone M}
  (hb : b.IsBilimit)

include hb

/-- The values of a direct sum have no homology where those of the summands have none. -/
theorem valueVanishes_of_isBilimit {y : (Prestack.dgPoints P.deRham : SSet.{u + 1}) _⦋0⦌} {n : ℤ}
    (hM : ∀ j, ValueVanishes P (M j).as.as y n) : ValueVanishes P b.pt.as.as y n := by
  have := Fintype.ofFinite J
  obtain ⟨R, hR⟩ := exists_algebraVertex_eq ((Prestack.dgPoints.algebra P.deRham).app _ y)
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map
    (hC := (SheafSuspensions.qcoh_stable_colimits P.deRham).1)
    (hD := FurtherNotions.PerfectModules.isStableCategory_moduleCategory R)
    (Prestack.preservesSmallColimits_value hR.symm)
  exact (valueVanishes_iff_stableValue hR.symm _ n).2 <|
    Preadditive.forall_eq_zero_of_sum_eq_id (stableValue hR.symm) (IsBilimit.total hb) fun j =>
      (valueVanishes_iff_stableValue hR.symm _ n).1 (hM j)

/-- Bounds at smooth charts pass to direct sums. -/
theorem hasChartBound_of_isBilimit {s : ℤ} (h : ∀ j, HasChartBound P s (M j).as.as) :
    HasChartBound P s b.pt.as.as :=
  fun d z hz n hn => valueVanishes_of_isBilimit hb fun j => h j d z hz n hn

/-- Supports pass to direct sums. -/
theorem mem_zeroCrystals_of_isBilimit {O : Set P.obj} (h : ∀ j, (M j).as.as ∈ zeroCrystals P O) :
    b.pt.as.as ∈ zeroCrystals P O :=
  LanglandsTheory.Kashiwara.mem_zeroCrystals_of_forall_homologyVanishes _ fun _ hy n =>
    valueVanishes_of_isBilimit hb fun j => homologyVanishes_of_mem_zeroCrystals (h j) hy n

end LanglandsStatement
