/-
The mixed Hodge structure of a smooth projective variety.
-/
import Canon.Lemmas.FurtherNotions.WeightFiltration.Hodge.Structure

/-!
# The Hodge structure of a smooth projective variety

On the cohomology of a smooth projective variety `S` the Hodge filtration of Deligne's mixed Hodge
structure is the classical one: `F^p` consists of the classes of the closed complex forms on `S`
whose types `(a, b)` have `a ≥ p`.

## Main definitions

* `FurtherNotions.WeightFiltration.constantTruncation S m`: the variety `S` in every level.

## Main results

* `FurtherNotions.WeightFiltration.hodge_mixedHodgeStructure_smooth`
-/

open AlgebraicTopology Module Module.Grassmannian

noncomputable section

namespace FurtherNotions.WeightFiltration

attribute [local instance] Grassmannian.classicalTopology

variable (S : SmoothProjectiveVariety)

/-- The smooth projective variety `S` in every level, with identity maps. -/
def constantTruncation (m : ℕ) : SmoothTruncation S.points m where
  obj _ := S
  face _ _ _ := id
  isRegular_face _ _ _ := isRegularPairMap_inclusion subset_rfl
  continuous_face _ _ _ := continuous_id
  face_face _ _ _ _ _ _ := rfl
  toBase _ := id
  isRegular_toBase _ := isRegularPairMap_inclusion subset_rfl
  continuous_toBase _ := continuous_id
  toBase_face _ _ _ _ := rfl

/-- The variety `S` in every level is a hypercovering of `S`. -/
theorem isHypercovering_constantTruncation (m : ℕ) : IsHypercovering (constantTruncation S m) where
  surjective_toBase _ := Function.surjective_id
  exists_face_eq _ _ y hy := ⟨y 0, fun i => hy.toBase_eq 0 i⟩

/-- The pull-back to the level `S` is injective. -/
theorem map_realisationMap_constantTruncation_injective (i : ℕ) : Function.Injective
    (singularCohomologyB.map ℝ ℝ i (constantTruncation S 1).realisationMap) := by
  let s : C(S.points, (constantTruncation S 1).Realisation) :=
    ⟨fun x => Quot.mk _ ⟨0, x, stdSimplex.vertex 0⟩,
      continuous_quot_mk.comp (continuous_sigmaMk.comp (continuous_id.prodMk continuous_const))⟩
  refine Function.LeftInverse.injective (g := singularCohomologyB.map ℝ ℝ i s) fun c => ?_
  rw [← LinearMap.comp_apply, ← singularCohomologyB.map_comp]
  exact LinearMap.congr_fun (singularCohomologyB.map_id _ _ _) c

/-- **The Hodge filtration of a smooth projective variety is the classical one**, by the types of
the closed complex forms. -/
theorem hodge_mixedHodgeStructure_smooth {i : ℕ}
    [FiniteDimensional ℚ (singularCohomologyB ℚ S.points ℚ i)] (p : ℤ) :
    (mixedHodgeStructure S.isZariskiClosed i).hodge p =
      ((formOperators (constantTruncation S 1)).hodgeFiltration i p).comap
        (complexFormsMap (constantTruncation S 1) i) := by
  have hX := isHypercovering_constantTruncation S (i + 2)
  rw [hodge_mixedHodgeStructure S.isZariskiClosed hX (Nat.lt_succ_self _)]
  exact comap_hodgeFiltration_eq (firstLevelsHom _ (Nat.le_add_left 1 (i + 1)))
    (complexFormsMap_bijective S.isZariskiClosed hX (Nat.lt_succ_self _)).2
    (complexFormsMap_injective (map_realisationMap_constantTruncation_injective S i)) p

end FurtherNotions.WeightFiltration
