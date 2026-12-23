/-
Colour coordinates of the chains of a diagram.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.IntegralSplittingResolution
import Canon.LinkPoly.FoamEvaluation.Complex

/-!
# Colour coordinates of chains

The classes of a resolution of a diagram are vectors on its colourings, over the rational
functions of the roots, and the map of a foam multiplies them by its colour matrix.  So a chain
has a coefficient at each coloured resolution, and the differential is read entry by entry.

## Main definitions

* `FloerLinks.RootValue.stateVector`: the vector of a class.
* `FloerLinks.RootValue.chainCoefficient`: the coefficient of a chain at a coloured resolution.

## Main results

* `FloerLinks.RootValue.stateVector_foamMap`: foams act by their colour matrices.
* `FloerLinks.RootValue.chainCoefficient_differential`: when a coefficient vanishes on
  boundaries.
* `FloerLinks.RootValue.differential_single_eq_zero`: when a class at one resolution is a cycle.
-/

namespace FloerLinks.RootValue

open GlFoam GlFoam.FoamBetween

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable (N : ℕ) (D : DrawnDiagram)

/-- The vector on the colourings of a class of a resolution. -/
noncomputable def stateVector (r : D.State) :
    StateSpace N ℤ (D.resolution r) →ₗ[SymPoly N ℤ] ColourFunction N (D.resolution r) :=
  (colourLattice N (D.resolution r)).subtype.comp
    (D.hasIntegralSplitting_resolution N r).covectorsSeparate.equiv.symm.toLinearMap

variable {N D} {r : D.State}

/-- The vector of the class of a vector is that vector. -/
theorem stateVector_classOfVector (x : colourLattice N (D.resolution r)) :
    stateVector N D r (classOfVector N _ x) = x.1 :=
  congrArg Subtype.val
    ((D.hasIntegralSplitting_resolution N r).covectorsSeparate.equiv.symm_apply_apply x)

/-- The vector of the class of a foam is its colour vector. -/
theorem stateVector_foamClass (F : FoamBetween PlaneWeb.empty (D.resolution r)) :
    stateVector N D r (StateSpace.foamClass N ℤ F) = colourVector N F := by
  rw [← classOfVector_colourVector, stateVector_classOfVector]

/-- A class is determined by its vector. -/
theorem stateVector_injective : Function.Injective (stateVector N D r) :=
  Subtype.val_injective.comp
    (D.hasIntegralSplitting_resolution N r).covectorsSeparate.equiv.symm.injective

/-- Every vector of the lattice is that of a class. -/
theorem exists_stateVector_eq {x : ColourFunction N (D.resolution r)}
    (hx : x ∈ colourLattice N (D.resolution r)) : ∃ v, stateVector N D r v = x :=
  ⟨classOfVector N _ ⟨x, hx⟩, stateVector_classOfVector _⟩

/-- A foam multiplies vectors by its colour matrix. -/
theorem stateVector_foamMap {E : DrawnDiagram} {r' : E.State}
    (W : FoamBetween (D.resolution r) (E.resolution r')) (v : StateSpace N ℤ (D.resolution r)) :
    stateVector N E r' (StateSpace.foamMap N ℤ W v) =
      Matrix.vecMul (stateVector N D r v) (colourMatrix N W) := by
  obtain ⟨x, rfl⟩ := classOfVector_surjective v
  rw [← StateSpace.matrixMap_colourMatrix
      (D.hasIntegralSplitting_resolution N r).covectorsSeparate W,
    StateSpace.matrixMap_classOfVector, stateVector_classOfVector, stateVector_classOfVector]

/-- The coefficient of a chain at a colouring of one resolution. -/
noncomputable def chainCoefficient (r : D.State) {i : ℤ} (h : D.stateDegree r = i)
    (γ : Fin (D.resolution r).numEdges → Finset (Fin N)) :
    D.Chain N ℤ i →ₗ[SymPoly N ℤ] FractionRing (MvPolynomial (Fin N) ℤ) where
  toFun x := stateVector N D r (x ⟨r, h⟩) γ
  map_add' x y := congrFun (map_add (stateVector N D r) (x ⟨r, h⟩) (y ⟨r, h⟩)) γ
  map_smul' a x := congrFun (map_smul (stateVector N D r) a (x ⟨r, h⟩)) γ

/-- The coefficient is an entry of the vector at the resolution. -/
theorem chainCoefficient_apply {i : ℤ} (h : D.stateDegree r = i)
    (γ : Fin (D.resolution r).numEdges → Finset (Fin N)) (x : D.Chain N ℤ i) :
    chainCoefficient r h γ x = stateVector N D r (x ⟨r, h⟩) γ :=
  rfl

/-- A coefficient at a colouring that no step reaches vanishes on boundaries. -/
theorem chainCoefficient_differential {i i' : ℤ} (h : D.stateDegree r = i')
    {γ : Fin (D.resolution r).numEdges → Finset (Fin N)}
    (hz : ∀ (c : Fin D.numCrossings) (r₀ : D.State) (hs : D.IsStepAt c r₀ r) γ₀,
      colourMatrix N (D.stepFoam hs) γ₀ γ = 0)
    (x : D.Chain N ℤ i) :
    chainCoefficient r h γ (D.differential N ℤ i i' x) = 0 := by
  classical
  simp only [chainCoefficient_apply, DrawnDiagram.differential, LinearMap.pi_apply,
    LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply, map_sum, Finset.sum_apply,
    DrawnDiagram.transition]
  refine Finset.sum_eq_zero fun r₀ _ => Finset.sum_eq_zero fun c _ => ?_
  split_ifs with hs
  · rw [LinearMap.smul_apply, map_zsmul, Pi.smul_apply, stateVector_foamMap, Matrix.vecMul,
      dotProduct, Finset.sum_eq_zero (fun γ₀ _ => by rw [hz c _ hs γ₀, mul_zero])]
    exact zsmul_zero _
  · rw [LinearMap.zero_apply, map_zero, Pi.zero_apply]

open Classical in
/-- A class at one resolution on colourings that no step leaves is a cycle. -/
theorem differential_single_eq_zero
    {v : StateSpace N ℤ (D.resolution r)}
    (hz : ∀ γ, stateVector N D r v γ ≠ 0 →
      ∀ (c : Fin D.numCrossings) (r' : D.State) (hs : D.IsStepAt c r r') γ',
        colourMatrix N (D.stepFoam hs) γ γ' = 0) (i' : ℤ) :
    D.differential N ℤ (D.stateDegree r) i' (Pi.single ⟨r, rfl⟩ v) = 0 := by
  classical
  funext r'
  simp only [DrawnDiagram.differential, LinearMap.pi_apply, LinearMap.sum_apply,
    LinearMap.comp_apply, LinearMap.proj_apply]
  refine Finset.sum_eq_zero fun r₀ _ => ?_
  by_cases h : r₀ = ⟨r, rfl⟩
  · subst h
    rw [Pi.single_eq_same]
    simp only [DrawnDiagram.transition, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun c _ => ?_
    split_ifs with hs
    · rw [LinearMap.smul_apply]
      refine (smul_eq_zero_of_right _ (stateVector_injective ?_))
      rw [map_zero, stateVector_foamMap]
      funext γ'
      rw [Matrix.vecMul, dotProduct]
      refine Finset.sum_eq_zero fun γ _ => ?_
      by_cases hγ : stateVector N D r v γ = 0
      · rw [hγ, zero_mul]
      · rw [hz γ hγ c _ hs γ', mul_zero]
    · rw [LinearMap.zero_apply]
  · rw [Pi.single_eq_of_ne h, map_zero]

end FloerLinks.RootValue
