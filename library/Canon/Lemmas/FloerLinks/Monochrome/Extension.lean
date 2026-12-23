/-
The chains of a diagram over the rational functions of the roots.
-/
import Canon.Lemmas.FloerLinks.RootValue.Coordinates
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Colour coordinates after extending the coefficients

With the rational functions of the roots as coefficients the classes of a resolution are all the
functions on its colourings, and so a chain is determined by its coordinates and each colouring of
one resolution has a chain that is one there and zero elsewhere.  The integral splitting of the
resolutions gives this chain.

## Main definitions

* `FloerLinks.Monochrome.resolutionCoordinates`: the coordinates of an extended class.
* `FloerLinks.Monochrome.colourPoint`: the extended class that is one at a colouring.

## Main results

* `FloerLinks.Monochrome.eq_sum_colourPoint`: extended classes are sums of these.
* `FloerLinks.Monochrome.resolutionCoordinates_injective`: coordinates determine classes.
* `FloerLinks.Monochrome.resolutionCoordinates_foamMap`: foams act by colour matrices.
-/

namespace FloerLinks.Monochrome

open GlFoam GlFoam.FoamBetween TensorProduct
open FloerLinks.RootValue

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable (N : ℕ) (D : DrawnDiagram) (r : D.State)

/-- The classes of a resolution over the rational functions of the roots. -/
abbrev ExtendedState : Type :=
  RatFunInt N ⊗[SymPoly N ℤ] StateSpace N ℤ (D.resolution r)

/-- The coordinates of an extended class at the colourings. -/
noncomputable def resolutionCoordinates :
    ExtendedState N D r →ₗ[RatFunInt N] ColourFunction N (D.resolution r) :=
  (stateVector N D r).liftBaseChange (RatFunInt N)

variable {N D r}

/-- The coordinates of a multiple of a class. -/
theorem resolutionCoordinates_tmul (a : RatFunInt N) (x : StateSpace N ℤ (D.resolution r)) :
    resolutionCoordinates N D r (a ⊗ₜ x) = a • stateVector N D r x :=
  LinearMap.liftBaseChange_tmul (A := RatFunInt N) (stateVector N D r) a x

/-- The vector of a class lies in the lattice. -/
theorem stateVector_mem (x : StateSpace N ℤ (D.resolution r)) :
    stateVector N D r x ∈ colourLattice N (D.resolution r) :=
  Subtype.mem _

/-- The splitting of a resolution in classes: every class is the combination of finitely many by
the products of its vector with the columns, and the product of columns and vectors is one. -/
theorem exists_classSplitting :
    ∃ (n : ℕ) (C : {γ // γ ∈ (D.resolution r).colourings N} → Fin n → RatFunInt N)
      (x : Fin n → StateSpace N ℤ (D.resolution r)),
      (∀ y, ∃ q : Fin n → SymPoly N ℤ, y = ∑ a, q a • x a ∧ ∀ a,
        algebraMap (SymPoly N ℤ) (RatFunInt N) (q a) =
          ∑ γ, stateVector N D r y γ.1 * C γ a) ∧
      ∀ γ γ' : {γ // γ ∈ (D.resolution r).colourings N},
        ∑ a, C γ a * stateVector N D r (x a) γ'.1 = if γ = γ' then 1 else 0 := by
  classical
  obtain ⟨n, d, C, X, hC, hX, hCX⟩ := D.hasIntegralSplitting_resolution N r
  choose z hz hzX using fun a => exists_mem_colourLattice_of_mem_rowPart (hX a)
  choose x hx using fun a => exists_stateVector_eq (hz a)
  have hxX : ∀ a (γ : {γ // γ ∈ (D.resolution r).colourings N}),
      stateVector N D r (x a) γ.1 = X a γ := fun a γ => by rw [hx a]; exact congrFun (hzX a) γ
  have hone : ∀ γ γ' : {γ // γ ∈ (D.resolution r).colourings N},
      ∑ a, C γ a * stateVector N D r (x a) γ'.1 = if γ = γ' then 1 else 0 := fun γ γ' => by
    have h := congrFun (congrFun hCX γ) γ'
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    simpa only [hxX] using h
  refine ⟨n, C, x, fun y => ?_, hone⟩
  have hmem : stateVector N D r y ∈ colourLattice N (D.resolution r) := Subtype.mem _
  have hoff := fun γ (hγ : ¬ (D.resolution r).IsColouring (N := N) γ) =>
    eq_zero_of_mem_colourLattice hmem hγ
  choose q hq using fun a => LinearMap.mem_range.1 (dotProduct_mem_of_mem_columnPart hoff
    (LinearMap.range (Algebra.linearMap (SymPoly N ℤ) (RatFunInt N)))
    (fun G => ⟨StateSpace.pairingWith N ℤ G y, by
      rw [Algebra.linearMap_apply]
      obtain ⟨v, rfl⟩ := classOfVector_surjective y
      rw [pairingWith_classOfVector, stateVector_classOfVector]⟩) (hC a))
  refine ⟨q, stateVector_injective (funext fun γ => ?_), fun a => hq a⟩
  rw [map_sum, Finset.sum_apply]
  by_cases hγ : (D.resolution r).IsColouring γ
  · let g : {γ // γ ∈ (D.resolution r).colourings N} :=
      ⟨γ, Finset.mem_filter.2 ⟨Finset.mem_univ _, hγ⟩⟩
    calc stateVector N D r y γ
        = ∑ γ', stateVector N D r y γ'.1 * (if γ' = g then 1 else 0) := by simp [g]
      _ = ∑ γ', ∑ a, stateVector N D r y γ'.1 * (C γ' a * stateVector N D r (x a) g.1) := by
        simp only [← Finset.mul_sum, hone]
      _ = ∑ a, (∑ γ', stateVector N D r y γ'.1 * C γ' a) * stateVector N D r (x a) γ := by
        rw [Finset.sum_comm]
        simp only [Finset.sum_mul, mul_assoc, g]
      _ = _ := Finset.sum_congr rfl fun a _ => by
        rw [map_smul, Pi.smul_apply, Algebra.smul_def, show
          algebraMap (SymPoly N ℤ) (RatFunInt N) (q a) = _ from hq a]
        rfl
  · rw [hoff γ hγ]
    exact (Finset.sum_eq_zero fun a _ => by
      rw [map_smul, Pi.smul_apply, eq_zero_of_mem_colourLattice (stateVector_mem _) hγ,
        smul_zero]).symm

open Classical in
/-- An extended class with the coordinate one at the colouring `γ` and zero at the others, made
from the splitting. -/
noncomputable def colourPoint (γ : {γ // γ ∈ (D.resolution r).colourings N}) :
    ExtendedState N D r :=
  ∑ a, (exists_classSplitting (N := N) (D := D) (r := r)).choose_spec.choose γ a ⊗ₜ
    (exists_classSplitting (N := N) (D := D) (r := r)).choose_spec.choose_spec.choose a

open Classical in
/-- The coordinates of the point of a colouring. -/
theorem resolutionCoordinates_colourPoint (γ : {γ // γ ∈ (D.resolution r).colourings N})
    (γ' : Fin (D.resolution r).numEdges → Finset (Fin N)) :
    resolutionCoordinates N D r (colourPoint γ) γ' = if γ.1 = γ' then 1 else 0 := by
  simp only [colourPoint, map_sum, resolutionCoordinates_tmul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul]
  by_cases hγ : (D.resolution r).IsColouring γ'
  · rw [(exists_classSplitting (N := N) (D := D) (r := r)).choose_spec.choose_spec.choose_spec.2 γ
      ⟨γ', Finset.mem_filter.2 ⟨Finset.mem_univ _, hγ⟩⟩]
    simp only [Subtype.ext_iff]
  · rw [Finset.sum_eq_zero fun a _ => by
      rw [eq_zero_of_mem_colourLattice (stateVector_mem _) hγ, mul_zero], if_neg]
    exact fun h => hγ (h ▸ (Finset.mem_filter.1 γ.2).2)

set_option maxHeartbeats 1000000 in
/-- An extended class is the combination of the points by its coordinates. -/
theorem eq_sum_colourPoint (v : ExtendedState N D r) :
    v = ∑ γ : {γ // γ ∈ (D.resolution r).colourings N},
      resolutionCoordinates N D r v γ.1 • colourPoint γ := by
  classical
  induction v using TensorProduct.induction_on with
  | zero => simp
  | add u w hu hw =>
    simp only [map_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
    rw [← hu, ← hw]
  | tmul b y =>
    obtain ⟨q, hy, hq⟩ :=
      (exists_classSplitting (N := N) (D := D) (r := r)).choose_spec.choose_spec.choose_spec.1 y
    conv_lhs => rw [hy, TensorProduct.tmul_sum]
    simp only [resolutionCoordinates_tmul, Pi.smul_apply, smul_eq_mul, colourPoint,
      Finset.smul_sum, TensorProduct.smul_tmul']
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← TensorProduct.sum_tmul]
    refine (TensorProduct.tmul_smul (q a) b _).trans ?_
    rw [TensorProduct.smul_tmul', Algebra.smul_def, hq a]
    congr 1
    rw [mul_comm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun γ _ => (mul_assoc _ _ _).symm

/-- The coordinates determine an extended class. -/
theorem resolutionCoordinates_injective :
    Function.Injective (resolutionCoordinates N D r) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  rw [eq_sum_colourPoint v]
  exact Finset.sum_eq_zero fun γ _ => by rw [hv, Pi.zero_apply, zero_smul]

/-- A foam multiplies the coordinates by its colour matrix. -/
theorem resolutionCoordinates_foamMap {E : DrawnDiagram} {r' : E.State}
    (W : FoamBetween (D.resolution r) (E.resolution r')) (v : ExtendedState N D r) :
    resolutionCoordinates N E r' ((StateSpace.foamMap N ℤ W).baseChange (RatFunInt N) v) =
      Matrix.vecMul (resolutionCoordinates N D r v) (colourMatrix N W) := by
  induction v using TensorProduct.induction_on with
  | zero => simp
  | add u w hu hw => simp only [map_add, hu, hw, Matrix.add_vecMul]
  | tmul a x =>
    rw [LinearMap.baseChange_tmul, resolutionCoordinates_tmul, resolutionCoordinates_tmul,
      stateVector_foamMap, Matrix.smul_vecMul]

end FloerLinks.Monochrome
