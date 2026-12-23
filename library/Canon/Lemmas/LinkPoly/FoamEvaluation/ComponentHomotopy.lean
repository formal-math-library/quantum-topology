/-
Homotopy equivalences of foam complexes given by their components between resolutions.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.GradedHomotopyComplex
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi

/-!
# Homotopy equivalences from components

The maps between chains of two diagrams are matrices of maps between the state spaces of their
resolutions.  Matrices in both directions and two matrices of homotopies, all of the degrees of the
gradings, give a graded homotopy equivalence once the equations hold component by component.

* `GlFoam.DrawnDiagram.componentMap`: the map of chains of a matrix.
* `GlFoam.DrawnDiagram.componentMap_comp_apply`: composites are products of matrices.
* `GlFoam.DrawnDiagram.gradedHomotopyEquivalent_of_components`: the constructor.
-/

namespace GlFoam

set_option maxSynthPendingDepth 3

namespace DrawnDiagram

variable {N : ℕ} {k : Type} [CommRing k] {D D' D'' : DrawnDiagram}

/-- The map of chains from homological degree `i` to `i'` with components `f r r'` between the
resolutions of these degrees.  The differential is the one with the transitions as components. -/
noncomputable def componentMap
    (f : ∀ r r', StateSpace N k (D.resolution r) →ₗ[SymPoly N k]
      StateSpace N k (D'.resolution r')) (i i' : ℤ) :
    D.Chain N k i →ₗ[SymPoly N k] D'.Chain N k i' :=
  LinearMap.pi fun r' => ∑ r : {r : D.State // D.stateDegree r = i},
    (f r.1 r'.1).comp (LinearMap.proj r)

/-- A component of the image. -/
theorem componentMap_apply
    (f : ∀ r r', StateSpace N k (D.resolution r) →ₗ[SymPoly N k]
      StateSpace N k (D'.resolution r')) {i i' : ℤ} (x : D.Chain N k i)
    (r' : {r : D'.State // D'.stateDegree r = i'}) :
    componentMap f i i' x r' = ∑ r : {r : D.State // D.stateDegree r = i}, f r.1 r'.1 (x r) := by
  simp [componentMap]

/-- The differential is the map of the transitions. -/
theorem componentMap_transition (i i' : ℤ) :
    componentMap (D.transition N k) i i' = D.differential N k i i' :=
  rfl

/-- A component of a composite, when every component of the product through a state of another
degree vanishes. -/
theorem componentMap_comp_apply
    (f : ∀ r r', StateSpace N k (D.resolution r) →ₗ[SymPoly N k]
      StateSpace N k (D'.resolution r'))
    (g : ∀ r r', StateSpace N k (D'.resolution r) →ₗ[SymPoly N k]
      StateSpace N k (D''.resolution r')) {i i' i'' : ℤ} (x : D.Chain N k i)
    (r'' : {r : D''.State // D''.stateDegree r = i''})
    (h : ∀ r r', D.stateDegree r = i → D'.stateDegree r' ≠ i' → ∀ z,
      g r' r''.1 (f r r' z) = 0) :
    componentMap g i' i'' (componentMap f i i' x) r'' =
      ∑ r : {r : D.State // D.stateDegree r = i}, ∑ r', g r' r''.1 (f r.1 r' (x r)) := by
  classical
  simp only [componentMap_apply, map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← Fintype.sum_subtype_add_sum_subtype (fun r' => D'.stateDegree r' = i')
    fun r' => g r' r''.1 (f r.1 r' (x r))]
  exact (add_eq_left.2 (Finset.sum_eq_zero fun r' _ => h r.1 r'.1 r.2 r'.2 _)).symm

/-- A matrix whose components have the degrees of the shifts keeps the degree `j`. -/
theorem componentMap_mem_chainPart
    (f : ∀ r r', StateSpace N k (D.resolution r) →ₗ[SymPoly N k]
      StateSpace N k (D'.resolution r'))
    (hf : ∀ r r' j x, x ∈ StateSpace.part N k (D.resolution r) j →
      f r r' x ∈ StateSpace.part N k (D'.resolution r')
        (j + D.stateShift N r - D'.stateShift N r'))
    (i i' j : ℤ) {x : D.Chain N k i} (hx : x ∈ D.chainPart N k i j) :
    componentMap f i i' x ∈ D'.chainPart N k i' j := by
  intro r' _
  rw [componentMap_apply]
  refine Submodule.sum_mem _ fun r _ => ?_
  have h := hf r.1 r'.1 _ _ (hx r (Set.mem_univ _))
  rwa [sub_add_cancel] at h

/-- A matrix that commutes with the transitions component by component commutes with the
differentials. -/
theorem componentMap_differential
    (f : ∀ r r', StateSpace N k (D.resolution r) →ₗ[SymPoly N k]
      StateSpace N k (D'.resolution r'))
    (f_support : ∀ r r', f r r' ≠ 0 → D'.stateDegree r' = D.stateDegree r)
    (f_comm : ∀ r r'', D'.stateDegree r'' = D.stateDegree r + 1 → ∀ x,
      ∑ r', D'.transition N k r' r'' (f r r' x) = ∑ r', f r' r'' (D.transition N k r r' x))
    (i i' : ℤ) (hi : i + 1 = i') (x : D.Chain N k i) :
    componentMap f i' i' (D.differential N k i i' x) =
      D'.differential N k i i' (componentMap f i i x) := by
  have hf : ∀ r r', D'.stateDegree r' ≠ D.stateDegree r → f r r' = 0 := fun r r' h =>
    by_contra fun h' => h (f_support r r' h')
  ext r''
  rw [← componentMap_transition, ← componentMap_transition,
    componentMap_comp_apply _ _ _ _ fun r r' _ hr' z => by
      rw [hf r' r''.1 (by rw [r''.2]; exact hr'.symm), LinearMap.zero_apply],
    componentMap_comp_apply _ _ _ _ fun r r' hr hr' z => by
      rw [hf r r' (by rw [hr]; exact hr'), LinearMap.zero_apply, map_zero]]
  exact Finset.sum_congr rfl fun r _ => (f_comm r.1 r''.1 (by rw [r''.2, r.2, hi]) _).symm

open Classical in
/-- The equation of a homotopy, component by component, gives that of the maps of chains. -/
theorem componentMap_homotopy
    (f : ∀ r r', StateSpace N k (D.resolution r) →ₗ[SymPoly N k]
      StateSpace N k (D'.resolution r'))
    (g : ∀ r r', StateSpace N k (D'.resolution r) →ₗ[SymPoly N k]
      StateSpace N k (D.resolution r'))
    (u : ∀ r r', StateSpace N k (D.resolution r) →ₗ[SymPoly N k]
      StateSpace N k (D.resolution r'))
    (f_support : ∀ r r', f r r' ≠ 0 → D'.stateDegree r' = D.stateDegree r)
    (u_support : ∀ r r', u r r' ≠ 0 → D.stateDegree r' + 1 = D.stateDegree r)
    (u_comm : ∀ r r'', D.stateDegree r'' = D.stateDegree r → ∀ x,
      ∑ r', g r' r'' (f r r' x) =
        Pi.single (M := fun r' => StateSpace N k (D.resolution r')) r x r'' +
          ∑ r', D.transition N k r' r'' (u r r' x) + ∑ r', u r' r'' (D.transition N k r r' x))
    (i₀ i i₁ : ℤ) (h₀ : i₀ + 1 = i) (h₁ : i + 1 = i₁) (x : D.Chain N k i) :
    componentMap g i i (componentMap f i i x) = x +
      D.differential N k i₀ i (componentMap u i i₀ x) +
      componentMap u i₁ i (D.differential N k i i₁ x) := by
  have hf : ∀ r r', D'.stateDegree r' ≠ D.stateDegree r → f r r' = 0 := fun r r' h =>
    by_contra fun h' => h (f_support r r' h')
  have hu : ∀ r r', D.stateDegree r' + 1 ≠ D.stateDegree r → u r r' = 0 := fun r r' h =>
    by_contra fun h' => h (u_support r r' h')
  ext r''
  rw [Pi.add_apply, Pi.add_apply, ← componentMap_transition, ← componentMap_transition,
    componentMap_comp_apply _ _ _ _ fun r r' hr hr' z => by
      rw [hf r r' (by rw [hr]; exact hr'), LinearMap.zero_apply, map_zero],
    componentMap_comp_apply _ _ _ _ fun r r' hr hr' z => by
      rw [hu r r' (by omega), LinearMap.zero_apply, map_zero],
    componentMap_comp_apply _ _ _ _ fun r r' _ hr' z => by
      rw [hu r' r''.1 (by have := r''.2; omega), LinearMap.zero_apply]]
  have hsum : ∑ r : {r : D.State // D.stateDegree r = i},
      Pi.single (M := fun r' => StateSpace N k (D.resolution r')) r.1 (x r) r''.1 = x r'' := by
    rw [Finset.sum_eq_single r'' (fun r _ hr =>
      Pi.single_eq_of_ne (fun h => hr (Subtype.ext h.symm)) _)
      (fun h => absurd (Finset.mem_univ _) h), Pi.single_eq_same]
  rw [← hsum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun r _ => u_comm r.1 r''.1 (r''.2.trans r.2.symm) _

open Classical in
/-- **Constructor.**  Matrices `f` and `g` between the resolutions of the same homological degree
and `u`, `v` lowering it by one, of the degrees of the shifts, with `g f = 1 + d u + u d`,
`f g = 1 + d v + v d` and both maps commuting with the transitions, give a graded homotopy
equivalence. -/
theorem gradedHomotopyEquivalent_of_components
    (f : ∀ r r', StateSpace N k (D.resolution r) →ₗ[SymPoly N k]
      StateSpace N k (D'.resolution r'))
    (g : ∀ r r', StateSpace N k (D'.resolution r) →ₗ[SymPoly N k]
      StateSpace N k (D.resolution r'))
    (u : ∀ r r', StateSpace N k (D.resolution r) →ₗ[SymPoly N k]
      StateSpace N k (D.resolution r'))
    (v : ∀ r r', StateSpace N k (D'.resolution r) →ₗ[SymPoly N k]
      StateSpace N k (D'.resolution r'))
    (f_support : ∀ r r', f r r' ≠ 0 → D'.stateDegree r' = D.stateDegree r)
    (g_support : ∀ r r', g r r' ≠ 0 → D.stateDegree r' = D'.stateDegree r)
    (u_support : ∀ r r', u r r' ≠ 0 → D.stateDegree r' + 1 = D.stateDegree r)
    (v_support : ∀ r r', v r r' ≠ 0 → D'.stateDegree r' + 1 = D'.stateDegree r)
    (f_degree : ∀ r r' j x, x ∈ StateSpace.part N k (D.resolution r) j →
      f r r' x ∈ StateSpace.part N k (D'.resolution r')
        (j + D.stateShift N r - D'.stateShift N r'))
    (g_degree : ∀ r r' j x, x ∈ StateSpace.part N k (D'.resolution r) j →
      g r r' x ∈ StateSpace.part N k (D.resolution r')
        (j + D'.stateShift N r - D.stateShift N r'))
    (u_degree : ∀ r r' j x, x ∈ StateSpace.part N k (D.resolution r) j →
      u r r' x ∈ StateSpace.part N k (D.resolution r')
        (j + D.stateShift N r - D.stateShift N r'))
    (v_degree : ∀ r r' j x, x ∈ StateSpace.part N k (D'.resolution r) j →
      v r r' x ∈ StateSpace.part N k (D'.resolution r')
        (j + D'.stateShift N r - D'.stateShift N r'))
    (f_comm : ∀ r r'', D'.stateDegree r'' = D.stateDegree r + 1 → ∀ x,
      ∑ r', D'.transition N k r' r'' (f r r' x) = ∑ r', f r' r'' (D.transition N k r r' x))
    (g_comm : ∀ r r'', D.stateDegree r'' = D'.stateDegree r + 1 → ∀ x,
      ∑ r', D.transition N k r' r'' (g r r' x) = ∑ r', g r' r'' (D'.transition N k r r' x))
    (u_comm : ∀ r r'', D.stateDegree r'' = D.stateDegree r → ∀ x,
      ∑ r', g r' r'' (f r r' x) = Pi.single (M := fun r' => StateSpace N k (D.resolution r')) r x r'' +
        ∑ r', D.transition N k r' r'' (u r r' x) + ∑ r', u r' r'' (D.transition N k r r' x))
    (v_comm : ∀ r r'', D'.stateDegree r'' = D'.stateDegree r → ∀ x,
      ∑ r', f r' r'' (g r r' x) =
        Pi.single (M := fun r' => StateSpace N k (D'.resolution r')) r x r'' +
          ∑ r', D'.transition N k r' r'' (v r r' x) +
          ∑ r', v r' r'' (D'.transition N k r r' x)) :
    GradedHomotopyEquivalent N k D D' := by
  exact gradedHomotopyEquivalent_iff.2 ⟨fun i => componentMap f i i,
    fun i => componentMap g i i, componentMap u, componentMap v,
    ⟨componentMap_differential f f_support f_comm, componentMap_differential g g_support g_comm⟩,
    ⟨componentMap_homotopy f g u f_support u_support u_comm,
      componentMap_homotopy g f v g_support v_support v_comm⟩,
    ⟨fun i j x => componentMap_mem_chainPart f f_degree i i j,
      fun i j x => componentMap_mem_chainPart g g_degree i i j⟩,
    fun i i' _ j x => componentMap_mem_chainPart u u_degree i i' j,
    fun i i' _ j x => componentMap_mem_chainPart v v_degree i i' j⟩

end DrawnDiagram

end GlFoam
