import Canon.Lemmas.Links2.LocalCoefficients.Subspace
import Canon.Lemmas.Links2.Subdivision.Small
import Canon.Published2.LocalCoefficients.Subdivision

/-!
# Lemmas on barycentric subdivision with local coefficients

The subdivision is a chain map, chain homotopic to the identity, and repeated subdivision makes
every chain small with respect to a family of sets whose interiors cover the space.
-/

universe u v w

noncomputable section

namespace Published2.LocalCoefficients

open Finsupp LinearChain

variable {R : Type v} [CommRing R] {X : Type u} [TopologicalSpace X] (L : LocalSystem.{u, v, w} R X)
  {k m n : ℕ}

/-- The boundary of the operator given by a linear chain is the operator given by its boundary. -/
theorem boundary_alongChain (c : LinearChain (stdSimplex ℝ (Fin (n + 1))) (m + 1))
    (a : Chain L n) :
    boundary L m (alongChain L c a) = alongChain L (LinearChain.boundary _ m c) a := by
  induction c using Finsupp.induction_linear with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add c c' h h' => simp only [map_add, LinearMap.add_apply, h, h']
  | single w k =>
    rw [← mul_one k, ← smul_eq_mul, ← smul_single, map_smul, map_smul, map_smul,
      LinearMap.smul_apply, LinearMap.smul_apply, map_zsmul, LinearChain.boundary_single, map_sum,
      LinearMap.sum_apply, alongChain_single, boundary_apply]
    refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
    have hi : (single (i.removeNth w) ((-1) ^ (i : ℕ)) : LinearChain _ m) =
        (-1 : ℤ) ^ (i : ℕ) • single (i.removeNth w) 1 := by rw [smul_single, smul_eq_mul, mul_one]
    rw [hi, map_smul, alongChain_single, ← simplex_comp_face, along_comp]
    rfl

/-- The operator given by a linear chain of a linear simplex of the standard simplex. -/
theorem alongChain_map (v : Fin (k + 1) → stdSimplex ℝ (Fin (n + 1)))
    (c : LinearChain (stdSimplex ℝ (Fin (k + 1))) m) (a : Chain L n) :
    alongChain L (LinearChain.map (simplex (convex_stdSimplex ℝ _) v) m c) a =
      alongChain L c (along L (simplex (convex_stdSimplex ℝ _) v) a) := by
  induction c using Finsupp.induction_linear with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add c c' h h' => simp only [map_add, LinearMap.add_apply, h, h']
  | single w k =>
    rw [← mul_one k, ← smul_eq_mul, ← smul_single, map_smul, map_smul, map_smul,
      LinearMap.smul_apply, LinearMap.smul_apply, map_single, alongChain_single, alongChain_single,
      ← simplex_comp_simplex, along_comp]
    rfl

/-- The operator of the identity simplex is the identity. -/
theorem alongChain_identity (a : Chain L n) : alongChain L (identity n) a = a := by
  have h : simplex (convex_stdSimplex ℝ (Fin (n + 1))) (fun i => stdSimplex.vertex i) = .id _ :=
    (simplex_eq_affine _).trans (ContinuousMap.ext SingularSubdivision.affine_vertices)
  rw [identity, alongChain_single, h, along_id, LinearMap.id_apply]

/-- The boundary of chains is given by the boundary of the identity simplex. -/
theorem boundary_eq_alongChain (a : Chain L (n + 1)) :
    boundary L n a = alongChain L (LinearChain.boundary _ n (identity (n + 1))) a := by
  rw [← boundary_alongChain, alongChain_identity]

/-- The subdivision of the operator given by a linear chain is given by its subdivision. -/
theorem subdivision_alongChain (c : LinearChain (stdSimplex ℝ (Fin (n + 1))) m) (a : Chain L n) :
    subdivision L m (alongChain L c a) =
      alongChain L (LinearChain.subdivision (convex_stdSimplex ℝ _) m c) a := by
  induction c using Finsupp.induction_linear with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add c c' h h' => simp only [map_add, LinearMap.add_apply, h, h']
  | single w k =>
    rw [← mul_one k, ← smul_eq_mul, ← smul_single, map_smul, map_smul, map_smul,
      LinearMap.smul_apply, LinearMap.smul_apply, map_zsmul, alongChain_single, subdivision,
      ← alongChain_map, ← map_simplex_identity (convex_stdSimplex ℝ _) w, subdivision_eq_sd,
      subdivision_eq_sd]
    exact congrArg (fun c => k • alongChain L c a)
      (TupleComplex.map_sd _ _ _ (fun k v => simplex_barycentre _ w v) _ _)

/-- The homotopy on the operator given by a linear chain is given by the homotopy of the chain. -/
theorem subdivisionHomotopy_alongChain (c : LinearChain (stdSimplex ℝ (Fin (n + 1))) m)
    (a : Chain L n) : subdivisionHomotopy L m (alongChain L c a) =
      alongChain L (LinearChain.subdivisionHomotopy (convex_stdSimplex ℝ _) m c) a := by
  induction c using Finsupp.induction_linear with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add c c' h h' => simp only [map_add, LinearMap.add_apply, h, h']
  | single w k =>
    rw [← mul_one k, ← smul_eq_mul, ← smul_single, map_smul, map_smul, map_smul,
      LinearMap.smul_apply, LinearMap.smul_apply, map_zsmul, alongChain_single, subdivisionHomotopy,
      ← alongChain_map, ← map_simplex_identity (convex_stdSimplex ℝ _) w, subdivisionHomotopy_eq_hty,
      subdivisionHomotopy_eq_hty]
    exact congrArg (fun c => k • alongChain L c a)
      (TupleComplex.map_hty _ _ _ (fun k v => simplex_barycentre _ w v) _ _)

/-- Subdivision commutes with the boundary. -/
theorem boundary_subdivision (a : Chain L (n + 1)) :
    boundary L n (subdivision L (n + 1) a) = subdivision L n (boundary L n a) := by
  rw [boundary_eq_alongChain L a, subdivision_alongChain, subdivision, boundary_alongChain,
    LinearChain.boundary_subdivision]

/-- The identity `∂T + T∂ = 1 - S` in positive dimensions. -/
theorem boundary_subdivisionHomotopy (a : Chain L (n + 1)) :
    boundary L (n + 1) (subdivisionHomotopy L (n + 1) a) + subdivisionHomotopy L n (boundary L n a) =
      a - subdivision L (n + 1) a := by
  rw [boundary_eq_alongChain L a, subdivisionHomotopy_alongChain, subdivisionHomotopy,
    boundary_alongChain]
  refine (LinearMap.congr_fun ((map_add (alongChain L) _ _).symm.trans (congrArg (alongChain L)
    (LinearChain.boundary_subdivisionHomotopy _ (identity (n + 1))))) a).trans ?_
  rw [map_sub, LinearMap.sub_apply, alongChain_identity]
  rfl

/-- The identity `∂T = 1 - S` in dimension zero. -/
theorem boundary_subdivisionHomotopy_zero (a : Chain L 0) :
    boundary L 0 (subdivisionHomotopy L 0 a) = a - subdivision L 0 a := by
  rw [subdivisionHomotopy, boundary_alongChain, subdivision,
    LinearChain.boundary_subdivisionHomotopy_zero, map_sub, LinearMap.sub_apply,
    alongChain_identity]

/-- The operator of a linear chain preserves small chains. -/
theorem alongChain_mem_smallChains {ι : Type*} {U : ι → Set X}
    (c : LinearChain (stdSimplex ℝ (Fin (n + 1))) m) {a : Chain L n} (ha : a ∈ smallChains L U n) :
    alongChain L c a ∈ smallChains L U m := by
  rw [alongChain, linearCombination_apply, Finsupp.sum, LinearMap.sum_apply]
  exact Submodule.sum_mem _ fun w _ => zsmul_mem (along_mem_smallChains _ ha) _

/-- Repeated subdivision of the operator given by a linear chain. -/
theorem subdivision_pow_alongChain (c : LinearChain (stdSimplex ℝ (Fin (n + 1))) m) (a : Chain L n)
    (j : ℕ) : (subdivision L m ^ j) (alongChain L c a) =
      alongChain L ((LinearChain.subdivision (convex_stdSimplex ℝ _) m)^[j] c) a := by
  induction j generalizing c with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ, Module.End.mul_apply, subdivision_alongChain, ih, Function.iterate_succ_apply]

open scoped Classical in
/-- If the interiors of the family cover the space, a single simplex with a coefficient becomes
small under repeated subdivision. -/
theorem exists_subdivision_pow_single_mem {ι : Type*} {U : ι → Set X}
    (hU : ⋃ i, interior (U i) = Set.univ) (σ : C(stdSimplex ℝ (Fin (n + 1)), X))
    (x : L.obj ⟨σ (stdSimplex.vertex 0)⟩) :
    ∃ k, ∀ j ≥ k, (subdivision L n ^ j) (DFinsupp.single σ x) ∈ smallChains L U n := by
  have hU' : ⋃ V ∈ Set.range U, interior V = Set.univ := by rwa [Set.biUnion_range]
  refine ⟨SingularSubdivision.depth (Set.range U) σ, fun j hj => ?_⟩
  rw [← alongChain_identity L (DFinsupp.single σ x), subdivision_pow_alongChain,
    LinearChain.subdivision_eq_sd, alongChain, linearCombination_apply, Finsupp.sum,
    LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun w hw => zsmul_mem ?_ _
  have h1 : (fun (k : ℕ) (v : Fin (k + 1) → stdSimplex ℝ (Fin (n + 1))) =>
      barycentre (convex_stdSimplex ℝ (Fin (n + 1))) v) = SingularSubdivision.bary :=
    funext fun k => funext fun v => barycentre_eq_bary v
  rw [h1] at hw
  obtain ⟨_, ⟨i, rfl⟩, hi⟩ := SingularSubdivision.fine_of_depth_le hU' σ hj n w
    (SingularSubdivision.chainMeshLE_sd_iterate_vertices n j w hw)
  rw [along_single]
  intro τ hτ
  obtain rfl : τ = σ.comp (simplex (convex_stdSimplex ℝ _) w) := by
    by_contra h
    exact hτ (DFinsupp.single_eq_of_ne h)
  exact ⟨i, by rwa [simplex_eq_affine]⟩

/-- If the interiors of the family cover the space, every chain becomes small under repeated
subdivision. -/
theorem exists_subdivision_pow_mem_smallChains {ι : Type*} {U : ι → Set X}
    (hU : ⋃ i, interior (U i) = Set.univ) (c : Chain L n) :
    ∃ k, ∀ j ≥ k, (subdivision L n ^ j) c ∈ smallChains L U n := by
  classical
  induction c using DFinsupp.induction with
  | h0 => exact ⟨0, fun j _ => by rw [map_zero]; exact zero_mem _⟩
  | ha σ x c _ _ hc =>
    obtain ⟨k, hk⟩ := exists_subdivision_pow_single_mem L hU σ x
    obtain ⟨l, hl⟩ := hc
    refine ⟨max k l, fun j hj => ?_⟩
    rw [map_add]
    exact add_mem (hk j (le_of_max_le_left hj)) (hl j (le_of_max_le_right hj))

/-- Repeated subdivision commutes with the boundary. -/
theorem boundary_subdivision_pow (N : ℕ) (a : Chain L (n + 1)) :
    boundary L n ((subdivision L (n + 1) ^ N) a) = (subdivision L n ^ N) (boundary L n a) := by
  induction N generalizing a with
  | zero => rfl
  | succ N ih =>
    rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih, boundary_subdivision]

/-- The homotopy for one more subdivision. -/
theorem iteratedHomotopy_succ (N : ℕ) (a : Chain L n) : iteratedHomotopy L (N + 1) n a =
    iteratedHomotopy L N n a + subdivisionHomotopy L n ((subdivision L n ^ N) a) := by
  rw [iteratedHomotopy, Finset.sum_range_succ]
  rfl

/-- The identity `∂D + D∂ = 1 - Sᴺ` in positive dimensions. -/
theorem boundary_iteratedHomotopy (N : ℕ) (a : Chain L (n + 1)) :
    boundary L (n + 1) (iteratedHomotopy L N (n + 1) a) + iteratedHomotopy L N n (boundary L n a) =
      a - (subdivision L (n + 1) ^ N) a := by
  induction N with
  | zero => simp [iteratedHomotopy]
  | succ N ih =>
    have h := boundary_subdivisionHomotopy L ((subdivision L (n + 1) ^ N) a)
    rw [boundary_subdivision_pow L N a] at h
    rw [iteratedHomotopy_succ, iteratedHomotopy_succ, map_add, pow_succ', Module.End.mul_apply]
    exact (add_add_add_comm _ _ _ _).trans
      ((congrArg₂ (· + ·) ih h).trans (sub_add_sub_cancel _ _ _))

/-- The identity `∂D = 1 - Sᴺ` in dimension zero. -/
theorem boundary_iteratedHomotopy_zero (N : ℕ) (a : Chain L 0) :
    boundary L 0 (iteratedHomotopy L N 0 a) = a - (subdivision L 0 ^ N) a := by
  induction N with
  | zero => simp [iteratedHomotopy]
  | succ N ih =>
    rw [iteratedHomotopy_succ, map_add, ih, boundary_subdivisionHomotopy_zero, sub_add_sub_cancel,
      pow_succ', Module.End.mul_apply]

end Published2.LocalCoefficients
