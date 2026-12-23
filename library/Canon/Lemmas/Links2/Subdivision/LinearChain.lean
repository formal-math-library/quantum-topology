/-
First properties of linear chains and of their barycentric subdivision.
-/
import Canon.Lemmas.SingularHomology.Subdivision
import Canon.Published2.Subdivision.LinearChain

/-!
# Linear chains: boundary, cones and subdivision

The operators on linear chains are read as the operators on ordered tuples of
`Canon/Lemmas/SingularHomology/Subdivision.lean`; their identities follow.
-/

noncomputable section

namespace Published2.LinearChain

open Finsupp

universe u v

section Algebra

variable {E : Type u} {Y : Set E} {n : ℕ}

/-- The boundary of a linear simplex. -/
theorem boundary_single (w : Fin (n + 2) → Y) :
    boundary Y n (single w 1) = ∑ i : Fin (n + 2), single (i.removeNth w) ((-1) ^ (i : ℕ)) := by
  rw [boundary, linearCombination_single, one_smul]

/-- The cone of a linear simplex. -/
theorem cone_single (b : Y) (w : Fin (n + 1) → Y) (a : ℤ) :
    cone b n (single w a) = single (Fin.cons b w : Fin (n + 2) → Y) a := by
  rw [cone, lmapDomain_apply, mapDomain_single]

/-- The image of a linear simplex under the map that a map of points induces. -/
theorem map_single {F : Type v} {Z : Set F} (f : Y → Z)
    (w : Fin (n + 1) → Y) (a : ℤ) : map f n (single w a) = single (f ∘ w) a := by
  rw [map, lmapDomain_apply, mapDomain_single]

/-- The boundary of linear chains is that of ordered tuples. -/
theorem boundary_eq_bdry (Y : Set E) (n : ℕ) : boundary Y n = TupleComplex.bdry Y (n + 1) := by
  refine TupleComplex.hom_ext fun w => ?_
  rw [boundary_single, TupleComplex.bdry_single]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_single, smul_eq_mul, mul_one]
  rfl

/-- The cone operator on linear chains is that on ordered tuples. -/
theorem cone_eq_cone (b : Y) (n : ℕ) : cone b n = TupleComplex.cone b (n + 1) :=
  rfl

/-- The boundary of a boundary is zero. -/
theorem boundary_boundary (c : LinearChain Y (n + 2)) :
    boundary Y n (boundary Y (n + 1) c) = 0 := by
  rw [boundary_eq_bdry, boundary_eq_bdry]
  exact TupleComplex.bdry_bdry c

/-- The boundary of a cone in positive dimensions. -/
theorem boundary_cone (b : Y) (c : LinearChain Y (n + 1)) :
    boundary Y (n + 1) (cone b (n + 1) c) = c - cone b n (boundary Y n c) := by
  rw [boundary_eq_bdry, boundary_eq_bdry]
  exact TupleComplex.bdry_cone b (n + 1) c

/-- The induced maps commute with the boundary. -/
theorem map_boundary {F : Type v} {Z : Set F} (f : Y → Z) (c : LinearChain Y (n + 1)) :
    map f n (boundary Y n c) = boundary Z n (map f (n + 1) c) := by
  rw [boundary_eq_bdry, boundary_eq_bdry]
  exact TupleComplex.map_bdry f _ c

variable [AddCommGroup E] [Module ℝ E]

/-- The barycentre of a simplex of dimension zero is its vertex. -/
theorem barycentre_zero (hY : Convex ℝ Y) (w : Fin 1 → Y) : barycentre hY w = w 0 :=
  Subtype.ext (by simp [barycentre])

/-- Subdivision of a linear simplex of positive dimension. -/
theorem subdivision_single (hY : Convex ℝ Y) (w : Fin (n + 2) → Y) :
    subdivision hY (n + 1) (single w 1) =
      cone (barycentre hY w) n (subdivision hY n (boundary Y n (single w 1))) := by
  rw [subdivision, linearCombination_single, one_smul]

/-- The operator `T` on a linear simplex of positive dimension. -/
theorem subdivisionHomotopy_single (hY : Convex ℝ Y) (w : Fin (n + 2) → Y) :
    subdivisionHomotopy hY (n + 1) (single w 1) = cone (barycentre hY w) (n + 1)
      (single w 1 - subdivisionHomotopy hY n (boundary Y n (single w 1))) := by
  rw [subdivisionHomotopy, linearCombination_single, one_smul]

/-- Barycentric subdivision is the subdivision of ordered tuples with the barycentres as centres. -/
theorem subdivision_eq_sd (hY : Convex ℝ Y) (n : ℕ) :
    subdivision hY n = TupleComplex.sd (fun _ w => barycentre hY w) (n + 1) := by
  induction n with
  | zero =>
    refine TupleComplex.hom_ext fun w => ?_
    rw [TupleComplex.sd_single, TupleComplex.sd_zero, barycentre_zero]
    change single w 1 = _
    rw [TupleComplex.single_eq_cone w, LinearMap.id_apply, TupleComplex.bdry_cone_zero]
  | succ n ih =>
    refine TupleComplex.hom_ext fun w => ?_
    rw [TupleComplex.sd_single, subdivision_single, ih, boundary_eq_bdry, cone_eq_cone]

/-- The operator `T` is the homotopy for ordered tuples with the barycentres as centres. -/
theorem subdivisionHomotopy_eq_hty (hY : Convex ℝ Y) (n : ℕ) :
    subdivisionHomotopy hY n = TupleComplex.hty (fun _ w => barycentre hY w) (n + 1) := by
  induction n with
  | zero =>
    refine TupleComplex.hom_ext fun w => ?_
    rw [TupleComplex.hty_single, TupleComplex.hty_zero, LinearMap.zero_apply, sub_zero,
      subdivisionHomotopy, linearCombination_single, one_smul, cone_eq_cone]
  | succ n ih =>
    refine TupleComplex.hom_ext fun w => ?_
    rw [TupleComplex.hty_single, subdivisionHomotopy_single, ih, boundary_eq_bdry, cone_eq_cone]

/-- Subdivision commutes with the boundary. -/
theorem boundary_subdivision (hY : Convex ℝ Y) (c : LinearChain Y (n + 1)) :
    boundary Y n (subdivision hY (n + 1) c) = subdivision hY n (boundary Y n c) := by
  rw [subdivision_eq_sd, subdivision_eq_sd, boundary_eq_bdry]
  exact TupleComplex.bdry_sd _ _ c

/-- The identity `∂T + T∂ = 1 - S` in positive dimensions. -/
theorem boundary_subdivisionHomotopy (hY : Convex ℝ Y) (c : LinearChain Y (n + 1)) :
    boundary Y (n + 1) (subdivisionHomotopy hY (n + 1) c) +
      subdivisionHomotopy hY n (boundary Y n c) = c - subdivision hY (n + 1) c := by
  rw [subdivision_eq_sd, subdivisionHomotopy_eq_hty, subdivisionHomotopy_eq_hty, boundary_eq_bdry,
    boundary_eq_bdry]
  exact TupleComplex.bdry_hty _ n c

/-- The identity `∂T = 1 - S` in dimension zero, where both sides vanish. -/
theorem boundary_subdivisionHomotopy_zero (hY : Convex ℝ Y) (c : LinearChain Y 0) :
    boundary Y 0 (subdivisionHomotopy hY 0 c) = c - subdivision hY 0 c := by
  rw [subdivision_eq_sd, subdivisionHomotopy_eq_hty, boundary_eq_bdry]
  exact TupleComplex.bdry_hty_zero _ c

variable {F : Type v} [AddCommGroup F] [Module ℝ F] {Z : Set F}

/-- An affine map carries the barycentre of a simplex to that of the image. -/
theorem map_barycentre (hY : Convex ℝ Y) (hZ : Convex ℝ Z) (f : E →ᵃ[ℝ] F) (hf : Set.MapsTo f Y Z)
    (w : Fin (n + 1) → Y) :
    hf.restrict f Y Z (barycentre hY w) = barycentre hZ (hf.restrict f Y Z ∘ w) := by
  have h1 : ∑ _i : Fin (n + 1), ((n : ℝ) + 1)⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_succ,
      mul_inv_cancel₀ (by positivity)]
  refine Subtype.ext ?_
  change f (∑ i, ((n : ℝ) + 1)⁻¹ • (w i : E)) = ∑ i, ((n : ℝ) + 1)⁻¹ • f (w i)
  rw [← Finset.univ.affineCombination_eq_linear_combination (fun i => (w i : E)) _ h1,
    Finset.map_affineCombination _ _ _ h1,
    Finset.univ.affineCombination_eq_linear_combination _ _ h1]
  rfl

/-- Subdivision is natural for affine maps. -/
theorem map_subdivision (hY : Convex ℝ Y) (hZ : Convex ℝ Z) (f : E →ᵃ[ℝ] F)
    (hf : Set.MapsTo f Y Z) (c : LinearChain Y n) :
    map (hf.restrict f Y Z) n (subdivision hY n c) =
      subdivision hZ n (map (hf.restrict f Y Z) n c) := by
  rw [subdivision_eq_sd, subdivision_eq_sd]
  exact TupleComplex.map_sd _ _ _ (fun k v => map_barycentre hY hZ f hf v) _ c

/-- The operator `T` is natural for affine maps. -/
theorem map_subdivisionHomotopy (hY : Convex ℝ Y) (hZ : Convex ℝ Z) (f : E →ᵃ[ℝ] F)
    (hf : Set.MapsTo f Y Z) (c : LinearChain Y n) :
    map (hf.restrict f Y Z) (n + 1) (subdivisionHomotopy hY n c) =
      subdivisionHomotopy hZ n (map (hf.restrict f Y Z) n c) := by
  rw [subdivisionHomotopy_eq_hty, subdivisionHomotopy_eq_hty]
  exact TupleComplex.map_hty _ _ _ (fun k v => map_barycentre hY hZ f hf v) _ c

end Algebra

variable {E : Type u} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E]
  [ContinuousSMul ℝ E] {Y : Set E} {n : ℕ}

/-- The linear simplex sends the vertices of the standard simplex to the listed points. -/
theorem simplex_vertex (hY : Convex ℝ Y) (w : Fin (n + 1) → Y) (i : Fin (n + 1)) :
    simplex hY w (stdSimplex.vertex i) = w i := by
  refine Subtype.ext ?_
  change ∑ j, (Pi.single i 1 : Fin (n + 1) → ℝ) j • (w j : E) = w i
  simp [Pi.single_apply]

end Published2.LinearChain
