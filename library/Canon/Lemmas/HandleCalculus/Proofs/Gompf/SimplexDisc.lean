/-
The open simplices of a smooth triangulation as discs.
-/
import Canon.Lemmas.EulerStructure.Vect.Carrier
import Canon.Lemmas.Triangulation.SimplexLocalHomology
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The open simplices of a smooth triangulation as discs

The open simplex of dimension `k` is parametrised by `ℝᵏ`: the coordinates of a point are the
logarithms of the ratios of its barycentric coordinates.  For a smooth triangulation of a manifold
the parametrisation is an injective immersion.

## Main definitions

* `HandleCalculus.Gompf.simplexDisc`: the parametrisation.
* `HandleCalculus.Gompf.logCoords`: its inverse, defined on the open star of the simplex.

## Main results

* `HandleCalculus.Gompf.contMDiff_simplexDisc`,
  `HandleCalculus.Gompf.injective_mfderiv_simplexDisc`: it is an immersion.
-/

open Set Function Filter Topology AbstractSimplicialComplex
open EulerVect (coords carrier mem_carrier_iff_pos coords_mem_stdSimplex coords_injective
  carrier_subset_iff)
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Gompf

variable {k : ℕ}

/-- The exponentials of `0` and of the coordinates of a point, scaled to the sum `1`. -/
def expPoint (w : EuclideanSpace ℝ (Fin k)) : stdSimplex ℝ (Fin (k + 1)) :=
  ⟨fun j => Real.exp (Fin.cons (α := fun _ => ℝ) 0 w j) /
      ∑ i, Real.exp (Fin.cons (α := fun _ => ℝ) 0 w i),
    fun j => by positivity, by
      rw [← Finset.sum_div]
      exact div_self (Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty).ne'⟩

/-- The sum of the exponentials is positive. -/
theorem sum_exp_pos (w : EuclideanSpace ℝ (Fin k)) :
    0 < ∑ i, Real.exp (Fin.cons (α := fun _ => ℝ) 0 w i) :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

/-- The scaled exponentials are positive. -/
theorem expPoint_pos (w : EuclideanSpace ℝ (Fin k)) (j : Fin (k + 1)) : 0 < expPoint w j :=
  div_pos (Real.exp_pos _) (sum_exp_pos w)

/-- The scaled exponentials are smooth. -/
theorem contDiff_expPoint :
    ContDiff ℝ ∞ fun (w : EuclideanSpace ℝ (Fin k)) (j : Fin (k + 1)) => expPoint w j := by
  have h : ∀ j : Fin (k + 1), ContDiff ℝ ∞ fun w : EuclideanSpace ℝ (Fin k) =>
      Real.exp (Fin.cons (α := fun _ => ℝ) 0 w j) := fun j => by
    refine Real.contDiff_exp.comp ?_
    cases j using Fin.cases with
    | zero => simpa using contDiff_const
    | succ j => simpa using (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ).contDiff
  exact contDiff_pi.2 fun j => (h j).div (ContDiff.sum fun i _ => h i) fun w => (sum_exp_pos w).ne'

variable {M : Type*} [TopologicalSpace M] {T : TriangulationB M} (s : T.Simplex k)

/-- The open simplex of dimension `k` parametrised by `ℝᵏ`. -/
def simplexDisc (w : EuclideanSpace ℝ (Fin k)) : M :=
  s.toSingular (expPoint w)

/-- The logarithms of the ratios of the barycentric coordinates at the vertices of a simplex. -/
def logCoords (x : M) : EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 fun i =>
    Real.log (coords T x (s.vertex i.succ)) - Real.log (coords T x (s.vertex 0))

variable {s}

/-- The barycentric coordinates of a point of the disc. -/
theorem coords_simplexDisc (w : EuclideanSpace ℝ (Fin k)) :
    coords T (simplexDisc s w) = stdSimplex.map s.vertex (expPoint w) :=
  EulerVect.coords_toHomeomorph _

/-- The barycentric coordinates of a point of the disc at the vertices of the simplex. -/
theorem coords_simplexDisc_vertex (w : EuclideanSpace ℝ (Fin k)) (j : Fin (k + 1)) :
    coords T (simplexDisc s w) (s.vertex j) = expPoint w j := by
  rw [coords_simplexDisc, s.map_vertex_apply]

/-- The vertices of a simplex in increasing order are its vertices. -/
theorem exists_vertex_eq {i : Fin T.numVertices} (hi : i ∈ s.1) : ∃ j, s.vertex j = i := by
  have h := Finset.range_orderEmbOfFin s.1 s.2.2
  exact h.superset hi

/-- The disc lies in the open simplex. -/
theorem carrier_simplexDisc (w : EuclideanSpace ℝ (Fin k)) : carrier T (simplexDisc s w) = s.1 := by
  refine Finset.Subset.antisymm (carrier_subset_iff.2 ?_) fun i hi => ?_
  · rw [coords_simplexDisc]
    exact map_mem_closedFace _ (Finset.orderEmbOfFin_mem _ _) _
  · obtain ⟨j, rfl⟩ := exists_vertex_eq hi
    rw [mem_carrier_iff_pos, coords_simplexDisc_vertex]
    exact expPoint_pos w j

/-- The logarithms are coordinates on the disc. -/
theorem logCoords_simplexDisc (w : EuclideanSpace ℝ (Fin k)) :
    logCoords s (simplexDisc s w) = w := by
  ext i
  show Real.log (coords T (simplexDisc s w) (s.vertex i.succ)) -
    Real.log (coords T (simplexDisc s w) (s.vertex 0)) = w i
  rw [coords_simplexDisc_vertex, coords_simplexDisc_vertex]
  show Real.log (_ / _) - Real.log (_ / _) = _
  rw [Real.log_div (Real.exp_pos _).ne' (sum_exp_pos w).ne',
    Real.log_div (Real.exp_pos _).ne' (sum_exp_pos w).ne', Real.log_exp, Real.log_exp]
  simp

/-- The parametrisation of an open simplex is injective. -/
theorem injective_simplexDisc : Injective (simplexDisc s) :=
  LeftInverse.injective logCoords_simplexDisc

/-- The disc is the open simplex. -/
theorem simplexDisc_logCoords {x : M} (hx : carrier T x = s.1) :
    simplexDisc s (logCoords s x) = x := by
  obtain ⟨y, hy⟩ := s.mem_range_toSingular (y := T.toHomeomorph.symm x)
    (carrier_subset_iff.1 hx.le)
  rw [T.toHomeomorph.apply_symm_apply] at hy
  subst hy
  have hc : ∀ j, coords T (s.toSingular y) (s.vertex j) = y j := fun j => by
    rw [show coords T (s.toSingular y) = stdSimplex.map s.vertex y from
      EulerVect.coords_toHomeomorph _, s.map_vertex_apply]
  have hpos : ∀ j, 0 < y j := fun j => by
    rw [← hc, ← mem_carrier_iff_pos, hx]
    exact Finset.orderEmbOfFin_mem _ _ _
  have hexp : ∀ j, Real.exp (Fin.cons (α := fun _ => ℝ) 0 (logCoords s (s.toSingular y)) j) =
      y j / y 0 := fun j => by
    cases j using Fin.cases with
    | zero => simp [(hpos 0).ne']
    | succ j =>
      rw [Fin.cons_succ]
      show Real.exp (Real.log _ - Real.log _) = _
      rw [Real.exp_sub, hc, hc, Real.exp_log (hpos _), Real.exp_log (hpos _)]
  refine congrArg s.toSingular (Subtype.ext (funext fun j => ?_))
  show _ / _ = _
  rw [Finset.sum_congr rfl fun j _ => hexp j, hexp, ← Finset.sum_div,
    div_div_div_cancel_right₀ (hpos 0).ne', show ∑ i, y i = 1 from y.2.2, div_one]
  rfl

/-- The logarithms are continuous on the open star of the simplex. -/
theorem continuousOn_logCoords : ContinuousOn (logCoords s) {x | s.1 ⊆ carrier T x} := by
  have h1 : ∀ j, ContinuousOn (fun x => Real.log (coords T x (s.vertex j)))
      {x | s.1 ⊆ carrier T x} := fun j =>
    ((continuous_apply _).comp EulerVect.continuous_coords).continuousOn.log fun x hx =>
      (mem_carrier_iff_pos.1 (hx (Finset.orderEmbOfFin_mem _ _ _))).ne'
  exact (PiLp.continuous_toLp 2 _).comp_continuousOn
    (continuousOn_pi.2 fun i => (h1 _).sub (h1 _))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold I ∞ M]

/-- The barycentric coordinates of the points of the disc are smooth. -/
theorem contDiff_coords_simplexDisc : ContDiff ℝ ∞ fun w => coords T (simplexDisc s w) := by
  have h1 : (fun w => coords T (simplexDisc s w)) =
      (FunOnFinite.linearMap ℝ ℝ s.vertex).toContinuousLinearMap ∘ fun w j => expPoint w j := by
    funext w
    rw [coords_simplexDisc, stdSimplex.map_coe]
    rfl
  rw [h1]
  exact (ContinuousLinearMap.contDiff _).comp contDiff_expPoint

/-- The differential of the barycentric coordinates of the points of the disc is injective. -/
theorem injective_fderiv_coords_simplexDisc (w : EuclideanSpace ℝ (Fin k)) :
    Injective (fderiv ℝ (fun w => coords T (simplexDisc s w)) w) := by
  let l : (Fin T.numVertices → ℝ) → Fin k → ℝ := fun y i =>
    Real.log (y (s.vertex i.succ)) - Real.log (y (s.vertex 0))
  have h1 : ∀ j, DifferentiableAt ℝ (fun y : Fin T.numVertices → ℝ => Real.log (y (s.vertex j)))
      (coords T (simplexDisc s w)) := fun j =>
    DifferentiableAt.log (differentiableAt_apply _ _) (by
      rw [coords_simplexDisc_vertex]
      exact (expPoint_pos w j).ne')
  have hl : DifferentiableAt ℝ l (coords T (simplexDisc s w)) :=
    differentiableAt_pi.2 fun i => (h1 _).sub (h1 _)
  have h2 := (hl.hasFDerivAt.comp w
    (contDiff_coords_simplexDisc.differentiable (by simp) w).hasFDerivAt).fderiv
  have h3 : l ∘ (fun w => coords T (simplexDisc s w)) = EuclideanSpace.equiv (Fin k) ℝ :=
    funext fun w => congrArg WithLp.ofLp (logCoords_simplexDisc w)
  rw [h3, ContinuousLinearEquiv.fderiv] at h2
  refine Injective.of_comp (f := fderiv ℝ l (coords T (simplexDisc s w))) ?_
  rw [← ContinuousLinearMap.coe_comp, ← h2]
  exact (EuclideanSpace.equiv (Fin k) ℝ).injective

/-- A smooth map of the closed simplex gives the disc. -/
theorem exists_simplexDisc_eq_comp (hT : T.IsOfClass I ∞) (s : T.Simplex k) :
    ∃ g : (Fin T.numVertices → ℝ) → M, simplexDisc s = g ∘ (fun w => coords T (simplexDisc s w)) ∧
      ContMDiffOn 𝓘(ℝ, Fin T.numVertices → ℝ) I ∞ g (closedFace s.1) ∧
      ∀ y ∈ closedFace s.1, ∀ L,
        HasMFDerivWithinAt 𝓘(ℝ, Fin T.numVertices → ℝ) I g (closedFace s.1) y L →
        ∀ v : Fin T.numVertices → ℝ, (∀ i, i ∉ s.1 → v i = 0) → ∑ i, v i = 0 → L v = 0 → v = 0 := by
  obtain ⟨g, hg, hgs, hgi⟩ := hT.2 s.1 s.2.1
  refine ⟨g, funext fun w => ?_, hgs, hgi⟩
  have h := hg (T.toHomeomorph.symm (simplexDisc s w))
    (carrier_subset_iff.1 (carrier_simplexDisc w).le)
  exact (h.trans (T.toHomeomorph.apply_symm_apply _)).symm

/-- The disc of a smooth triangulation is smooth. -/
theorem contMDiff_simplexDisc (hT : T.IsOfClass I ∞) : ContMDiff (𝓡 k) I ∞ (simplexDisc s) := by
  obtain ⟨g, hg, hgs, -⟩ := exists_simplexDisc_eq_comp hT s
  rw [hg, ← contMDiffOn_univ]
  exact hgs.comp contDiff_coords_simplexDisc.contMDiff.contMDiffOn
    fun w _ => carrier_subset_iff.1 (carrier_simplexDisc w).le

/-- **The disc of a smooth triangulation is an immersion.** -/
theorem injective_mfderiv_simplexDisc (hT : T.IsOfClass I ∞) (w : EuclideanSpace ℝ (Fin k)) :
    Injective (mfderiv (𝓡 k) I (simplexDisc s) w) := by
  obtain ⟨g, hg, hgs, hgi⟩ := exists_simplexDisc_eq_comp hT s
  have hw : ∀ w, coords T (simplexDisc s w) ∈ closedFace s.1 := fun w =>
    carrier_subset_iff.1 (carrier_simplexDisc w).le
  have hp := (contDiff_coords_simplexDisc (s := s)).differentiable (by simp) w
  have hL := ((hgs _ (hw w)).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt
  have h1 := (HasMFDerivWithinAt.comp (s := univ) w hL
    hp.hasFDerivAt.hasMFDerivAt.hasMFDerivWithinAt fun w _ => mem_preimage.2 (hw w)).hasMFDerivAt
      univ_mem
  have hd : ∀ i, HasFDerivAt (fun w => coords T (simplexDisc s w) i)
      ((ContinuousLinearMap.proj i).comp (fderiv ℝ (fun w => coords T (simplexDisc s w)) w)) w :=
    hasFDerivAt_pi'.1 hp.hasFDerivAt
  rw [hg, h1.mfderiv]
  refine (injective_iff_map_eq_zero _).2 fun u hu => ?_
  refine (injective_iff_map_eq_zero _).1 (injective_fderiv_coords_simplexDisc w) u
    (hgi _ (hw w) _ hL _ (fun i hi => ?_) ?_ hu)
  · refine DFunLike.congr_fun ((hd i).unique ((hasFDerivAt_const 0 w).congr_of_eventuallyEq
      (Eventually.of_forall fun w => (hw w).2 i hi))) u
  · have h2 := (HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) => hd i).unique
      ((hasFDerivAt_const 1 w).congr_of_eventuallyEq (Eventually.of_forall fun w => (hw w).1.2))
    exact (sum_apply _ _ _).symm.trans (DFunLike.congr_fun h2 u)

end HandleCalculus.Gompf
