/-
The trisection diagram of genus one with three parallel curves.
-/
import Canon.Lemmas.HandleCalculus.StabilisingTrisection.Diagram

/-!
# The diagram of three parallel curves

Three parallel circles on the torus, each two of them the diagram of genus one of `S¹ × S²`, form
a trisection diagram with parameters `(1; 1, 1, 1)`, that of `S¹ × S³`.  Its datum has no
crossings.

* `HandleCalculus.Stabilising.parallelDiagram`: the diagram.
* `HandleCalculus.Stabilising.isCode_parallelDiagram`: a datum of genus one without crossings is
  its datum.
-/

open Set Metric
open scoped Manifold ContDiff Real

noncomputable section

namespace HandleCalculus.Stabilising

open Trisection TorusCurves
open Manifold (FlatTorus)

/-- The three circles along the second angle, over the angles `0`, `π / 2` and `π`. -/
def parallelCurve (c : Fin 3) : Fin 1 → Circle → FlatTorus 2 :=
  TorusCurves.curves (shiftShear (π * c / 2)) π 1

theorem coord_parallelCurve (c : Fin 3) (i : Fin 1) (u : Circle) :
    coord (parallelCurve c i u) = (Circle.exp (π * c / 2), u) := by
  obtain ⟨t, rfl⟩ := Circle.exp_surjective u
  have hpi := Real.pi_ne_zero
  have e : ∀ x : ℝ, 2 * π * ((2 * π)⁻¹ * x) = x := fun x => by field_simp
  rw [parallelCurve, curves_exp, coord_proj]
  simp only [path, angles, shiftShear, PiLp.smul_apply, smul_eq_mul, e]
  simp

theorem disjoint_parallelCurve {c c' : Fin 3} (h : c ≠ c') (i j : Fin 1) :
    Disjoint (range (parallelCurve c i)) (range (parallelCurve c' j)) := by
  refine disjoint_left.2 ?_
  rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
  have e := congrArg (fun q => (coord q).1) hv
  simp only [coord_parallelCurve] at e
  refine h (Fin.ext ?_)
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 e
  have h4 : ((c' : ℕ) : ℝ) = (c : ℕ) + 4 * m := by
    have hpi := Real.pi_pos
    nlinarith
  have h4' : ((c' : ℕ) : ℤ) = (c : ℕ) + 4 * m := by exact_mod_cast h4
  have := c.isLt
  have := c'.isLt
  omega

/-- The three circles form a trisection diagram of genus one with parameters `(1, 1, 1)`. -/
theorem areDiagramCurves_parallelCurve : AreDiagramCurves 1 (fun _ => 1) parallelCurve where
  isSmoothEmbedding c i := TorusCurves.isSmoothEmbedding_curves _ _ _ i fun t h => by
    have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 1) h
    simp [vel, dir, shiftShear, Real.pi_ne_zero] at h1
  transverse c c' hc i j s t he :=
    absurd he fun he => disjoint_left.1 (disjoint_parallelCurve hc i j) (mem_range_self _)
      ⟨_, he.symm⟩
  noTriple i j l := (disjoint_parallelCurve (by decide) j l).mono_left inter_subset_right
  heegaard c := exists_heegaard_parallel continuous_coord coord_bijective _ _
    (coord_parallelCurve c) (coord_parallelCurve (c + 1))

/-- The diagram of three parallel circles on the torus. -/
def parallelDiagram : Diagram :=
  .ofCurves { carrier := FlatTorus 2, orientation := Manifold.FlatTorus.orientation 2 }
    areDiagramCurves_parallelCurve

/-- A datum of genus one without crossings is the datum of the diagram. -/
theorem isCode_parallelDiagram (D : Code 1) (hAB : D.numAB = 0) (hBC : D.numBC = 0)
    (hCA : D.numCA = 0) : IsCode parallelDiagram D := by
  have : IsEmpty (Fin D.numAB) := hAB ▸ inferInstance
  have : IsEmpty (Fin D.numBC) := hBC ▸ inferInstance
  have : IsEmpty (Fin D.numCA) := hCA ▸ inferInstance
  have key : ∀ {c c' : Fin 3}, c ≠ c' → ∀ (i j : Fin 1) (s t : ℝ),
      parallelCurve c i (Circle.exp s) ≠ parallelCurve c' j (Circle.exp t) :=
    fun hc i j s t he => disjoint_left.1 (disjoint_parallelCurve hc i j) (mem_range_self _)
      ⟨_, he.symm⟩
  refine ⟨isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim,
    fun i => List.pairwise_of_forall_mem_list fun x => isEmptyElim x,
    fun i => List.pairwise_of_forall_mem_list fun x => isEmptyElim x,
    fun i => List.pairwise_of_forall_mem_list fun x => isEmptyElim x,
    ⟨fun _ _ x => isEmptyElim x, ?_⟩, ⟨fun _ _ x => isEmptyElim x, ?_⟩,
    fun _ _ x => isEmptyElim x, ?_⟩ <;>
  exact fun i j s _ t _ he => absurd he (key (by decide) i j s t)

end HandleCalculus.Stabilising

end
