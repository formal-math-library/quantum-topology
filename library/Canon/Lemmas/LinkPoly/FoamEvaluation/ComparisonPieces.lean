/-
The comparison from pieces in frames.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.ComparisonClosure
import Canon.Lemmas.LinkPoly.FoamEvaluation.ComparisonReduction
import Canon.Lemmas.LinkPoly.FoamEvaluation.VinylFunctorInstance
import Canon.Lemmas.LinkPoly.FoamEvaluation.VinylFunctorSteps
import Canon.Lemmas.LinkPoly.FoamEvaluation.ComplexAssembly
import Canon.Lemmas.LinkPoly.FoamEvaluation.VinylTransition

/-!
# The comparison from pieces

The frames of the resolutions of drawn closures have pieces and the membranes of the steps
realise the maps of the changed letters, so the cube of a closure has the homology of Khovanov and
Rozansky, and so has every diagram if the foam complex depends only on the link.

* `GlFoam.BraidDrawing.nonempty_cubeHomology_equiv_linkHomology_of_pieces`: the comparison.
* `GlFoam.nonempty_specialHomology_equiv_linkHomology_of_invariance`: that of all diagrams.
-/

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

namespace GlFoam

namespace Vinyl

variable {m : ℕ}

/-- The change of equal words is generated. -/
theorem generated_wordCast {v v' : List ℕ} (h : v = v') :
    Generated m (wordCast (m := m) h).toLinearMap := by
  subst h
  exact Generated.id v

end Vinyl

namespace BraidDrawing

-- the rational structure of the rational functions with which rows are defined
attribute [local instance 2000] OreLocalization.instAlgebra

open Vinyl

variable {m N : ℕ} (w : List (Fin (m - 1) × Bool))

/-- The letters of the word of a resolution are between the strands. -/
theorem succ_lt_of_mem_vertexWord (ε : Fin w.length → Bool) :
    ∀ x ∈ vertexWord w ε, x + 1 < m := fun x hx => by
  obtain ⟨a, -, rfl⟩ := List.mem_map.1 hx
  exact succ_lt_of_fin a

set_option maxHeartbeats 1000000 in
/-- **The cube from pieces.**  If the frames of the resolutions have pieces, the cube of a drawn
closure has the homology of Khovanov and Rozansky of the closure. -/
theorem nonempty_cubeHomology_equiv_linkHomology_of_pieces (hN : 1 ≤ N)
    (hS : HasPieces (resolutionFrames N m)) (i j : ℤ) :
    Nonempty (CubeHomology (k := ℚ) (W := (diagram w).CubeVertex N j) (diagram w).stateDegree
        ((diagram w).reducedTransition N j) i ≃ₗ[ℚ]
      KhovanovRozansky.linkHomology N (Braid.closureDiagram w) (Braid.closureOrientation w)
        i j) := by
  obtain ⟨Φ₀, hΦ₀⟩ := hS.nonempty [] fun x hx => absurd hx List.not_mem_nil
  have hw := fun r => succ_lt_of_mem_vertexWord w (wide w r)
  have hmem := fun r => resolutionFrame_mem w N r (wideWord_eq_wideLetters w r)
  choose T hT hdeg using fun r => hS.exists_traceEquiv hN (hw r) hΦ₀ (hmem r)
  refine nonempty_cubeHomology_equiv_linkHomology w hN T hdeg (fun _ => 1)
    (fun _ => one_ne_zero) (fun c r r' h x => ?_) i j
  have hM := (diagram w).isMatrixOfDegree_stepFoam N h
  have hf : Generated m ((wordCast (congrArg (vertexWord w)
      (update_wide_eq w h))).toLinearMap.comp (vertexFlip w (wide w r) c)) :=
    ((generated_flipMap _ _).comp (generated_wordCast _)).comp (generated_wordCast _)
  have key := WordRows.apply_traceMap (hS.isFoamRows (hw r) hΦ₀ (hmem r))
    (hS.isFoamRows (hw r') hΦ₀ (hmem r')) (exists_generatedValue_eq hN (hw r)) (hT r) (hT r') hf
    (c := 1) hM (fun y => by rw [one_smul]; exact row_invariantsMap_step w h y) x
  rw [one_smul] at key
  refine (one_smul ℚ _).trans (key.trans (Eq.trans ?_ (one_smul ℚ _).symm))
  exact congrArg (fun f : StateSpace.AtZero N ℚ _ →ₗ[ℚ] StateSpace.AtZero N ℚ _ => f (T r x))
    (mapAtZero_foamMap _ hM (resolutionFrame w N r rfl).hasDualFamilies
      (resolutionFrame w N r' rfl).hasDualFamilies).symm

end BraidDrawing

open scoped Manifold ContDiff in
/-- **All diagrams.**  If for `N ≥ 2` the foam complex depends up to homotopy only on the link,
then for every diagram of a link the foam homology at zero is that of Khovanov and Rozansky in
the same degrees. -/
theorem nonempty_specialHomology_equiv_linkHomology_of_invariance (N : ℕ) (hN : 1 ≤ N)
    (hinv : 2 ≤ N → ∀ {n : ℕ}
      (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
      (D D' : DrawnDiagram) (P P' : Diagram.PD) (o : P.Orientation) (o' : P'.Orientation),
      (∀ e, D.colour e = 1) → (∀ e, D'.colour e = 1) → D.IsCodedBy P o → D'.IsCodedBy P' o' →
      P.IsDiagramOf o L → P'.IsDiagramOf o' L →
        DrawnDiagram.GradedHomotopyEquivalent N ℤ D D')
    {n : ℕ} (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (P : Diagram.PD) (o : P.Orientation) (D : DrawnDiagram) (hP : P.IsDiagramOf o L)
    (hD : ∀ e, D.colour e = 1) (hc : D.IsCodedBy P o) :
    IsGradedComplex (D.differential N ℤ) (D.chainPart N ℤ) ∧ ∀ i j : ℤ,
      Nonempty (D.specialHomology N ℤ ℚ i j ≃ₗ[ℚ] KhovanovRozansky.linkHomology N P o i j) :=
  ⟨D.isComplex N ℤ, fun i j => nonempty_specialHomology_equiv_linkHomology_of_cubes N hN hinv
    (fun _ m w i j =>
      haveI : NeZero N := ⟨by omega⟩
      BraidDrawing.nonempty_cubeHomology_equiv_linkHomology_of_pieces w hN
        (BraidDrawing.hasPieces_resolutionFrames N m) i j) L P o D hP hD hc i j⟩

end GlFoam
