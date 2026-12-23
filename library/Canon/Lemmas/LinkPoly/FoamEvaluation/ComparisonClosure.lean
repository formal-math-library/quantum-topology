/-
The cube of a drawn braid closure compared with the cube of trace quotients.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.BraidWebStates
import Canon.Lemmas.LinkPoly.FoamEvaluation.ComparisonChains
import Canon.Lemmas.LinkPoly.FoamEvaluation.VinylTraceCube

/-!
# The closure of a braid word

Isomorphisms of the state spaces at zero of the resolutions with the trace quotients of their
words that keep the degrees and carry the membrane of every step to the map of the changed letter,
up to scalars at the resolutions, give the homology of Khovanov and Rozansky in the same degrees.

* `GlFoam.BraidDrawing.nonempty_cubeHomology_equiv_linkHomology`: the comparison.
-/

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 100000

namespace GlFoam

namespace BraidDrawing

open Vinyl

variable {m N : ℕ} (w : List (Fin (m - 1) × Bool))

/-- The degree of the parts at a resolution is that of its vertex in the cube of the word. -/
theorem sub_stateShift_eq (j : ℤ) (r : (diagram w).State) :
    j - (diagram w).stateShift N r =
      j - ((N : ℤ) - 1) * KhovanovRozansky.Rasmussen.writhe w +
        KhovanovRozansky.Rasmussen.cubeDegree w (wide w r) := by
  rw [stateShift_eq]
  ring

/-- The changed letter of a step. -/
theorem update_wide_eq {c : Fin w.length} {r r' : (diagram w).State}
    (h : (diagram w).IsStepAt c r r') :
    Function.update (wide w r) c (!wide w r c) = wide w r' := by
  obtain ⟨h₁, h₂⟩ := (isStepAt_iff w r r' c).1 h
  rw [h₁, h₂]

set_option maxHeartbeats 1000000 in
/-- **The cube of a drawn closure.**  Isomorphisms at the resolutions that keep the degrees and
commute with the steps up to scalars at the resolutions give the homology of Khovanov and
Rozansky of the closure. -/
theorem nonempty_cubeHomology_equiv_linkHomology (hN : 0 < N)
    (T : ∀ r : (diagram w).State,
      traceQuotient N (bottSamelson m (vertexWord w (wide w r))) ≃ₗ[ℚ]
        StateSpace.AtZero N ℚ ((diagram w).resolution r))
    (hT : ∀ r d, (tracePart N (vertexWord w (wide w r)) d).map (T r).toLinearMap =
      StateSpace.partAtZero N ℚ ((diagram w).resolution r) d)
    (s : (diagram w).State → ℚ) (hs : ∀ r, s r ≠ 0)
    (hstep : ∀ (c : Fin w.length) r r' (h : (diagram w).IsStepAt c r r') x,
      s r • T r' (traceMap N ((wordCast (congrArg (vertexWord w)
          (update_wide_eq w h))).toLinearMap.comp (vertexFlip w (wide w r) c)) x) =
        s r' • StateSpace.mapAtZero N (StateSpace.foamMap N ℚ ((diagram w).stepFoam h)) (T r x))
    (i j : ℤ) :
    Nonempty (CubeHomology (k := ℚ) (W := (diagram w).CubeVertex N j) (diagram w).stateDegree
        ((diagram w).reducedTransition N j) i ≃ₗ[ℚ]
      KhovanovRozansky.linkHomology N (Braid.closureDiagram w) (Braid.closureOrientation w)
        i j) := by
  classical
  obtain ⟨e₁⟩ := nonempty_linkHomology_linearEquiv_traceCube N w hN i j
  set c₀ := j - ((N : ℤ) - 1) * KhovanovRozansky.Rasmussen.writhe w
  have hpart : ∀ r, (vertexPart N w c₀ (wide w r)).map (T r).toLinearMap =
      StateSpace.partAtZero N ℚ ((diagram w).resolution r) (j - (diagram w).stateShift N r) :=
    fun r => by
    rw [vertexPart, hT, sub_stateShift_eq]
  let φ : ∀ r, (diagram w).CubeVertex N j r ≃ₗ[ℚ] vertexPart N w c₀ (wide w r) := fun r =>
    ((LinearEquiv.ofEq _ _ (hpart r).symm).trans
      ((vertexPart N w c₀ (wide w r)).equivMapOfInjective _ (T r).injective).symm)
  have hφ : ∀ r x, T r (φ r x).1 = x.1 := fun r x => by
    have h := ((vertexPart N w c₀ (wide w r)).equivMapOfInjective (T r).toLinearMap
      (T r).injective).apply_symm_apply (LinearEquiv.ofEq _ _ (hpart r).symm x)
    exact congrArg Subtype.val h
  refine (nonempty_cubeHomology_congr (diagram w).stateDegree
    ((diagram w).reducedTransition N j) (KhovanovRozansky.Rasmussen.cubeDegree w)
    (cubeEdge N w c₀) (stateEquiv w) (fun r => (stateDegree_eq_cubeDegree w r).symm) φ s hs
    (fun r r' _ x => ?_) i).map fun e => e.trans e₁.symm
  refine Subtype.ext ((T r').injective ?_)
  refine ((T r').map_smul _ _).trans (Eq.trans ?_ ((T r').map_smul _ _).symm)
  refine Eq.trans ?_ (congrArg (s r' • ·) (hφ r' _)).symm
  show s r • T r' (edgeTrace N w (wide w r) (wide w r') (φ r x).1) =
    s r' • StateSpace.mapAtZero N ((diagram w).transition N ℚ r r') x.1
  rw [← hφ r x]
  generalize ((φ r x).1 : traceQuotient N (bottSamelson m (vertexWord w (wide w r)))) = z
  rw [edgeTrace, LinearMap.sum_apply, map_sum, Finset.smul_sum]
  obtain ⟨y, hy⟩ := Submodule.Quotient.mk_surjective _ (T r z)
  rw [← hy, StateSpace.mapAtZero_mk, DrawnDiagram.transition, LinearMap.sum_apply,
    ← Submodule.mkQ_apply, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun (c : Fin w.length) _ => ?_
  by_cases h : (diagram w).IsStepAt c r r'
  · rw [dif_pos h, dif_pos ⟨((isStepAt_iff w r r' c).1 h).1, update_wide_eq w h⟩,
      LinearMap.smul_apply, LinearMap.smul_apply, map_zsmul, map_zsmul, smul_comm (s r),
      smul_comm (s r'), stepSign_diagram]
    congr 1
    · congr 2
      refine Finset.filter_congr fun l _ => and_congr_right fun hl => ?_
      rw [((isStepAt_iff w r r' c).1 h).2, Function.update_of_ne hl.ne]
    · refine (hstep c r r' h _).trans ?_
      rw [← hy, StateSpace.mapAtZero_mk]
      rfl
  · rw [dif_neg h, dif_neg fun hv => h ((isStepAt_iff w r r' c).2
      ⟨hv.1, by rw [← hv.2, hv.1]⟩)]
    simp

end BraidDrawing

end GlFoam
