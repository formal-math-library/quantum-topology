import Canon.Bordism.Morse
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.CobordismMaps.Proofs.Pieces.Defs
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.HandleCalculus.Proofs.Crossing.OrbitMap
import Mathlib.Tactic.Have

/-!
# Adapted Morse functions as heights

The bottom and the top level of an adapted Morse function are the two ends, so the function is a
height of a based cobordism over the same bordism.  A section of a level for the reversed field
of a flow is one for the field itself, with the level function negated.

## Main results

* `FurtherProofs.DInvariant.FloerAnalysis.Piece.isHeight_toFun`: the height.
* `FurtherProofs.DInvariant.HandleCalculus.IsLevelSection.ofNegField`: the reversed section.
-/

open Set Function Manifold

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.HandleCalculus

open FurtherProofs.DInvariant

variable {n m : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin m)) N]
  {X : M → EuclideanSpace ℝ (Fin n)} {h : M → ℝ} {j : N → M}

/-- Negating both the field and the level function keeps a section. -/
theorem IsLevelSection.ofNegField (hj : IsLevelSection (m := m) (fun x => -X x) h j) :
    IsLevelSection (m := m) X (fun x => -h x) j :=
  { isFlowCut :=
      ⟨hj.isFlowCut.contMDiff.neg, fun x hx => lt_of_lt_of_eq
        (hj.isFlowCut.pos x (neg_eq_zero.1 hx))
        (((Canon.differential (𝓡 n) 𝓘(ℝ, ℝ) h x).map_neg (X x)).trans
          (DFunLike.congr_fun (mfderiv_neg (f := h) (x := x)) (X x)).symm)⟩
    contMDiff := hj.contMDiff
    injective := hj.injective
    injective_mfderiv := hj.injective_mfderiv
    range_eq := hj.range_eq.trans (Set.ext fun _ => neg_eq_zero.symm) }

end FurtherProofs.DInvariant.HandleCalculus

namespace FurtherProofs.DInvariant.FloerAnalysis.Piece

open _root_.FloerAnalysis

variable {X X' : BasedThreeManifold}

/-- The height that an adapted Morse function gives to a based cobordism. -/
theorem isHeight_toFun (W : BasedCobordism X X')
    (F : BordismB.AdaptedMorseFunction W.bordism) : IsHeight ⟨W, F.toFun⟩ :=
  have hzero : ∀ t : EuclideanHalfSpace 1, halfLineCoord t = 0 → t = halfLineMk 0 := fun t ht =>
    ht ▸ (halfLineMk_coord t).symm
  { contMDiff := F.contMDiff_toFun
    mem_Icc := F.mem_Icc
    eq_zero_iff := fun x => (Set.ext_iff.1 F.preimage_zero x).trans
      ⟨fun ⟨q, hq, e⟩ =>
          ⟨q.2, (congrArg (fun t => W.bordism.inCollar (t, q.2)) (hzero q.1 hq).symm).trans e⟩,
        fun ⟨y, e⟩ => ⟨(halfLineMk 0, y), halfLineCoord_mk_of_nonneg le_rfl, e⟩⟩
    eq_one_iff := fun x => (Set.ext_iff.1 F.preimage_one x).trans
      ⟨fun ⟨q, hq, e⟩ =>
          ⟨q.2, (congrArg (fun t => W.bordism.outCollar (t, q.2)) (hzero q.1 hq).symm).trans e⟩,
        fun ⟨y, e⟩ => ⟨(halfLineMk 0, y), halfLineCoord_mk_of_nonneg le_rfl, e⟩⟩
    isInteriorPoint := F.isInteriorPoint
    nondegenerate := F.nondegenerate }

end FurtherProofs.DInvariant.FloerAnalysis.Piece
