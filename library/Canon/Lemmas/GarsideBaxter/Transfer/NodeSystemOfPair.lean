/-
The generators of the affine nodes form a node system.
-/
import Canon.Lemmas.GarsideBaxter.Loop.BorelHopf
import Canon.Lemmas.GarsideBaxter.Loop.NodeZeroPair
import Canon.Lemmas.GarsideBaxter.Transfer.RMatrixFamily

/-!
# The node system of a pair of generators of the node `0`

The presentation of the Borel algebra and the exact relations of `e_0` and `f_0` supply everything
the construction of the R-matrix uses.

## Main statements

* `GarsideBaxter.Transfer.isNodeSystem_of_isNodeZeroPair`.
* `GarsideBaxter.Transfer.exists_isNodeZeroPair_existsUnique`: the R-matrix of some pair.
-/

open QuantumGroup QuantumGroup.QuantumAffine Finsupp
open GarsideBaxter.Loop (affineDatum swap)

namespace GarsideBaxter.Transfer

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}
  (hC : C.IsFiniteType) (hind : C.IsIndecomposable) (hq : ¬ IsOfFinOrder q)
include hC hind hq

/-- **Every pair of generators of the node `0` gives a node system.** -/
theorem isNodeSystem_of_isNodeZeroPair {e₀ : borel C q} {f₀ : QuantumLoop C q}
    (h : IsNodeZeroPair C q e₀ f₀) : IsNodeSystem hC hind e₀ f₀ := by
  obtain ⟨l, j, hpath, ⟨c, hc⟩, ⟨d, hd⟩, -⟩ := isNodeZeroPair_iff.1 h
  set p : {p : List I × I // IsHighestRootPath C p.1 p.2} := ⟨(l, j), hpath⟩
  have hK := Borel.hasRadicalKernel hC hind hq p
  set u : Option I → ℂˣ := fun o => o.elim c fun _ => 1 with hu
  have he : ∀ o, (nodeE C q e₀ o : QuantumLoop C q) =
      (u o : ℂ) • (Borel.nodeLetter (q := q) p o : QuantumLoop C q) := fun o => by
    cases o with
    | none => exact hc
    | some i => simp [hu, nodeE, Borel.nodeLetter]
  refine ⟨isPreRep_node hq h (fun i => ?_) (fun i => ?_), fun x hx μ => ?_, fun s hs => ?_, ?_⟩
  · exact Loop.commute_nodeE_nodeF hC hind hq h (o := none) (p := some i) (by simp)
  · exact (Loop.commute_nodeE_nodeF hC hind hq h (o := some i) (p := none) (by simp)).symm
  · set y := Finsupp.mapRange.linearMap (scaleWord fun o => (u o : ℂ)) x with hy
    have hval :
        (borel C q).val (Presentation.normalEval (Borel.nodeLetter p) (torus C q) y) = 0 := by
      rw [Presentation.map_normalEval, ← hx, hy]
      simp only [he]
      clear hx hy
      induction x using Finsupp.induction_linear with
      | zero => simp
      | add a b ha hb => simp only [map_add, ha, hb]
      | single μ r =>
        simp only [Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single,
          Presentation.normalEval_single, eval_smul_letters]
        rfl
    have hmem := hK.mem_radical y (Subtype.ext hval) μ
    have hinv : scaleWord (fun o => ((u o)⁻¹ : ℂˣ).val) (y μ) = x μ := by
      rw [hy, Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_apply]
      exact scaleWord_scaleWord (fun o => Units.inv_mul (u o)) _
    exact hinv ▸ scaleWord_mem_radical _ hmem
  · simp only [he]
    rw [eval_smul_letters]
    have h0 := congrArg (borel C q).val (hK.eval_eq_zero _ (scaleWord_mem_radical
      (fun o => (u o : ℂ)) hs))
    rw [Words.map_eval, map_zero] at h0
    exact h0
  · obtain ⟨b, hb⟩ := Loop.exists_swap_fZero_eq hC hq l j
    refine ⟨fun o => o.elim (d * b * c⁻¹) fun _ => 1, fun o => ?_⟩
    cases o with
    | none =>
      simp only [nodeF, nodeE, Option.elim, hc, hd, map_smul, hb, smul_smul, ← Units.val_mul,
        inv_mul_cancel_right]
    | some i => simp [nodeF, nodeE, Loop.swap_x, QuantumAffine.Borel.e]

/-- **The generators of the node `0` exist and their R-matrix family exists and is unique.** -/
theorem exists_isNodeZeroPair_existsUnique :
    ∃ e₀ f₀, IsNodeZeroPair C q e₀ f₀ ∧ ∃! Θ, IsRaisingIntertwiner C q e₀ f₀ Θ := by
  obtain ⟨e₀, f₀, h⟩ := Loop.exists_isNodeZeroPair hC hind hq
  exact ⟨e₀, f₀, h,
    (isNodeSystem_of_isNodeZeroPair hC hind hq h).existsUnique_isRaisingIntertwiner hq h⟩

end GarsideBaxter.Transfer
