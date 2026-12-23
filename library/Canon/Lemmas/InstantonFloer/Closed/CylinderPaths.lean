/-
Smooth paths of connections as connections on the cylinder in temporal gauge.
-/
import Canon.InstantonFloer.Closed.Grading
import Canon.Lemmas.InstantonFloer.Closed.FlatConnection
import Canon.Lemmas.InstantonFloer.Closed.HessianLinear
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Cylinder

/-!
# Smooth paths of connections

A smooth path of connections of a three-manifold `M` is a connection on the cylinder `ℝ × M` in
temporal gauge: one whose form vanishes in the direction of the line. Two connections are always
joined by such a path, as the connections are an affine space.

## Main results

* `InstantonFloer.Closed.isPath_iff_exists_connection`: paths are connections on the cylinder.
* `InstantonFloer.Closed.exists_isPath_of_isConnection`: any two connections are joined by a path.
-/

open scoped Manifold ContDiff Quaternion Matrix.Norms.L2Operator
open Set FurtherProofs.InstantonKnot
open Matrix (specialUnitaryGroup)
open Quaternion (toMatrix toMatrixCLM ofMatrixCLM)

namespace InstantonFloer.Closed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {A A' : Form M}

/-- **Paths of connections** (`InstantonFloer.Closed.IsPath`) from `A` to `A'` are the connections
on `ℝ × M` in temporal gauge that restrict to `A` at the time `0` and to `A'` at the time `1`. -/
theorem isPath_iff_exists_connection (e : OrientedFrame o) {B : ℝ → Form M} :
    IsPath A A' B ↔ B 0 = A ∧ B 1 = A' ∧
      ∃ C : Gauge.Connection (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × M) (specialUnitaryGroup (Fin 2) ℂ),
        ∀ t x, C (t, x) ![((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 3)))] = 0 ∧
          ∀ a, C (t, x) ![((0 : ℝ), (e.toFun a x : EuclideanSpace ℝ (Fin 3)))] =
            toMatrix (B t a x) := by
  have he := isLocalFrameOn_cylinderFrame e.isFrame
  rw [preimage_univ] at he
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun ⟨hB, hs⟩ => ?_, fun ⟨C, hC⟩ => ?_⟩
  · let b : Fin 4 → ℝ × M → ℍ[ℝ] := Fin.cons 0 fun a p => B p.1 a p.2
    have hb (k : Fin 4) : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (b k) :=
      Fin.cases contMDiff_const hs k
    have hb0 (k : Fin 4) (p : ℝ × M) : (b k p).re = 0 :=
      Fin.cases (motive := fun k => (b k p).re = 0) rfl (fun a => (hB p.1 a).2 p.2) k
    refine ⟨⟨Manifold.ofFrame he fun k p => toMatrix (b k p), Manifold.isSmoothForm_ofFrame he
      fun k => toMatrixCLM.contDiff.comp_contMDiff (hb k), fun p v => ?_⟩, fun t x =>
        ⟨(Manifold.ofFrame_apply_frame he (fun k p => toMatrix (b k p)) 0 (t, x)).trans
          (map_zero toMatrix), fun a =>
            Manifold.ofFrame_apply_frame he (fun k p => toMatrix (b k p)) a.succ (t, x)⟩⟩
    rw [show v = ![v 0] from funext fun i => by fin_cases i; rfl, Manifold.ofFrame_apply]
    simp only [← map_smul, ← map_sum]
    exact Quaternion.toMatrix_mem_lieAlgebra (Finset.sum_induction _ (fun q : ℍ[ℝ] => q.re = 0)
      (fun p q hp hq => by simp [hp, hq]) rfl fun k _ => by simp [hb0])
  · have hre (t : ℝ) (a : Fin 3) (x : M) : (B t a x).re = 0 := by
      have h := ((Gauge.mem_lieAlgebra_specialUnitaryGroup_iff _).1 (C.mem_lieAlgebra' (t, x)
        ![((0 : ℝ), (e.toFun a x : EuclideanSpace ℝ (Fin 3)))])).2
      simpa [Quaternion.trace_toMatrix] using
        (congrArg Matrix.trace ((hC t x).2 a)).symm.trans h
    have hs (a : Fin 3) : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
        fun p : ℝ × M => B p.1 a p.2 := by
      have h := Manifold.IsSmoothForm.contMDiff_apply_vectorField C.smooth'
        (contMDiffOn_univ.1 (he.contMDiffOn a.succ))
      exact (ofMatrixCLM.contDiff.comp_contMDiff h).congr fun p =>
        (Quaternion.ofMatrixCLM_toMatrix _).symm.trans
          (congrArg ofMatrixCLM ((hC p.1 p.2).2 a).symm)
    exact ⟨fun t a => ⟨(hs a).comp (contMDiff_const.prodMk contMDiff_id), hre t a⟩, hs⟩

omit [IsManifold (𝓡 3) ∞ M] in
/-- **Any two connections are joined by a path** (`InstantonFloer.Closed.IsPath`). -/
theorem exists_isPath_of_isConnection (hA : IsConnection A) (hA' : IsConnection A') :
    ∃ B : ℝ → Form M, IsPath A A' B :=
  ⟨fun t => (1 - t) • A + t • A', by simp, by simp,
    fun t => (hA.smul (1 - t)).add (hA'.smul t),
    fun a => ((contMDiff_const.sub contMDiff_fst).smul ((hA a).1.comp contMDiff_snd)).add
      (contMDiff_fst.smul ((hA' a).1.comp contMDiff_snd))⟩

end InstantonFloer.Closed
