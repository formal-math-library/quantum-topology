/-
Smooth positive frames of oriented three-manifolds.
-/
import Canon.InstantonFloer.Closed.Connection
import Canon.Lemmas.Manifold.Orientation.Basic
import Canon.Lemmas.Manifold.Orientation.Frame
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.LinearAlgebra.Matrix.Gershgorin

/-!
# Smooth positive frames

A continuous coframe of a compact three-manifold gives a smooth frame, and a frame of a connected
manifold or its opposite is positive.

## Main results

* `FurtherProofs.SurgeryFrame.exists_isLocalFrameOn`: a continuous coframe gives a smooth frame.
* `FurtherProofs.SurgeryFrame.nonempty_orientedFrame_of_isLocalFrameOn`: a positive frame.
-/

open Set Function Module InstantonFloer.Closed
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.SurgeryFrame

/-- Vectors near the standard basis are independent. -/
theorem linearIndependent_of_near {w : Fin 3 → EuclideanSpace ℝ (Fin 3)}
    (h : ∀ i, dist (w i) (EuclideanSpace.single i 1) < 1 / 3) : LinearIndependent ℝ w := by
  have hij (i j : Fin 3) : |w i j - EuclideanSpace.single i (1 : ℝ) j| < 1 / 3 :=
    (PiLp.norm_apply_le (w i - EuclideanSpace.single i 1) j).trans_lt
      ((dist_eq_norm _ _).symm.trans_lt (h i))
  have hdet : (Matrix.of fun i j => w i j).det ≠ 0 := by
    refine det_ne_zero_of_sum_row_lt_diag fun i => ?_
    have h1 : 2 / 3 < |w i i| := by
      have := abs_sub_lt_iff.1 (hij i i)
      simp at this
      exact lt_abs.2 (.inl (by linarith))
    have h2 (j) (hj : j ∈ Finset.univ.erase i) : |w i j| < 1 / 3 := by
      simpa [(Finset.ne_of_mem_erase hj)] using hij i j
    calc _ < ∑ j ∈ Finset.univ.erase i, (1 / 3 : ℝ) := Finset.sum_lt_sum_of_nonempty ⟨i + 1, by
            fin_cases i <;> decide⟩ h2
      _ = 2 / 3 := by simp; norm_num
      _ < _ := h1
  exact (Matrix.linearIndependent_rows_of_det_ne_zero hdet).of_comp
    (WithLp.linearEquiv 2 ℝ _).toLinearMap

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- A compact manifold with a continuous coframe has a smooth frame. -/
theorem exists_isLocalFrameOn [T2Space M] [CompactSpace M]
    (A : (x : M) → TangentSpace (𝓡 3) x →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
    (hA : ∀ x, Bijective (A x))
    (hc : Continuous fun v : TangentBundle (𝓡 3) M => A v.proj v.2) :
    ∃ f : Fin 3 → (x : M) → TangentSpace (𝓡 3) x,
      IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ := by
  have key (i : Fin 3) := exists_contMDiffSection_forall_mem_convex_of_local (𝓡 3) (n := ⊤)
    (F_fiber := EuclideanSpace ℝ (Fin 3)) (TangentSpace (𝓡 3) (M := M))
    (fun x => A x ⁻¹' Metric.ball (EuclideanSpace.single i 1) (1 / 3))
    (fun x => (convex_ball _ _).linear_preimage (A x)) fun x => by
      obtain ⟨w, hw⟩ := (hA x).2 (EuclideanSpace.single i 1)
      obtain ⟨U, hU, hs⟩ := FiberBundle.exists_contMDiffOn_extend (k := ∞) (𝓡 3)
        (EuclideanSpace ℝ (Fin 3)) w
      refine ⟨_, Filter.inter_mem hU (((hc.comp_continuousOn hs.continuousOn).continuousAt
        hU).preimage_mem_nhds (Metric.isOpen_ball.mem_nhds ?_)), _, hs.mono inter_subset_left,
        fun y hy => hy.2⟩
      simp [hw]
  choose s hs using key
  have hl (x : M) : LinearIndependent ℝ fun i => s i x :=
    (linearIndependent_of_near fun i => hs i x).of_comp (A x)
  exact ⟨fun i => s i, fun {x} _ => hl x, fun {x} _ => (hl x).span_eq_top_of_card_eq_finrank
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm |>.ge, fun i =>
    (s i).contMDiff.contMDiffOn⟩

/-- A frame of a connected manifold or its opposite is positive. -/
theorem nonempty_orientedFrame_of_isLocalFrameOn [ConnectedSpace M]
    (o : Manifold.Orientation (𝓡 3) M) {f : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
    (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ f univ) :
    Nonempty (OrientedFrame o) := by
  let b (x : M) := hf.toBasisAt (mem_univ x)
  rcases Manifold.Orientation.eq_or_eq_neg o ⟨_,
    Manifold.Orientation.eventually_map_frame_orientation finrank_euclideanSpace_fin b fun i => by
      simpa only [b, IsLocalFrameOn.toBasisAt_coe] using
        (contMDiffOn_univ.1 (hf.contMDiffOn i)).continuous⟩ with rfl | rfl
  · exact ⟨f, hf, fun _ => rfl⟩
  have hb (x : M) (i : Fin 3) : (b x).unitsSMul (fun _ => -1) i = -f i x := by
    simp [b, Basis.unitsSMul_apply]
  have hg : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (fun i x => -f i x) univ :=
    ⟨fun {x} _ => by simpa only [← hb] using ((b x).unitsSMul _).linearIndependent,
      fun {x} _ => by simpa only [← hb] using ((b x).unitsSMul _).span_eq.ge,
      fun i => (hf.contMDiffOn i).neg_section⟩
  refine ⟨_, hg, fun x => ?_⟩
  have h : hg.toBasisAt (mem_univ x) = (b x).unitsSMul fun _ => -1 :=
    Basis.eq_of_apply_eq fun i => by rw [hb, hg.toBasisAt_coe]
  rw [h, Basis.orientation_reindex, Basis.orientation_unitsSMul, Finset.prod_const,
    Finset.card_fin, Odd.neg_one_pow (by decide), inv_neg_one, Module.Ray.neg_units_smul, one_smul,
    Orientation.reindex_neg, ← Basis.orientation_reindex]
  rfl

end FurtherProofs.SurgeryFrame
