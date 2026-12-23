/-
Frames with given fields near the fixed points of a map of the manifold.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.NeckFrame
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Frames near a retract

A manifold has a frame, and a second frame is given on an open part of it.  If a map of the manifold
to this part fixes the points of a compact set, then the manifold has a frame which is equal to the
second one near this set: the difference of the two frames at the image of a point changes the first
frame.  So a circle that is a retract is no obstruction.

## Main results

* `FurtherProofs.PropertyP.exists_frame_eventually_eq`
-/

open scoped Manifold ContDiff Topology Matrix
open Set Module Manifold Manifold.ClosedBall Filter

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M] {n : ℕ} {e f : Fin n → (x : M) → TangentSpace I x}

/-- **Given fields near a retract.**  The fields `f` on the open set `V` have the orientation of the
frame `e`, and the map `r` with values in `V` fixes the points of the compact set `C`.  Then a frame
with the orientation of `e` is equal to `f` near `C`. -/
theorem exists_frame_eventually_eq (he : IsLocalFrameOn I E ∞ e univ) {V : Set M} (hV : IsOpen V)
    (hf : ∀ i, ∀ x ∈ V,
      ContMDiffAt I (I.prod 𝓘(ℝ, E)) ∞ (fun x => (⟨x, f i x⟩ : TangentBundle I M)) x)
    (hpos : ∀ x ∈ V, frameVectors he f x ∈ PositiveFrames n) {r : M → M} (hr : ContMDiff I I ∞ r)
    (hrV : ∀ x, r x ∈ V) {C : Set M} (hC : IsCompact C) (hrC : ∀ x ∈ C, r x = x) :
    ∃ e' : Fin n → (x : M) → TangentSpace I x, IsLocalFrameOn I E ∞ e' univ ∧
      (∀ x, frameVectors he e' x ∈ PositiveFrames n) ∧ ∀ᶠ x in 𝓝ˢ C, ∀ i, e' i x = f i x := by
  have hB : ∀ x ∈ V, ∀ i j, ContMDiffAt I 𝓘(ℝ) ∞ (fun x => frameVectors he f x i j) x :=
    fun x hx i j => (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.contMDiff.contMDiffAt.comp x
      (contMDiffAt_pi_space.1 (contMDiffAt_frameRotation he (fun i => hf i x hx) (hpos x hx)).1 i)
  let m : ℝ → M → Matrix (Fin n) (Fin n) ℝ := fun t x => Matrix.of fun i j =>
    frameVectors he f (r x) i j + t * (frameVectors he f x i j - frameVectors he f (r x) i j)
  have hm0 : ∀ x, 0 < (m 0 x).det := fun x => by
    simpa [m] using mem_positiveFrames_iff.1 (hpos _ (hrV x))
  -- the matrices near the compact set
  have hU : ∀ x ∈ C, ∀ᶠ y in 𝓝 x, ∀ t ∈ Icc (0 : ℝ) 1, 0 < (m t y).det := fun x hx => by
    have hxV : x ∈ V := hrC x hx ▸ hrV x
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t _ => ?_
    have hc : ContinuousAt (fun z : M × ℝ => (m z.2 z.1).det) (x, t) := by
      have h1 : ∀ i j, ContinuousAt (fun z : M × ℝ => frameVectors he f z.1 i j) (x, t) :=
        fun i j => (hB x hxV i j).continuousAt.comp_of_eq continuousAt_fst rfl
      have h2 : ∀ i j, ContinuousAt (fun z : M × ℝ => frameVectors he f (r z.1) i j) (x, t) :=
        fun i j => ContinuousAt.comp_of_eq (g := fun x => frameVectors he f x i j)
          (hB _ (hrV x) i j).continuousAt (hr.continuous.comp continuous_fst).continuousAt rfl
      exact (continuous_id.matrix_det.continuousAt (x := m t x)).comp_of_eq
        (f := fun z : M × ℝ => m z.2 z.1) (continuousAt_pi.2 fun i => continuousAt_pi.2 fun j =>
          (h2 i j).add (continuousAt_snd.mul ((h1 i j).sub (h2 i j)))) rfl
    refine hc.eventually (lt_mem_nhds ?_)
    have h1 : m t x = m 0 x := by
      ext i j
      simp [m, hrC x hx]
    show 0 < (m t x).det
    rw [h1]
    exact hm0 x
  have := Manifold.locallyCompact_of_finiteDimensional I (M := M)
  let U : Set M := interior {x ∈ V | ∀ t ∈ Icc (0 : ℝ) 1, 0 < (m t x).det}
  obtain ⟨l, hl0, hl1, hl⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed I (n := ⊤)
    isOpen_interior.isClosed_compl hC.isClosed (s := Uᶜ) (disjoint_compl_left_iff_subset.2
      fun x hx => mem_interior_iff_mem_nhds.2 (by
        filter_upwards [hV.mem_nhds (hrC x hx ▸ hrV x), hU x hx] with y hy hy' using ⟨hy, hy'⟩))
  have hdet : ∀ x, 0 < (m (l x) x).det := fun x => by
    by_cases hx : x ∈ U
    · exact (interior_subset hx).2 _ (hl x)
    · rw [hl0.self_of_nhdsSet x hx]
      exact hm0 x
  have hm : ∀ i j, ContMDiff I 𝓘(ℝ) ∞ fun x => m (l x) x i j := fun i j x => by
    have h1 : ∀ y, ContMDiffAt I 𝓘(ℝ) ∞ (fun x => frameVectors he f (r x) i j) y := fun y =>
      ContMDiffAt.comp (g := fun x => frameVectors he f x i j) y (hB _ (hrV y) i j) (hr y)
    by_cases hx : x ∈ U
    · exact (h1 x).add ((l.contMDiff x).mul ((hB x (interior_subset hx).1 i j).sub (h1 x)))
    · refine (h1 x).congr_of_eventuallyEq ?_
      filter_upwards [hl0.filter_mono (nhds_le_nhdsSet hx)] with y hy
      simp [m, hy]
  obtain ⟨he', hpos'⟩ := isLocalFrameOn_sum_smul he hm hdet
  refine ⟨_, he', hpos', ?_⟩
  filter_upwards [hl1] with x hx i
  conv_rhs => rw [← sum_frameVectors he f x i]
  exact Finset.sum_congr rfl fun j _ => by simp [m, hx]

end FurtherProofs.PropertyP
