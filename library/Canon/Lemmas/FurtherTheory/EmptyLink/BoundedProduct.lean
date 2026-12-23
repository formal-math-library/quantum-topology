/-
Products of bounded functions of Sobolev class on a closed three-manifold.
-/
import Canon.Lemmas.FurtherTheory.EmptyLink.CovariantSobolev
import Canon.Lemmas.SeibergWitten.GaugeGroup.Group

/-!
# Products of bounded functions of Sobolev class

On a closed three-manifold the bounded functions of class `L²_k` are closed under products, for
every `k`, and a bounded function of class `L²_{k+1}` multiplies `L²_k`.

* `FurtherTheory.EmptyLink.memFrameL2Sobolev_bilin_of_bound`: the second fact.
* `FurtherTheory.EmptyLink.memFrameL2Sobolev_bilin_of_bounds`: the first one.
-/

open Set MeasureTheory Module Manifold
open scoped Manifold ContDiff Quaternion

noncomputable section

namespace FurtherTheory.EmptyLink

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}
  {he : IsLocalFrameOn I E ∞ e univ}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V']
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- A bilinear expression in a bounded function of class `L²_{k+1}` and one of class `L²_k` is of
class `L²_k`. -/
theorem memFrameL2Sobolev_bilin_of_bound (hE : finrank ℝ E = 3) (B : V →L[ℝ] V' →L[ℝ] W) {k : ℕ}
    {f : M → V} {f' : M → V'} (hf : MemFrameL2Sobolev he (k + 1) f) {C : ℝ}
    (hC : ∀ᵐ x ∂frameVolume e, ‖f x‖ ≤ C) (hf' : MemFrameL2Sobolev he k f') :
    MemFrameL2Sobolev he k fun x => B (f x) (f' x) := by
  induction k generalizing f' with
  | zero => exact SeibergWitten.memLp_bilin_of_ae_norm_le B hf.1.1 hC hf'
  | succ k ih =>
    obtain ⟨h0, g, hg⟩ := hf
    obtain ⟨h0', g', hg'⟩ := id hf'
    exact ⟨SeibergWitten.memLp_bilin_of_ae_norm_le B h0.1 hC h0',
      fun i x => B (g i x) (f' x) + B (f x) (g' i x), fun i =>
      ⟨SobolevEmbedding.isWeakFrameDeriv_bilin he B h0 (fun j => (hg j).2.memLp)
        (fun j => (hg j).1) h0' (hg' i).2.memLp (hg' i).1,
        ((hg i).2.bilin hE B hf').add (ih (MemFrameL2Sobolev.of_succ ⟨h0, g, hg⟩) (hg' i).2)⟩⟩

/-- A bilinear expression in two bounded functions of class `L²_k` is of class `L²_k`. -/
theorem memFrameL2Sobolev_bilin_of_bounds (hE : finrank ℝ E = 3) (B : V →L[ℝ] V' →L[ℝ] W) {k : ℕ}
    {f : M → V} {f' : M → V'} (hf : MemFrameL2Sobolev he k f) {C : ℝ}
    (hC : ∀ᵐ x ∂frameVolume e, ‖f x‖ ≤ C) (hf' : MemFrameL2Sobolev he k f') {C' : ℝ}
    (hC' : ∀ᵐ x ∂frameVolume e, ‖f' x‖ ≤ C') :
    MemFrameL2Sobolev he k fun x => B (f x) (f' x) := by
  cases k with
  | zero => exact SeibergWitten.memLp_bilin_of_ae_norm_le B hf.1 hC hf'
  | succ k =>
    obtain ⟨h0, g, hg⟩ := id hf
    obtain ⟨h0', g', hg'⟩ := id hf'
    exact ⟨SeibergWitten.memLp_bilin_of_ae_norm_le B h0.1 hC h0',
      fun i x => B (g i x) (f' x) + B (f x) (g' i x), fun i =>
      ⟨SobolevEmbedding.isWeakFrameDeriv_bilin he B h0 (fun j => (hg j).2.memLp)
        (fun j => (hg j).1) h0' (hg' i).2.memLp (hg' i).1,
        (memFrameL2Sobolev_bilin_of_bound hE B.flip hf' hC' (hg i).2).add
          (memFrameL2Sobolev_bilin_of_bound hE B hf hC (hg' i).2)⟩⟩

end FurtherTheory.EmptyLink
