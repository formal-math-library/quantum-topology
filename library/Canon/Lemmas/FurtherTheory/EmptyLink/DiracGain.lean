/-
Weak solutions of systems of Dirac type gain one derivative.
-/
import Canon.Lemmas.Manifold.FrameDiracType.Regularity
import Canon.Lemmas.FurtherTheory.EmptyLink.CovariantSobolev
import Canon.Lemmas.FurtherProofs.PropertyP.Regularity.Derivative

/-!
# The gain of one derivative for systems of Dirac type

On a closed manifold with a frame, a square integrable weak solution of `∑ i, σ i (e i f) = h`,
where the `σ i` satisfy the Clifford relations, is of class `L²_{k+1}` if `h` is of class `L²_k`:
its derivatives along the frame solve the same system with the commutators in the right side.

* `FurtherTheory.EmptyLink.memFrameL2Sobolev_succ_of_isWeakSolution`: the gain.
-/

open Set MeasureTheory Manifold
open FurtherProofs.PropertyP
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

namespace FurtherTheory.EmptyLink

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {e : ι → (x : M) → TangentSpace I x}
  {he : IsLocalFrameOn I E ∞ e univ}
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- **The gain of one derivative.** -/
theorem memFrameL2Sobolev_succ_of_isWeakSolution {σ : ι → F →L[ℝ] F}
    (hskew : ∀ i p q, ⟪σ i p, q⟫ = -⟪p, σ i q⟫)
    (hcl : ∀ i j p, σ i (σ j p) + σ j (σ i p) = (if i = j then (-2 : ℝ) else 0) • p) {k : ℕ}
    {f h : M → F} (hf : MemLp f 2 (frameVolume e)) (hh : MemFrameL2Sobolev he k h)
    (hfh : IsWeakSolution he σ f h) : MemFrameL2Sobolev he (k + 1) f := by
  have := isLocallyFiniteMeasure_frameVolume he
  induction k generalizing f h with
  | zero =>
    set z : M → F := fun x => ∑ i, frameDivergence he i x • σ i (f x)
    have hz : MemLp z 2 (frameVolume e) := memLp_finsetSum _ fun i _ =>
      memLp_clm_field (A := fun x => frameDivergence he i x • σ i)
        ((continuous_frameDivergence he i).smul continuous_const) hf
    have hint : ∀ {u φ : M → F}, MemLp u 2 (frameVolume e) → Continuous φ →
        Integrable (fun x => ⟪u x, φ x⟫) (frameVolume e) := fun hu hφ =>
      (hu.norm.integrable_mul ((hφ.norm).memLp_of_hasCompactSupport (p := 2)
        (HasCompactSupport.of_compactSpace _))).mono' (hu.1.inner hφ.aestronglyMeasurable)
        (ae_of_all _ fun x => by simpa using norm_inner_le_norm (𝕜 := ℝ) _ _)
    choose g hg hgw using FrameDiracType.exists_isWeakFrameDeriv_of_weakSolution he hskew hcl hf
      (hh.memLp.add hz) fun φ hφ => by
        have hP : Continuous fun x => ∑ i, σ i (frameDeriv e i φ x) :=
          continuous_finsetSum _ fun i _ => (σ i).continuous.comp
            (continuous_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i).continuous
              (hφ.of_le (by simp)) le_rfl)
        simp only [Pi.add_apply, inner_add_left]
        rw [integral_add (hint hh.memLp hφ.continuous) (hint hz hφ.continuous),
          hfh φ hφ (HasCompactSupport.of_compactSpace φ), ← sub_eq_iff_eq_add,
          ← integral_sub (hint hf hP) (hint hz hφ.continuous), ← integral_neg]
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        simp only [z, inner_sum, sum_inner, real_inner_smul_left, hskew, ← Finset.sum_neg_distrib,
          ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by
          rw [map_add, map_smul, inner_add_right, real_inner_smul_right]
          ring
    exact ⟨hf, g, fun i => ⟨hgw i, hg i⟩⟩
  | succ k ih =>
    have hfk := ih hf hh.of_succ hfh
    obtain ⟨-, g, hg⟩ := id hfk
    have hj : IsLocalJet he f g := ⟨fun K _ => hf.restrict K,
      fun i K _ => (hg i).2.memLp.restrict K, fun i => (hg i).1⟩
    obtain ⟨-, h', hh'⟩ := id hh
    have hgh : (fun x => ∑ i, σ i (g i x)) =ᵐ[frameVolume e] h :=
      (isWeakSolution_of_isWeakFrameDeriv σ (hf.locallyIntegrable one_le_two)
        hj.isWeakFrameDeriv).ae_eq hfh (MemLp.locallyIntegrable (memLp_finsetSum _ fun i _ =>
          (σ i).comp_memLp' (hg i).2.memLp) one_le_two) (hh.memLp.locallyIntegrable one_le_two)
    refine ⟨hf, g, fun j => ⟨(hg j).1, ih (hg j).2.memLp ?_
      (hj.isWeakSolution_deriv hgh (hh' j).1)⟩⟩
    refine (hh' j).2.add (MemFrameL2Sobolev.sum _ fun i _ => (MemFrameL2Sobolev.sum _ fun l _ =>
      (hg l).2.clm_field (A := fun x => structureFunction he i j l x • ContinuousLinearMap.id ℝ F)
        ((contMDiff_structureFunction he i j l).smul contMDiff_const)).clm_comp (σ i))

end FurtherTheory.EmptyLink
