/-
Definitions and first lemmas: the Laplacian of real functions.
-/
import Canon.Lemmas.Manifold.WeakFrameBilinear

/-!
# The Laplacian of real functions: definitions and first lemmas

## Main definitions

* `FurtherProofs.PropertyP.laplacian he u`: the Laplacian of a real function.
-/

open scoped Manifold ContDiff  RealInnerProductSpace Topology
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}

/-- The Laplacian of a real function for the metric of the frame. -/
def laplacian (he : IsLocalFrameOn I E ∞ e univ) (u : M → ℝ) (x : M) : ℝ :=
  ∑ i, (frameDeriv e i (frameDeriv e i u) x + frameDivergence he i x * frameDeriv e i u x)

omit [IsManifold I ∞ M] [Fintype ι] in
/-- The derivative of a function of a function. -/
theorem frameDeriv_comp_of_hasDerivAt {G : ℝ → ℝ} {g : M → ℝ} {x : M} {d : ℝ} (i : ι)
    (hG : HasDerivAt G d (g x)) (hg : MDifferentiableAt I 𝓘(ℝ) g x) :
    frameDeriv e i (fun z => G (g z)) x = d * frameDeriv e i g x := by
  have h := ((hasMFDerivAt_iff_hasFDerivAt.2 hG.hasFDerivAt).comp x hg.hasMFDerivAt).mfderiv
  refine (congrArg (fun L : TangentSpace I x →L[ℝ] ℝ => L (e i x)) h).trans ?_
  show (frameDeriv e i g x : ℝ) • d = _
  exact mul_comm _ _

/-- The Laplacian of a function of a function. -/
theorem laplacian_comp {G : ℝ → ℝ} {g : M → ℝ} (hg : ContMDiff I 𝓘(ℝ) ∞ g)
    (hG : ∀ z, ContDiffAt ℝ ∞ G (g z)) (x : M) : laplacian he (fun z => G (g z)) x =
      deriv (deriv G) (g x) * ∑ i, frameDeriv e i g x ^ 2 + deriv G (g x) * laplacian he g x := by
  have hd : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hG' : ∀ z, ContDiffAt ℝ ∞ (deriv G) (g z) := fun z => by
    have h : deriv G = fun y => fderiv ℝ G y 1 := rfl
    rw [h]
    exact ((hG z).fderiv_right (m := ∞) le_rfl).clm_apply contDiffAt_const
  have h1 : ∀ i, frameDeriv e i (fun z => G (g z)) = fun z => deriv G (g z) * frameDeriv e i g z :=
    fun i => funext fun z => frameDeriv_comp_of_hasDerivAt i ((hG z).differentiableAt hd).hasDerivAt
      (hg.mdifferentiableAt hd)
  have hs : ContMDiff I 𝓘(ℝ) ∞ fun z => deriv G (g z) := fun z =>
    (hG' z).contMDiffAt.comp z (hg z)
  rw [laplacian, laplacian, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h1, frameDeriv_fun_mul e i (hs.mdifferentiableAt hd)
    ((contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) hg).mdifferentiableAt hd),
    frameDeriv_comp_of_hasDerivAt i ((hG' x).differentiableAt hd).hasDerivAt
      (hg.mdifferentiableAt hd)]
  ring

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [BoundarylessManifold I M]

theorem continuous_laplacian {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) ∞ u) :
    Continuous (laplacian he u) :=
  continuous_finsetSum _ fun i _ => by
    have hei := contMDiff_totalSpace_of_isLocalFrameOn he i
    exact (contMDiff_frameDeriv hei (contMDiff_frameDeriv hei hu)).continuous.add
      ((continuous_frameDivergence he i).mul (contMDiff_frameDeriv hei hu).continuous)

end FurtherProofs.PropertyP
