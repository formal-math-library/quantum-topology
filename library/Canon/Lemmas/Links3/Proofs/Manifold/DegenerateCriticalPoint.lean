import Canon.Bridge.Proofs.Waldhausen.Sweep.Polynomials
import Canon.Lemmas.Manifold.Morse
import Canon.Published3.Manifold.DegenerateCriticalPoint

/-!
# Degenerate critical points of a family on a vector space

`Canon.BirthJet.IsDegenerateJet` describes the degenerate points of a smooth family of functions on
a vector space `E` by the derivatives of one function on `ℝ × E`.  The official
`Published3.IsDegenerateCriticalPoint` is a notion for functions on a manifold.  On a vector space
they agree.

## Main results

* `Published3.Links.BirthJet.isDegenerateCriticalPoint_iff`: the degenerate points agree.
-/

open Filter Manifold
open Canon.BirthJet (IsDegenerateJet contDiffOn_dir differentiableAt_of_mem dir spaceD
  spaceD_dir_comm)
open scoped ContDiff Manifold Topology

namespace Published3.Links.BirthJet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {G : ℝ × E → ℝ} {U : Set (ℝ × E)}
  {s : ℝ} {x : E}

/-- The differential in space is the derivative of the function at the given time. -/
theorem spaceD_eq_fderiv (h : DifferentiableAt ℝ G (s, x)) :
    spaceD G (s, x) = fderiv ℝ (fun y => G (s, y)) x :=
  (HasFDerivAt.comp (g := G) x h.hasFDerivAt (hasFDerivAt_prodMk_right (𝕜 := ℝ) s x)).fderiv.symm

variable (hU : IsOpen U) (hG : ContDiffOn ℝ ∞ G U) (hz : (s, x) ∈ U)
include hU hG hz

/-- The differential in space of the derivative in a direction `v` is the second derivative of the
function at the given time, evaluated on `v`. -/
theorem spaceD_dir_eq_fderiv_fderiv (v : E) :
    spaceD (dir v G) (s, x) = fderiv ℝ (fderiv ℝ fun y => G (s, y)) x v := by
  ext u
  rw [spaceD_dir_comm hU hG hz v u,
    spaceD_eq_fderiv (differentiableAt_of_mem hU (contDiffOn_dir hU hG u) hz)]
  have h1 : (fun y => dir u G (s, y)) =ᶠ[𝓝 x] fun y => fderiv ℝ (fun y => G (s, y)) y u := by
    filter_upwards [(Continuous.prodMk_right s).continuousAt.preimage_mem_nhds (hU.mem_nhds hz)]
      with y hy
    rw [dir, spaceD_eq_fderiv (differentiableAt_of_mem hU hG hy)]
  have h2 : ContDiffAt ℝ ∞ (fun y => G (s, y)) x :=
    (hG.contDiffAt (hU.mem_nhds hz)).comp x (contDiffAt_const.prodMk contDiffAt_id)
  have h3 : DifferentiableAt ℝ (fderiv ℝ fun y => G (s, y)) x :=
    (h2.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  rw [h1.fderiv_eq, fderiv_clm_apply h3 (differentiableAt_const u)]
  simp

/-- A point of a vector space is a degenerate critical point of the function at the time `s` of a
smooth family if and only if it is one in the sense of `Canon.BirthJet.IsDegenerateJet`, for some
vector in the kernel of the second derivative. -/
theorem isDegenerateCriticalPoint_iff [FiniteDimensional ℝ E] :
    IsDegenerateCriticalPoint 𝓘(ℝ, E) (fun y => G (s, y)) x ↔ ∃ v, IsDegenerateJet G (s, x) v := by
  have hd : DifferentiableAt ℝ (fun y => G (s, y)) x :=
    (differentiableAt_of_mem hU hG hz).comp x (by fun_prop)
  simp only [IsDegenerateJet, spaceD_eq_fderiv (differentiableAt_of_mem hU hG hz),
    spaceD_dir_eq_fderiv_fderiv hU hG hz]
  rw [IsDegenerateCriticalPoint, isNondegenerateCriticalPoint_iff_fderiv,
    isCriticalPoint_iff_fderiv]
  constructor
  · rintro ⟨-, h1, h2⟩
    rw [not_and, forall_prop_of_true h1] at h2
    push Not at h2
    obtain ⟨v, hv, h⟩ := h2
    exact ⟨v, hv, h1.2, ContinuousLinearMap.ext h⟩
  · rintro ⟨v, hv, h1, h2⟩
    refine ⟨BoundarylessManifold.isInteriorPoint, ⟨hd, h1⟩, fun h => ?_⟩
    obtain ⟨u, hu⟩ := h.2 v hv
    exact hu (by rw [h2]; rfl)

end Published3.Links.BirthJet
