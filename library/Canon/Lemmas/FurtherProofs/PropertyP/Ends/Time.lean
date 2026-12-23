/-
The time of a system of torus ends is an exhaustion of bounded slope.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.End
import Canon.Lemmas.FurtherProofs.PropertyP.Linear.Exhaustion
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# The time on torus ends

The derivatives of the time along the frame of the manifold are the entries of the first row of the
turn, so they are bounded by one on the ends.

## Main results

* `FurtherProofs.PropertyP.IsTorusTime.frameDeriv_time`: the derivatives of the time.
* `FurtherProofs.PropertyP.IsEndSystem.isExhaustion`: the time is an exhaustion.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Matrix

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M]
  {κ : Type*} {τ : M → ℝ} {Φ : κ → TorusEnd e G}

/-- The derivatives of the time along the frame. -/
theorem IsTorusTime.frameDeriv_time (h : IsTorusTime τ Φ) (k : κ) {t : ℝ} (ht : 0 < t)
    (x : Fin 3 → ℝ) (j : Fin 4) : frameDeriv e j τ ((Φ k).toFun (t, x)) = (Φ k).turn x 0 j := by
  have hO : IsOpen {p : ℝ × (Fin 3 → ℝ) | 0 < p.1} := isOpen_lt continuous_const continuous_fst
  have hd : MDifferentiableAt 𝓘(ℝ, ℝ × (Fin 3 → ℝ)) I (Φ k).toFun (t, x) :=
    ((Φ k).contMDiffOn_toFun.contMDiffAt (hO.mem_nhds ht)).mdifferentiableAt (by simp)
  have hτ : MDifferentiableAt I 𝓘(ℝ) τ ((Φ k).toFun (t, x)) :=
    h.contMDiff.mdifferentiableAt (by simp)
  have hfst : τ ∘ (Φ k).toFun =ᶠ[𝓝 (t, x)] Prod.fst := by
    filter_upwards [hO.mem_nhds (show 0 < (t, x).1 from ht)] with p hp using h.height k p.1 p.2 hp
  have hcomp := (hτ.hasMFDerivAt.comp (t, x) hd.hasMFDerivAt).mfderiv
  rw [hfst.mfderiv_eq] at hcomp
  have h1 : (Φ k).turn x *ᵥ (fun j => frameDeriv e j τ ((Φ k).toFun (t, x))) = Pi.single 0 1 := by
    funext i
    have h2 := congrArg (fun L : ℝ × (Fin 3 → ℝ) →L[ℝ] ℝ => L (endBasis i)) hcomp
    have h3 : (endBasis i).1 = (Fin.cons 1 (Φ k).length : Fin 4 → ℝ) i *
        ∑ j, (Φ k).turn x i j * frameDeriv e j τ ((Φ k).toFun (t, x)) := by
      rw [mfderiv_eq_fderiv, fderiv_fst] at h2
      refine h2.trans ((congrArg (mfderiv I 𝓘(ℝ) τ ((Φ k).toFun (t, x)))
        ((Φ k).mfderiv_toFun t x i ht)).trans ?_)
      rw [map_smul, map_sum]
      simp only [map_smul]
      rfl
    change ∑ j, (Φ k).turn x i j * frameDeriv e j τ ((Φ k).toFun (t, x)) = _
    revert h3
    refine Fin.cases (fun h3 => ?_) (fun i h3 => ?_) i
    · simpa [endBasis] using h3.symm
    · simpa [endBasis, ((Φ k).length_pos i).ne'] using h3.symm
  have h4 : ((Φ k).turn x)ᵀ * (Φ k).turn x = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (Fin 4) ℝ).1
      (Matrix.mem_specialOrthogonalGroup_iff.1 ((Φ k).turn_mem x)).1
  have h5 := congrArg (((Φ k).turn x)ᵀ *ᵥ ·) h1
  simp only [Matrix.mulVec_mulVec, h4, Matrix.one_mulVec] at h5
  rw [congrFun h5 j]
  simp

/-- The derivatives of the time are at most one. -/
theorem IsTorusTime.abs_frameDeriv_le (h : IsTorusTime τ Φ) {x : M} (hx : 0 < τ x) (i : Fin 4) :
    |frameDeriv e i τ x| ≤ 1 := by
  obtain ⟨k, y, hy⟩ := h.exists_eq x hx
  rw [← hy, h.frameDeriv_time k hx]
  exact entry_norm_bound_of_unitary
    (Matrix.mem_specialOrthogonalGroup_iff.1 ((Φ k).turn_mem y)).1 0 i

/-- A proper function whose slope is bounded far out is an exhaustion. -/
theorem isExhaustion_of_abs_frameDeriv_le [IsManifold I ∞ M] (he : IsLocalFrameOn I E ∞ e univ)
    (hτ : ContMDiff I 𝓘(ℝ) ∞ τ) (hc : ∀ r, IsCompact {x | τ x ≤ r}) {r D : ℝ}
    (hD : ∀ x i, r < τ x → |frameDeriv e i τ x| ≤ D) : IsExhaustion e τ where
  contMDiff := hτ
  isCompact_le := hc
  exists_bound := by
    have h1 : ∀ i, Continuous (frameDeriv e i τ) := fun i =>
      (contMDiff_frameDeriv (contMDiffOn_univ.1 (he.contMDiffOn i)) hτ).continuous
    choose B hB using fun i => (hc r).exists_bound_of_continuousOn (h1 i).continuousOn
    refine ⟨max D (∑ i, |B i|), fun x i => ?_⟩
    rcases le_or_gt (τ x) r with hx | hx
    · exact ((hB i x hx).trans (le_abs_self _)).trans ((Finset.single_le_sum (f := fun i => |B i|)
        (fun i _ => abs_nonneg _) (Finset.mem_univ i)).trans (le_max_right _ _))
    · exact (hD x i hx).trans (le_max_left _ _)

/-- **The time is an exhaustion of bounded slope.** -/
theorem IsEndSystem.isExhaustion [IsManifold I ∞ M] (h : IsEndSystem τ Φ)
    (he : IsLocalFrameOn I E ∞ e univ) : IsExhaustion e τ :=
  isExhaustion_of_abs_frameDeriv_le he h.contMDiff h.isCompact_le fun _ i hx =>
    h.abs_frameDeriv_le hx i

end FurtherProofs.PropertyP
