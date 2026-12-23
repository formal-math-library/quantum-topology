/-
The time of a product end is an exhaustion of bounded slope.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Index.CylinderFrame
import Canon.Lemmas.FurtherProofs.PropertyP.Index.ProductEnd
import Canon.Lemmas.FurtherProofs.PropertyP.Linear.Exhaustion
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# The time on product ends

The derivatives of the time along the frame of the manifold are the entries of the first row of the
turn, so they are bounded by one on the end.

## Main results

* `FurtherProofs.PropertyP.IsProductPart.frameDeriv_time`: the derivatives of the time.
* `FurtherProofs.PropertyP.IsProductEnd.isExhaustion`: the time is an exhaustion.
-/

open scoped Manifold ContDiff Topology
open Set Manifold
open InstantonFloer (cylinderFrame)

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {G : Type*} [Group G] [MulAction G N] [MulAction G M]
  {f : Fin 3 → (y : N) → TangentSpace J y} {e : Fin 4 → (x : M) → TangentSpace I x} {τ : M → ℝ}
  {R : N → Matrix (Fin 4) (Fin 4) ℝ} {j : OpenPartialHomeomorph (ℝ × N) M}

/-- The points of a product part. -/
theorem IsProductPart.exists_eq {S : Set ℝ} (h : IsProductPart G f e S τ R j) {x : M}
    (hx : τ x ∈ S) : ∃ y : N, j (τ x, y) = x :=
  ⟨(j.symm x).2, by rw [← h.symm_fst hx, Prod.mk.eta, j.right_inv (h.target_eq.superset hx)]⟩

/-- The time is smooth on a product part. -/
theorem IsProductPart.contMDiffOn_time {S : Set ℝ} (h : IsProductPart G f e S τ R j) :
    ContMDiffOn I 𝓘(ℝ) ∞ τ (τ ⁻¹' S) :=
  (contMDiff_fst.comp_contMDiffOn (h.contMDiffOn_symm.mono h.target_eq.superset)).congr
    fun _ hx => (h.symm_fst hx).symm

/-- The derivatives of the time along the frame of a product part. -/
theorem IsProductPart.frameDeriv_time {S : Set ℝ} (h : IsProductPart G f e S τ R j) {p : ℝ × N}
    (hp : p.1 ∈ S) (k : Fin 4) : frameDeriv e k τ (j p) = R p.2 0 k := by
  have h0 : τ ⁻¹' S ∈ 𝓝 (j p) := by
    rw [show τ ⁻¹' S = j.target from h.target_eq.symm]
    exact j.open_target.mem_nhds (j.map_source (h.mem_source hp))
  rw [← h.frameDeriv_comp hp ((h.contMDiffOn_time.contMDiffAt h0).mdifferentiableAt (by simp))]
  have h1 : (fun q => τ (j q)) =ᶠ[𝓝 p] Prod.fst := by
    filter_upwards [h.eventually_mem hp] with q hq using h.height q hq
  have h2 : frameDeriv (turnedFrame f R) k Prod.fst p =
      ∑ i, R p.2 i k * frameDeriv (cylinderFrame f) i Prod.fst p := by
    unfold frameDeriv turnedFrame
    rw [map_sum]
    simp only [map_smul]
    rfl
  have h3 : frameDeriv (turnedFrame f R) k (fun q => τ (j q)) p =
      frameDeriv (turnedFrame f R) k Prod.fst p := by
    unfold frameDeriv
    rw [h1.mfderiv_eq]
    rfl
  rw [h3, h2]
  simp [frameDeriv_cylinderFrame_fst]

namespace IsProductEnd

variable (h : IsProductEnd G f e τ R j)
include h

/-- The points with positive time are those of the end. -/
theorem exists_eq {x : M} (hx : 0 < τ x) : ∃ y : N, j (τ x, y) = x :=
  h.isProductPart.exists_eq hx

/-- **The time is an exhaustion of bounded slope.** -/
theorem isExhaustion [CompactSpace N] [IsManifold I ∞ M] (he : IsLocalFrameOn I E ∞ e univ)
    (hτ : ContMDiff I 𝓘(ℝ) ∞ τ) {r : ℝ} (hr : 0 < r) (hc : IsCompact {x | τ x ≤ r}) :
    IsExhaustion e τ where
  contMDiff := hτ
  isCompact_le := fun s => by
    have h1 : IsCompact (j '' (Icc r s ×ˢ (univ : Set N))) :=
      (isCompact_Icc.prod isCompact_univ).image_of_continuousOn
        (j.continuousOn.mono fun p hp => h.mem_source (hr.trans_le hp.1.1))
    refine (hc.union h1).of_isClosed_subset (isClosed_le hτ.continuous continuous_const)
      fun x hx => ?_
    rcases le_or_gt (τ x) r with hxr | hxr
    · exact Or.inl hxr
    · obtain ⟨y, hy⟩ := h.exists_eq (hr.trans hxr)
      exact Or.inr ⟨(τ x, y), ⟨⟨hxr.le, hx⟩, mem_univ _⟩, hy⟩
  exists_bound := by
    have h0 : ∀ i, Continuous (frameDeriv e i τ) := fun i =>
      (contMDiff_frameDeriv (contMDiffOn_univ.1 (he.contMDiffOn i)) hτ).continuous
    choose B hB using fun i => hc.exists_bound_of_continuousOn (h0 i).continuousOn
    refine ⟨1 + ∑ i, |B i|, fun x i => ?_⟩
    have hs : |B i| ≤ ∑ i, |B i| :=
      Finset.single_le_sum (f := fun i => |B i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)
    rcases le_or_gt (τ x) r with hx | hx
    · exact ((hB i x hx).trans (le_abs_self _)).trans (by linarith)
    · obtain ⟨y, hy⟩ := h.exists_eq (hr.trans hx)
      have h1 := entry_norm_bound_of_unitary
        (Matrix.mem_specialOrthogonalGroup_iff.1 (h.turn_mem y)).1 0 i
      rw [← hy, h.isProductPart.frameDeriv_time (hr.trans hx)]
      exact h1.trans (by linarith [abs_nonneg (B i)])

end IsProductEnd

end FurtherProofs.PropertyP
