/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.SLnCut.Transverse

/-!
# Transversality read from the oriented framed points of a web

A web is transverse to a wall if its oriented framed points over the wall have transverse
directions and upward framings and their heights on each component of the wall are different.

## Main statement

* `FurtherTheorems.SLnInjective.isTransverse_of_frames`
-/

open scoped Manifold ContDiff Topology
open Set Skein

noncomputable section

namespace FurtherTheorems.SLnInjective

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {n : ℕ} {A : Set S} {W : FramedWeb I S n}

/-- **Transversality read from the oriented framed points.** -/
theorem isTransverse_of_frames (hb : Disjoint A (I.boundary S)) (hv : ∀ p ∈ W.vertices, p.1 ∉ A)
    (h : ∀ x ∈ W.frames, x.1.1 ∈ A → ∃ U ∈ 𝓝 x.1.1, ∃ φ : S → ℝ, ContMDiffOn I 𝓘(ℝ) ∞ φ U ∧
      A ∩ U = {z ∈ U | φ z = 0} ∧ mfderiv I 𝓘(ℝ) φ x.1.1 (show E × ℝ from x.2.1).1 ≠ 0 ∧
      ∃ a r : ℝ, 0 < r ∧ @Eq (E × ℝ) x.2.2 (a • (show E × ℝ from x.2.1) + ((0 : E), r)))
    (hh : ∀ p ∈ W.carrier, ∀ q ∈ W.carrier, p.1 ∈ A → q.1 ∈ A →
      connectedComponentIn A p.1 = connectedComponentIn A q.1 → p.2 = q.2 → p = q) :
    W.IsTransverse A := by
  obtain ⟨nC, nE, c, e, s, hp, hf, hvx, hs⟩ := W.exists_param
  refine ⟨nC, nE, c, e, s, hp, hf, hvx, hs, ?_⟩
  have key : ∀ (F : ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)) (S' : Set ℝ) (t : ℝ),
      framedPoints F S' ⊆ webFrames c e → IsFramedCurve F S' → S' ∈ 𝓝 t → (F t).proj.1 ∈ A →
      IsTransverseAtB I A (fun r => (F r).proj.1) t ∧ ∃ a r : ℝ, 0 < r ∧ @Eq (E × ℝ) (F t).2
        (a • (show E × ℝ from curveVelocity F S' t) + ((0 : E), r)) := by
    intro F S' t hFW hF hS' hA
    let v : E × ℝ := curveVelocity F S' t
    let w : E × ℝ := (F t).2
    have hx : (⟨(F t).proj, v, w⟩ : TangentPair (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)) ∈ webFrames c e :=
      hFW ⟨t, mem_of_mem_nhds hS', 1, 1, 0, one_pos, one_pos,
        tangentPair_ext rfl (one_smul ℝ v).symm
          (show w = (1 : ℝ) • w + (0 : ℝ) • v by simp)⟩
    obtain ⟨U, hU, φ, hφ, hAU, hd, a, r, hr, ha⟩ := h _ (hf ▸ hx) hA
    exact ⟨⟨U, hU, φ, hφ, hAU, _, hd,
      hasDerivAt_comp_velocity hS' ((hφ.contMDiffAt hU).mdifferentiableAt (by simp)) hF.1⟩,
      a, r, hr, ha⟩
  refine ⟨fun x hx => ?_, fun i t ht => key (c i) univ t ?_ (hp.1 i).1 Filter.univ_mem ht,
    fun i t ht hA => key (e i) (Icc 0 1) t ?_ (hp.2.1 i).1 (Icc_mem_nhds ht.1 ht.2) hA, ?_⟩
  · refine hv (endFrame e x).proj ?_ hx
    rw [hvx]
    refine ⟨?_, x, rfl⟩
    rw [← I.compl_boundary]
    exact disjoint_left.1 hb hx
  · exact fun x hx => Or.inl (mem_iUnion.2 ⟨i, hx⟩)
  · exact fun x hx => Or.inr (mem_iUnion.2 ⟨i, hx⟩)
  · rwa [← hf]

end FurtherTheorems.SLnInjective
