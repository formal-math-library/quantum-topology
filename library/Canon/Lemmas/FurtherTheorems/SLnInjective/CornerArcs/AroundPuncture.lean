/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.BadArcs.Vanishing

/-!
# Upward arcs around a boundary puncture

## Main results

* `FurtherTheorems.SLnInjective.isotopic_riseWeb_of_isOrientedCorner`: two upward arcs around a
  boundary puncture in one direction are isotopic if the heights of their ends are in one order.
* `FurtherTheorems.SLnInjective.exists_isCornerArc_isotopic`: such an arc is isotopic to a corner arc.
-/

open scoped Manifold ContDiff
open Set Function Surface

noncomputable section

namespace FurtherTheorems.SLnInjective

open Skein SLnTriangle RiseArcs SLnQuantumTrace

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {n : ℕ}
  {ψ : EuclideanHalfSpace 2 → S}

/-- The points of the standard curve lie in the chart. -/
theorem norm_lt_of_mem_cornerCurve {x : EuclideanHalfSpace 2} (hx : x ∈ cornerCurve) :
    x ≠ 0 ∧ ‖x.1‖ < 3 := by
  have hx' : 4 * x.1 0 = 1 - x.1 1 ^ 2 := hx
  refine ⟨fun h => ?_, ?_⟩
  · rw [h] at hx'
    change 4 * (0 : ℝ) = 1 - (0 : ℝ) ^ 2 at hx'
    norm_num at hx'
  · have h2 : 0 ≤ x.1 0 := x.2
    have h3 : ‖x.1‖ ^ 2 = x.1 0 ^ 2 + x.1 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
        sq_abs]
    nlinarith [norm_nonneg x.1]

/-- Upward arcs around a boundary puncture in one direction are isotopic if the heights of their
ends are in the same order. -/
theorem isotopic_riseWeb_of_isOrientedCorner (hψ : IsOrientedCorner o ψ) {e : ℝ}
    (he : e = 1 ∨ e = -1) {b b' : ℝ → puncturedHalfPlane} {c c' : ℝ → S} {η η' : ℝ → ℝ}
    (hc : IsArcs (𝓡∂ 2) fun _ : Fin 1 => c) (hc' : IsArcs (𝓡∂ 2) fun _ : Fin 1 => c')
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, ψ (shrink (b t)) = c t)
    (hb' : ∀ t ∈ Icc (0 : ℝ) 1, ψ (shrink (b' t)) = c' t)
    (h0 : 0 < e * (b 0).1.1 1) (h1 : 0 < -e * (b 1).1.1 1)
    (h0' : 0 < e * (b' 0).1.1 1) (h1' : 0 < -e * (b' 1).1.1 1)
    (hs : IsSeparated (𝓡∂ 2) (fun _ : Fin 1 => c) (fun _ => η) fun _ _ => False)
    (hs' : IsSeparated (𝓡∂ 2) (fun _ : Fin 1 => c') (fun _ => η') fun _ _ => False)
    (hη : η 0 < η 1 ↔ η' 0 < η' 1) (s : Fin 1 → Bool → Fin n) :
    (riseWeb hc hs s).Isotopic (riseWeb hc' hs' s) := by
  have he' : -e = 1 ∨ -e = -1 := by
    rcases he with rfl | rfl <;> simp
  have hemb := isOpenEmbedding_comp_shrink hψ
  have hcont : ∀ {c : ℝ → S} {b : ℝ → puncturedHalfPlane} (_ : IsArcs (𝓡∂ 2) fun _ : Fin 1 => c)
      (_ : ∀ t ∈ Icc (0 : ℝ) 1, ψ (shrink (b t)) = c t), ContinuousOn b (Icc 0 1) := fun hc hb =>
    hemb.isInducing.continuousOn_iff.2 ((hc.contMDiffOn 0).continuousOn.congr hb)
  have hzero : ∀ {c : ℝ → S} {b : ℝ → puncturedHalfPlane} (_ : IsArcs (𝓡∂ 2) fun _ : Fin 1 => c)
      (_ : ∀ t ∈ Icc (0 : ℝ) 1, ψ (shrink (b t)) = c t) (x : Bool),
      (b (endTime x)).1.1 0 = 0 := fun {c b} hc hbc x => by
    rw [← PuncturedHalfPlane.mem_boundary_iff, ← mem_boundary_comp_shrink_iff hψ,
      hbc _ (endTime_mem_Icc x)]
    exact (hc.mem_boundary_iff 0 _ (endTime_mem_Icc x)).2 (by cases x <;> simp [endTime])
  have e0 := ofPunctured_fst_eq he (hzero hc hb false) h0
  have e1 := ofPunctured_fst_eq he' (hzero hc hb true) h1
  have e0' := ofPunctured_fst_eq he (hzero hc' hb' false) h0'
  have e1' := ofPunctured_fst_eq he' (hzero hc' hb' true) h1'
  refine isotopic_riseWeb_of_isStrip isStrip_puncturedHalfPlane (isLocalDiffeomorph_comp_shrink hψ)
    hemb.injective (mem_boundary_comp_shrink_iff hψ) (hcont hc hb) (hcont hc' hb') hc hc' hb hb'
    (e0.trans e0'.symm) (e1.trans e1'.symm) (fun h => ?_) hs hs' hη s
  have h2 := e0.symm.trans (h.trans e1)
  rcases he with rfl | rfl <;> norm_num at h2

/-- The projection of the lift of an arc. -/
theorem fst_image_carrier_riseWeb {c : ℝ → S} {η : ℝ → ℝ} (hc : IsArcs (𝓡∂ 2) fun _ : Fin 1 => c)
    (hs : IsSeparated (𝓡∂ 2) (fun _ : Fin 1 => c) (fun _ => η) fun _ _ => False)
    (s : Fin 1 → Bool → Fin n) : Prod.fst '' (riseWeb hc hs s).carrier = c '' Icc 0 1 := by
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨i, -⟩ | ⟨k, t, ht, rfl⟩ := (FramedWeb.mem_carrier_iff_of_frames_eq rfl).1 hp
    · exact i.elim0
    · exact ⟨t, ht, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨_, (FramedWeb.mem_carrier_iff_of_frames_eq rfl).2 (Or.inr ⟨0, t, ht, rfl⟩), rfl⟩

/-- **An upward arc around a boundary puncture is isotopic to a corner arc.** -/
theorem exists_isCornerArc_isotopic (hψ : IsOrientedCorner o ψ) {b : ℝ → puncturedHalfPlane}
    {c : ℝ → S} {η : ℝ → ℝ} (hc : IsArcs (𝓡∂ 2) fun _ : Fin 1 => c)
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, ψ (shrink (b t)) = c t)
    (hs : IsSeparated (𝓡∂ 2) (fun _ : Fin 1 => c) (fun _ => η) fun _ _ => False)
    (s : Fin 1 → Bool → Fin n) :
    ((b 0).1.1 1 < 0 → 0 < (b 1).1.1 1 →
      ∃ W, IsCornerArc o (s 0 false) (s 0 true) W ∧ (riseWeb hc hs s).Isotopic W) ∧
    (0 < (b 0).1.1 1 → (b 1).1.1 1 < 0 →
      ∃ W, IsCornerArc o (s 0 true) (s 0 false) W ∧ (riseWeb hc hs s).Isotopic W) := by
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, arch (fun t => 2 * t - 1) t ∈ cornerCurve := fun t ht =>
    image_arch ▸ mem_image_of_mem _ ht
  have hex : ∀ t ∈ Icc (0 : ℝ) 1, ∃ z : puncturedHalfPlane,
      shrink z = arch (fun t => 2 * t - 1) t := fun t ht =>
    exists_shrink_eq (norm_lt_of_mem_cornerCurve (hmem t ht)).1
      (norm_lt_of_mem_cornerCurve (hmem t ht)).2
  have : Nonempty puncturedHalfPlane := ⟨b 0⟩
  choose! b₀ hb₀ using hex
  have hsign : (b₀ 0).1.1 1 < 0 ∧ 0 < (b₀ 1).1.1 1 := by
    obtain ⟨r, hr, h⟩ := exists_shrink_apply (b₀ 0)
    obtain ⟨r', hr', h'⟩ := exists_shrink_apply (b₀ 1)
    have h1 := h 1
    have h1' := h' 1
    rw [hb₀ _ (by simp), arch_val_one] at h1 h1'
    exact ⟨by nlinarith, by nlinarith⟩
  obtain ⟨δ, hδ, hη⟩ : ∃ δ : ℝ, δ ≠ 0 ∧ (η 0 < η 1 ↔ δ * 0 < δ * 1) := by
    by_cases h : η 0 < η 1
    exacts [⟨1, one_ne_zero, iff_of_true h (by simp)⟩, ⟨-1, by simp, iff_of_false h (by simp)⟩]
  have hs₀ : ∀ c : ℝ → S, IsSeparated (𝓡∂ 2) (fun _ : Fin 1 => c) (fun _ t => δ * t)
      fun _ _ => False := fun c => isSeparated_single (by fun_prop) fun _ => by simpa using hδ.symm
  have hA := isArcs_arch hψ
  have e0 : arch (fun t => 2 * t - 1) 0 ∈ {x ∈ cornerCurve | x.1 1 = -1} :=
    ⟨hmem 0 (by simp), by rw [arch_val_one]; norm_num⟩
  have e1 : arch (fun t => 2 * t - 1) 1 ∈ {x ∈ cornerCurve | x.1 1 = 1} :=
    ⟨hmem 1 (by simp), by rw [arch_val_one]; norm_num⟩
  refine ⟨fun h0 h1 => ⟨riseWeb hA (hs₀ _) s, ⟨ψ, hψ, ?_, .inl ?_⟩, ?_⟩,
    fun h0 h1 => ⟨riseWeb (isArcs_reverse hA) (hs₀ _) s, ⟨ψ, hψ, ?_, .inr ?_⟩, ?_⟩⟩
  · rw [fst_image_carrier_riseWeb, ← image_arch, ← image_comp]
    rfl
  · exact isSimpleArc_riseWeb hA _ s (mem_image_of_mem ψ e0) (mem_image_of_mem ψ e1)
  · exact isotopic_riseWeb_of_isOrientedCorner hψ (.inr rfl) hc hA hb
      (fun t ht => congrArg ψ (hb₀ t ht)) (by linarith) (by linarith) (by linarith) (by linarith) _
      _ hη s
  · rw [fst_image_carrier_riseWeb, ← image_arch, ← image_comp]
    refine Set.ext fun x => ⟨?_, ?_⟩ <;> rintro ⟨t, ht, rfl⟩ <;>
      exact ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, by simp⟩
  · exact isSimpleArc_riseWeb (isArcs_reverse hA) _ s (by simpa using mem_image_of_mem ψ e1)
      (by simpa using mem_image_of_mem ψ e0)
  · refine isotopic_riseWeb_of_isOrientedCorner hψ (.inl rfl) (b' := fun t => b₀ (1 - t)) hc
      (isArcs_reverse hA) hb
      (fun t ht => congrArg ψ (hb₀ _ ⟨by linarith [ht.2], by linarith [ht.1]⟩)) (by linarith)
      (by linarith) (by simpa using hsign.2) (by simpa using hsign.1) _ _ hη s

end FurtherTheorems.SLnInjective
