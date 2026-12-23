/-
The integral of a framed knot and its push-offs tends to the Kontsevich integral of the knot among
unframed chord diagrams.
-/
import Canon.Lemmas.Kontsevich.Pushoff.FormBound
import Canon.Lemmas.Kontsevich.Pushoff.WordLimit
import Canon.Lemmas.Kontsevich.Pushoff.TermLimit

/-!
# The limit of the integral of a framed knot and its push-offs, among unframed chord diagrams

Let `K` be a framed knot in Morse position whose framing is horizontal near the critical points of
the height.  Modulo the diagrams with an isolated chord, the integral `Z(K, K_ε)` tends to the
Kontsevich integral of `K` for `ε → 0`.

## Main results

* `Kontsevich.Pushoff.IsArcs.exists_approaches`: the push-offs tend to the knot in the sense of
  `Kontsevich.Pushoff.Approaches`.
* `Kontsevich.Pushoff.IsArcs.tendsto_term`: the limit in every degree.
-/

open ChordDiagram Set Filter
open scoped Topology

noncomputable section

namespace Kontsevich

namespace Pushoff

open Invariance

variable {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1} {G : ℝ → Knot3} {c : ℕ}
  {s : Fin (c + 1) → ℝ} {up : Fin c → Bool} {ξ : Fin c → ℝ → ℝ → ℝ} {ε η : ℝ}

namespace IsArcs

/-- At a height of an edge the point of the edge on a copy tends to the point of the knot. -/
theorem tendsto_edgeParam (h : IsArcs K G s up ξ ε η) {f : Fin c} {t : ℝ}
    (ht : ((family G s up ξ).pic 0).Alive f t) :
    Tendsto (fun u => edgeParam (G u) s f t) (𝓝 0) (𝓝 (edgeParam (G 0) s f t)) := by
  have hΛ : Ioo (-ε) ε ∈ 𝓝 (0 : ℝ) := isOpen_Ioo.mem_nhds h.zero_mem
  have hmem : ∀ u ∈ Ioo (-ε) ε, ((u, t) : ℝ × ℝ) ∈ {p : ℝ × ℝ | p.1 ∈ Ioo (-ε) ε ∧
      min ((G p.1).height 0 (s f.castSucc)) ((G p.1).height 0 (s f.succ)) < p.2 ∧
      p.2 < max ((G p.1).height 0 (s f.castSucc)) ((G p.1).height 0 (s f.succ))} := by
    intro u hu
    refine ⟨hu, ?_, ?_⟩
    · exact (h.arcs.lo_eq hu f).symm.trans_lt ((h.lo_eq hu f).trans_lt ht.1)
    · exact ht.2.trans_eq ((h.hi_eq hu f).symm.trans (h.arcs.hi_eq hu f))
  have h1 : Tendsto (fun u => ξ f u t) (𝓝 0) (𝓝 (ξ f 0 t)) :=
    ((h.arcs.contDiffOn_ξ f).continuousOn (0, t) (hmem 0 h.zero_mem)).tendsto.comp
      (tendsto_nhdsWithin_iff.2 ⟨(Continuous.prodMk_left t).tendsto 0,
        Filter.eventually_of_mem hΛ hmem⟩)
  rw [h.edgeParam_eq h.zero_mem ht]
  refine h1.congr' ?_
  filter_upwards [hΛ] with u hu
  exact (h.edgeParam_eq hu ht).symm

/-- The push-offs of a framed knot tend to the knot. -/
theorem exists_approaches (h : IsArcs K G s up ξ ε η) :
    ∃ C : ℝ, Approaches (G 0) ((family G s up ξ).pic 0) s G
      (fun u f => (family G s up ξ).pos f u) η C := by
  have hΛ : Ioo (-ε) ε ∈ 𝓝 (0 : ℝ) := isOpen_Ioo.mem_nhds h.zero_mem
  obtain ⟨d, hd, hdist⟩ := exists_mul_abs_le_norm_shiftPoint_sub K
  obtain ⟨C, hC, hform⟩ := exists_mixedForm_le_edgeWeight isOpen_Ioo h.zero_mem h.arcs h.morse
    (fun _ _ _ => rfl) (fun u hu j => h.height_critical hu j) hd (by
      filter_upwards [hdist, hΛ] with u hu huΛ x y
      rw [h.apply u huΛ, h.apply_zero]
      exact hu x y)
  have hite : ∀ {p q : Prop} {_ : Decidable p} {_ : Decidable q} {x : ℝ}, (p → q) → 0 ≤ x →
      (if p then x else 0) ≤ if q then x else 0 := by
    intro p q _ _ x hpq hx
    by_cases hp : p
    · rw [if_pos hp, if_pos (hpq hp)]
    · rw [if_neg hp]
      split_ifs
      exacts [hx, le_rfl]
  refine ⟨C, h.arcs.presentsBy h.zero_mem, h.morse.pic isOpen_Ioo h.zero_mem, h.eta_pos, hC, ?_,
    ?_, ?_, fun e f t hef he hf => ?_, fun f t hf => ?_⟩
  · filter_upwards [nhdsWithin_le_nhds hΛ] with u hu using h.presentsBy hu
  · filter_upwards [nhdsWithin_le_nhds hΛ] with u hu
    exact h.height_eq u hu
  · filter_upwards [nhdsWithin_mono 0 (fun u (hu : 0 < u) => hu.ne') hform] with u hu e f t he hf
    exact (hu e f t he hf).trans (add_le_add (add_le_add le_rfl
      (hite (fun h => h.2) (div_nonneg hC (abs_nonneg _))))
      (hite (fun h => h.2) (div_nonneg hC (abs_nonneg _))))
  · exact (tendsto_mixedForm isOpen_Ioo h.zero_mem h.morse (fun _ _ _ => rfl)
      (fun u hu j => h.height_critical hu j) hef he hf).mono_left nhdsWithin_le_nhds
  · exact (h.tendsto_edgeParam hf).mono_left nhdsWithin_le_nhds

/-- **The integral of a framed knot and its push-offs tends to the Kontsevich integral of the knot
among unframed chord diagrams.** -/
theorem tendsto_term (h : IsArcs K G s up ξ ε η) (m : ℕ) (ψ : ReducedSpace ℂ 1 →ₗ[ℂ] ℂ) :
    Tendsto (fun u => ψ (Space.toReduced ℂ 1 (preliminaryFramedIntegral.term K u m))) (𝓝[>] 0)
      (𝓝 (ψ (integral.term K.toLink m))) := by
  obtain ⟨C, hC⟩ := h.exists_approaches
  exact tendsto_term_of_words h (fun w g hg => hC.tendsto_integral w hg) ψ

end IsArcs

end Pushoff

end Kontsevich

end
