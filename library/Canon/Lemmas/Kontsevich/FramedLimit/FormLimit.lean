/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Kontsevich.FramedLimit.PushFamilyBasic
import Canon.Lemmas.Kontsevich.Invariance.FormBound

/-!
# The forms of the chords between a knot and its push-off converge

As the push-off of a framed Morse knot approaches the knot, the position and the slope of each of
its edges at a fixed height tend to those of the same edge of the knot.  So the form of the chord
between an edge of the knot and another edge of the push-off tends to the form of the two edges of
the knot.

## Main results

* `Kontsevich.FramedLimit.IsPushFamily.tendsto_pos`, `IsPushFamily.tendsto_deriv_pos`: the
  positions and the slopes of the edges converge.
* `Kontsevich.FramedLimit.IsPushFamily.tendsto_form`: the forms converge.
-/

open Set Filter Topology

noncomputable section

namespace Kontsevich.FramedLimit

open Invariance

variable {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1} {G : ℝ → Knot3} {c : ℕ}
    {s : Fin (c + 1) → ℝ} {up : Fin c → Bool} {ξ : Fin c → ℝ → ℝ → ℝ} {δ : ℝ}

namespace IsPushFamily

/-- The times and the heights of an edge at these times form an open set. -/
theorem isOpen_alive (h : IsPushFamily K G s up ξ δ) (e : Fin c) :
    IsOpen {p : ℝ × ℝ | p.1 ∈ Ioo (-δ) δ ∧ (pushPicture G s up ξ p.1).Alive e p.2} :=
  h.isMorseLikeOn.isOpen_alive isOpen_Ioo e

/-- As the push-off approaches the knot, the position of an edge at one of its heights tends to
that of the edge of the knot. -/
theorem tendsto_pos (h : IsPushFamily K G s up ξ δ) {e : Fin c} {t : ℝ}
    (he : (pushPicture G s up ξ 0).Alive e t) :
    Tendsto (fun u => (pushPicture G s up ξ u).pos e t) (𝓝 0)
      (𝓝 ((pushPicture G s up ξ 0).pos e t)) := by
  have hc := (h.isMorseLikeOn.smooth e).continuousOn.continuousAt
    ((h.isOpen_alive e).mem_nhds (x := ((0 : ℝ), t)) ⟨h.zero_mem, he⟩)
  exact hc.comp (f := fun u : ℝ => (u, t)) (by fun_prop)

/-- As the push-off approaches the knot, the slope of an edge at one of its heights tends to that
of the edge of the knot. -/
theorem tendsto_deriv_pos (h : IsPushFamily K G s up ξ δ) {e : Fin c} {t : ℝ}
    (he : (pushPicture G s up ξ 0).Alive e t) :
    Tendsto (fun u => deriv ((pushPicture G s up ξ u).pos e) t) (𝓝 0)
      (𝓝 (deriv ((pushPicture G s up ξ 0).pos e) t)) := by
  have hc := (continuousOn_deriv_snd_of_contDiffOn (h.isOpen_alive e)
    (h.isMorseLikeOn.smooth e)).continuousAt
    ((h.isOpen_alive e).mem_nhds (x := ((0 : ℝ), t)) ⟨h.zero_mem, he⟩)
  exact hc.comp (f := fun u : ℝ => (u, t)) (by fun_prop)

/-- **The forms converge.**  As the push-off approaches the knot, the form of the chord between an
edge of the knot and another edge of the push-off tends to `(4πi)⁻¹` times the signs of the two
edges times the form of the two edges of the knot. -/
theorem tendsto_form (h : IsPushFamily K G s up ξ δ) {e f : Fin c} (hef : e ≠ f)
    {t : ℝ} (he : (pushPicture G s up ξ 0).Alive e t) (hf : (pushPicture G s up ξ 0).Alive f t) :
    Tendsto (fun u => (pushChords G s up ξ u).form (e, f) t) (𝓝[>] 0)
      (𝓝 ((4 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        ((bif up e then 1 else -1) * (bif up f then 1 else -1)) *
          (pushPicture G s up ξ 0).form (e, f) t)) := by
  have hne : (pushPicture G s up ξ 0).pos e t - (pushPicture G s up ξ 0).pos f t ≠ 0 :=
    sub_ne_zero.2 (h.isMorseLikeOn.pos_ne 0 h.zero_mem e f t hef he hf)
  refine (((((tendsto_const_nhds.sub (h.tendsto_deriv_pos hf)).div
    (tendsto_const_nhds.sub (h.tendsto_pos hf)) hne).const_mul _).mono_left
      nhdsWithin_le_nhds)).congr' ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds h.zero_mem.1 h.pos)] with u hu
  exact (if_pos ⟨he, (h.alive_iff hu f t).2 hf⟩).symm

end IsPushFamily

end Kontsevich.FramedLimit

end
