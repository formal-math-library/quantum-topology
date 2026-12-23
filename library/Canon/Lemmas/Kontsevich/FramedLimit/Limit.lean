/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Kontsevich.FramedLimit.DegreeOne
import Canon.Lemmas.Kontsevich.FramedLimit.GroupLike
import Canon.Lemmas.Kontsevich.FramedLimit.PushFamilyExists
import Canon.Lemmas.Kontsevich.FramedLimit.ReducedLimit
import Canon.Lemmas.Kontsevich.FramedSplitting
import Canon.Lemmas.Kontsevich.FramedTerms

/-!
# The framed Kontsevich integral as a limit

Let the framing of a Morse knot `K` be horizontal to first order at the critical points of the
height.  For small `u` the series `Z(K, K_u)` of the knot and its push-off is group-like with
`w / 2` in degree one, `w` being the self-linking number, so it is the lift of its unframed part
times `exp (w Θ / 2)`.  The unframed part tends to the Kontsevich integral of `K`, hence `Z(K, K_u)`
tends to the framed Kontsevich integral.

## Main results

* `IsPushFamily.preliminaryFramedIntegral_eq`: the splitting of `Z(K, K_u)` for small `u`.
* `Kontsevich.FramedLimit.tendsto_preliminaryFramedIntegral`: the limit.
-/

open ChordDiagram MeasureTheory Set Filter Topology
open scoped Manifold

noncomputable section

namespace Kontsevich.FramedLimit

open Invariance

variable {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1} {G : ℝ → Knot3} {c : ℕ}
  {s : Fin (c + 1) → ℝ} {up : Fin c → Bool} {ξ : Fin c → ℝ → ℝ → ℝ} {δ : ℝ}

namespace IsPushFamily

/-- The terms of `Z(K, K_u)` are the iterated integrals of the chords between the edges of `K` and
`K_u`. -/
theorem term_eq (h : IsPushFamily K G s up ξ δ) {u : ℝ} (hu : u ∈ Ioo 0 δ) (m : ℕ) :
    (preliminaryFramedIntegral K u m : Space ℂ 1) = (pushChords G s up ξ u).term m := by
  have h0 := h.presentsBy h.zero_mem
  have hint := h.integrable_form hu
  unfold pushChords at hint ⊢
  rw [h.zero] at h0 hint ⊢
  exact preliminaryFramedIntegral_term_eq K u (h.apply_eq u (mem_Ioo_neg_of_mem_Ioo hu)) h0
    (h.presentsBy (mem_Ioo_neg_of_mem_Ioo hu)) hint m

/-- **The splitting of `Z(K, K_u)`.**  For small `u` the series is the lift of its unframed part
times `exp (w Θ / 2)`, where `w` is the self-linking number of the framing. -/
theorem preliminaryFramedIntegral_eq (h : IsPushFamily K G s up ξ δ) {w : ℤ}
    (hw : K.IsSelfLinkingNumber w) {u : ℝ} (hu : u ∈ Ioo 0 δ) :
    preliminaryFramedIntegral K u =
      framedIntegral.toFramed (Space.Completed.toReduced ℂ 1 (preliminaryFramedIntegral K u)) *
        framedIntegral.expTheta ((w : ℂ) / 2) := by
  have hu' := mem_Ioo_neg_of_mem_Ioo hu
  have hform := h.integrable_form hu
  have hfoot := h.measurable_foot hu
  obtain ⟨P, hP0, hP1, hP⟩ := h.exists_linkingNumber_eq hw hu
  have hsplit := eq_foldr_expTheta_toFramed (preliminaryFramedIntegral K u)
    ((h.term_eq hu 0).trans (ChordFamily.term_zero _))
    (fun n => by
      simp only [h.term_eq hu]
      exact ChordFamily.comul_term _ hform hfoot n)
    (fun _ => (w : ℂ) / 2) (fun d => by
      rw [Subsingleton.elim d 0, h.term_eq hu, ChordFamily.onlyOn_term_one _ hform hfoot, ← hP]
      exact sum_integral_mixedChords_form (h.presentsBy h.zero_mem) (h.presentsBy hu')
        (h.isMorse h.zero_mem) (h.isMorse hu') P hP0 hP1 hform)
  rw [mul_comm]
  exact hsplit

/-- The unframed part of `Z(K, K_u)` tends to the Kontsevich integral of `K`, tested with linear
forms. -/
theorem tendsto_toReduced (h : IsPushFamily K G s up ξ δ) (m : ℕ)
    (φ : ReducedSpace ℂ 1 →ₗ[ℂ] ℂ) :
    Tendsto (fun u => φ (Space.toReduced ℂ 1 (preliminaryFramedIntegral K u m : Space ℂ 1)))
      (𝓝[>] 0) (𝓝 (φ (integral.term K.toLink m))) := by
  refine (h.tendsto_value m φ).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT h.pos] with u hu
  rw [h.term_eq hu]
  exact (ChordFamily.map_term _ (h.integrable_form hu) (h.measurable_foot hu) m
    (φ ∘ₗ Space.toReduced ℂ 1)).symm

end IsPushFamily

/-- **The framed Kontsevich integral is a limit.**  Let `K` be a framed Morse knot with self-linking
number `w` whose framing is horizontal to first order at the critical points of the height.  Then
in every degree `Z(K, K_ε)` tends, as `ε > 0` tends to zero, to the framed Kontsevich integral
`ι(Z(K)) · exp (w Θ / 2)`. -/
theorem tendsto_preliminaryFramedIntegral (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1)
    (hM : K.toLink.IsMorse)
    (hK : ∀ x, deriv (K.toLink.height 0) x = 0 →
      K.framing 0 x 2 = 0 ∧ deriv (fun y => K.framing 0 y 2) x = 0)
    {w : ℤ} (hw : K.IsSelfLinkingNumber w) (m : ℕ) (φ : Space ℂ 1 →ₗ[ℂ] ℂ) :
    Tendsto (fun ε => φ (preliminaryFramedIntegral K ε m)) (𝓝[>] 0)
      (𝓝 (φ (framedIntegral K.toLink (fun _ => w) m))) := by
  obtain ⟨G, c, s, up, ξ, δ, h⟩ := exists_isPushFamily K hM hK
  have hlim : ∀ p : ℕ × ℕ, Tendsto (fun u => φ (unframedSection ℂ 1
      (Space.toReduced ℂ 1 (preliminaryFramedIntegral K u p.1 : Space ℂ 1)) *
        (framedIntegral.expTheta ((w : ℂ) / 2) p.2 : Space ℂ 1))) (𝓝[>] 0)
      (𝓝 (φ (unframedSection ℂ 1 (integral.term K.toLink p.1) *
        (framedIntegral.expTheta ((w : ℂ) / 2) p.2 : Space ℂ 1)))) := fun p =>
    h.tendsto_toReduced p.1 (φ ∘ₗ LinearMap.mulRight ℂ
      (framedIntegral.expTheta ((w : ℂ) / 2) p.2 : Space ℂ 1) ∘ₗ unframedSection ℂ 1)
  have hsum := tendsto_finsetSum (Finset.HasAntidiagonal.antidiagonal m) fun p _ => hlim p
  have hgoal : φ (framedIntegral K.toLink (fun _ => w) m : Space ℂ 1) =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m,
        φ (unframedSection ℂ 1 (integral.term K.toLink p.1) *
          (framedIntegral.expTheta ((w : ℂ) / 2) p.2 : Space ℂ 1)) := by
    rw [framedIntegral_eq_mul, Space.Completed.mul_apply, map_sum]
    rfl
  rw [hgoal]
  refine hsum.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT h.pos] with u hu
  conv_rhs => rw [h.preliminaryFramedIntegral_eq hw hu, Space.Completed.mul_apply, map_sum]
  rfl

end Kontsevich.FramedLimit

end
