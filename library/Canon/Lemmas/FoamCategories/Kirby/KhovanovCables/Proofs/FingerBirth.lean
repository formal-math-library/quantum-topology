/-
Births of fingers over a straight horizontal piece of a link.
-/
import Canon.Bridge.Proofs.KhRTwo.Records
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.FlatFinger
import Canon.Lemmas.Knot.SkeinTriple.Column
import Canon.Lemmas.FurtherTheorems.TangleCobordism.ClosedSteps.Region
import Canon.Lemmas.FurtherProofs.LasagnaAlgebra.MirrorCobordism

/-!
# Births of fingers

A finger that is born as a round circle over a straight horizontal piece of a link is the birth of a
circle in the plane.

## Main results

* `FoamCat.KirbyColour.exists_isBirthStep_of_fingerSet`.
-/

open scoped Manifold
open Diagram Set
open KhRTwo (mirrorRecord)
open FurtherProofs.LasagnaAlgebra (mirrorCobordism)

namespace FoamCat.KirbyColour

variable {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {m : Fin n → ℕ}
  {T : Knot.Tube L} {ε : ℝ} {i : Fin n} {y : Parallel m → ℝ} {θ₀ d : ℝ}
  {w : EuclideanSpace ℝ (Fin 3)} {X Y : DrawnLink} {S : Knot.LinkCobordism X.link Y.link}
  {v : ℝ → ℝ → ℝ} {R : ℝ → ℝ} {ρ τ : ℝ}

/-- **The birth of a finger as a round circle** of the radius `√(R t)` is a birth step. -/
theorem exists_isBirthStep_of_fingerSet (hT : T.IsRibbon ε) (hf : IsFlatSpot T i w θ₀ d)
    (hS : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p, (p, t) ∈ S.carrier ↔ p ∈ fingerSet T i y (v t))
    (hρ : 0 < ρ) (hρd : ρ ≤ d) (hρy : ∀ l, ρ < ε * |Real.arctan (y ⟨i, l⟩)|) (hρε : ρ ≤ ε)
    (hτ : τ ∈ Ioo (0 : ℝ) 1)
    (hround : ∀ t ∈ Icc (0 : ℝ) 1, ∀ s, |s| ≤ d → v t (θ₀ + s) = (R t - s ^ 2) / ε ^ 2)
    (hneg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ θ, (∀ k : ℤ, d < |θ - θ₀ - k * (2 * Real.pi)|) → v t θ < 0)
    (hper : ∀ t, Function.Periodic (v t) (2 * Real.pi))
    (hR : ∀ t ∈ Icc (0 : ℝ) 1, R t < ρ ^ 2 ∧ (t < τ → R t < 0) ∧ (τ < t → 0 < R t)) :
    ∃ s, s.kind = .birth ∧
      Knot.IsBirthStep (mirrorRecord X).frame (mirrorRecord Y).frame (mirrorCobordism S) s := by
  have hε := hT.1
  have hW := hf.sq_add_sq_pos
  set W := w 0 ^ 2 + w 1 ^ 2 with hWdef
  have hdist : ∀ s u : ℝ, ‖vertProj (L i θ₀ + s • w - u • leftNormal w) - vertProj (L i θ₀)‖ ^ 2 =
      W * (s ^ 2 + u ^ 2) := IsFlatSpot.norm_vertProj_sub_sq _ w
  have hball : ∀ s u : ℝ, vertProj (L i θ₀ + s • w - u • leftNormal w) ∈
      Metric.closedBall (vertProj (L i θ₀)) (√W * ρ) ↔ s ^ 2 + u ^ 2 ≤ ρ ^ 2 := fun s u => by
    rw [mem_closedBall_iff_norm, ← sq_le_sq₀ (norm_nonneg _) (by positivity), hdist, mul_pow,
      Real.sq_sqrt hW.le, mul_le_mul_iff_right₀ hW]
  -- outside the disc there are only the parallels
  have hout : ∀ t ∈ Icc (0 : ℝ) 1, ∀ p,
      vertProj p ∉ Metric.closedBall (vertProj (L i θ₀)) (√W * ρ) →
        (p ∈ fingerSet T i y (v t) ↔ ∃ (a : Parallel m) (θ : ℝ), T a.1 (θ, (y a : ℂ)) = p) := by
    refine fun t ht p hp => ⟨?_, Or.inl⟩
    rintro (h | ⟨θ, x, hx, rfl⟩)
    · exact h
    obtain ⟨k, hk⟩ : ∃ k : ℤ, |θ - θ₀ - k * (2 * Real.pi)| ≤ d := by
      by_contra! h
      exact (sq_nonneg _).not_gt (hx.trans_lt (hneg t ht θ h))
    have e : θ = θ₀ + (θ - θ₀ - k * (2 * Real.pi)) + k * (2 * Real.pi) := by ring
    have hTp : Function.Periodic (fun θ => T i (θ, (x : ℂ))) (2 * Real.pi) :=
      fun θ => T.periodic i θ x
    have h1 := hround t ht _ hk
    rw [← (hper t).int_mul k, ← e, ← hx, eq_div_iff (by positivity)] at h1
    refine (hp ?_).elim
    rw [e, show T i (_, (x : ℂ)) = _ from hTp.int_mul k _, hf.apply hT hk, hball]
    linarith [(hR t ht).1]
  obtain ⟨s, hk, hs⟩ := FurtherTheorems.TangleCobordism.exists_tracksStatic .birth
    (mirrorRecord X).frame (mirrorRecord Y).frame
  refine ⟨s, hk, vertProj (L i θ₀), √W * ρ, -(L i θ₀ 2), τ, fun t => W * R t, by positivity, hτ.1,
    hτ.2, fun t ht x hx => ?_, fun t ht x hx => ?_, fun t ht => ?_, hs⟩
  · replace hx : vertProj (Knot.mirrorMap x) ∉ Metric.closedBall (vertProj (L i θ₀)) (√W * ρ) := by
      rwa [Knot.vertProj_mirrorMap]
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    obtain ⟨δ, hδ, hb⟩ := S.bottom'
    exact (hS t ht _).trans (((hout t ht _ hx).trans (hout 0 h0 _ hx).symm).trans
      ((hS 0 h0 _).symm.trans (((hb 0 hδ).1 _).trans
        (FurtherProofs.LasagnaAlgebra.mem_carrier_mirror X.link x).symm)))
  · obtain ⟨s, u, hsu⟩ := hf.exists_vertProj_eq (Knot.mirrorMap x)
    have h1 : s ^ 2 + u ^ 2 ≤ ρ ^ 2 := by
      rw [← hball, ← hsu, Knot.vertProj_mirrorMap]
      exact hx
    have h2 : |s| ≤ d := (abs_le_of_sq_le_sq (by nlinarith [sq_nonneg u]) hρ.le).trans hρd
    have h3 : |u| ≤ ρ := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg s]) hρ.le
    refine (hS t ht _).trans ((hf.mem_fingerSet_iff hT (hper t) h2 ?_
      (fun l h => ?_) hsu).trans ?_)
    · nlinarith [Real.pi_gt_three]
    · rw [h, abs_mul, abs_of_pos hε] at h3
      exact h3.not_gt (hρy l)
    · rw [← Knot.vertProj_mirrorMap x, hsu, hdist, Knot.mirrorMap_apply_two, neg_eq_iff_eq_neg,
        hround t ht s h2, mul_div_cancel₀ _ (by positivity), mul_right_inj' hW.ne',
        eq_sub_iff_add_eq']
  · obtain ⟨h1, h2, h3⟩ := hR t ht
    rw [mul_pow, Real.sq_sqrt hW.le]
    exact ⟨fun h => mul_neg_of_pos_of_neg hW (h2 h), fun h => ⟨mul_pos hW (h3 h),
      mul_lt_mul_of_pos_left h1 hW⟩⟩

end FoamCat.KirbyColour
