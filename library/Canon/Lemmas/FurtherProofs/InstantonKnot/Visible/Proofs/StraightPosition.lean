/-
Closed curves that are straight next to a fibre.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Visible.GenericLevel
import Canon.Lemmas.FurtherProofs.InstantonKnot.Visible.Proofs.StretchedCollar
import Canon.Lemmas.FurtherProofs.InstantonKnot.Visible.StraightCollar
import Canon.Lemmas.RibbonGraph.SmoothStep

/-!
# Closed curves that are straight next to a fibre

A closed curve is moved until it consists of straight lines in a collar of a given fibre of a map to
the circle.  The collar can be almost as wide as one likes.

## Main results

* `FurtherProofs.InstantonKnot.exists_straight`
-/

noncomputable section

open Set Filter Function Topology Complex
open scoped Manifold ContDiff

namespace FurtherProofs.InstantonKnot

open PropertyP

/-- An increasing function that moves nothing off an interval and takes a part of it next to a given
point. -/
theorem exists_gather {ρ δ α η : ℝ} (hδ : 0 < δ) (hδρ : δ < ρ) (hα : α ∈ Ioo (-ρ) ρ) (hη : 0 < η) :
    ∃ (δ' : ℝ) (l : ℝ → ℝ), δ' < ρ ∧ ContDiff ℝ ∞ l ∧ (∀ t, 0 < deriv l t) ∧
      (∀ t, δ' ≤ |t| → l t = t) ∧ ∀ t, |t| ≤ δ → |l t - α| < η := by
  obtain ⟨δ', h1, h2⟩ := exists_between (max_lt hδρ (abs_lt.2 hα))
  obtain ⟨h1, h3⟩ := max_lt_iff.1 h1
  obtain ⟨κ, hκ, hκ'⟩ : ∃ κ : ℝ, 0 < κ ∧ κ * δ < min η (δ' - |α|) :=
    ⟨min η (δ' - |α|) / (2 * δ), by have := sub_pos.2 h3; positivity, by
      have h4 : 0 < min η (δ' - |α|) := lt_min hη (sub_pos.2 h3)
      have h5 : min η (δ' - |α|) / (2 * δ) * δ = min η (δ' - |α|) / 2 := by field_simp
      linarith⟩
  obtain ⟨h4, h5⟩ := lt_min_iff.1 hκ'
  have h6 := abs_le.1 (le_refl |α|)
  have hid : ∀ t : ℝ, 0 < deriv (fun t : ℝ => t) t := fun t => by simp
  obtain ⟨f, hf, hf', hfl, hfr⟩ := RibbonGraphB.exists_smooth_increasing_glue
    (contDiff_id (𝕜 := ℝ)) (g := fun t => α + κ * t) (by fun_prop) hid
    (fun t => by simpa using hκ) (a := -δ') (b := -δ) (by linarith) (by simp only [id]; nlinarith)
  obtain ⟨l, hl, hl', hll, hlr⟩ := RibbonGraphB.exists_smooth_increasing_glue hf
    (contDiff_id (𝕜 := ℝ)) hf' hid h1 (by rw [hfr δ (by linarith)]; simp only [id]; linarith)
  refine ⟨δ', l, h2, hl, hl', fun t ht => ?_, fun t ht => ?_⟩
  · rcases le_abs'.1 ht with h | h
    · rw [hll t (by linarith), hfl t h, id]
    · exact hlr t h
  · obtain ⟨h7, h8⟩ := abs_le.1 ht
    rw [hll t h8, hfr t h7, add_sub_cancel_left, abs_mul, abs_of_pos hκ]
    nlinarith

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] {w : Set N} {n : ℕ} {c : Fin n → C^∞⟮𝓡 1, Circle; 𝓡 3, N⟯}
  {E : N → ℂ} {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] [CompactSpace S] [ConnectedSpace S] {J : S × ℝ → N} {ρ δ : ℝ}

/-- **A closed curve is straight next to a fibre** after a diffeomorphism that keeps the classes of
maps to the circle. -/
theorem exists_straight (hc : IsCircles w c) (hJ : IsCollar E J ρ) (hE : IsCircleMap E)
    (hρ : ρ < Real.pi) (o : Manifold.Orientation (𝓡 3) N) (hδ : 0 < δ) (hδρ : δ < ρ) :
    ∃ (f : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N) (J' : S × ℝ → N) (F : Set S), o.Preserves o f ∧ (∀ θ, IsCircleMap θ →
        ∃ g : N → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g ∧ ∀ x, θ (f x) = θ x * exp (g x * I)) ∧
      IsCollar E J' ρ ∧ F.Finite ∧ ∀ t, |t| ≤ δ → ∀ s, f (J' (s, t)) ∈ w ↔ s ∈ F := by
  obtain ⟨α, hα, hw⟩ := hc.exists_isTransverseCurve hE hJ.pos
  have hα' : α ∈ Ioo (-ρ) ρ := ⟨by linarith [hα.1, hJ.pos], hα.2⟩
  obtain ⟨J', F, hJ', hF, hw'⟩ := exists_straight_collar hJ hE hρ hα' hw
  obtain ⟨η, hη, hw'⟩ := Metric.eventually_nhds_iff.1 hw'
  obtain ⟨δ', l, hδ', hl, hl', hl1, hlα⟩ := exists_gather hδ hδρ hα' hη
  obtain ⟨f, hfo, hf, -, -, hfθ⟩ := exists_stretch_collar hJ' hE hρ o hl hl' hδ' hl1
  refine ⟨f, J', F, hfo, hfθ, hJ', hF, fun t ht s => ?_⟩
  rw [hf s t (abs_lt.1 (ht.trans_lt hδρ))]
  exact hw' (by rw [Real.dist_eq]; exact hlα t ht) s

end FurtherProofs.InstantonKnot
