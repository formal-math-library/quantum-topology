/-
Closing a family of tangles between two times.
-/
import Canon.Lemmas.FurtherTheorems.TangleCobordism.ClosedFamilies.Levels
import Canon.Lemmas.FurtherTheorems.TangleCobordism.ClosedFamilies.Time
import Canon.Lemmas.FurtherTheorems.TangleCobordism.Exterior.Family

/-!
# Closed families of tangles

A surface shows a family of tangles between two times and rests near these times.  Then its closed
part is the trace of a smooth family of links.

## Main definitions

* `FurtherTheorems.TangleCobordism.IsClosable`: the tangles between the two times can be closed.
* `FurtherTheorems.TangleCobordism.IsClosable.link`: the closed tangles.

## Main results

* `FurtherTheorems.TangleCobordism.IsClosable.exists_time`
-/

open Set
open scoped Manifold ContDiff Topology

namespace FurtherTheorems.TangleCobordism

open FurtherTheorems.TangleMovie (longCarrier)

variable {k l k₀ l₀ : ℕ} {T₀ : TangleB k₀ l₀} {Φ : ℝ → TangleB k l} {a b : Fin k ≃ Fin k₀} {r t : ℝ}

/-- From the time `r` to the time `t` the tangles of the smooth family `Φ` run on along the
half-lines at their ends, and they have the ends of `T₀`. -/
structure IsClosable (T₀ : TangleB k₀ l₀) (Φ : ℝ → TangleB k l) (a b : Fin k ≃ Fin k₀) (r t : ℝ) :
    Prop where
  isSmoothFamily : TangleB.IsSmoothFamily Φ
  hasRays₀ : HasRays T₀
  hasRays : ∀ τ ∈ Icc r t, HasRays (Φ τ)
  endsAgree : ∀ τ ∈ Icc r t, EndsAgree T₀ (Φ τ) a b
  width_eq : ∀ τ, (Φ τ).width = T₀.width

namespace IsClosable

variable (h : IsClosable T₀ Φ a b r t)

/-- The tangle at a time, closed. -/
noncomputable def link {τ : ℝ} (hτ : τ ∈ Icc r t) :
    Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))
      (numCyc (closePerm l l₀ a b)) :=
  closeLink h.hasRays₀ (h.hasRays τ hτ) (h.endsAgree τ hτ)

/-- Only the tangle at the time matters. -/
theorem link_eq {τ : ℝ} (hτ : τ ∈ Icc r t) {T : TangleB k l} (e : Φ τ = T) {h₀ : HasRays T₀}
    {hT : HasRays T} {hab : EndsAgree T₀ T a b} : h.link hτ = closeLink h₀ hT hab := by
  subst e
  rfl

/-- The closed tangles at times that depend smoothly on another one. -/
theorem contDiff_link {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (hI : ∀ u, θ u ∈ Icc r t)
    (i : Fin (numCyc (closePerm l l₀ a b))) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => h.link (hI p.1) i p.2 := by
  obtain ⟨h1, h2, h3, h4⟩ := h.isSmoothFamily
  refine contDiff_closeLink (F := fun u => Φ (θ u)) h.hasRays₀ (fun u => h.hasRays _ (hI u))
    (fun u => h.endsAgree _ (hI u)) ⟨fun u => ?_, fun u => ?_, fun i => ?_, fun j => ?_⟩ i
  · rw [h1, h1 (θ 0)]
  · rw [h2, h2 (θ 0)]
  · exact (h3 i).comp (f := fun p : ℝ × ℝ => (θ p.1, p.2))
      ((hθ.comp contDiff_fst).prodMk contDiff_snd)
  · exact (h4 j).comp (f := fun p : ℝ × ℝ => (θ p.1, p.2))
      ((hθ.comp contDiff_fst).prodMk contDiff_snd)

variable {m m' : ℕ} {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
  {L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m'}
  {A : Set ((ℝ × ℝ × ℝ) × ℝ)} {E : Knot.LinkCobordism L L'}

/-- The closed part of a surface that shows the family, and rests near the two times, is the trace
of the closed family, with a change of time that is affine except near the ends. -/
theorem exists_time (hE : IsClosedPart T₀ A r t E) (hrt : r < t)
    (hA : ∀ τ ∈ Icc r t, ∀ x, (x, τ) ∈ A ↔ x ∈ longCarrier (Φ τ))
    (hr : ∀ᶠ τ in 𝓝 r, ∀ x, (x, τ) ∈ A ↔ (x, r) ∈ A)
    (ht : ∀ᶠ τ in 𝓝 t, ∀ x, (x, τ) ∈ A ↔ (x, t) ∈ A) {t₀ : ℝ} (ht₀ : t₀ ∈ Ioo r t) :
    ∃ (θ : ℝ → ℝ) (hI : ∀ u, θ u ∈ Icc r t), ContDiff ℝ ∞ θ ∧ θ 0 = r ∧ θ 1 = t ∧
      (∀ u ∈ Icc (0 : ℝ) 1, θ u = t₀ ↔ r + (t - r) * u = t₀) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ x, (x, u) ∈ E.carrier ↔ x ∈ (h.link (hI u)).carrier := by
  obtain ⟨δ₁, hδ₁, h1⟩ := Metric.eventually_nhds_iff.1 hr
  obtain ⟨δ₂, hδ₂, h2⟩ := Metric.eventually_nhds_iff.1 ht
  obtain ⟨δ, hδ, hδ'⟩ : ∃ δ > 0, δ ≤ δ₁ ∧ δ ≤ δ₂ ∧ δ ≤ t₀ - r ∧ δ ≤ t - t₀ :=
    ⟨min (min δ₁ δ₂) (min (t₀ - r) (t - t₀)), lt_min (lt_min hδ₁ hδ₂)
      (lt_min (sub_pos.2 ht₀.1) (sub_pos.2 ht₀.2)), (min_le_left _ _).trans (min_le_left _ _),
      (min_le_left _ _).trans (min_le_right _ _), (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨h3, h4, h5, h6⟩ := hδ'
  obtain ⟨θ, hθ, hθ0, hθ1, hI, hθu⟩ := exists_restTime hrt hδ
  have hJ : ∀ u ∈ Icc (0 : ℝ) 1, r + (t - r) * u ∈ Icc r t := fun u hu => by
    have h7 := mul_nonneg (sub_pos.2 hrt).le hu.1
    have h8 := mul_le_of_le_one_right (sub_pos.2 hrt).le hu.2
    exact ⟨by linarith, by linarith⟩
  refine ⟨θ, hI, hθ, hθ0, hθ1, fun u hu => ?_, fun u hu => ?_⟩
  · rcases hθu u hu with h7 | ⟨h7, h8⟩ | ⟨h7, h8⟩
    · rw [h7]
    · exact iff_of_false (by linarith) (by linarith)
    · exact iff_of_false (by linarith) (by linarith)
  · refine hE.mem_iff_closeLink h.hasRays₀ (h.hasRays _ (hI u)) (h.endsAgree _ (hI u))
      (h.width_eq _) hu fun x => ?_
    rw [← hA _ (hI u)]
    obtain ⟨h9, h10⟩ := hI u
    obtain ⟨h11, h12⟩ := hJ u hu
    rcases hθu u hu with h7 | ⟨h7, h8⟩ | ⟨h7, h8⟩
    · rw [h7]
    · rw [h1 (y := θ u) (by rw [Real.dist_eq, abs_of_nonneg] <;> linarith),
        h1 (by rw [Real.dist_eq, abs_of_nonneg] <;> linarith)]
    · rw [h2 (y := θ u) (by rw [Real.dist_eq, abs_of_nonpos] <;> linarith),
        h2 (by rw [Real.dist_eq, abs_of_nonpos] <;> linarith)]

end IsClosable

end FurtherTheorems.TangleCobordism
