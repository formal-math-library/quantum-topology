/-
Numbers that describe spheres over a family of arcs.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Resolution.ArcNorm
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Resolution.ArcPath
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Resolution.ArcPhase
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Resolution.StrandCharts

/-!
# Spheres over families of arcs

## Main definitions

* `SymplecticKhovanov.IsArcFamily`: the numbers that belong to a family of arcs.

## Main results

* `SymplecticKhovanov.IsArcFamily.image_arcSphere`: their bundles of spheres.
-/

open EmbeddedKahler FurtherTheory.SymplecticKhovanov Function Matrix Metric Set SeidelSmith
open FurtherProofs.SeidelSmith Polynomial
open scoped ComplexConjugate ComplexOrder ContDiff Matrix.Norms.Frobenius

noncomputable section

namespace SymplecticKhovanov

/-- The functions `a`, `e`, `q` of the time `s` and the height `u` describe the matrices of spheres
over the arcs `Γ s`, for three points that are the roots of `x ^ 3 + p s x - r s`.  The arcs are
horizontal at their ends. -/
structure IsArcFamily (p r : ℝ → ℂ) (Γ : ℝ → Set ℂ) (a e q : ℝ × ℝ → ℂ) : Prop where
  contDiff_entry : ContDiff ℝ ∞ a
  contDiff_corner : ContDiff ℝ ∞ e
  contDiff_block : ContDiff ℝ ∞ q
  block_ne_zero : ∀ x, q x ≠ 0
  exists_height : ∀ s ∈ Icc (0 : ℝ) 1, ∃ l : ℂ → ℝ, ContDiff ℝ ∞ l ∧ ∀ u, |u| ≤ 1 → l (a (s, u)) = u
  image_eq : ∀ s ∈ Icc (0 : ℝ) 1, (fun u => -a (s, u)) '' {u | |u| ≤ 1} = Γ s
  corner_eq : ∀ s ∈ Icc (0 : ℝ) 1, ∀ u, |u| ≤ 1 → e (s, u) = (-a (s, u)) ^ 2 + p s
  block_eq : ∀ s ∈ Icc (0 : ℝ) 1, ∀ u, |u| ≤ 1 → q (s, u) ^ 2 * (1 - (u : ℂ) ^ 2) =
    -((-a (s, u)) ^ 3 + p s * -a (s, u) - r s)
  exists_phase : ∀ s ∈ Icc (0 : ℝ) 1, ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
    ∃ t : ℝ, 3 * a (s, σ) ^ 2 + p s = t * q (s, σ) ^ 2

namespace IsArcFamily

variable {p r : ℝ → ℂ} {Γ : ℝ → Set ℂ} {a e q : ℝ × ℝ → ℂ} (h : IsArcFamily p r Γ a e q)
  {V : Type*} {P : V → Matrix (Fin 2) (Fin 2) ℂ} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
include h hs

/-- The matrices lie in the spheres over the arcs. -/
theorem arcSphere_mem {z : V × EuclideanSpace ℝ (Fin 3)} (htr : (P z.1).trace = 1)
    (hdet : (P z.1).det = 0) (hz : ‖z.2‖ = 1) :
    arcSphere P a e q s z ∈ arcMatrices (P z.1) (p s) (r s) {-a (s, splitEntry (P z.1) z.2)} := by
  have hu := (splitEntry_spec htr hdet hz).2
  have h1 := crossMatrix_mem_arcMatrices (Γ := {-a (s, splitEntry (P z.1) z.2)}) htr hdet hz rfl
    (h.block_ne_zero _) (h.block_eq s hs _ hu)
  rwa [neg_neg, ← h.corner_eq s hs _ hu] at h1

/-- **The bundles of spheres over the arcs.** -/
theorem image_arcSphere {E : Type*} {A : Set V} (hA : ∀ Q ∈ A, (P Q).trace = 1 ∧ (P Q).det = 0)
    (Ψ : V × Matrix (Fin 2) (Fin 2) ℂ → E) :
    (fun z => Ψ (z.1, arcSphere P a e q s z)) '' A ×ˢ sphere 0 1 =
      arcSet P Ψ (p s) (r s) (Γ s) A := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨⟨Q, v⟩, ⟨hQ, hv⟩, rfl⟩
    obtain ⟨htr, hdet⟩ := hA Q hQ
    have hv' := mem_sphere_zero_iff_norm.1 hv
    obtain ⟨_, rfl, h2⟩ := h.arcSphere_mem hs (z := (Q, v)) htr hdet hv'
    exact ⟨Q, hQ, _, ⟨_, h.image_eq s hs ▸ mem_image_of_mem _ (splitEntry_spec htr hdet hv').2, h2⟩,
      rfl⟩
  · rintro _ ⟨Q, hQ, m, ⟨x, hx, hm⟩, rfl⟩
    obtain ⟨htr, hdet⟩ := hA Q hQ
    rw [← h.image_eq s hs] at hx
    obtain ⟨u, hu, rfl⟩ := hx
    obtain ⟨v, hv, rfl, h2⟩ := exists_crossMatrix_eq htr hdet hu (h.block_ne_zero (s, u))
      (h.block_eq s hs u hu) (m := m) ⟨_, rfl, hm⟩
    refine ⟨(Q, v), ⟨hQ, mem_sphere_zero_iff_norm.2 hv⟩, congrArg (fun m => Ψ (Q, m)) ?_⟩
    rw [← h2, neg_neg, ← h.corner_eq s hs _ hu]
    rfl

end IsArcFamily

end SymplecticKhovanov
