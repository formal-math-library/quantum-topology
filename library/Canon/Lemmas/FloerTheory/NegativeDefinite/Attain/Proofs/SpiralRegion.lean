/-
A small translate among other strands as a factor.
-/
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.RegionFactor

/-!
# Regions among other strands

Other strands of the family of the first side may cross the region of a small translate.  They
stay away from the short side, so a disc in the region with its right half on the family has it
on the short side, and the region is still a factor.

## Main results

* `FloerTheory.NegativeDefinite.isTriangleFactor_widen`: a factor for a larger first set.
* `FloerTheory.NegativeDefinite.isTriangleFactor_region`: the factor of a small translate.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Filter Metric FloerAnalysis Manifold3

noncomputable section

namespace FloerTheory.NegativeDefinite

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {A₀ A₁ B C₀ : Set S} {Ψ : ℂ → S}

/-- **A larger first set.**  A factor is one for a larger first set that adds inside it only a
closed set away from the side. -/
theorem isTriangleFactor_widen (h : IsTriangleFactor A₁ B C₀ Ψ)
    (hA₁ : IsClosed (A₁ ∩ Ψ '' closedBall 0 1))
    (hrest : IsClosed ((A₀ ∩ Ψ '' closedBall 0 1) \ A₁))
    (hx : Ψ (-Complex.I) ∈ A₁) (harc : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z.re → Ψ z ∈ A₀) :
    IsTriangleFactor A₀ B C₀ Ψ := by
  set K := Ψ '' closedBall 0 1
  -- the right half of a disc that is somewhere on the side stays there
  have hside : ∀ f : ℂ → S, ContinuousOn f (closedBall 0 1) → MapsTo f (closedBall 0 1) K →
      (∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z.re → f z ∈ A₀) →
      ∀ z₀ : ℂ, ‖z₀‖ = 1 → 0 ≤ z₀.re → f z₀ ∈ A₁ →
      ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ z.re → f z ∈ A₁ := by
    intro f hf hfK hfA z₀ hz₀ hz₀' he z hz hre
    set s : Set ℂ := {z | ‖z‖ = 1 ∧ 0 ≤ z.re}
    have hs : s ⊆ closedBall 0 1 := fun x hx => mem_closedBall_zero_iff.2 hx.1.le
    have hcov : f '' s ⊆ (A₁ ∩ K) ∪ ((A₀ ∩ K) \ A₁) := by
      rintro _ ⟨x, hx, rfl⟩
      exact (em (f x ∈ A₁)).imp (fun h1 => ⟨h1, hfK (hs hx)⟩)
        fun hn => ⟨⟨hfA x hx.1 hx.2, hfK (hs hx)⟩, hn⟩
    by_contra hn
    obtain ⟨y, -, hy, hy'⟩ := isPreconnected_closed_iff.1
      (Surgery.isPreconnected_rightArc.image f (hf.mono hs)) _ _ hA₁ hrest hcov
      ⟨f z₀, mem_image_of_mem f ⟨hz₀, hz₀'⟩, he, hfK (hs ⟨hz₀, hz₀'⟩)⟩
      ⟨f z, mem_image_of_mem f ⟨hz, hre⟩, ⟨hfA z hz hre, hfK (hs ⟨hz, hre⟩)⟩, hn⟩
    exact hy'.2 hy.1
  have hΨI : Ψ Complex.I ∈ A₁ := hside Ψ h.continuousOn (mapsTo_image _ _) harc (-Complex.I)
    (by simp) (by simp) hx Complex.I (by simp) (by simp)
  refine ⟨h.continuousOn, h.mdifferentiableAt, fun f hf hfK hfd hA hB hC hvert =>
    h.eqOn f hf hfK hfd (hside f hf hfK hA (-Complex.I) (by simp) (by simp)
      (by rw [hvert _ (Or.inl rfl)]; exact hx)) hB hC hvert, ?_, h.noDisc_y, ?_⟩
  · intro f z₀ hz₀ hf hfK hfd hfp hA hB'
    exact h.noDisc_x f z₀ hz₀ hf hfK hfd hfp (hside f hf hfK hA z₀
      (by rcases hz₀ with rfl | rfl <;> simp) (by rcases hz₀ with rfl | rfl <;> simp)
      (hfp ▸ hx)) hB'
  · intro f z₀ hz₀ hf hfK hfd hfp hA hC'
    exact h.noDisc_v f z₀ hz₀ hf hfK hfd hfp (hside f hf hfK hA z₀
      (by rcases hz₀ with rfl | rfl <;> simp) (by rcases hz₀ with rfl | rfl <;> simp)
      (hfp ▸ hΨI)) hC'

variable [RiemannSurface S] {α β γ : Circle → S} {K E : Set S} {Φ : S → ℂ}
  {φ : OpenPartialHomeomorph S ℂ}

/-- **The region is a factor** for the whole family of the first side, when the two other sets
are inside it the two curves, which meet in finitely many points. -/
theorem isTriangleFactor_region (h : HS.IsTranslateRegion A₀ α β γ K E Φ Ψ φ)
    (hα : range α ⊆ A₀) (hB : B ∩ K ⊆ range β) (hC : C₀ ∩ K ⊆ range γ)
    (hfin : (range β ∩ range γ).Finite) : IsTriangleFactor A₀ B C₀ Ψ := by
  have hK : Ψ '' closedBall 0 1 = K := h.region.image_eq
  have hE : E ∩ K = E := inter_eq_left.2 fun p hp => (h.side_subset hp).2
  exact isTriangleFactor_widen (h.isTriangleFactor (A := E) inter_subset_left hB hC hfin)
    (by rw [hK, hE]; exact h.isCompact_side.isClosed)
    (by rw [hK]; exact h.isClosed_rest) h.vertex_mem
    fun z hz hre => hα ((h.hasFactorTurns.mem hz).1 hre)

end FloerTheory.NegativeDefinite

end
