/-
The strands of the lower circles through their crossings in tunnel and torus coordinates.
-/
import Canon.Lemmas.FloerAnalysis.HS.CrossingStrand
import Canon.Lemmas.FloerAnalysis.IND.RegionDefining
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.TriangleCrossing
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.TriangleFrame
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Strands of a family through a crossing

A family of curves that crosses the axis of band coordinates, or of periodic coordinates like
those of the torus, is next to the crossing one strand over the heights.  The torus coordinates
become those of a band when the height is bent by a sine.

## Main definitions

* `FloerAnalysis.Surgery.IsStrand`: one strand of a family over the heights.

## Main results

* `FloerAnalysis.Surgery.exists_isStrand_band`: in band coordinates.
-/

open scoped Manifold ContDiff Topology ComplexConjugate Real
open Set Filter Function Manifold Manifold3 HeegaardFloer HeegaardFloer.CurveFamily

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Surgery

open _root_.FloerAnalysis
open FurtherProofs.RationalSurgery

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}

/-- Over the heights below `r` the family `a` is, within `η` of `s₀`, the strand `s = σ t` of its
curve `k`, whose slope is at most `Ls` and along which the curve moves along `(σ' t, 1)`. -/
structure IsStrand (G : ℝ × ℝ → S) (a : Fin d → Circle → S) (k : Fin d) (s₀ η r Ls : ℝ)
    (σ : ℝ → ℝ) : Prop where
  /-- The width is positive. -/
  width_pos : 0 < η
  /-- The height is positive. -/
  height_pos : 0 < r
  /-- It starts at the crossing. -/
  zero : σ 0 = s₀
  /-- It stays near the crossing. -/
  near : ∀ t ∈ Ioo (-r) r, |σ t - s₀| < η
  /-- It has a derivative. -/
  differentiableAt : ∀ t ∈ Ioo (-r) r, DifferentiableAt ℝ σ t
  /-- The slope is bounded. -/
  deriv_le : ∀ t ∈ Ioo (-r) r, |deriv σ t| ≤ Ls
  /-- The slope is continuous. -/
  deriv_continuousOn : ContinuousOn (deriv σ) (Ioo (-r) r)
  /-- It is on the curve. -/
  mem : ∀ t ∈ Ioo (-r) r, G (σ t, t) ∈ range (a k)
  /-- It is all of the family there. -/
  only : ∀ p : ℝ × ℝ, |p.1 - s₀| < η → |p.2| < r → G p ∈ circleSet a → p.1 = σ p.2
  /-- The curve moves along it. -/
  velocity : ∀ t ∈ Ioo (-r) r, ∀ u : Circle, a k u = G (σ t, t) → ∃ q : ℝ → ℝ × ℝ, ∃ μ : ℝ, μ ≠ 0 ∧
    HasDerivAt q (μ * deriv σ t, μ) 0 ∧ q 0 = (σ t, t) ∧
    (fun φ => a k (u * Circle.exp φ)) =ᶠ[𝓝 0] G ∘ q

omit [TopologicalSpace S] [ChartedSpace ℂ S] in
/-- A lower height keeps a strand. -/
theorem IsStrand.mono {G : ℝ × ℝ → S} {a : Fin d → Circle → S} {k : Fin d} {s₀ η r Ls : ℝ}
    {σ : ℝ → ℝ} (h : IsStrand G a k s₀ η r Ls σ) {r' : ℝ} (hr : 0 < r') (hle : r' ≤ r) :
    IsStrand G a k s₀ η r' Ls σ where
  width_pos := h.width_pos
  height_pos := hr
  zero := h.zero
  near t ht := h.near t (Ioo_subset_Ioo (neg_le_neg hle) hle ht)
  differentiableAt t ht := h.differentiableAt t (Ioo_subset_Ioo (neg_le_neg hle) hle ht)
  deriv_le t ht := h.deriv_le t (Ioo_subset_Ioo (neg_le_neg hle) hle ht)
  deriv_continuousOn := h.deriv_continuousOn.mono (Ioo_subset_Ioo (neg_le_neg hle) hle)
  mem t ht := h.mem t (Ioo_subset_Ioo (neg_le_neg hle) hle ht)
  only p hp hp' := h.only p hp (hp'.trans_le hle)
  velocity t ht := h.velocity t (Ioo_subset_Ioo (neg_le_neg hle) hle ht)

variable [RiemannSurface S]

/-- **The strand in band coordinates.** -/
theorem exists_isStrand_band {G : ℝ × ℝ → S} (hG : Isotopy.IsBand G) {a : Fin d → Circle → S}
    (ha : IsCurveFamily a) {k : Fin d} {θ₀ s₀ : ℝ} (h₀ : a k (Circle.exp θ₀) = G (s₀, 0))
    (htr : signedArea (curveVelocity (fun θ => a k (Circle.exp θ)) θ₀)
      (Isotopy.bandDeriv G (s₀, 0) ((1 : ℝ), (0 : ℝ))) ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ σ : ℝ → ℝ, ∃ η r Ls : ℝ, η ≤ δ ∧ r ≤ δ ∧ IsStrand G a k s₀ η r Ls σ := by
  -- the other curves are away from the crossing
  have hO : IsOpen (⋃ j ∈ {j | j ≠ k}, range (a j))ᶜ :=
    ((Set.toFinite {j | j ≠ k}).isClosed_biUnion fun j _ =>
      (isCompact_range (ha.continuous j)).isClosed).isOpen_compl
  have hmem : G (s₀, 0) ∈ (⋃ j ∈ {j | j ≠ k}, range (a j))ᶜ := by
    simp only [mem_compl_iff, mem_iUnion, not_exists]
    exact fun j hj hm => disjoint_left.1 (ha.disjoint hj) hm ⟨_, h₀⟩
  obtain ⟨δ₁, hδ₁, hout⟩ := Metric.mem_nhds_iff.1
    (hG.contMDiff.continuous.continuousAt.preimage_mem_nhds (hO.mem_nhds hmem))
  have hper : Periodic (fun s => G (s, (0 : ℝ → ℝ) s)) (2 * π) := fun s => hG.periodic s 0
  have hb : ∀ s : ℝ, graphCircle G 0 (Circle.exp s) = G (s, 0) := circleDescent_exp hper
  have hb1 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => graphCircle G 0 (Circle.exp θ) :=
    ((hG.contMDiff.of_le (by simp)).comp
      (contDiff_id.prodMk (contDiff_const (c := (0 : ℝ)))).contMDiff).congr hb
  have htr' : (conj (velocity (a k) (Circle.exp θ₀)) *
      velocity (graphCircle G 0) (Circle.exp s₀)).im ≠ 0 := by
    rw [im_conj_mul_eq_signedArea, ← RegionIndex.curveVelocity_comp_exp (ha.contMDiff k),
      hG.velocity_eq hb1 (q := fun s => (s, (0 : ℝ)))
        ((hasDerivAt_id s₀).prodMk (hasDerivAt_const s₀ (0 : ℝ))) (Eventually.of_forall hb)]
    exact htr
  obtain ⟨σ, η, hη, r, hr, Ls, h0, hσ, hσc, honly, hvel⟩ :=
    HS.exists_strand hG (ha.injective k) (ha.contMDiff k) hb1 hb h₀ htr' (lt_min hδ hδ₁)
  refine ⟨σ, η, min r (min δ δ₁), Ls, hη.2.trans (min_le_left _ _),
    (min_le_right _ _).trans (min_le_left _ _), ?_⟩
  have hr' : Ioo (-min r (min δ δ₁)) (min r (min δ δ₁)) ⊆ Ioo (-r) r :=
    Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _)
  exact
    { width_pos := hη.1
      height_pos := lt_min hr.1 (lt_min hδ hδ₁)
      zero := h0
      near := fun t ht => (hσ t (hr' ht)).1
      differentiableAt := fun t ht => (hσ t (hr' ht)).2.1
      deriv_le := fun t ht => (hσ t (hr' ht)).2.2.1
      deriv_continuousOn := hσc.mono hr'
      mem := fun t ht => (hσ t (hr' ht)).2.2.2
      only := fun p hp hp' hp'' => by
        obtain ⟨j, hj⟩ := mem_iUnion.1 hp''
        obtain rfl : j = k := by
          by_contra hne
          refine hout (show p ∈ Metric.ball (s₀, (0 : ℝ)) δ₁ from ?_)
            (mem_iUnion₂.2 ⟨j, hne, hj⟩)
          rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero]
          exact max_lt (hp.trans_le (hη.2.trans (min_le_right _ _)))
            (hp'.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
        exact honly p hp (hp'.trans_le (min_le_left _ _)) hj
      velocity := fun t ht => hvel t (hr' ht) }

end FurtherProofs.RationalSurgery.FloerAnalysis.Surgery
