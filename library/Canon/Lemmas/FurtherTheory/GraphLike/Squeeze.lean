/-
Closed bands above relative links squeezed towards height zero.
-/
import Canon.Lemmas.FurtherTheory.GraphLike.PushBeside
import Canon.Skein.Algebra

/-!
# Closed bands above squeezed relative links

In `P × [-1, 1]`, with framed points at height zero, a relative link squeezed by
`(x, t) ↦ (x, t / 4)` keeps its points, and closed bands at heights above `1/4` lie beside it; so
they act linearly on the relative skein module, from above.

## Main results

* `FurtherTheory.exists_linearMap_squeezeBeside`.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace FurtherTheory

open Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {P : Set F} {k : ℕ} {ξ : Fin k → ℝ → F × ℝ} {n' : ℕ} {c : Fin n' → ℝ × ℝ → F × ℝ}

/-- Squeezing is smooth. -/
theorem contDiff_div_four : ContDiff ℝ ∞ fun t : ℝ => t / 4 := contDiff_id.div_const 4

/-- Squeezing is increasing. -/
theorem deriv_div_four_pos (t : ℝ) : 0 < deriv (fun t : ℝ => t / 4) t := by
  rw [deriv_div_const, deriv_id'']
  norm_num

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] in
/-- Squeezing maps the interior of `P × [-1, 1]` to itself. -/
theorem squeeze_mem_interior {x : F × ℝ} (hx : x ∈ interior (P ×ˢ Icc (-1 : ℝ) 1)) :
    Prod.map id (fun t : ℝ => t / 4) x ∈ interior (P ×ˢ Icc (-1 : ℝ) 1) := by
  rw [interior_prod_eq, interior_Icc] at hx ⊢
  exact ⟨hx.1, ⟨by simp; linarith [hx.2.1], by simp; linarith [hx.2.2]⟩⟩

omit [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] in
/-- Bands above the height `1/4` miss the squeezed slab. -/
theorem disjoint_squeeze (hch : ∀ x ∈ bandSet c, 1 / 4 < x.2) :
    Disjoint (Prod.map id (fun t : ℝ => t / 4) '' (P ×ˢ Icc (-1 : ℝ) 1)) (bandSet c) := by
  rw [disjoint_left]
  rintro _ ⟨x, hx, rfl⟩ hc
  have := hch _ hc
  simp only [Prod.map_snd] at this
  linarith [hx.2.2]

omit [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] in
/-- Squeezing has a left inverse. -/
theorem leftInverse_squeeze : Function.LeftInverse (Prod.map (id : F → F) fun t : ℝ => 4 * t)
    (Prod.map id fun t : ℝ => t / 4) := fun x =>
  Prod.ext rfl (mul_div_cancel₀ x.2 four_ne_zero)

/-- At height zero the left inverse of squeezing maps the boundary of `P × [-1, 1]` to itself. -/
theorem eventually_mem_regionBoundary {x : F × ℝ} (hx : x.2 = 0) :
    ∀ᶠ y in 𝓝 x, y ∈ regionBoundary ((𝓡 2).prod 𝓘(ℝ, ℝ)) (P ×ˢ Icc (-1 : ℝ) 1) →
      Prod.map id (fun t : ℝ => 4 * t) y ∈
        regionBoundary ((𝓡 2).prod 𝓘(ℝ, ℝ)) (P ×ˢ Icc (-1 : ℝ) 1) := by
  have h : ∀ᶠ y : F × ℝ in 𝓝 x, y.2 ∈ Ioo (-(1 / 4) : ℝ) (1 / 4) :=
    continuousAt_snd.eventually (Ioo_mem_nhds (by rw [hx]; norm_num) (by rw [hx]; norm_num))
  filter_upwards [h] with y hy hyb
  rw [regionBoundary, ModelWithCorners.Boundaryless.boundary_eq_empty, inter_empty, union_empty,
    frontier_prod_eq, isClosed_Icc.closure_eq] at hyb ⊢
  have h1 : y.2 ∉ frontier (Icc (-1 : ℝ) 1) := by
    rw [frontier_Icc (by norm_num)]
    rintro (h | h) <;> linarith [hy.1, hy.2, show y.2 = _ from h]
  rcases hyb with h2 | h2
  · exact absurd h2.2 h1
  · exact Or.inr ⟨h2.1, by simp only [Prod.map_snd]; linarith [hy.1],
      by simp only [Prod.map_snd]; linarith [hy.2]⟩

variable [T2Space F] [IsManifold (𝓡 2) ∞ F]

/-- A relative link squeezed below bands above the height `1/4` makes a relative link with
them. -/
theorem isRelLink_squeezeBeside
    (hξ : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, (ξ i t).2 = 0 ∧ ξ i t ∈ (P ×ˢ Icc (-1 : ℝ) 1) ∩
      regionBoundary ((𝓡 2).prod 𝓘(ℝ, ℝ)) (P ×ˢ Icc (-1 : ℝ) 1))
    (hc : IsBandFamily ((𝓡 2).prod 𝓘(ℝ, ℝ)) c) (hcN : bandSet c ⊆ interior (P ×ˢ Icc (-1 : ℝ) 1))
    (hch : ∀ x ∈ bandSet c, 1 / 4 < x.2) {L : Set (F × ℝ)}
    (hL : IsRelLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (P ×ˢ Icc (-1 : ℝ) 1) ξ L) :
    IsRelLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (P ×ˢ Icc (-1 : ℝ) 1) ξ
      (Prod.map id (fun t : ℝ => t / 4) '' L ∪ bandSet c) :=
  isRelLink_pushBeside (ξ' := ξ) (Height.contMDiff_prodMap_id contDiff_div_four)
    (Height.contMDiff_prodMap_id (contDiff_const.mul contDiff_id)) leftInverse_squeeze
    (fun _ hx => squeeze_mem_interior hx)
    (fun i t ht => ⟨Prod.ext rfl (by simp [(hξ i t ht).1]), (hξ i t ht).2,
      eventually_mem_regionBoundary (hξ i t ht).1⟩)
    hc hcN (disjoint_squeeze hch) hL

/-- **Bands above act from above**: there is a linear map sending the class of a link to that of
the bands with the squeezed link below. -/
theorem exists_linearMap_squeezeBeside (o : Manifold.Orientation (𝓡 2) F)
    (hξ : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, (ξ i t).2 = 0 ∧ ξ i t ∈ (P ×ˢ Icc (-1 : ℝ) 1) ∩
      regionBoundary ((𝓡 2).prod 𝓘(ℝ, ℝ)) (P ×ˢ Icc (-1 : ℝ) 1))
    (hc : IsBandFamily ((𝓡 2).prod 𝓘(ℝ, ℝ)) c) (hcN : bandSet c ⊆ interior (P ×ˢ Icc (-1 : ℝ) 1))
    (hch : ∀ x ∈ bandSet c, 1 / 4 < x.2) (R : Type*) [CommRing R] (A : Rˣ) :
    ∃ T : Module.End R (RelSkeinModule (thickenedOrientation o) (P ×ˢ Icc (-1 : ℝ) 1) ξ R A),
      ∀ L, IsRelLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (P ×ˢ Icc (-1 : ℝ) 1) ξ L →
        T (RelSkeinModule.mk (thickenedOrientation o) (P ×ˢ Icc (-1 : ℝ) 1) ξ R A L) =
          RelSkeinModule.mk (thickenedOrientation o) (P ×ˢ Icc (-1 : ℝ) 1) ξ R A
            (Prod.map id (fun t : ℝ => t / 4) '' L ∪ bandSet c) :=
  exists_linearMap_pushBeside (ξ' := ξ) (Height.contMDiff_prodMap_id contDiff_div_four)
    (Height.contMDiff_prodMap_id (contDiff_const.mul contDiff_id)) leftInverse_squeeze
    (fun _ hx => squeeze_mem_interior hx)
    (fun i t ht => ⟨Prod.ext rfl (by simp [(hξ i t ht).1]), (hξ i t ht).2,
      eventually_mem_regionBoundary (hξ i t ht).1⟩)
    hc hcN (disjoint_squeeze hch)
    (thickenedOrientation_preserves_prodMap_id o (contDiff_div_four.differentiable (by simp))
      deriv_div_four_pos) R A

end FurtherTheory

end
