/-
Annular isotopies extend to ambient isotopies of the thickened annulus.
-/
import Canon.Lemmas.IsotopyExtension.ClosedCurves
import Canon.Lemmas.Knot.CurveFamily
import Canon.Lemmas.FurtherNotions.ClosedAnnulus
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Isotopy extension for annular links

A smooth family of links in the interior of `A × I` is carried along by a smooth isotopy of the
space that preserves `A × I` and fixes its boundary.

## Main results

* `FurtherNotions.interior_closure_thickenedAnnulus`: the interior of the closed thickened annulus.
* `FurtherNotions.exists_diffeomorph_of_annularIsotopic`: annular isotopies extend to isotopies of
  `A × I` relative to the boundary.
-/

open scoped Manifold ContDiff Topology
open Knot Set Function

namespace FurtherNotions

variable {n : ℕ}

/-- The interior of the thickened annulus is open. -/
theorem isOpen_thickenedAnnulus : IsOpen thickenedAnnulus := by
  have h₁ : Continuous fun p : EuclideanSpace ℝ (Fin 3) => p 0 ^ 2 + p 1 ^ 2 := by fun_prop
  have h₂ : Continuous fun p : EuclideanSpace ℝ (Fin 3) => p 2 := by fun_prop
  exact (isOpen_Ioo.preimage h₁).inter (isOpen_Ioo.preimage h₂)

/-- The interior of the closed thickened annulus is the open one. -/
theorem interior_closure_thickenedAnnulus :
    interior (closure thickenedAnnulus) = thickenedAnnulus := by
  refine Subset.antisymm (fun p hp => ?_)
    (isOpen_thickenedAnnulus.subset_interior_iff.2 subset_closure)
  -- move the point along the radius and along the height
  have hr : Continuous fun t : ℝ => (!₂[t * p 0, t * p 1, p 2 + (t - 1)] :
      EuclideanSpace ℝ (Fin 3)) := by fun_prop
  have h1 : (!₂[1 * p 0, 1 * p 1, p 2 + (1 - 1)] : EuclideanSpace ℝ (Fin 3)) = p := by
    ext i
    fin_cases i <;> simp
  have hev := hr.tendsto 1 (by rw [h1]; exact mem_interior_iff_mem_nhds.1 hp)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have key : ∀ t, |t - 1| < δ → (1 ≤ (t * p 0) ^ 2 + (t * p 1) ^ 2 ∧
      (t * p 0) ^ 2 + (t * p 1) ^ 2 ≤ 4) ∧ 0 ≤ p 2 + (t - 1) ∧ p 2 + (t - 1) ≤ 1 := fun t ht =>
    mem_closure_thickenedAnnulus.1 (hball (by rwa [Real.dist_eq]))
  have hε : 0 < min (δ / 2) (1 / 2) := by positivity
  have hεδ : min (δ / 2) (1 / 2) < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hε1 : min (δ / 2) (1 / 2) ≤ 1 / 2 := min_le_right _ _
  set ε := min (δ / 2) (1 / 2)
  obtain ⟨⟨ha, -⟩, hb, -⟩ := key (1 - ε) (by rwa [sub_sub_cancel_left, abs_neg, abs_of_pos hε])
  obtain ⟨⟨-, hc⟩, -, hd⟩ := key (1 + ε) (by rwa [add_sub_cancel_left, abs_of_pos hε])
  have hs : 0 ≤ p 0 ^ 2 + p 1 ^ 2 := by positivity
  have hc' : (1 + 2 * ε) * (p 0 ^ 2 + p 1 ^ 2) ≤ 4 := by nlinarith [mul_nonneg (sq_nonneg ε) hs]
  refine ⟨⟨by nlinarith, ?_⟩, by linarith, by linarith⟩
  by_contra h
  nlinarith [not_lt.1 h, mul_nonneg hε.le hs]

/-- **Isotopy extension for annular links**: annularly isotopic links are carried to each other by a
smooth isotopy of the space that preserves the thickened annulus and fixes its boundary. -/
theorem exists_diffeomorph_of_annularIsotopic {L L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (h : L.AnnularIsotopic L') :
    ∃ (σ : Equiv.Perm (Fin n))
      (ψ : ℝ → EuclideanSpace ℝ (Fin 3) ≃ₘ⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3)),
      (ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞
        fun p : ℝ × EuclideanSpace ℝ (Fin 3) => ψ p.1 p.2) ∧
      (∀ x, ψ 0 x = x) ∧ (∀ u, ∀ x ∈ thickenedAnnulus, ψ u x ∈ thickenedAnnulus) ∧
      (∀ u, ∀ x ∈ frontier thickenedAnnulus, ψ u x = x) ∧ ∀ i t, ψ 1 (L (σ i) t) = L' i t := by
  obtain ⟨σ, F, hF, h0, rfl, hA⟩ := h
  have hF' : ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => F p.1 i p.2 := fun i =>
    Link.contMDiff_prod_iff_contDiff.1 (hF i)
  have hopen : frontier (closure thickenedAnnulus) =
      closure thickenedAnnulus \ thickenedAnnulus := by
    rw [frontier, closure_closure, interior_closure_thickenedAnnulus]
  obtain ⟨H, hH, hH1⟩ := IsotopyExtension.exists_isAmbientIsotopyRel_of_family
    (B := closure thickenedAnnulus) isClosed_closure (fun _ : Fin n => univ)
    (fun i s t => F s i t) hF'
    (fun s => isCompact_iUnion fun i => by
      rw [image_univ]
      exact ((F s).periodic i).compact_of_continuous Real.two_pi_pos.ne'
        ((F s).contMDiff i).continuous)
    (fun s i t₁ _ ε hε => by
      obtain ⟨U, hU, h⟩ := IsotopyExtension.exists_nhds_forall_eq_add_period Real.two_pi_pos
        (fun i => ((F s).contMDiff i).continuous) (fun i => (F s).periodic i)
        (fun i j s t hst => (F _).injective hst) i t₁ hε
      refine ⟨U, hU, fun j t' _ ht' => ?_⟩
      obtain ⟨rfl, k, hk⟩ := h j t' ht'
      exact ⟨t' - k * (2 * Real.pi), hk, fun s' => (((F s').periodic j).sub_int_mul_eq k).symm⟩)
    (fun s i t _ => Or.inl ⟨(F s).deriv_ne_zero i t, fun hfr => (hopen ▸ hfr).2 (hA s i t)⟩)
  choose K hK hKl hKr using fun u => (hH.2.2 u).1
  have hfix : ∀ u, ∀ x ∈ closure thickenedAnnulus \ thickenedAnnulus, H u x = x := fun u x hx =>
    (hH.2.2 u).2.1 x (hopen ▸ hx)
  refine ⟨σ, fun u => ⟨⟨H u, K u, hKl u, hKr u⟩,
    (hH.1.comp (contDiff_const.prodMk contDiff_id)).contMDiff, (hK u).contMDiff⟩, ?_, hH.2.1,
    fun u x hx => ?_, fun u x hx => ?_, fun i t => ?_⟩
  · rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact hH.1.contMDiff
  · change H u x ∈ thickenedAnnulus
    by_contra hx'
    have hx'' : H u x ∈ closure thickenedAnnulus \ thickenedAnnulus :=
      ⟨(hH.2.2 u).2.2.1 (subset_closure hx), hx'⟩
    exact hx' (by rwa [(hKl u).injective (hfix u _ hx'')])
  · exact hfix u x (isOpen_thickenedAnnulus.frontier_eq ▸ hx)
  · have := hH1 i t (mem_univ t)
    rw [h0] at this
    exact this

end FurtherNotions
