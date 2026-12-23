/-
Annular isotopy is ambient isotopy in the thickened annulus.
-/
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.FurtherNotions.AnnularAmbient
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Annular isotopy and ambient isotopy

Two links in the interior of `A × I` are annularly isotopic if and only if a smooth isotopy of the
space that preserves `A × I` carries one to the other, up to a renumbering of the components.

## Main results

* `FurtherNotions.isPreconnected_thickenedAnnulus`: the thickened annulus is connected.
* `FurtherNotions.annularIsotopic_iff_exists_diffeomorph`: annular isotopy is ambient isotopy.
-/

open scoped Manifold ContDiff
open Knot Set

namespace FurtherNotions

/-- The thickened annulus is connected. -/
theorem isPreconnected_thickenedAnnulus : IsPreconnected thickenedAnnulus := by
  have h : IsPreconnected ((fun p : ℝ × ℝ × ℝ =>
      (!₂[p.1 * Real.cos p.2.1, p.1 * Real.sin p.2.1, p.2.2] : EuclideanSpace ℝ (Fin 3))) ''
        (Ioo 1 2 ×ˢ univ ×ˢ Ioo 0 1)) :=
    (isPreconnected_Ioo.prod (isPreconnected_univ.prod isPreconnected_Ioo)).image _
      (by fun_prop)
  convert h
  ext p
  constructor
  · rintro ⟨⟨h₁, h₂⟩, h₃⟩
    have hz : ‖(⟨p 0, p 1⟩ : ℂ)‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_mk]
      ring
    refine ⟨(‖(⟨p 0, p 1⟩ : ℂ)‖, Complex.arg ⟨p 0, p 1⟩, p 2), ⟨⟨?_, ?_⟩, mem_univ _, h₃⟩, ?_⟩
    · exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by linarith)
    · exact lt_of_pow_lt_pow_left₀ 2 zero_le_two (by linarith)
    · ext i
      fin_cases i
      · exact Complex.norm_mul_cos_arg _
      · exact Complex.norm_mul_sin_arg _
      · rfl
  · rintro ⟨⟨r, θ, z⟩, ⟨⟨h₁, h₂⟩, -, h₃⟩, rfl⟩
    have hr : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
      rw [mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one]
    refine ⟨?_, h₃⟩
    change 1 < (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 ∧
      (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 < 4
    rw [hr]
    constructor <;> nlinarith

/-- A homeomorphism that maps a connected open set into itself and fixes its frontier maps the set
onto itself. -/
theorem image_eq_of_frontier {X : Type*} [TopologicalSpace X] {U : Set X} (hU : IsOpen U)
    (hc : IsPreconnected U) (f : X ≃ₜ X) (hf : MapsTo f U U) (h : ∀ x ∈ frontier U, f x = x) :
    f '' U = U := by
  refine hf.image_subset.antisymm ?_
  rcases U.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact empty_subset _
  refine hc.subset_left_of_subset_union (v := (f '' closure U)ᶜ) (f.isOpenMap U hU)
    (f.isClosedMap _ isClosed_closure).isOpen_compl
    (disjoint_compl_right_iff_subset.2 (image_mono subset_closure)) (fun y hy => ?_)
    ⟨f x, hf hx, x, hx, rfl⟩
  by_contra hy'
  rw [mem_union, not_or, notMem_compl_iff] at hy'
  obtain ⟨hy₁, z, hz, rfl⟩ := hy'
  have hz' : z ∈ frontier U := hU.frontier_eq ▸ ⟨hz, fun hzU => hy₁ ⟨z, hzU, rfl⟩⟩
  rw [h z hz'] at hy
  exact (hU.frontier_eq ▸ hz').2 hy

variable {n : ℕ}

/-- **Annular isotopy is ambient isotopy**: links in the interior of the thickened annulus `A × I`
are annularly isotopic if and only if a smooth isotopy of the space that preserves `A × I` carries
one to the other, up to a renumbering of the components. -/
theorem annularIsotopic_iff_exists_diffeomorph {L L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (hL : L.IsAnnular) :
    L.AnnularIsotopic L' ↔
      ∃ (σ : Equiv.Perm (Fin n))
        (ψ : ℝ → EuclideanSpace ℝ (Fin 3) ≃ₘ⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3)),
        (ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞
          fun p : ℝ × EuclideanSpace ℝ (Fin 3) => ψ p.1 p.2) ∧
        (∀ x, ψ 0 x = x) ∧ (∀ u, ψ u '' closure thickenedAnnulus = closure thickenedAnnulus) ∧
        ∀ i t, ψ 1 (L (σ i) t) = L' i t := by
  constructor
  · intro h
    obtain ⟨σ, ψ, hψ, h0, hA, hfr, h1⟩ := exists_diffeomorph_of_annularIsotopic h
    refine ⟨σ, ψ, hψ, h0, fun u => ?_, h1⟩
    have := image_eq_of_frontier isOpen_thickenedAnnulus isPreconnected_thickenedAnnulus
      (ψ u).toHomeomorph (hA u) (hfr u)
    exact ((ψ u).toHomeomorph.image_closure _).trans (congrArg closure this)
  · rintro ⟨σ, ψ, hψ, h0, hA, h1⟩
    have hA' : ∀ u, ψ u '' thickenedAnnulus = thickenedAnnulus := fun u => by
      have := (ψ u).toHomeomorph.image_interior (closure thickenedAnnulus)
      rw [interior_closure_thickenedAnnulus] at this
      exact this.trans ((congrArg interior (hA u)).trans interior_closure_thickenedAnnulus)
    refine ⟨σ, fun u => (L.reindex σ).mapDiffeo (ψ u), fun i => ?_, ?_, ?_, fun u i t => ?_⟩
    · exact hψ.comp (contMDiff_fst.prodMk (((L.reindex σ).contMDiff i).comp contMDiff_snd))
    · exact Link.ext fun i t => h0 _
    · exact Link.ext fun i t => h1 i t
    · exact hA' u ▸ mem_image_of_mem _ (hL (σ i) t)

end FurtherNotions
