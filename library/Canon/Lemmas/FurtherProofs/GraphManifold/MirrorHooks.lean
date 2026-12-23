/-
The hooks of the transpose of a staircase.
-/
import Canon.FloerAnalysis.HatSurgeryComplex
import Canon.Lemmas.FloerApplications.LensSpace.StaircaseDegree
import Canon.Lemmas.FloerAnalysis.ALG.KnotComplexStaircase
import Canon.Lemmas.FloerAnalysis.SURG.HookEuler
import Canon.Lemmas.FloerAnalysis.SURG.KnotRow
import Canon.Lemmas.FloerAnalysis.SURG.LSpaceEndgame
import Canon.Lemmas.FurtherProofs.GraphManifold.Corners

/-!
# The hooks of the transpose of a staircase

The complex of the mirror image of a knot is the transpose of that of the knot.  When the complex
of the knot is a staircase, the hooks of the transpose are its corners, so they have rank three
below the degree of the Alexander polynomial and rank one from there on.

## Main results

* `GraphManifold.regionRank_min_of_isStaircaseOf`: the corners of the staircase of a knot.
* `GraphManifold.finrank_hatSurgeryHomology_of_transpose`: the hooks of its transpose.
-/

noncomputable section

open Finsupp Module HeegaardFloer KnotFloer FloerAnalysis FloerAnalysis.Surgery
open FarFloer.LensSpace (levelSum_le_eq_regionRank)
open scoped Manifold ContDiff LaurentPolynomial

namespace FurtherProofs.GraphManifold

/-- The full differential of a transposed minus differential is transposed. -/
theorem infinityDifferential_transpose {G G' : Type*}
    {δ : (G →₀ MvPolynomial (Fin 1) (ZMod 2)) →ₗ[MvPolynomial (Fin 1) (ZMod 2)]
      (G →₀ MvPolynomial (Fin 1) (ZMod 2))}
    {δ' : (G' →₀ MvPolynomial (Fin 1) (ZMod 2)) →ₗ[MvPolynomial (Fin 1) (ZMod 2)]
      (G' →₀ MvPolynomial (Fin 1) (ZMod 2))} {σ : G' → G}
    (h : ∀ x y, δ' (single x 1) y = δ (single (σ y) 1) (σ x)) (x y : G') (a b : ℤ) :
    infinityDifferential δ' (single (x, a) 1) (y, b) =
      infinityDifferential δ (single (σ y, -b) 1) (σ x, -a) := by
  rcases lt_or_ge a b with hab | hab
  · rw [infinityDifferential_apply_eq_zero _ _ _ hab,
      infinityDifferential_apply_eq_zero _ _ _ (neg_lt_neg hab)]
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hab)
    rw [show b = a - k by omega, infinityDifferential_single_apply_sub, h,
      show -a = -(a - k) - k by ring, infinityDifferential_single_apply_sub]

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {G : Type} [Fintype G]

section Degree

variable {D : (G × ℤ →₀ ZMod 2) →ₗ[ZMod 2] (G × ℤ →₀ ZMod 2)} {A M : G → ℤ}
  (h : IsStaircaseOf K D A M) {Δ : ℤ[T;T⁻¹]}
  (hΔ : Alexander.IsNormalizedAlexanderPolynomial K.complement Δ) {g : ℤ}
  (hg : IsGreatest {j : ℤ | Δ.coeff j ≠ 0} g)

include h hΔ hg

/-- **The corners of the staircase of a knot.** -/
theorem regionRank_min_of_isStaircaseOf (t : ℤ) :
    regionRank D A {p : ℤ × ℤ | min p.1 (p.2 - t) = 0} = if |t| < g then 3 else 1 := by
  have hE : ∀ j, Δ.coeff j = levelSum M A (· ≤ j) - levelSum M A (· ≤ j - 1) := fun j => by
    rw [(Alexander.existsUnique_isNormalizedAlexanderPolynomial_complement K).unique hΔ
      h.isNormalizedAlexanderPolynomial_eulerSum, coeff_eulerSum, levelSum_eq_sub]
  have hsym : ∀ j, Δ.coeff (-j) = Δ.coeff j := fun j => by
    conv_rhs => rw [← hΔ.2.1]
    rw [LaurentPolynomial.invert_apply]
  have hout : ∀ j, g < |j| → levelSum M A (· = j) = 0 := fun j hj => by
    rw [levelSum_eq_sub, ← hE]
    by_contra h0
    have h1 := hg.2 h0
    have h2 := hg.2 (show Δ.coeff (-j) ≠ 0 by rwa [hsym])
    exact hj.not_ge (abs_le.2 ⟨by omega, h1⟩)
  have hg0 : 0 ≤ g := by
    have := hg.2 (show Δ.coeff (-g) ≠ 0 by rw [hsym]; exact hg.1)
    omega
  obtain ⟨B, hB⟩ := (Set.finite_range A).bddAbove
  obtain ⟨B', hB'⟩ := (Set.finite_range A).bddBelow
  have hlow : ∀ m < -g, levelSum M A (· ≤ m) = 0 := fun m hm => by
    rw [levelSum_le_eq_of_gap (min_le_left m (B' - 1)) fun c h1 h2 => hout c (by
      rw [abs_of_neg] <;> omega), levelSum, Finset.sum_filter]
    refine Finset.sum_eq_zero fun x _ => if_neg ?_
    have := hB' ⟨x, rfl⟩
    omega
  have hup : ∀ m ≥ g, levelSum M A (· ≤ m) = 1 := fun m hm => by
    rw [← levelSum_le_eq_of_gap (le_max_left m B) fun c h1 h2 => hout c (by
      rw [abs_of_nonneg] <;> omega), levelSum, Finset.sum_filter, ← h.sum_negOnePow]
    refine Finset.sum_congr rfl fun x _ => if_pos ?_
    have := hB ⟨x, rfl⟩
    omega
  have hrank := levelSum_le_eq_regionRank h.sq h.fil h.shift h.deg h.hook h.sum_negOnePow
  have h01 := levelSum_le_eq_zero_or_one h.sq h.fil h.shift h.deg h.hook h.sum_negOnePow
  have h1 : Δ.coeff g ≠ 0 := hg.1
  have h2 : Δ.coeff (-g) ≠ 0 := by rwa [hsym]
  refine regionRank_min h.sq h.fil h.shift h.hook hg0 (fun m hm => ?_) (fun m hm => ?_) ?_ ?_ t
  · exact_mod_cast (hrank m).symm.trans (hlow m hm)
  · exact_mod_cast (hrank m).symm.trans (hup m hm)
  · have h3 := hrank (g - 1)
    rw [sub_add_cancel] at h3
    rw [hE, hup g le_rfl] at h1
    have := h01 (g - 1)
    omega
  · have h3 := hrank (-g)
    rw [hE, hlow (-g - 1) (by omega)] at h2
    have := h01 (-g)
    omega

end Degree

/-- **The hooks of the transpose of a staircase**, up to a shift `c` of its levels. -/
theorem finrank_hatSurgeryHomology_of_transpose {C : KnotComplex G}
    (h : IsStaircaseOf K (infinityDifferential C.differential) C.alexander C.maslov) {Δ : ℤ[T;T⁻¹]}
    (hΔ : Alexander.IsNormalizedAlexanderPolynomial K.complement Δ) {g : ℤ}
    (hg : IsGreatest {j : ℤ | Δ.coeff j ≠ 0} g) {G' : Type} {C' : KnotComplex G'} (σ : G' ≃ G)
    (hC : ∀ x y, C'.differential (single x 1) y = C.differential (single (σ y) 1) (σ x)) {c : ℤ}
    (hA : ∀ x, C'.alexander x = c - C.alexander (σ x)) (s : ℤ) :
    finrank (ZMod 2) (hatSurgeryHomology C' s) = if |c - s| < g then 3 else 1 := by
  have : Finite G' := .of_equiv _ σ.symm
  exact (regionRank_max_of_transpose σ h.sq h.fil C'.infinityDifferential_sq
    (infinityDifferential_le C') (infinityDifferential_transpose hC) hA s).trans
    (regionRank_min_of_isStaircaseOf h hΔ hg (c - s))

end FurtherProofs.GraphManifold

end
