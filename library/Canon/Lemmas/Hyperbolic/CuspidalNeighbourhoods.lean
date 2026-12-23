/-
Neighbourhoods of the parabolic fixed points in the enlarged half-space.
-/
import Canon.Lemmas.Hyperbolic.CuspCompactificationSpace

/-!
# Neighbourhoods of parabolic points

A neighbourhood of a parabolic fixed point contains the high part of a horoball at it, and a
parabolic element fixing the point keeps every height in a coordinate at the point.

## Main results

* `Hyperbolic.CuspidalHalfSpace.exists_height_subset`
* `Hyperbolic.IsParabolicFixedPoint.exists_height_preserving`
-/

noncomputable section

open Hyperbolic Matrix Set Topology DecoratedSimplex
open scoped MatrixGroups OnePoint

namespace Hyperbolic

variable {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}

/-- Minus the identity fixes every point at infinity. -/
theorem moebiusAtInfinity_neg_one (p : OnePoint ℂ) : moebiusAtInfinity (-1) p = p := by
  have h : SignedVec.point (.mk (PreBloch.coord p) (coord_ne_zero p)) = p :=
    (SignedVec.point_mk _ _).trans (pointOf_coord p)
  rw [← h, moebiusAtInfinity_point, neg_one_smul_signedVec]

/-- **A parabolic element at a fixed point** keeps the heights in every coordinate at that
point and moves every point. -/
theorem IsParabolicFixedPoint.exists_height_preserving {p : OnePoint ℂ}
    (hp : IsParabolicFixedPoint Γ p) {g : SL(2, ℂ)} (hg : moebiusAtInfinity g ∞ = p) :
    ∃ h : SL(2, ℂ), moebius h ∈ Γ ∧ moebius h ≠ 1 ∧
      ∀ x : UpperHalfSpace, ((g⁻¹ * h * g) • x).t = x.t := by
  obtain ⟨h, hh, hpar, hfix⟩ := hp
  refine ⟨h, hh, fun h1 => ?_, fun x => ?_⟩
  · rcases (moebius_eq_one_iff h).1 h1 with rfl | rfl
    · exact hpar.1 ⟨1, by simp⟩
    · exact hpar.1 ⟨-1, by simp [map_neg]⟩
  · have hc : (g⁻¹ * h * g) 1 0 = 0 := OnePoint.smul_infty_eq_self_iff.1
      (show moebiusAtInfinity (g⁻¹ * h * g) ∞ = ∞ by
        rw [moebiusAtInfinity_mul, moebiusAtInfinity_mul, hg, hfix, ← hg,
          moebiusAtInfinity_inv_apply])
    have hk : ((g⁻¹ * h * g : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ).IsParabolic := by
      have := (Matrix.isParabolic_conj'_iff (g := SpecialLinearGroup.toGL g)
        (m := (h : Matrix (Fin 2) (Fin 2) ℂ))).2 hpar
      simpa [Matrix.inv_def] using this
    generalize g⁻¹ * h * g = k at hc hk
    have hdet := k.det_coe
    rw [Matrix.det_fin_two, hc, mul_zero, sub_zero] at hdet
    have hdisc := hk.2
    rw [Matrix.discr_fin_two, Matrix.trace_fin_two, Matrix.det_fin_two, hc] at hdisc
    have had : k 1 1 = k 0 0 := by
      have : (k 1 1 - k 0 0) ^ 2 = 0 := by linear_combination hdisc
      exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
    rw [had] at hdet
    have hn : Complex.normSq (k 1 1) = 1 := by
      rw [had]
      rcases mul_self_eq_one_iff.1 hdet with h | h <;> simp [h]
    rw [UpperHalfSpace.smul_t, UpperHalfSpace.denom, hc]
    simp [hn]

namespace CuspidalHalfSpace

/-- The translation by an element acting trivially is the identity. -/
theorem translate_eq_self {g : SL(2, ℂ)} (hg : moebius g ∈ Γ) (h : moebius g = 1)
    (x : CuspidalHalfSpace Γ) : translate g hg x = x := by
  rcases x with x | p
  · exact congrArg Sum.inl (by rw [h]; rfl)
  · refine congrArg Sum.inr (Subtype.ext ?_)
    show moebiusAtInfinity g p.1 = p.1
    rcases (moebius_eq_one_iff g).1 h with rfl | rfl
    · exact moebiusAtInfinity_one p.1
    · exact moebiusAtInfinity_neg_one p.1

/-- **A neighbourhood of a parabolic point** contains the points that are high in a coordinate at
it. -/
theorem exists_height_subset {p : {p : OnePoint ℂ // IsParabolicFixedPoint Γ p}} {g : SL(2, ℂ)}
    (hg : moebiusAtInfinity g ∞ = p.1) {U : Set (CuspidalHalfSpace Γ)} (hU : IsOpen U)
    (hp : ofCusp p ∈ U) : ∃ R : ℝ, ∀ x : UpperHalfSpace, R < x.t → ofPoint (g • x) ∈ U := by
  obtain ⟨A, hA, hAU⟩ := (isOpen_iff.1 hU).2 p hp
  obtain ⟨c, -, e⟩ := exists_horoball_eq_of_infty_eq (hA.trans hg.symm)
  exact ⟨c, fun x hx => hAU (e ▸ ⟨x, hx, rfl⟩)⟩

end CuspidalHalfSpace

end Hyperbolic

end
