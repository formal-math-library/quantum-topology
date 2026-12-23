/-
Two lifted faces along an interior edge of an ideal triangulation, for the shear-bend parameters
of a pleated surface.
-/
import Canon.Hyperbolic.PleatedSurface
import Canon.Lemmas.Hyperbolic.IdealMoebius
import Canon.Lemmas.Teichmuller.FaceLifts

/-!
# Lifted faces along an interior edge

An interior edge of an ideal triangulation is the side of two faces, or two sides of one face.
Through a surjective covering map the two faces have lifts that agree along the edge
(`exists_adjacent_isFaceLift`); this is what makes the shear-bend parameter of a pleated surface
along the edge unique.  The cross-ratio of the parameter is written with the brackets of points
of `ℂ ∪ {∞}`: it does not vanish when the points are distinct (`crossRatio_ne_zero`), it is the
same for the other direction of the edge (`crossRatio_swap`) and it is unchanged by the Möbius
transformations (`crossRatio_smul`).  A pleated surface moved by an isometry of hyperbolic space
is a pleated surface for the conjugate homomorphism (`IsPleatedSurface.conj`).
-/

open Topology Matrix

open scoped OnePoint

namespace Hyperbolic

open Surface Teichmuller UpperHalfSpace Pleated

variable {S X F E : Type*} [TopologicalSpace S] [TopologicalSpace X]

/-- Conjugating the homomorphism of a pleated surface by a matrix `g` of `SL(2, ℂ)` and moving
its map by `g` gives a pleated surface. -/
theorem IsPleatedSurface.conj {T : IdealTriangulation S F E} {p : C(X, S)} {x₀' : X} {x₀ : S}
    {ρ : FundamentalGroup S x₀ →* SpecialLinearGroup (Fin 2) ℂ} {f : X → UpperHalfSpace}
    (h : IsPleatedSurface T p x₀' ρ f) (g : SpecialLinearGroup (Fin 2) ℂ) :
    IsPleatedSurface T p x₀' ((MulAut.conj g).toMonoidHom.comp ρ) (fun x => g • f x) := by
  obtain ⟨hcov, hsurj, hsc, hedge, hface, h₀, heq⟩ := h
  have hg : Topology.IsEmbedding (fun q : UpperHalfSpace => g • q) :=
    (isometry_smul UpperHalfSpace g).isEmbedding
  refine ⟨hcov, hsurj, hsc, fun e x hx => ?_, fun x hx => ?_, h₀, fun x y a b hxy => ?_⟩
  · obtain ⟨h1, h2⟩ := hedge e x hx
    refine ⟨hg.comp h1, ?_⟩
    have h3 := isGeodesicLine_image_smul g h2
    rwa [Set.image_image] at h3
  · obtain ⟨h1, h2⟩ := hface x hx
    refine ⟨hg.comp h1, ?_⟩
    have h3 := isIdealTriangle_image_smul g h2
    rwa [Set.image_image] at h3
  · show g • f y = (g * ρ (deckClass p h₀ a b hxy) * g⁻¹) • g • f x
    rw [heq x y a b hxy, smul_smul, smul_smul, inv_mul_cancel_right]

/-- Along an edge that is not a boundary edge, two faces of an ideal triangulation have lifts
through a surjective covering map that agree at all the pairs of glued points of their sides on
the edge. -/
theorem exists_adjacent_isFaceLift (T : IdealTriangulation S F E) {π : X → S}
    (hπ : IsCoveringMap π) (hsurj : Function.Surjective π) {e : E}
    (he : ¬ T.IsBoundaryEdge e) :
    ∃ (φ φ' : F) (k k' : Fin 3) (J J' : idealTriangle → X), (φ, k) ≠ (φ', k') ∧
      T.side φ k = e ∧ T.side φ' k' = e ∧ IsFaceLift T π φ J ∧ IsFaceLift T π φ' J' ∧
      ∀ y y' : idealTriangle, (y : Fin 3 → ℝ) (k + 2) = 0 → (y' : Fin 3 → ℝ) (k' + 2) = 0 →
        T.faceMap φ y = T.faceMap φ' y' → J y = J' y' := by
  obtain ⟨φ, k, rfl⟩ := T.side_surjective e
  obtain ⟨φ', k', hne, hs⟩ := exists_side_eq_of_not_isBoundaryEdge T φ k he
  obtain ⟨J, J', hJ, hJ', h⟩ := exists_isFaceLift_pair T hπ hsurj hne hs
  exact ⟨φ, φ', k, k', J, J', hne, rfl, hs.symm, hJ, hJ', h⟩

/-- The cross-ratio of four points of `ℂ ∪ {∞}` does not vanish when the two last points are
different from the two first ones. -/
theorem crossRatio_ne_zero {zm zp zl zr : OnePoint ℂ} (h1 : zl ≠ zp) (h2 : zl ≠ zm)
    (h3 : zr ≠ zp) (h4 : zr ≠ zm) :
    -(idealBracket zl zp * idealBracket zr zm) / (idealBracket zl zm * idealBracket zr zp) ≠ 0 := by
  have e1 : idealBracket zl zp ≠ 0 := fun h => h1 (idealBracket_eq_zero_iff.mp h)
  have e2 : idealBracket zl zm ≠ 0 := fun h => h2 (idealBracket_eq_zero_iff.mp h)
  have e3 : idealBracket zr zp ≠ 0 := fun h => h3 (idealBracket_eq_zero_iff.mp h)
  have e4 : idealBracket zr zm ≠ 0 := fun h => h4 (idealBracket_eq_zero_iff.mp h)
  exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero e1 e4)) (mul_ne_zero e2 e3)

/-- The cross-ratio is unchanged when the two first points are exchanged together with the two
last ones. -/
theorem crossRatio_swap (zm zp zl zr : OnePoint ℂ) :
    -(idealBracket zr zm * idealBracket zl zp) / (idealBracket zr zp * idealBracket zl zm) =
      -(idealBracket zl zp * idealBracket zr zm) / (idealBracket zl zm * idealBracket zr zp) := by
  rw [mul_comm (idealBracket zr zm), mul_comm (idealBracket zr zp)]

/-- The cross-ratio is unchanged by the Möbius transformations of `ℂ ∪ {∞}`. -/
theorem crossRatio_smul (g : SpecialLinearGroup (Fin 2) ℂ) (zm zp zl zr : OnePoint ℂ) :
    -(idealBracket (SpecialLinearGroup.toGL g • zl) (SpecialLinearGroup.toGL g • zp) *
        idealBracket (SpecialLinearGroup.toGL g • zr) (SpecialLinearGroup.toGL g • zm)) /
      (idealBracket (SpecialLinearGroup.toGL g • zl) (SpecialLinearGroup.toGL g • zm) *
        idealBracket (SpecialLinearGroup.toGL g • zr) (SpecialLinearGroup.toGL g • zp)) =
      -(idealBracket zl zp * idealBracket zr zm) / (idealBracket zl zm * idealBracket zr zp) := by
  obtain ⟨l, hl, h⟩ := exists_idealBracket_smul g
  have hm := hl zm
  have hp := hl zp
  have hL := hl zl
  have hr := hl zr
  rw [h zl zp, h zr zm, h zl zm, h zr zp]
  by_cases h0 : idealBracket (SpecialLinearGroup.toGL g • zl) (SpecialLinearGroup.toGL g • zm) *
      idealBracket (SpecialLinearGroup.toGL g • zr) (SpecialLinearGroup.toGL g • zp) = 0
  · rw [h0, div_zero]
    have e : l zl * l zm * idealBracket (SpecialLinearGroup.toGL g • zl)
        (SpecialLinearGroup.toGL g • zm) * (l zr * l zp * idealBracket
        (SpecialLinearGroup.toGL g • zr) (SpecialLinearGroup.toGL g • zp)) = 0 := by
      linear_combination (l zl * l zm * l zr * l zp) * h0
    rw [e, div_zero]
  · field_simp

end Hyperbolic
