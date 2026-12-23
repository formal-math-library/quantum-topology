/-
Complex lengths of isometries of hyperbolic 3-space in the two forms.
-/
import Canon.Bridge.Proofs.Hyperbolic.Space
import Canon.Lemmas.Hyperbolic.CuspTubeLift
import Canon.Lemmas.Hyperbolic.CuspidalHalfSpace
import Canon.Published2.ComplexLength

/-!
# Complex lengths

`Canon.HasComplexLengthAlong` and `Canon.HasComplexLengths` say with cylindrical coordinates about a
geodesic that isometries translate along it and rotate about it.  They are compared with the complex
lengths of `Published2.ComplexLength`.

## Main statements

* `Published2.Links.HyperbolicStructures.hasComplexLengthAlong_iff`: the complex lengths of one
  isometry are the same.
* `Published2.Links.HyperbolicStructures.hasComplexLengths_iff`: those of two isometries are the
  same, except when one of the two is parabolic.
-/

open Hyperbolic Hyperbolic.UpperHalfSpace
open scoped MatrixGroups OnePoint

namespace Published2.Links.HyperbolicStructures

open Published2.ComplexLength

/-- The isometry `axial u` adds `u` to the second cylindrical coordinate. -/
theorem toOther_axial {r : ℝ} {w : ℂ} {p : UpperHalfSpace}
    (hp : toOther p = Canon.UpperHalfSpace3.axisCoordinates r w) (u : ℂ) :
    toOther (axial u p) = Canon.UpperHalfSpace3.axisCoordinates r (w + u) := by
  have hz : p.z = Complex.exp w * (Real.tanh r : ℂ) :=
    congrArg Canon.UpperHalfSpace3.base hp
  have ht : p.t = Real.exp w.re / Real.cosh r := congrArg Canon.UpperHalfSpace3.height hp
  refine Canon.UpperHalfSpace3.ext ?_ ?_
  · show Complex.exp u * p.z = Complex.exp (w + u) * (Real.tanh r : ℂ)
    rw [hz, Complex.exp_add]
    ring
  · show Real.exp u.re * p.t = Real.exp (w + u).re / Real.cosh r
    rw [ht, Complex.add_re, Real.exp_add]
    ring

/-- An isometry has the complex length `u` in the cylindrical coordinates about the geodesic from
`g 0` to `g ∞` exactly if in the coordinate `g` it is the isometry `axial u`. -/
theorem hasComplexLengthAlong_iff_forall (g : SL(2, ℂ)) (h : UpperHalfSpace ≃ᵢ UpperHalfSpace)
    (u : ℂ) :
    Canon.HasComplexLengthAlong g (isometryGroupEquiv h) u ↔ ∀ p, h (g • p) = g • axial u p := by
  have key : ∀ {r : ℝ} {w : ℂ} {p : UpperHalfSpace},
      toOther p = Canon.UpperHalfSpace3.axisCoordinates r w →
        (isometryGroupEquiv h (g • Canon.UpperHalfSpace3.axisCoordinates r w) =
          g • Canon.UpperHalfSpace3.axisCoordinates r (w + u) ↔ h (g • p) = g • axial u p) := by
    intro r w p hp
    rw [← hp, ← toOther_axial hp, ← toOther_smul, ← toOther_smul, isometryGroupEquiv_apply,
      toOther.injective.eq_iff]
  constructor
  · intro hu p
    obtain ⟨r, w, hp⟩ := Canon.UpperHalfSpace3.exists_axisCoordinates (toOther p)
    exact (key hp.symm).1 (hu r w)
  · intro hu r w
    obtain ⟨p, hp⟩ := toOther.surjective (Canon.UpperHalfSpace3.axisCoordinates r w)
    exact (key hp).2 (hu p)

/-- A matrix that fixes the points `0` and `∞` at infinity commutes with the isometries
`axial u`. -/
theorem smul_axial_of_fixed {k : SL(2, ℂ)} (h0 : moebiusAtInfinity k (0 : ℂ) = (0 : ℂ))
    (h1 : moebiusAtInfinity k ∞ = ∞) (u : ℂ) (p : UpperHalfSpace) :
    k • axial u p = axial u (k • p) := by
  have h10 : k 1 0 = 0 := OnePoint.smul_infty_eq_self_iff.1 h1
  have hdet : k 0 0 * k 1 1 = 1 := by
    have := k.det_coe
    rwa [Matrix.det_fin_two, h10, mul_zero, sub_zero] at this
  have h01 : k 0 1 = 0 := by
    have h := h0
    rw [moebiusAtInfinity, OnePoint.smul_some_eq_ite] at h
    simpa [Matrix.SpecialLinearGroup.toGL, h10, right_ne_zero_of_mul_eq_one hdet] using h
  rw [axial_eq_affineMatrix_smul, axial_eq_affineMatrix_smul, ← mul_smul, ← mul_smul,
    show k * affineMatrix u 0 = affineMatrix u 0 * k from Subtype.ext ?_]
  rw [affineMatrix_mul_coe, mul_affineMatrix_coe, h01, h10]
  simp [mul_comm]

/-- **The complex lengths of an isometry along an oriented geodesic are the same in the two forms**:
`Canon.HasComplexLengthAlong g` is `Published2.ComplexLength.IsComplexLength` for the geodesic from
`g 0` to `g ∞`, for every isometry and every complex number. -/
theorem hasComplexLengthAlong_iff (g : SL(2, ℂ)) (h : UpperHalfSpace ≃ᵢ UpperHalfSpace) (u : ℂ) :
    Canon.HasComplexLengthAlong g (isometryGroupEquiv h) u ↔
      IsComplexLength h (moebiusAtInfinity g (0 : ℂ)) (moebiusAtInfinity g ∞) u := by
  rw [hasComplexLengthAlong_iff_forall]
  refine ⟨fun hu => ⟨g, rfl, rfl, hu⟩, ?_⟩
  rintro ⟨k, h0, h1, hk⟩ p
  have hkg := smul_axial_of_fixed (k := k⁻¹ * g)
    (by rw [moebiusAtInfinity_mul, ← h0, moebiusAtInfinity_inv_apply])
    (by rw [moebiusAtInfinity_mul, ← h1, moebiusAtInfinity_inv_apply]) u p
  rw [mul_smul, mul_smul, inv_smul_eq_iff] at hkg
  rw [hkg, ← hk, smul_inv_smul]

/-- Two isometries are translations about a common point at infinity in the one form exactly if they
are in the other. -/
theorem forall_translationMatrix_iff (h₁ h₂ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (g : SL(2, ℂ))
    (a b : ℂ) :
    (∀ q, isometryGroupEquiv h₁ (g • q) = g • Canon.UpperHalfSpace3.translationMatrix a • q ∧
        isometryGroupEquiv h₂ (g • q) = g • Canon.UpperHalfSpace3.translationMatrix b • q) ↔
      ∀ p, h₁ (g • p) = g • shift a p ∧ h₂ (g • p) = g • shift b p := by
  refine toOther.surjective.forall.trans (forall_congr' fun p => ?_)
  rw [← toOther_shift, ← toOther_shift, ← toOther_smul, ← toOther_smul, ← toOther_smul,
    isometryGroupEquiv_apply, isometryGroupEquiv_apply, toOther.injective.eq_iff,
    toOther.injective.eq_iff]

/-- **The complex lengths of two isometries are the same in the two forms, except when one of the
two is parabolic.**  In the exceptional case, two translations about a common point at infinity one
of which is not the identity, `Canon.HasComplexLengths` gives the complex lengths `0` and `0`, and
`Published2.ComplexLength.AreComplexLengths` gives none. -/
theorem hasComplexLengths_iff (h₁ h₂ : UpperHalfSpace ≃ᵢ UpperHalfSpace) (u v : ℂ) :
    Canon.HasComplexLengths (isometryGroupEquiv h₁) (isometryGroupEquiv h₂) u v ↔
      AreComplexLengths h₁ h₂ u v ∨ u = 0 ∧ v = 0 ∧ ∃ (g : SL(2, ℂ)) (c d : ℂ), (c ≠ 0 ∨ d ≠ 0) ∧
        ∀ p, h₁ (g • p) = g • shift c p ∧ h₂ (g • p) = g • shift d p := by
  have haxis : (∃ g : SL(2, ℂ), Canon.HasComplexLengthAlong g (isometryGroupEquiv h₁) u ∧
      Canon.HasComplexLengthAlong g (isometryGroupEquiv h₂) v) ↔ AreComplexLengths h₁ h₂ u v := by
    simp only [hasComplexLengthAlong_iff]
    refine ⟨fun ⟨g, h⟩ => ⟨_, _, h⟩, ?_⟩
    rintro ⟨_, _, ⟨g, rfl, rfl, hg⟩, hv⟩
    exact ⟨g, ⟨g, rfl, rfl, hg⟩, hv⟩
  simp only [Canon.HasComplexLengths, haxis, forall_translationMatrix_iff]
  refine ⟨fun h => h.elim Or.inl fun ⟨hu, hv, g, c, d, hg⟩ => ?_,
    fun h => h.imp_right fun ⟨hu, hv, g, c, d, _, hg⟩ => ⟨hu, hv, g, c, d, hg⟩⟩
  by_cases hcd : c ≠ 0 ∨ d ≠ 0
  · exact Or.inr ⟨hu, hv, g, c, d, hcd, hg⟩
  · obtain ⟨rfl, rfl⟩ : c = 0 ∧ d = 0 := by simpa using hcd
    subst hu hv
    have h0 (p : UpperHalfSpace) : shift 0 p = axial 0 p :=
      UpperHalfSpace.ext (by simp [axial, shift]) (by simp [axial, shift])
    exact Or.inl ⟨_, _, ⟨g, rfl, rfl, fun p => (hg p).1.trans (congrArg (g • ·) (h0 p))⟩, g, rfl,
      rfl, fun p => (hg p).2.trans (congrArg (g • ·) (h0 p))⟩

end Published2.Links.HyperbolicStructures
