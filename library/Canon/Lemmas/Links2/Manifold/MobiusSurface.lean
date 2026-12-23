/-
The compact Möbius band as a surface over the half-plane, with a collar of its boundary circle.
-/
import Canon.Lemmas.Bordism.CylinderCollar
import Canon.Lemmas.Bordism.FlatTorusCircleProduct
import Canon.Lemmas.Manifold.KleinBottle

/-!
# The Möbius band with a collar of its boundary

The Möbius band is the quotient of the strip `[0, 1] × ℝ` by the glide reflection
`(u, t) ↦ (1 - u, t + 1)`, that is, the mapping torus of the reflection of the interval.  Its
boundary is one circle, which runs twice around the band: the point `exp (i θ)` of the circle is the
class of `(0, θ / π)`.

## Main definitions

* `Manifold.MobiusSurface`: the Möbius band, charted over the half-plane.
* `Manifold.MobiusSurface.mk`: the quotient map from the strip.
* `Manifold.MobiusSurface.collar`: a collar of the boundary circle.

## Main results

* `Manifold.MobiusSurface.isLocalDiffeomorph_collar`, `Manifold.MobiusSurface.injective_collar`,
  `Manifold.MobiusSurface.boundary_eq`: the collar is an open embedding of `[0, ∞) × S¹` which sends
  `{0} × S¹` onto the boundary.
-/

open scoped Manifold ContDiff
open Set BordismB

noncomputable section

namespace Manifold

/-- The Möbius band: the quotient of the strip `[0, 1] × ℝ` by the identifications
`(u, t) ∼ (1 - u, t + 1)`, charted over the half-plane. -/
abbrev MobiusSurface : Type :=
  HalfSpaceProdRealOverHalfSpace kleinCoord kleinCoord_inl_zero
    (MappingTorusB intervalFlip.toHomeomorph)

namespace MobiusSurface

/-- The identity map from the mapping torus of the reflection of the interval onto the Möbius band
charted over the half-plane, as a diffeomorphism. -/
def ofMappingTorus : MappingTorusB intervalFlip.toHomeomorph
    ≃ₘ^∞⟮(𝓡∂ 1).prod 𝓘(ℝ, ℝ), 𝓡∂ 2⟯ MobiusSurface :=
  HalfSpaceProdRealOverHalfSpace.diffeomorph kleinCoord kleinCoord_inl_zero _ ∞

/-- The quotient map from the strip `[0, 1] × ℝ` onto the Möbius band. -/
def mk (p : Icc (0 : ℝ) 1 × ℝ) : MobiusSurface :=
  ofMappingTorus (MappingTorusB.mk intervalFlip.toHomeomorph p)

/-- The collar of the boundary circle of the Möbius band: the point `(s, exp (i θ))` of
`[0, ∞) × S¹` goes to the class of `(s / (1 + 2 s), θ / π)`. -/
def collar (p : EuclideanHalfSpace 1 × Circle) : MobiusSurface :=
  mk (cylinderInCollar ℝ (p.1, Complex.arg p.2 / Real.pi))

/-- The quotient map onto the Möbius band is a local diffeomorphism. -/
theorem isLocalDiffeomorph_mk :
    IsLocalDiffeomorph ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞ mk := fun p =>
  IsLocalDiffeomorphAt.comp (K := 𝓡∂ 2) (P := MobiusSurface)
    (MappingTorusB.isLocalDiffeomorph_mk intervalFlip p) (ofMappingTorus.isLocalDiffeomorph _)

/-- Every point of the Möbius band is the class of a point of the strip. -/
theorem surjective_mk : Function.Surjective mk :=
  ofMappingTorus.surjective.comp (MappingTorusB.mk_surjective _)

/-- Two points of the strip have the same class exactly if a power of the glide reflection takes one
to the other. -/
theorem mk_eq_mk_iff {p q : Icc (0 : ℝ) 1 × ℝ} :
    mk p = mk q ↔ ∃ n : ℤ, q = ((intervalFlip.toHomeomorph ^ n) p.1, p.2 + n) :=
  ofMappingTorus.injective.eq_iff.trans (MappingTorusB.mk_eq_mk_iff _)

/-- An even power of the reflection of the interval is the identity. -/
theorem intervalFlip_zpow_two_mul (k : ℤ) (u : Icc (0 : ℝ) 1) :
    (intervalFlip.toHomeomorph ^ (2 * k)) u = u := by
  have h : intervalFlip.toHomeomorph ^ (2 : ℤ) = 1 := by
    ext v
    exact congrArg Subtype.val (unitInterval.symm_symm v)
  rw [zpow_mul, h, one_zpow]
  rfl

/-- An odd power of the reflection of the interval is the reflection. -/
theorem intervalFlip_zpow_two_mul_add_one (k : ℤ) (u : Icc (0 : ℝ) 1) :
    (intervalFlip.toHomeomorph ^ (2 * k + 1)) u = unitInterval.symm u := by
  rw [zpow_add, zpow_one]
  exact intervalFlip_zpow_two_mul k _

/-- The glide reflection does not change the class of a point of the strip. -/
theorem mk_symm_add_one (u : Icc (0 : ℝ) 1) (t : ℝ) :
    mk (unitInterval.symm u, t + 1) = mk (u, t) :=
  congrArg ofMappingTorus (MappingTorusB.mk_apply_add_one intervalFlip.toHomeomorph u t)

/-- The class of a point of the strip is periodic in the second coordinate with period `2`. -/
theorem mk_add_two_mul (u : Icc (0 : ℝ) 1) (t : ℝ) (k : ℤ) : mk (u, t + 2 * k) = mk (u, t) :=
  (mk_eq_mk_iff.2 ⟨2 * k, by
    rw [intervalFlip_zpow_two_mul]
    push_cast
    rfl⟩).symm

/-- The value of the collar at the point of the circle with the angle `θ`. -/
theorem collar_exp (s : EuclideanHalfSpace 1) (θ : ℝ) :
    collar (s, Circle.exp θ) = mk (cylinderInCollar ℝ (s, θ / Real.pi)) := by
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp θ))
  have h : Complex.arg (Circle.exp θ) / Real.pi = θ / Real.pi + 2 * k := by
    rw [hk]
    field_simp
  change mk (_, Complex.arg (Circle.exp θ) / Real.pi) = _
  rw [h]
  exact mk_add_two_mul _ _ _

/-- The collar of the boundary of the Möbius band is injective. -/
theorem injective_collar : Function.Injective collar := by
  rintro ⟨s, z⟩ ⟨s', z'⟩ h
  obtain ⟨n, hn⟩ := mk_eq_mk_iff.1 h
  obtain ⟨k, rfl | rfl⟩ := Int.even_or_odd' n
  · rw [intervalFlip_zpow_two_mul] at hn
    have h0 : (cylinderInCollar ℝ (s', (0 : ℝ))).1 = (cylinderInCollar ℝ (s, (0 : ℝ))).1 :=
      (Prod.ext_iff.1 hn).1
    have h1 := injective_cylinderInCollar (X := ℝ) (a₁ := (s', 0)) (a₂ := (s, 0)) (Prod.ext h0 rfl)
    have h2 : Complex.arg z' / Real.pi = Complex.arg z / Real.pi + 2 * k := by
      have := congrArg Prod.snd hn
      push_cast at this
      exact this
    have h3 : Complex.arg z' = Complex.arg z + k * (2 * Real.pi) := by
      field_simp at h2
      linarith
    refine Prod.ext (congrArg Prod.fst h1).symm ?_
    rw [← Circle.exp_arg z', h3, Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one, Circle.exp_arg]
  · exfalso
    rw [intervalFlip_zpow_two_mul_add_one] at hn
    have h1 : ((cylinderInCollar ℝ (s', Complex.arg z' / Real.pi)).1 : ℝ) =
        1 - (cylinderInCollar ℝ (s, Complex.arg z / Real.pi)).1 :=
      congrArg (fun q : Icc (0 : ℝ) 1 × ℝ => (q.1 : ℝ)) hn
    have h2 := cylinderInCollar_fst_lt (s, Complex.arg z / Real.pi)
    have h3 := cylinderInCollar_fst_lt (s', Complex.arg z' / Real.pi)
    linarith

/-- The collar of the boundary of the Möbius band is a local diffeomorphism. -/
theorem isLocalDiffeomorph_collar :
    IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ collar := by
  rintro ⟨s, z⟩
  have h1 : IsLocalDiffeomorph ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 1).prod (𝓡 1)) ∞
      (Prod.map (id : EuclideanHalfSpace 1 → EuclideanHalfSpace 1)
        (fun t : ℝ => Circle.exp (Real.pi * t))) :=
    IsLocalDiffeomorph.prodMap (Diffeomorph.refl (𝓡∂ 1) _ ∞).isLocalDiffeomorph
      (isLocalDiffeomorph_circleExp_mul Real.pi_ne_zero)
  have h2 : collar ∘ Prod.map (id : EuclideanHalfSpace 1 → EuclideanHalfSpace 1)
        (fun t : ℝ => Circle.exp (Real.pi * t)) = mk ∘ cylinderInCollar ℝ := by
    ext1 p
    refine (collar_exp p.1 (Real.pi * p.2)).trans ?_
    rw [mul_div_cancel_left₀ _ Real.pi_ne_zero]
    rfl
  have h3 : IsLocalDiffeomorph ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (𝓡∂ 2) ∞ (mk ∘ cylinderInCollar ℝ) :=
    fun p => (isLocalDiffeomorph_cylinderInCollar p).comp (𝓡∂ 2) MobiusSurface
      (isLocalDiffeomorph_mk _)
  rw [← h2] at h3
  have h4 := IsLocalDiffeomorphAt.of_comp_right (g := collar)
    (h1 (s, Complex.arg z / Real.pi)) (h3 _)
  have h5 : Circle.exp (Real.pi * (Complex.arg z / Real.pi)) = z := by
    rw [mul_div_cancel₀ _ Real.pi_ne_zero, Circle.exp_arg]
  exact (congrArg (fun w => IsLocalDiffeomorphAt _ _ ∞ collar (s, w)) h5).mp h4

/-- The boundary of the Möbius band is the image of the circle `{0} × S¹` under the collar. -/
theorem boundary_eq : (𝓡∂ 2).boundary MobiusSurface = collar '' {p | p.1.1 0 = 0} := by
  rw [HalfSpaceProdRealOverHalfSpace.boundary_eq, ← IsLocalDiffeomorph.image_boundary
    (MappingTorusB.isLocalDiffeomorph_mk intervalFlip) (by simp) (MappingTorusB.mk_surjective _),
    ModelWithCorners.boundary_of_boundaryless_right, boundary_Icc]
  have h0 : halfLineCoord (halfLineMk 0) = 0 := halfLineCoord_mk_of_nonneg le_rfl
  have hs : ∀ (s : EuclideanHalfSpace 1) (t : ℝ), halfLineCoord s = 0 →
      cylinderInCollar ℝ (s, t) = (⊥, t) := fun s t h =>
    Prod.ext (Subtype.ext ((cylinderInCollar_fst_eq_zero_iff (s, t)).2 h)) rfl
  have hz : ∀ t : ℝ, collar (halfLineMk 0, Circle.exp (Real.pi * t)) = mk (⊥, t) := by
    intro t
    rw [collar_exp, mul_div_cancel_left₀ _ Real.pi_ne_zero, hs _ _ h0]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨_, ⟨⟨u, t⟩, ⟨hu, -⟩, rfl⟩, rfl⟩
    rcases hu with rfl | rfl
    · exact ⟨_, h0, hz t⟩
    · refine ⟨_, h0, (hz (t + 1)).trans ?_⟩
      have h1 : unitInterval.symm ⊤ = ⊥ := unitInterval.symm_one
      exact h1 ▸ mk_symm_add_one ⊤ t
  · rintro _ ⟨⟨s, z⟩, h, rfl⟩
    exact ⟨_, ⟨(⊥, Complex.arg z / Real.pi), ⟨Or.inl rfl, mem_univ _⟩, rfl⟩,
      congrArg mk (hs s _ h).symm⟩

end MobiusSurface

end Manifold
