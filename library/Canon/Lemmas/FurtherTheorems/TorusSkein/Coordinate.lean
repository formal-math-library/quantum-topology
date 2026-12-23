/-
Linear functionals on the skein algebra of the torus which read the slope of a simple closed curve.
-/
import Canon.Lemmas.FurtherTheorems.TorusSkein.Slope

/-!
# The coordinates of the classes of simple closed curves of the torus

The unit and the powers of the classes of the straight curves form a basis of the skein algebra of
the torus.  The class of a simple closed curve of slope `w` is the class of the straight curve of
slope `w` when `w ≠ 0`, and a multiple of the unit when `w = 0`.  So the coordinate at the straight
curve of slope `x` is a linear functional which tells whether a simple closed curve has slope `±x`.

## Main results

* `FurtherTheorems.TorusSkein.HasSlope.exists_curveClass_eq_smul_one`: the class of a curve of slope
  zero.
* `FurtherTheorems.TorusSkein.exists_slope_coordinate`: the coordinate at a slope.
-/

open scoped Manifold
open Skein Skein.Punctured Skein.TorusProductToSum

noncomputable section

namespace FurtherTheorems.TorusSkein

variable {p : Circle × Circle} {K : Knot.Link ((𝓡 1).prod (𝓡 1)) (Circle × Circle) 1} {w : ℤ × ℤ}

/-- The class of a simple closed curve of the torus of slope zero is a multiple of the unit. -/
theorem HasSlope.exists_curveClass_eq_smul_one (h : HasSlope p K 0)
    (o : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (Circle × Circle)) (R : Type*) [CommRing R]
    (A : Rˣ) : ∃ r : R, curveClass o R A K.carrier = r • (1 : SkeinAlgebra o R A) := by
  obtain ⟨c, hc, hK⟩ := h
  have ho := o.restrictOpens_preserves Surface.puncturedTorus
  rw [curveClass_eq_mapAlgHom_pClass hc hK ho]
  obtain ⟨r, h | h | ⟨hco, -⟩⟩ := isStdLoop_pClass (o.restrictOpens Surface.puncturedTorus) R A hc
  · exact ⟨r, by rw [h, map_smul, map_one]⟩
  · exact ⟨r * -((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)), by
      rw [h, map_smul, mapAlgHom_val_punctureClass, mul_smul, neg_smul]⟩
  · exact absurd hco not_isCoprime_zero_zero

/-- The class of a simple closed curve of the torus of slope `w` other than zero is the class of the
straight curve of slope `w` through the unit of the torus. -/
theorem HasSlope.curveClass_eq_torusCurve (h : HasSlope p K w) (hw : w ≠ 0)
    (o : Manifold.Orientation ((𝓡 1).prod (𝓡 1)) (Circle × Circle)) (R : Type*) [CommRing R]
    (A : Rˣ) :
    IsCoprime w.1 w.2 ∧ curveClass o R A K.carrier = curveClass o R A (torusCurve w.1 w.2) := by
  have hco : IsCoprime w.1 w.2 := by
    obtain ⟨c, hc, -⟩ := h
    exact hc.isCoprime_of_ne_zero hw
  exact ⟨hco, by rw [h.curveClass_eq hw (Or.inl rfl) (o.restrictOpens_preserves _),
    mapAlgHom_val_slopeClass _ R A _ hco]⟩

/-- **The coordinate at a slope.**  For a primitive vector `x` there is a linear functional of the
skein algebra of the torus whose value on the class of a simple closed curve is `1` if the curve has
slope `±x`, and `0` if it has another slope. -/
theorem exists_slope_coordinate (R : Type*) [CommRing R] (A : Rˣ) {x : ℤ × ℤ}
    (hx : IsCoprime x.1 x.2) :
    ∃ φ : SkeinAlgebra Surface.torusOrientation R A →ₗ[R] R,
      ∀ (p : Circle × Circle) (K : Knot.Link ((𝓡 1).prod (𝓡 1)) (Circle × Circle) 1) (w : ℤ × ℤ),
        HasSlope p K w → φ (curveClass Surface.torusOrientation R A K.carrier) =
          if w = x ∨ w = -x then 1 else 0 := by
  have hne {y : ℤ × ℤ} (hy : IsCoprime y.1 y.2) : y ≠ 0 := fun h =>
    not_isCoprime_zero_zero (R := ℤ) (by rwa [h] at hy)
  wlog hr : IsRep x generalizing x
  · obtain ⟨φ, hφ⟩ := this (x := -x) hx.neg_neg
      (((eq_zero_or_isRep_or_isRep_neg x).resolve_left (hne hx)).resolve_left hr)
    exact ⟨φ, fun p K w h => by simp only [hφ p K w h, neg_neg, or_comm]⟩
  obtain ⟨b, hb⟩ := exists_basis_torusPower R A
  have hval {y : ℤ × ℤ} (hy : IsCoprime y.1 y.2) (hry : IsRep y) :
      curveClass Surface.torusOrientation R A (torusCurve y.1 y.2) = b (some ⟨y, hry⟩) := by
    simp [hb, torusPower, Int.isCoprime_iff_gcd_eq_one.1 hy]
  refine ⟨b.coord (some ⟨x, hr⟩), fun p K w h => ?_⟩
  by_cases hw : w = 0
  · subst hw
    obtain ⟨r, hr'⟩ := h.exists_curveClass_eq_smul_one Surface.torusOrientation R A
    have h1 : (1 : SkeinAlgebra Surface.torusOrientation R A) = b none := by
      rw [hb]
      rfl
    have hx0 : ¬ ((0 : ℤ × ℤ) = x ∨ 0 = -x) := by
      rintro (h | h)
      · exact hne hx h.symm
      · exact hne hx (neg_eq_zero.1 h.symm)
    rw [hr', h1, map_smul, b.coord_apply, b.repr_self, Finsupp.single_eq_of_ne (by simp), smul_zero,
      if_neg hx0]
  · obtain ⟨hco, he⟩ := h.curveClass_eq_torusCurve hw Surface.torusOrientation R A
    rw [he, b.coord_apply]
    rcases (eq_zero_or_isRep_or_isRep_neg w).resolve_left hw with h1 | h1
    · have hwx : w ≠ -x := fun h => not_isRep_neg hr (h ▸ h1)
      rw [hval hco h1, b.repr_self, Finsupp.single_apply]
      simp [hwx]
    · have hwx : w ≠ x := fun h => not_isRep_neg hr (h ▸ h1)
      have h2 := hval (y := -w) hco.neg_neg h1
      rw [Prod.fst_neg, Prod.snd_neg, torusCurve_neg_neg] at h2
      rw [h2, b.repr_self, Finsupp.single_apply]
      simp [hwx, neg_eq_iff_eq_neg]

end FurtherTheorems.TorusSkein
