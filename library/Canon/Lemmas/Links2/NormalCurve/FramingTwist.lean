/-
A twist of the framing changes the isotopy class of a framed link of a thickened surface.
-/
import Canon.Lemmas.Skein.FramingTwist
import Canon.Lemmas.Skein.MulticurveBasis

/-!
# Twists of the framing of links over a surface

One positive twist of the framing multiplies the class of a framed link in the skein module by
`-A³`. The skein module of a thickened surface is free, and the class of a framed link is not zero.
So a framed link of a thickened surface is not isotopic to the link with one more twist.

## Main results

* `Published2.NormalCurve.not_isotopicB_of_isFramingTwist`
-/

open scoped Manifold ContDiff LaurentPolynomial
open Skein

namespace Published2.NormalCurve

/-- **A twist of the framing matters.** In the thickening of an oriented surface a framed link is
not isotopic to the link with one more positive twist of its framing. -/
theorem not_isotopicB_of_isFramingTwist {F : Type*} [TopologicalSpace F]
    [ChartedSpace (EuclideanHalfSpace 2) F] [T2Space F] [IsManifold (𝓡∂ 2) ∞ F]
    (o : Manifold.Orientation (𝓡∂ 2) F) {L L' : FramedLink ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (F × ℝ)}
    (ht : IsFramingTwist (thickenedOrientation o) L L') : ¬ L.IsotopicB L' := by
  intro h
  let A : (ℤ[T;T⁻¹])ˣ := ⟨.T 1, .T (-1), by rw [← LaurentPolynomial.T_add]; rfl,
    by rw [← LaurentPolynomial.T_add]; rfl⟩
  -- modulo seven, at the value three of the variable, all framed links may have the value one
  let w : (ZMod 7)ˣ := ⟨3, 5, by decide, by decide⟩
  let : Module ℤ[T;T⁻¹] (ZMod 7) :=
    Module.compHom (ZMod 7) (LaurentPolynomial.eval₂ (Int.castRingHom (ZMod 7)) w)
  have hA : ∀ x : ZMod 7, (A : ℤ[T;T⁻¹]) • x = 3 * x := fun x =>
    congrArg (· * x) (LaurentPolynomial.eval₂_T _ _ 1)
  have hA' : ∀ x : ZMod 7, ((A⁻¹ : (ℤ[T;T⁻¹])ˣ) : ℤ[T;T⁻¹]) • x = 5 * x := fun x =>
    congrArg (· * x) (LaurentPolynomial.eval₂_T _ _ (-1))
  let f := SkeinModule.lift (N := ZMod 7) (thickenedOrientation o) ℤ[T;T⁻¹] A (fun _ => 1)
    (fun _ _ _ => rfl) (fun _ _ _ _ => by rw [hA, hA']; decide)
    (fun _ _ _ => by rw [add_smul, mul_smul, mul_smul, hA, hA, hA', hA']; decide)
  have hf : f (SkeinModule.mk _ _ A L) = 1 := SkeinModule.lift_mk _ _ _ _ _ _ _ L
  -- the class of the link is killed by `1 + A³`
  have h1 := SkeinModule.mk_eq_neg_pow_three_smul_of_isFramingTwist (thickenedOrientation o)
    ℤ[T;T⁻¹] A ht
  rw [← SkeinModule.mk_eq_of_isotopic _ _ A h] at h1
  have h2 : (1 + (A : ℤ[T;T⁻¹]) ^ 3) • SkeinModule.mk (thickenedOrientation o) ℤ[T;T⁻¹] A L = 0 := by
    rw [add_smul, one_smul]
    nth_rw 1 [h1]
    exact neg_add_cancel _
  obtain ⟨b, -⟩ := exists_basis_curveClass_smoothMulticurveClass o ℤ[T;T⁻¹] A
  have := b.isTorsionFree
  have h3 : SkeinModule.mk (thickenedOrientation o) ℤ[T;T⁻¹] A L = 0 :=
    (smul_eq_zero.1 h2).resolve_left fun h0 => by
      have h4 := congrArg (LaurentPolynomial.eval₂ (RingHom.id ℤ) 1) h0
      rw [map_add, map_pow, map_one, map_zero, show (A : ℤ[T;T⁻¹]) = .T 1 from rfl,
        LaurentPolynomial.eval₂_T] at h4
      norm_num at h4
  rw [h3, map_zero] at hf
  exact absurd hf (by decide)

end Published2.NormalCurve
