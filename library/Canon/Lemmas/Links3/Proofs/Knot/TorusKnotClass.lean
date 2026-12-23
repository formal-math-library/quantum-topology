/-
The torus knot `T(p, q)` as the simple closed curve of class `(p, q)` on the unknotted torus.
-/
import Canon.Lemmas.Checks.TorusSlopeCurve
import Canon.Lemmas.Links3.Proofs.Knot.TameTorusKnot

/-!
# Torus knots by their classes

For Purcell the torus knot `T(p, q)` is the knot in the 3-sphere given by the simple closed curve
of class `(p, q)` on the unknotted torus.  The library draws one such curve,
`z ↦ (z ^ q, z ^ p) / √2` on the Clifford torus.  Here it is shown that the choice of the curve
does not matter: every simple closed curve on the Clifford torus that winds `q` times in the angle
of the first complex coordinate and `p` times in the angle of the second gives the same knot.

## Main results

* `Knot.ambientIsotopic_torusKnot_iff`: the knots of type `T(p, q)` are the simple closed curves
  of class `(p, q)` on the unknotted torus.
-/

open Set

namespace Knot

/-- A simple closed curve on the torus with coprime winding numbers `a` and `b` is isotopic to the
curve `z ↦ (z ^ a, z ^ b)`. -/
theorem ambientIsotopic_range_torusSlopeCurve {γ : C(Circle, Circle × Circle)}
    (hγ : Function.Injective γ) {a b : ℤ} (h : IsCoprime a b)
    (ha : Circle.degree (ContinuousMap.fst.comp γ) = a)
    (hb : Circle.degree (ContinuousMap.snd.comp γ) = b) :
    AmbientIsotopic (range γ) (range (Skein.torusSlopeCurve a b h)) := by
  have hn : ¬ γ.Nullhomotopic := by
    rintro ⟨c, hc⟩
    have h₁ := Circle.degree_eq_of_homotopic
      ((ContinuousMap.Homotopic.refl ContinuousMap.fst).comp hc)
    have h₂ := Circle.degree_eq_of_homotopic
      ((ContinuousMap.Homotopic.refl ContinuousMap.snd).comp hc)
    rw [ha, show ContinuousMap.fst.comp (ContinuousMap.const Circle c) =
      ContinuousMap.const Circle c.1 from rfl, Circle.degree_const] at h₁
    rw [hb, show ContinuousMap.snd.comp (ContinuousMap.const Circle c) =
      ContinuousMap.const Circle c.2 from rfl, Circle.degree_const] at h₂
    subst h₁ h₂
    exact not_isUnit_zero (isCoprime_zero_left.1 h)
  obtain ⟨⟨⟨a', b'⟩, hv⟩, hiso, -⟩ :=
    Checks.TorusSlopeCurve.existsUnique_orientedAmbientIsotopic hγ hn
  obtain ⟨h₁, h₂⟩ := Checks.TorusSlopeCurve.degree_eq hiso
  obtain rfl : a' = a := h₁.symm.trans ha
  obtain rfl : b' = b := h₂.symm.trans hb
  obtain ⟨g, θ, ⟨F⟩, -, he⟩ := hiso
  refine ⟨fun t => (F.prop t).homeomorph _, F.continuous, Homeomorph.ext F.apply_zero, ?_⟩
  rw [← range_comp, ← θ.surjective.range_comp (Skein.torusSlopeCurve a' b' hv)]
  exact congrArg range (funext fun z => (F.apply_one (γ z)).trans (he z))

/-- **The torus knot `T(p, q)` is the curve of class `(p, q)` on the unknotted torus.**  A subset
of the 3-sphere is ambient isotopic to `torusKnot p q` exactly when it is ambient isotopic to some
simple closed curve on the Clifford torus that winds `q` times in the angle of the first complex
coordinate and `p` times in the angle of the second. -/
theorem ambientIsotopic_torusKnot_iff {p q : ℤ} (h : Int.gcd p q = 1)
    {A : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} :
    AmbientIsotopic A (torusKnot p q h).carrier ↔
      ∃ γ : C(Circle, Circle × Circle), Function.Injective γ ∧
        Circle.degree (ContinuousMap.fst.comp γ) = q ∧
        Circle.degree (ContinuousMap.snd.comp γ) = p ∧
        AmbientIsotopic A (range fun z => cliffordMap (γ z).1 (γ z).2) := by
  have hc : IsCoprime q p := (Int.isCoprime_iff_gcd_eq_one.2 h).symm
  rw [carrier_torusKnot_eq_range_cliffordCurve]
  refine ⟨fun hA => ⟨⟨Skein.torusSlopeCurve q p hc,
    (continuous_zpow q).prodMk (continuous_zpow p)⟩, (Skein.torusSlopeCurve q p hc).injective,
    Circle.degree_zpow q, Circle.degree_zpow p, hA⟩, ?_⟩
  rintro ⟨γ, hγ, hq, hp, hA⟩
  refine hA.trans ?_
  have key := Published3.Links.TameTorusKnot.ambientIsotopic_image_cliffordMap
    (ambientIsotopic_range_torusSlopeCurve hγ hc hq hp)
  rwa [← range_comp, ← range_comp] at key

end Knot
