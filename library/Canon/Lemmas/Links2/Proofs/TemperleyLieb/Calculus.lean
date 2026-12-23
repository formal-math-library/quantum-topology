import Canon.Lemmas.PlanarAlgebra.ShadedTemperleyLieb.Subfactor

/-!
# The calculus of Temperley–Lieb boxes and the Temperley–Lieb planar algebra

The calculus of boxes `TemperleyLiebB.starCalculus` has cups, caps, insertions and a reflection of
combinations of crossingless pairings of any number of points on a line; the planar algebra
`ShadedPlanar.temperleyLieb` lets every planar tangle act on combinations of crossingless pairings
of an even number of points.  For every real loop value they agree: the space of a colour with
`2 n` marked points is the part of degree `2 n` of the calculus
(`Published2.Links.TemperleyLiebCalculus.boxEquiv`), every tangle acts by the operations of the
calculus that its slices name, and the involution is the reflection
(`Published2.Links.TemperleyLiebCalculus.boxEquiv_act`,
`Published2.Links.TemperleyLiebCalculus.boxEquiv_star`).
-/

namespace Published2.Links.TemperleyLiebCalculus

open TemperleyLiebB PlanarEmbedding ShadedPlanar

variable (δ : ℝ)

/-- The space of a colour with `2 n` marked points is the part of degree `2 n` of the calculus. -/
noncomputable def boxEquiv (c : Colour) :
    TemperleyLiebSpace c ≃ₗ[ℂ] (starCalculus δ).gr c.1 (2 * c.2) :=
  LinearEquiv.ofInjective (boxEmb (2 * c.2)) (boxEmb_injective _)

/-- **A tangle acts on the Temperley–Lieb planar algebra by the calculus of boxes**: its value is
obtained from the empty box by the cups, caps and insertions that its slices name. -/
theorem boxEquiv_act {ι : Type} {X : ι → Colour} {Y : Colour} (T : Picture X Y)
    (x : ∀ i, TemperleyLiebSpace (X i)) :
    (boxEquiv δ Y ((temperleyLieb δ).act T x) : Boxes) =
      (starCalculus δ).eval (c := fun i => (X i).1) (s := Y.1)
        (fun i => (boxEquiv δ (X i) (x i) : Boxes)) T.word ((starCalculus δ).unit Y.1) :=
  boxEmb_stackWord δ x T.word T.valid _

/-- **The involution of the Temperley–Lieb planar algebra is the reflection of the calculus.** -/
theorem boxEquiv_star (c : Colour) (v : TemperleyLiebSpace c) :
    (boxEquiv δ c ((temperleyLieb δ).star v) : Boxes) =
      (starCalculus δ).adj (s := c.1) (boxEquiv δ c v : Boxes) :=
  boxEmb_star δ v

end Published2.Links.TemperleyLiebCalculus
