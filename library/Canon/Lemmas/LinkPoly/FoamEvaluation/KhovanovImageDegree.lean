/-
The degrees of `gl₃` foams and of Khovanov's foams.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.FoamWeightsDegree
import Canon.Lemmas.LinkPoly.FoamEvaluation.KhovanovImageColouring
import Canon.Lemmas.LinkPoly.FoamEvaluation.KhovanovPairs

/-!
# The degree of the image of a `gl₃` foam

A `gl₃` foam that is part of a coloured closed foam has the same degree as the foam of Khovanov that
it becomes.

## Main results

* `GlFoam.FoamBetween.degree_thinVertex`: the two degrees.
-/

namespace GlFoam.FoamBetween

open Triangulation

/-- The degree of a foam of Khovanov that a `gl₃` foam becomes is the degree of the `gl₃` foam and
twice the number of dots, if the foam is part of a coloured closed foam. -/
theorem degree_thinVertex {Γ : PlaneWeb} (F : FoamBetween PlaneWeb.empty Γ)
    (G : FoamBetween Γ PlaneWeb.empty) (c : Colouring 3 (F.stack G).toFoam)
    (h3 : ∀ f, F.thickness f ≤ 3) {T : ℕ} (e : Fin T ≃ {t // F.toFoam.thinSign t ≠ 0})
    (dots : Fin T → ℕ) (hc : KhovanovFoam.IsComplex (F.toFoam.thinVertex e))
    {Γ₀ Γ₁ : KhovanovFoam.Web} (hb : KhovanovFoam.IsBetween (F.toFoam.thinVertex e) Γ₀ Γ₁) :
    (KhovanovFoam.Foam.mk T (F.toFoam.thinVertex e) dots hc hb).degree =
      F.toFoam.degree 3 + 2 * ∑ t, (dots t : ℤ) := by
  let k : Fin T → Fin 3 := fun t => (F.lowerColouring G c).thinColour (e t).1
  have h1 := F.sum_eulerChar_bichrome_lower G c
  have h2 := (KhovanovFoam.Foam.mk T (F.toFoam.thinVertex e) dots hc hb).sum_eulerChar_pairSurface
    (c := k) ((F.lowerColouring G c).isColouring_thinColour h3 e)
  have h4 : ∀ i j : Fin 3, i ≠ j → eulerChar (F.toFoam.thinVertex e)
      (KhovanovFoam.pairSurface k i j) = eulerChar F.vertex ((F.lowerColouring G c).bichrome i j) :=
    fun _ _ hij => (F.lowerColouring G c).eulerChar_pairSurface e hij
  rw [show pigmentPairs 3 = {(0, 1), (0, 2), (1, 2)} by decide, Finset.sum_insert (by decide),
    Finset.sum_pair (by decide)] at h1
  rw [h4 0 1 (by decide), h4 0 2 (by decide), h4 1 2 (by decide)] at h2
  rw [KhovanovFoam.Foam.degree]
  linarith

end GlFoam.FoamBetween
