/-
Signed sequences with the same word and idempotent have the same divided powers.
-/
import Canon.Lemmas.KacMoody.DividedPowerObject

/-!
# Equal divided powers

The shifted divided power of a signed sequence only depends on its plain word, the diagram of
its idempotent and the total shift.

* `KacMoody.U.divPowObj_congr`: the statement.
-/

universe u v w

open CategoryTheory CategoryTheory.Bicategory PresentedBicategory

namespace KacMoody.U

variable {I : Type u} {X : Type v} [AddCommGroup X]
  {k : Type w} [CommRing k] {α : I → X} {h : I → X →+ ℤ}
  {Q : I → I → MvPolynomial (Fin 2) k} {c : X → I → kˣ} [Fact (IsBubbleCompatible α h Q c)]
  {C : QuantumGroup.CartanDatum I} {hα : ∀ i j, h i (α j) = C.cartan i j} {hQ0 : ∀ i, Q i i = 0}
  {hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
    (Q i j) (-(2 * C.pairing i j))}
  {w w' : List (ℤˣ × I × ℕ)} {lam mu : X}

/-- Equal words, idempotents and shifts give equal objects. -/
theorem divPowObj_congr (hw : lam + QuantumGroup.Udot.wtDiv α w = mu)
    (hw' : lam + QuantumGroup.Udot.wtDiv α w' = mu) {s s' : ℤ}
    (hp : plainWord w = plainWord w')
    (hi : seqIdem (Ex := LeftGen I X) k α lam w [] = seqIdem k α lam w' [])
    (hs : divShift C w + s = divShift C w' + s') :
    divPowObj k α h Q c C hα hQ0 hQ w lam mu hw s =
      divPowObj k α h Q c C hα hQ0 hQ w' lam mu hw' s' := by
  let _ := grading k α h Q c C hα hQ0 hQ
  suffices H : ∀ (f g : obj k α h Q c lam ⟶ obj k α h Q c mu) (t t' : ℤ)
      (ρ : PreCell k (Letter I) (Gen I X (LeftGen I X))) hρ hρ' he hd he' hd',
      f.1 = g.1 → t = t' →
      Shifted.idemObj f t (cell f f ρ hρ) he hd = Shifted.idemObj g t' (cell g g ρ hρ') he' hd' by
    unfold divPowObj divIdem KacMoody.divIdem
    simp only [hi]
    exact H _ _ _ _ _ _ _ _ _ _ _ hp hs
  intro f g t t' ρ hρ hρ' he hd he' hd' hfg ht
  obtain rfl : f = g := Subtype.ext hfg
  subst ht
  rfl

end KacMoody.U
