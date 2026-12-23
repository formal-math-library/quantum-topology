/-
The surface of the exchange of two rungs of an sl2 ladder acts like the exchange.
-/
import Canon.Lemmas.FoamCategories.Sl2.Surfaces.ExchangeFar
import Canon.Lemmas.FoamCategories.Sl2.Surfaces.ExchangeNear

/-!
# The surface of an exchange on coloured ladders

* `FoamCat.Sl2.exists_localStep_exchange`: the two membranes of an exchange act like the exchange.
-/

open PresentedBicategory GlFoam GlFoam.Brick
open MvPolynomial (X)

namespace FoamCat.Sl2

variable {m : ℕ} {K : Type*} [Field K] {φ : MvPolynomial (Fin 2) ℤ →+* K} {ℓ : Labels m}
  {w w' : Rows m} {H H' H'' : ℤ × ℤ →₀ ℤ} {S : FoamBetween (web H) (web H')}
  {S' : FoamBetween (web H') (web H'')} {a b : Step m}

/-- **The exchange of two rungs.** Its two membranes act on coloured ladders like the exchange. -/
theorem exists_localStep_exchange (hφ : φ (X 0) ≠ φ (X 1)) (hab : a.2 ≠ b.2) (hS : IsMembrane S)
    (hS' : IsMembrane S') (hH : Shows ℓ (w ++ [some (.single a), some (.single b)] ++ w') H)
    (hmid : ∀ i : ℕ, i ≤ m → H' (i, (w.length : ℤ) + 1) = H' (i, (w.length : ℤ) + 2))
    (hH'' : Shows ℓ (w ++ [some (.single b), some (.single a)] ++ w') H'') :
    ∃ W W', HasWeights S W ∧ HasWeights S' W' ∧
      IsLocalStep φ w [some (.single a), some (.single b)] [some (.single b), some (.single a)]
        (Colouring.pieceValue (dotVar φ) (.exchange a b)) (W * W') :=
  exists_localStep_of_exchangeSum hφ hab hS hS' hH hmid hH'' fun h' h'' c =>
    if hn : a.Near b then exchangeSum_near hφ hn hH hH'' h' h'' c.2
    else exchangeSum_far hφ hab hn hH h' h'' c.2

end FoamCat.Sl2
