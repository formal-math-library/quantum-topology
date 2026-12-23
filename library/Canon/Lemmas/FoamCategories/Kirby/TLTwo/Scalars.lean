/-
Temperley–Lieb algebras over any ring of scalars.
-/
import Canon.Lemmas.FoamCategories.Kirby.TLTwo.Relations

/-!
# The scalars of a Temperley–Lieb algebra

The definition of a ring that is a Temperley–Lieb algebra asks for scalars in the centre of the
ring.  Any commutative ring over which it is an algebra will do.

* `FoamCat.Kirby.tlTwo_iff_exists_algEquiv`: the property over any scalars.
-/

universe u

open TemperleyLiebB

namespace FoamCat.Kirby

/-- **Any scalars.**  A ring with the chosen elements `e i` is the Temperley–Lieb algebra exactly if
it is isomorphic to the algebra with generators and relations over some commutative ring, its
scalars, in such a way that the generators go to the `e i`. -/
theorem tlTwo_iff_exists_algEquiv {A : Type u} [Ring A] {n : ℕ} (e : Fin n → A)
    (β : Subring.center A) :
    TLTwo e β ↔ ∃ (k : Type u) (_ : CommRing k) (_ : Algebra k A) (b : k)
      (φ : PresentedTL k b (n + 1) ≃ₐ[k] A), algebraMap k A b = β ∧
        ∀ i : Fin n, φ (PresentedTL.gen k b (n + 1) i) = e i := by
  constructor
  · rintro ⟨R, b, φ, rfl, hφ⟩
    exact ⟨R, inferInstance, inferInstance, b, φ, rfl, hφ⟩
  · rintro ⟨k, _, _, b, φ, hb, hφ⟩
    exact .of_algEquiv φ hφ hb.symm

end FoamCat.Kirby
