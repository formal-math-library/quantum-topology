import Canon.Lemmas.FoamCategories.Kirby.TLElements
import Canon.Lemmas.FoamCategories.Kirby.TLTwo
import Canon.Lemmas.TemperleyLieb.PresentedAlgebra

/-!
# Generators of Temperley–Lieb algebras

The generators of a ring that is a Temperley–Lieb algebra satisfy the defining relations.  The
scalars of the algebra may be any commutative ring over which the ring is an algebra.

## Main results

* `FoamCat.Kirby.TLTwo.of_algEquiv`: rings isomorphic to the presented algebra over any scalars.
* `FoamCat.Kirby.TLTwo.mul_self`, `FoamCat.Kirby.TLTwo.zigzag`, `FoamCat.Kirby.TLTwo.comm`: the
  relations.
-/

namespace FoamCat.Kirby.TLTwo

open TemperleyLiebB

variable {A : Type*} [Ring A] {n : ℕ} {β : Subring.center A} {e : Fin n → A}

/-- The square of a generator is the loop value times the generator. -/
theorem mul_self (he : TLTwo e β) (i : Fin n) : e i * e i = β * e i := by
  obtain ⟨R, b, φ, rfl, hφ⟩ := he.exists_algEquiv
  rw [← hφ, ← map_mul, PresentedTL.gen_mul_self (k := R) (n := n + 1), map_smul, Algebra.smul_def]
  rfl

/-- A generator absorbs a neighbour placed between two copies of it. -/
theorem zigzag (he : TLTwo e β) (i j : Fin n) (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    e i * e j * e i = e i := by
  obtain ⟨R, b, φ, rfl, hφ⟩ := he.exists_algEquiv
  rw [← hφ, ← hφ, ← map_mul, ← map_mul,
    PresentedTL.gen_mul_gen_mul_gen (k := R) (n := n + 1) i j h]

/-- Distant generators commute. -/
theorem comm (he : TLTwo e β) (i j : Fin n) (h : (i : ℕ) + 1 < j) : e i * e j = e j * e i := by
  obtain ⟨R, b, φ, rfl, hφ⟩ := he.exists_algEquiv
  rw [← hφ, ← hφ, ← map_mul, ← map_mul, PresentedTL.gen_mul_gen_comm (k := R) (n := n + 1) i j h]

/-- The square of a generator at the loop value `2`. -/
theorem sq (he : TLTwo e) (i : Fin n) : e i * e i = 2 * e i :=
  he.mul_self i

/-- At the loop value `2` the generators satisfy the relations. -/
theorem elements (he : TLTwo e) : TLElements e where
  sq := he.sq
  zigzag_right i j h := he.zigzag i j (Or.inl h)
  zigzag_left i j h := he.zigzag j i (Or.inr h)
  comm := he.comm

/-- **Any scalars.**  An algebra over a commutative ring that is isomorphic to the presented algebra
over this ring is a Temperley–Lieb algebra. -/
theorem of_algEquiv {k : Type*} [CommRing k] [Algebra k A] {b : k}
    (φ : PresentedTL k b (n + 1) ≃ₐ[k] A)
    (hφ : ∀ i : Fin n, φ (PresentedTL.gen k b (n + 1) i) = e i)
    (hβ : (β : A) = algebraMap k A b) : TLTwo e β := by
  obtain ⟨R, b', ψ, hb, hψ⟩ := PresentedTL.exists_algEquiv_center φ
  exact ⟨R, b', ψ, Subtype.ext (hb.trans hβ.symm), fun i => (hψ i).trans (hφ i)⟩

end FoamCat.Kirby.TLTwo
