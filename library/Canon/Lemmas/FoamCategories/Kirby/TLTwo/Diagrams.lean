/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FoamCategories.Kirby.TLTwo.Relations
import Canon.Lemmas.TemperleyLieb.PresentedDiagrams

/-!
# Temperley–Lieb algebras are algebras of diagrams

A ring with chosen elements is a Temperley–Lieb algebra exactly if it is the algebra of planar
diagrams over some scalars, and the elements are the diagrams that join two neighbouring points on
either side.

## Main result

* `FoamCat.Kirby.tlTwo_iff_exists_diagrams`
-/

universe u

namespace FoamCat.Kirby

open TemperleyLiebB

/-- **A ring is a Temperley–Lieb algebra exactly if it is an algebra of diagrams**: over some
commutative ring, with a scalar `b` as the value of a loop, it is isomorphic to the algebra of
planar diagrams on `n + 1` strands, and the elements `e i` are its generators. -/
theorem tlTwo_iff_exists_diagrams {A : Type u} [Ring A] {n : ℕ} (e : Fin n → A)
    (β : Subring.center A) :
    TLTwo e β ↔ ∃ (k : Type u) (_ : CommRing k) (_ : Algebra k A) (b : k)
      (φ : TL k b (n + 1) ≃ₐ[k] A), algebraMap k A b = β ∧
        ∀ i : Fin n, φ (TL.gen k b (i : ℕ) (Nat.succ_lt_succ i.2)) = e i := by
  constructor
  · rintro ⟨R, b, φ, rfl, hφ⟩
    obtain ⟨ψ, hψ⟩ := PresentedTL.exists_algEquiv_TL R b (n + 1)
    refine ⟨R, inferInstance, inferInstance, b, ψ.symm.trans φ, rfl, fun i => ?_⟩
    exact (congrArg φ (ψ.symm_apply_eq.2 (hψ i).symm)).trans (hφ i)
  · rintro ⟨k, _, _, b, φ, hb, hφ⟩
    obtain ⟨ψ, hψ⟩ := PresentedTL.exists_algEquiv_TL k b (n + 1)
    exact .of_algEquiv (ψ.trans φ) (fun i => (congrArg φ (hψ i)).trans (hφ i)) hb.symm

end FoamCat.Kirby
