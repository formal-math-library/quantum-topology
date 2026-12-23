/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherNotions.KnorrerPush.Unique

/-!
# Factorizations of Koszul form

## Main definitions

* `FurtherNotions.KnorrerPush.IsKoszulPart`: a factorization whose values are a product with an exterior
  algebra and whose differential is the Koszul differential of some coordinates, up to terms that
  anticommute with the generators.
-/

noncomputable section

open MatrixFactorization MatrixFactorization.BorelSpace FurtherNotions.OblomkovRozansky

namespace FurtherNotions.KnorrerPush

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {S : BorelSpace G R₀ n ℓ}

/-- The values of a factorization `P` are a product with an exterior algebra.  The operators `e` and
`i` act as its generators and as the contractions with the dual ones, `q` and `j` are the projection
to the part `W` without generators and its inclusion, and the differential is the Koszul
differential of the coordinates `c` up to terms that anticommute with the generators. -/
structure IsKoszulPart {F : S.Point → ℂ} (P : MixedFactorization S F) {W : Type*} [AddCommGroup W]
    [Module ℂ W] (ρ : Representation ℂ (EquivGroup G n ℓ) W) (σ : W →ₗ[ℂ] W) {ι : Type*} [Fintype ι]
    (c : ι → S.Point → ℂ) (χ : ι → StrongGroup G n ℓ → ℂˣ) (e i : ι → Module.End ℂ P.carrier)
    (q : P.carrier →ₗ[ℂ] W) (j : W →ₗ[ℂ] P.carrier) : Prop extends IsKoszulAction e i where
  ext_diff : ∀ z a v, e a (P.diff ∅ z v - ∑ b, c b z • i b v) =
    -(P.diff ∅ z (e a v) - ∑ b, c b z • i b (e a v))
  sign_ext : ∀ a v, P.sign (e a v) = -e a (P.sign v)
  sign_int : ∀ a v, P.sign (i a v) = -i a (P.sign v)
  rep_ext : ∀ a s v, (s.2.2.2 : ℂ) • e a (P.rep (strongIncl G n ℓ s) v) =
    (χ a s : ℂ) • P.rep (strongIncl G n ℓ s) (e a v)
  int_ext_rep : ∀ a s v, i a (e a (P.rep (strongIncl G n ℓ s) v)) =
    P.rep (strongIncl G n ℓ s) (i a (e a v))
  project_ext : ∀ a v, q (e a v) = 0
  eq_zero : ∀ v, (∀ a, i a v = 0) → q v = 0 → v = 0
  project_incl : ∀ w, q (j w) = w
  sign_incl : ∀ w, P.sign (j w) = j (σ w)
  rep_incl : ∀ s w, P.rep (strongIncl G n ℓ s) (j w) = j (ρ (strongIncl G n ℓ s) w)

end FurtherNotions.KnorrerPush

end
