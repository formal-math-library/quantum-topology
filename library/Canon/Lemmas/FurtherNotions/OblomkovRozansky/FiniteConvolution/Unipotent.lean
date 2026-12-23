import Canon.MatrixFactorization.Equivariant.Category
import Canon.OblomkovRozansky.Space

/-!
# Unipotent factorizations

A factorization of the potential of `𝒳_2` is unipotent when its representation is a finite sum of
characters of the tori and, at the points with `X = 0`, its differentials raise a level of these
characters.

## Main definitions

* `FurtherNotions.OblomkovRozansky.IsUnipotent`: these factorizations.
-/

noncomputable section

open MatrixFactorization OblomkovRozansky

namespace FurtherNotions.OblomkovRozansky

variable {n : ℕ}

/-- A factorization on whose representation `GL n` and the unipotent radicals act trivially, with a
finite basis of eigenvectors of the group and the sign whose level the differential and its
corrections raise where the matrix `X` vanishes. -/
def IsUnipotent (K : MixedFactorization (configurationSpace n 2) (potential n)) : Prop :=
  (∀ g, K.rep (g, 1, 1) = 1) ∧ (∀ a t, K.rep (rootSubgroup a t) = 1) ∧
    ∃ (ι : Type) (_ : Finite ι) (e : Module.Basis ι ℂ K.carrier) (level : ι → ℕ),
      (∀ h i, ∃ c : ℂ, K.rep h (e i) = c • e i) ∧
        (∀ i, ∃ c : ℂ, K.sign (e i) = c • e i) ∧
          ∀ T (z : ConfigPoint n 2), z.X = 0 → ∀ i j,
            e.repr (K.diff T z (e i)) j ≠ 0 → level i < level j

end FurtherNotions.OblomkovRozansky
