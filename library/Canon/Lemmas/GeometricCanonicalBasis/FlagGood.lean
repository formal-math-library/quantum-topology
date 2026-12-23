import Canon.Lemmas.GeometricCanonicalBasis.Finiteness.ProjectiveLine
import Canon.Lemmas.GeometricCanonicalBasis.FlagTower

/-!
# The morphisms from the schemes of stable flags are good

The scheme of stable flags is proper over the space of representations, and the direct image along
this morphism keeps constructible complexes and commutes with base change.
-/

universe u

open CategoryTheory

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {I Ω : Type u} [Finite I] [Finite Ω] {out inn : Ω → I} {k : Type u} [Field k]
  [IsAlgClosed k] {ℓ : ℕ} [Fact ℓ.Prime] {m : ℕ} {d : I → ℕ}

/-- **The morphism from the scheme of stable flags to the space of representations is good.** -/
theorem isGood_flagMap (hℓ : (ℓ : k) ≠ 0) (ν : Fin m → I → ℕ) :
    IsGood ℓ k (flagMap out inn k d ν) :=
  have : NeZero (ℓ : k) := ⟨hℓ⟩
  flagMap_mem (P := @IsGood ℓ _ k _) (fun _ _ _ _ => .of_isClosedImmersion _)
    (fun _ _ _ _ _ _ h => .of_lift h) (fun _ _ _ ⟨L⟩ => L.isGood) d ν

end ComparisonTheorems.GeometricCanonicalBasis
