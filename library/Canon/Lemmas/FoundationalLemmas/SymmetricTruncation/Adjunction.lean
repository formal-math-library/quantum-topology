import Canon.AlgebraicTopology.Spectrum.Symmetric.Truncation
import Mathlib.CategoryTheory.Adjunction.Basic

/-!
# Right extension of truncated symmetric spectra

The functor `r_k` from `k`-truncated symmetric spectra to symmetric spectra is right adjoint to
`τ_{≤k}`, and truncating `r_k X` gives back `X`.  So every `k`-truncated symmetric spectrum is the
truncation of a symmetric spectrum.

## Main results

* `FoundationalLemmas.SymmetricTruncation.truncationAdjunction`: `τ_{≤k} ⊣ r_k`.
* `FoundationalLemmas.SymmetricTruncation.rightExtensionTruncationIso`: `τ_{≤k} r_k ≅ 𝟭`.
* `FoundationalLemmas.SymmetricTruncation.exists_truncation_iso`: `τ_{≤k}` is essentially surjective.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial SSet.SymmetricSpectrum

namespace FoundationalLemmas.SymmetricTruncation

variable (k : ℕ)

/-- The value of `(r_k X)ₙ` for `n ≤ k`, read as a simplex of `Xₙ`. -/
def evalLevel (X : Truncated.{u} k) (n : Fin (k + 1)) :
    ((rightExtension k ⋙ truncation k).obj X).X n ≅ X.X n where
  hom := { app := fun _ => TypeCat.ofHom fun y => y ⟨Nat.le_of_lt_succ n.2⟩ }
  inv := { app := fun _ => TypeCat.ofHom fun x _ => x }

/-- Truncating the right extension of a truncated spectrum gives the spectrum back. -/
def rightExtensionTruncationIso : rightExtension.{u} k ⋙ truncation k ≅ 𝟭 _ :=
  NatIso.ofComponents
    (fun X =>
      { hom := { app := fun n => (evalLevel k X n).hom
                 base := fun _ => rfl
                 act := fun _ _ => rfl
                 σ := fun _ _ => rfl }
        inv := { app := fun n => (evalLevel k X n).inv
                 base := fun _ => rfl
                 act := fun _ _ => rfl
                 σ := fun _ _ => rfl }
        hom_inv_id := Truncated.Hom.ext (funext fun n => (evalLevel k X n).hom_inv_id)
        inv_hom_id := Truncated.Hom.ext (funext fun n => (evalLevel k X n).inv_hom_id) })
    fun _ => Truncated.Hom.ext (funext fun _ => rfl)

/-- A simplex of `Xₙ` as a simplex of `(r_k τ_{≤k} X)ₙ`. -/
def diagonal (X : SSet.SymmetricSpectrum.{u}) :
    X ⟶ (truncation k ⋙ rightExtension k).obj X where
  app n := { app := fun _ => TypeCat.ofHom fun x _ => x }
  base _ := rfl
  act _ _ := rfl
  σ _ := rfl

/-- The right extension is right adjoint to truncation. -/
def truncationAdjunction : truncation.{u} k ⊣ rightExtension k where
  unit := { app := diagonal k }
  counit := (rightExtensionTruncationIso k).hom
  left_triangle_components _ := Truncated.Hom.ext (funext fun _ => rfl)
  right_triangle_components _ := SSet.SymmetricSpectrum.Hom.ext (funext fun _ => rfl)

/-- Every truncated symmetric spectrum is the truncation of a symmetric spectrum. -/
theorem exists_truncation_iso (E : Truncated.{u} k) :
    ∃ X : SSet.SymmetricSpectrum.{u}, Nonempty ((truncation k).obj X ≅ E) :=
  ⟨(rightExtension k).obj E, ⟨(rightExtensionTruncationIso k).app E⟩⟩

end FoundationalLemmas.SymmetricTruncation
