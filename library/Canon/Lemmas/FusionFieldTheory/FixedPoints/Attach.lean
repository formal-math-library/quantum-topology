/-
Lifting against an inclusion that attaches one copy of a simplicial set to a subcomplex.
-/
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.SubcomplexColimits
import Mathlib.CategoryTheory.LiftingProperties.Limits

/-!
# Attaching a simplicial set to a subcomplex

If `σ : K ⟶ X` is a monomorphism and `S` a subcomplex of `X`, the inclusion of `S` in the union
of `S` and the range of `σ` is a pushout of the inclusion of the preimage of `S`.

* `FusionFieldTheory.hasLiftingProperty_homOfLE_attach`: it lifts against a map when the latter
  inclusion does.
-/

universe u

open CategoryTheory Limits Simplicial

namespace FusionFieldTheory

variable {X K E B : SSet.{u}}

/-- The inclusion of a subcomplex in its union with the range of a monomorphism lifts against a
map when the inclusion of the preimage of the subcomplex does. -/
theorem hasLiftingProperty_homOfLE_attach {S T : X.Subcomplex} {A : K.Subcomplex} (σ : K ⟶ X)
    [Mono σ] (hT : T = S ⊔ SSet.Subcomplex.range σ) (hA : S.preimage σ = A) (p : E ⟶ B)
    (h : HasLiftingProperty A.ι p) (hle : S ≤ T) :
    HasLiftingProperty (SSet.Subcomplex.homOfLE hle) p := by
  have sq : SSet.Subcomplex.BicartSq (A.image σ) S (SSet.Subcomplex.range σ) T :=
    { sup_eq := hT.symm
      inf_eq := by
        subst hA
        ext n x
        constructor
        · rintro ⟨hS, ⟨a, rfl⟩⟩
          exact ⟨a, hS, rfl⟩
        · rintro ⟨a, ha, rfl⟩
          exact ⟨ha, ⟨a, rfl⟩⟩ }
  have : Mono (A.toImage σ) := mono_of_mono_fac (SSet.Subcomplex.toImage_ι A σ)
  have : IsIso (A.toImage σ) := isIso_of_mono_of_epi _
  have e : Arrow.mk A.ι ≅ Arrow.mk (SSet.Subcomplex.homOfLE sq.le₁₃) :=
    Arrow.isoMk' _ _ (asIso (A.toImage σ)) (asIso (SSet.Subcomplex.toRange σ)) rfl
  have := HasLiftingProperty.of_arrow_iso_left e p
  exact sq.isPushout.hasLiftingProperty p

end FusionFieldTheory
