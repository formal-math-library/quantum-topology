/-
The data of the twist of a crossed extension, and their uniqueness.
-/
import Canon.Lemmas.FurtherNotions.CrossedRigidity
import Canon.Lemmas.TensorCat.Picard.CrossedGlue.CrossedToGraded
import Canon.Published2.GradedExtension.CocycleTwist

/-!
# The data of the twist of a crossed extension, and their uniqueness

Without its action, the twist `TensorCat.BraidedGCrossedExtension.cocycleTwist` of a braided
`G`-crossed extension by a normalised cocycle `ω` is the twist of a graded extension: only the
associativity constraint changes, by `ω`. The crossed braiding stays. These two properties determine
the twist, because the tensor structures of the translations and their compositions can be read off
from the crossed braiding; the scalars by which they change are computed below.

* `FurtherTheory.CrossedTwist.gradedExtension_cocycleTwist`,
  `FurtherTheory.CrossedTwist.crossedBraiding_cocycleTwist`: the twist without its action, and its
  crossed braiding.
* `FurtherTheory.CrossedTwist.δ_cocycleTwist`, `FurtherTheory.CrossedTwist.γ_cocycleTwist`:
  the translations of tensor products and the compositions of translations.
* `FurtherTheory.CrossedTwist.cocycleTwist_unique`: the twist is determined by its
  associativity constraint and its crossed braiding.
-/

noncomputable section

namespace FurtherTheory.CrossedTwist

open CategoryTheory MonoidalCategory groupCohomology TensorCat
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w v u t

/-- Without its action, the twist of a crossed extension is the twist of its graded extension. -/
theorem gradedExtension_cocycleTwist {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k}
    [BraidedCategory C.carrier] {G : Type t} [Group G]
    (E : BraidedGCrossedExtension k G C.carrier) {ω : G → G → G → kˣ}
    (hω : IsNormalizedMulCocycle₃ ω) :
    (E.cocycleTwist ω hω).gradedExtension =
      Published2.GradedExtension.cocycleTwist E.gradedExtension ω hω :=
  rfl

variable {k : Type w} [Field k] {C : FinTensorCat.{w, v, u} k} [BraidedCategory C.carrier]
  {G : Type t} [Group G] (E : BraidedGCrossedExtension k G C.carrier) {ω : G → G → G → kˣ}
  (hω : IsNormalizedMulCocycle₃ ω)

/-- The twist has the crossed braiding of the extension. -/
theorem crossedBraiding_cocycleTwist {g : G} {X : E.total.carrier}
    (hX : E.total.crossed.grading.component g X) (Y : E.total.carrier) :
    ((E.cocycleTwist ω hω).total.crossed.braiding g X hX Y).hom =
      (E.total.crossed.braiding g X hX Y).hom :=
  rfl

/-- The inverse of the scalars of a twist, as a fraction. -/
private theorem inv_eq_div {M : Type*} [CommGroup M] (a b c : M) :
    (a * b * c⁻¹)⁻¹ = c / (b * a) := by
  rw [mul_inv, inv_inv, mul_comm a, mul_comm, div_eq_mul_inv]

/-- The isomorphism `T_l (X ⊗ Y) ≅ T_l X ⊗ T_l Y` of the twist, when `T_l X` and `T_l Y` have the
degrees `g` and `h`. -/
theorem δ_cocycleTwist (l : G) {g h : G} {X Y : E.total.carrier}
    (hX : E.total.crossed.grading.component (l⁻¹ * g * l) X)
    (hY : E.total.crossed.grading.component (l⁻¹ * h * l) Y) :
    δ ((E.cocycleTwist ω hω).total.crossed.action.F l) X Y =
      ((ω g l (l⁻¹ * h * l) / (ω g h l * ω l (l⁻¹ * g * l) (l⁻¹ * h * l)) : kˣ) : k) •
        δ (E.total.crossed.action.F l) X Y := by
  classical
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := E.total.carrier)
  have := IsMultitensor.monoidalLinear (k := k) (C := E.total.carrier)
  have e (a : G) : l * (l⁻¹ * a * l) * l⁻¹ = a := by group
  refine (tensorIso_inv_of_mem E.total.crossed l hX hY).trans ?_
  rw [tensorScalar, inv_eq_div, e, e]

/-- The composition `T_g T_h X ≅ T_{gh} X` of the twist, when `T_{gh} X` has the degree `l`. -/
theorem γ_cocycleTwist (g h : G) {l : G} {X : E.total.carrier}
    (hX : E.total.crossed.grading.component (h⁻¹ * (g⁻¹ * l * g) * h) X) :
    ((E.cocycleTwist ω hω).total.crossed.action.γ g h).hom.app X =
      ((ω g (g⁻¹ * l * g) h / (ω l g h * ω g h (h⁻¹ * (g⁻¹ * l * g) * h)) : kˣ) : k) •
        (E.total.crossed.action.γ g h).hom.app X := by
  classical
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := E.total.carrier)
  have := IsMultitensor.monoidalLinear (k := k) (C := E.total.carrier)
  have e (x a : G) : x * (x⁻¹ * a * x) * x⁻¹ = a := by group
  refine (compositionIso_hom_of_mem E.total.crossed g h hX).trans ?_
  rw [compScalar, inv_eq_div, e, e]

/-- **The twist is determined by its associativity constraint and its crossed braiding.** Let `B` be
a crossed structure on the twisted category, and let isomorphisms `θ g` from the translations of the
twist to those of `B` carry the crossed braiding of `E` to that of `B`. They are monoidal, and
compatible with the compositions of translations. -/
theorem cocycleTwist_unique [IsAlgClosed k]
    {B : BraidedGCrossed k G (E.cocycleTwist ω hω).total.carrier}
    (hB : ∀ g X, E.total.crossed.grading.component g X → B.grading.component g X)
    (θ : ∀ g, (E.cocycleTwist ω hω).total.crossed.action.F g ≅ B.action.F g)
    (hθ : ∀ g X (hX : E.total.crossed.grading.component g X) Y,
      (E.total.crossed.braiding g X hX Y).hom ≫ (θ g).hom.app Y ▷ X =
        (B.braiding g X (hB g X hX) Y).hom) :
    (∀ g, NatTrans.IsMonoidal (θ g).hom) ∧
      ∀ g h Y, (θ g).hom.app (((E.cocycleTwist ω hω).total.crossed.action.F h).obj Y) ≫
          (B.action.F g).map ((θ h).hom.app Y) ≫ (B.action.γ g h).hom.app Y =
        ((E.cocycleTwist ω hω).total.crossed.action.γ g h).hom.app Y ≫ (θ (g * h)).hom.app Y := by
  have := (E.cocycleTwist ω hω).total.isFusion
  have hf : B.grading.IsFaithful := fun g =>
    (E.isFaithful g).imp fun X hX => ⟨hB g X hX.1, hX.2⟩
  let S := (E.cocycleTwist ω hω).total.crossed
  exact ⟨FurtherNotions.CrossedRigidity.isMonoidal (B := S) hf hB θ hθ,
    FurtherNotions.CrossedRigidity.composition (B := S) hf hB θ hθ⟩

end FurtherTheory.CrossedTwist

end
