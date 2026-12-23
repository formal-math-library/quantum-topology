/-
Graded vector spaces acting on themselves through the functor that forgets degrees.
-/
import Canon.Lemmas.TensorCat.Dual.VectAction
import Canon.Lemmas.TensorCat.MoritaRestrict
import Canon.Lemmas.TensorCat.VecG.CenterSemisimple
import Canon.Lemmas.TensorCat.VecG.Pushforward
import Canon.Lemmas.HigherFusion.GappedBoundary.SemisimpleKelly

/-!
# An action on graded vector spaces that no object generates

The vector spaces graded by `{1, -1}` act on their own underlying category through the monoidal
functor that puts every degree to `1`.

* `HigherFusion.degreeForgetAction`: the action.
* `HigherFusion.isRightExactBilinear_degreeForgetAction`: it is right exact and linear in each
  variable.
* `HigherFusion.not_generated_degreeForgetAction`: no object generates.
-/

namespace HigherFusion

open CategoryTheory MonoidalCategory TensorCat

open scoped MonoidalLeftAction

/-- The vector spaces over `ℚ` graded by the group `{1, -1}`. -/
abbrev GradedSigns : Type 1 := VecG.{0, 0} ℚ (1 : groupCohomology.mulCocycles₃ ℤˣ ℚˣ)

/-- The constant homomorphism, compatible with the trivial cocycle. -/
def constHom :
    VecG.CocycleHom (1 : groupCohomology.mulCocycles₃ ℤˣ ℚˣ)
      (1 : groupCohomology.mulCocycles₃ ℤˣ ℚˣ) where
  toMonoidHom := 1
  map_cocycle _ _ _ := rfl

/-- The action `a ⊙ m = F a ⊗ m`, with `F` the functor that forgets degrees. -/
@[instance_reducible]
noncomputable def degreeForgetAction : MonoidalLeftAction GradedSigns GradedSigns :=
  RestrictAlong.restrictAction (F := VecG.pushforward constHom) (M := GradedSigns)

/-- The action is right exact and linear in each variable. -/
theorem isRightExactBilinear_degreeForgetAction :
    letI := degreeForgetAction
    IsRightExactBilinear ℚ (MonoidalLeftAction.curriedAction GradedSigns GradedSigns) := by
  have h :=
    (FinTensorCat.vecG ℚ (1 : groupCohomology.mulCocycles₃ ℤˣ ℚˣ)).tensor_bilinear
  have hF : IsRightExactLinear ℚ (VecG.pushforward constHom) :=
    ⟨inferInstance, inferInstance,
      preservesFiniteColimits_of_isSemisimple (k := ℚ) (C := GradedSigns)
        (VecG.pushforward constHom)⟩
  exact ⟨fun a => h.1 ((VecG.pushforward constHom).obj a), fun m => hF.comp (h.2 m)⟩

/-- No object generates the action: the degrees of every `a ⊙ v` are among those of `v`, and
every one of these occurs as soon as `a ⊙ v` is not zero. -/
theorem not_generated_degreeForgetAction (v : GradedSigns) :
    letI := degreeForgetAction
    ¬ ∀ m : GradedSigns, ∃ a : GradedSigns, Nonempty (a ⊙ₗ v ≅ m) := by
  intro hv
  let δ : ℤˣ → GradedSigns := fun g => VecG.Obj.of ℚ _ PUnit fun _ => g
  have key : ∀ g : ℤˣ, ∃ a : GradedSigns,
      Nonempty ((VecG.pushforward constHom).obj a ⊗ v ≅ δ g) := fun g => hv (δ g)
  obtain ⟨a, ⟨e⟩⟩ := key 1
  obtain ⟨⟨i, j⟩, hj⟩ := VecG.exists_deg_eq_of_iso e PUnit.unit
  obtain ⟨a', ⟨e'⟩⟩ := key (-1)
  obtain ⟨⟨i', -⟩, -⟩ := VecG.exists_deg_eq_of_iso e' PUnit.unit
  obtain ⟨_, hp⟩ := VecG.exists_deg_eq_of_iso e'.symm (i', j)
  have h1 : (1 : ℤˣ) * v.deg j = 1 := hj
  have h2 : (-1 : ℤˣ) = 1 * v.deg j := hp
  rw [h1] at h2
  exact absurd h2 (by decide)

end HigherFusion
