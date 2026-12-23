/-
Monoidal automorphisms of the identity functor of graded vector spaces.
-/
import Canon.Lemmas.TensorCat.VecG.DirectSum
import Canon.Lemmas.TensorCat.VecG.TwistedIdentity
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# The monoidal automorphisms of the identity of `Vec_G^ω` are the characters of `G`

* `TensorCat.VecG.exists_eq_characterIso`: every monoidal endomorphism of the identity functor is
  the action of a character.
* `TensorCat.VecG.characterIso_injective`: the character is unique.
-/

namespace TensorCat.VecG

open CategoryTheory MonoidalCategory

universe u v

variable {k : Type u} [Field k] {G : Type v} [Group G] {ω : groupCohomology.mulCocycles₃ G kˣ}

/-- The scalar by which a natural endomorphism of the identity functor acts on the line of
degree `g`. -/
def lineScalar (τ : 𝟭 (VecG k ω) ⟶ 𝟭 (VecG k ω)) (g : G) : k :=
  mat (τ.app (single k ω g)) PUnit.unit PUnit.unit

theorem mat_app (τ : 𝟭 (VecG k ω) ⟶ 𝟭 (VecG k ω)) (X : VecG k ω) (i j : X.ι) :
    mat (τ.app X) i j = if i = j then lineScalar τ (X.deg i) else 0 := by
  have h : incl X i ≫ τ.app X = τ.app (single k ω (X.deg i)) ≫ incl X i := τ.naturality _
  have h' := congrArg (fun f => mat f PUnit.unit j) h
  refine (mat_incl_comp X i _ PUnit.unit j).symm.trans (h'.trans ?_)
  rw [mat_comp_apply]
  change ∑ u : PUnit, _ = _
  rw [Fintype.sum_unique, mat_incl, mul_ite, mul_one, mul_zero]
  rfl

theorem lineScalar_mul (τ : 𝟭 (VecG k ω) ⟶ 𝟭 (VecG k ω)) [NatTrans.IsMonoidal τ] (g h : G) :
    lineScalar τ (g * h) = lineScalar τ g * lineScalar τ h := by
  have e : τ.app (single k ω g ⊗ single k ω h) =
      τ.app (single k ω g) ⊗ₘ τ.app (single k ω h) := by
    simpa using NatTrans.IsMonoidal.tensor (τ := τ) (single k ω g) (single k ω h)
  have e' := congrArg (fun f => mat f (PUnit.unit, PUnit.unit) (PUnit.unit, PUnit.unit)) e
  have e'' := mat_app τ (single k ω g ⊗ single k ω h) (PUnit.unit, PUnit.unit)
    (PUnit.unit, PUnit.unit)
  rw [if_pos rfl] at e''
  exact e''.symm.trans e'

theorem lineScalar_one (τ : 𝟭 (VecG k ω) ⟶ 𝟭 (VecG k ω)) [NatTrans.IsMonoidal τ] :
    lineScalar τ 1 = 1 := by
  have e : τ.app (𝟙_ (VecG k ω)) = 𝟙 _ := by
    simpa using NatTrans.IsMonoidal.unit (τ := τ)
  exact (mat_app τ (𝟙_ (VecG k ω)) PUnit.unit PUnit.unit).symm.trans
    ((congrArg (fun f => mat f PUnit.unit PUnit.unit) e).trans (mat_id_apply_self _ _))

/-- Every monoidal endomorphism of the identity functor is the action of a character. -/
theorem exists_eq_characterIso (τ : 𝟭 (VecG k ω) ⟶ 𝟭 (VecG k ω)) [NatTrans.IsMonoidal τ] :
    ∃ χ : G →* kˣ, τ = (characterIso ω χ).hom := by
  let c : G →* k :=
    { toFun := lineScalar τ
      map_one' := lineScalar_one τ
      map_mul' := lineScalar_mul τ }
  refine ⟨c.toHomUnits, NatTrans.ext (funext fun X => hom_ext fun i j => ?_)⟩
  rw [mat_app]
  rfl

instance isMonoidal_characterIso (χ : G →* kˣ) :
    NatTrans.IsMonoidal (characterIso ω χ).hom where
  unit := by simpa using characterIso_hom_app_unit ω χ
  tensor X Y := by simpa using characterIso_hom_app_tensor ω χ X Y

theorem characterIso_injective :
    Function.Injective fun χ : G →* kˣ => (characterIso ω χ).hom := by
  intro χ χ' h
  ext g
  have h' := congrArg (fun τ => mat (τ.app (single k ω g)) PUnit.unit PUnit.unit) h
  exact h'

end TensorCat.VecG
