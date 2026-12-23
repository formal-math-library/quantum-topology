/-
Decompositions of objects under a linear action.
-/
import Canon.HigherFusion.FusionTwo.LinearEnd
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.PointwiseSum.Cover

/-!
# Decompositions under a linear action

The action of an object on a linear module 2-category carries decompositions to decompositions,
and a 2-category with direct sums has decompositions for the families of two objects and for the
empty family.

* `HigherFusion.ModuleTwoCategory.actDecomposition`: the image of a decomposition.
* `HigherFusion.Reduction.HasDecompositions`: all families have decompositions.
* `HigherFusion.Reduction.hasDecompositions_bool`, `HigherFusion.Reduction.hasDecompositions_empty`:
  pairs and the empty family.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory Limits
open scoped CategoryTheory.Prod

noncomputable section

namespace HigherFusion

namespace ModuleTwoCategory

open Reduction ModuleTwoFunctor

variable (k : Type w) [Field k] {C : Type u₁} [Bicategory.{w₁, v₁} C]
  [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, CategoryTheory.Linear k (a ⟶ b)]
  {MC : MonoidalBicategory C} {N : Type u₂} [Bicategory.{w₂, v₂} N]
  [∀ a b : N, Preadditive (a ⟶ b)] [∀ a b : N, CategoryTheory.Linear k (a ⟶ b)]
  (B : ModuleTwoCategory MC N) [B.IsLinear k] (x : C) {J : Type*} [Fintype J] {a : J → N} {c : N}

/-- Acting on 2-morphisms as an additive map. -/
abbrev actHomAdd {p q : N} (f g : p ⟶ q) : (f ⟶ g) →+ (B.actHom (𝟙 x) f ⟶ B.actHom (𝟙 x) g) :=
  AddMonoidHom.mk' (fun θ => B.actHom₂ (𝟙 (𝟙 x)) θ) (actHom₂_add k B _)

/-- **The action carries decompositions to decompositions.** -/
def actDecomposition (E : Decomposition a c) :
    Decomposition (fun j => B.actObj x (a j)) (B.actObj x c) where
  ι j := B.actHom (𝟙 x) (E.ι j)
  π j := B.actHom (𝟙 x) (E.π j)
  ιπ j := B.mergeRight x (E.ι j) (E.π j) ≪≫ B.actHomIso (Iso.refl _) (E.ιπ j) ≪≫ B.actIdIso x _
  isZero_ιπ {i j} h := by
    refine IsZero.of_iso ?_ (B.mergeRight x (E.ι i) (E.π j))
    rw [IsZero.iff_id_eq_zero]
    refine Eq.trans ?_ ((congrArg (actHomAdd k B x _ _)
      ((IsZero.iff_id_eq_zero _).1 (E.isZero_ιπ h))).trans (map_zero _))
    exact (B.act.map₂_id _).symm
  s j := (B.actIdIso x c).inv ≫ B.actHom₂ (𝟙 (𝟙 x)) (E.s j) ≫ (B.mergeRight x _ _).inv
  r j := (B.mergeRight x _ _).hom ≫ B.actHom₂ (𝟙 (𝟙 x)) (E.r j) ≫ (B.actIdIso x c).hom
  total := by
    have h : ∑ j, B.actHom₂ (𝟙 (𝟙 x)) (E.s j) ≫ B.actHom₂ (𝟙 (𝟙 x)) (E.r j) =
        𝟙 (B.actHom (𝟙 x) (𝟙 c)) := by
      calc _ = ∑ j, actHomAdd k B x _ _ (E.s j ≫ E.r j) := Finset.sum_congr rfl fun j _ => by
            change B.act.map₂ _ ≫ B.act.map₂ _ = B.act.map₂ _
            rw [← B.act.map₂_comp]
            exact congrArg B.act.map₂ (Prod.ext (Category.comp_id _) rfl)
        _ = actHomAdd k B x _ _ (𝟙 (𝟙 c)) := by rw [← map_sum, E.total]
        _ = _ := B.act.map₂_id _
    calc _ = ∑ j, (B.actIdIso x c).inv ≫
          (B.actHom₂ (𝟙 (𝟙 x)) (E.s j) ≫ B.actHom₂ (𝟙 (𝟙 x)) (E.r j)) ≫ (B.actIdIso x c).hom := by
          simp
      _ = _ := by rw [← Preadditive.comp_sum, ← Preadditive.sum_comp, h]; simp

end ModuleTwoCategory

namespace Reduction

variable (N : Type u₂) [Bicategory.{w₂, v₂} N] [∀ a b : N, Preadditive (a ⟶ b)]

/-- Every family indexed by `J` has a decomposed sum. -/
def HasDecompositions (J : Type*) [Fintype J] : Prop :=
  ∀ a : J → N, ∃ c : N, Nonempty (Decomposition a c)

variable [HasFiniteDirectSums N]

/-- The empty family has a decomposed sum. -/
theorem hasDecompositions_empty : HasDecompositions N Empty := fun _ => by
  obtain ⟨Z, hZ⟩ := HasFiniteDirectSums.exists_isZero (B := N)
  exact ⟨Z, ⟨{
    ι := fun j => j.elim
    π := fun j => j.elim
    ιπ := fun j => j.elim
    isZero_ιπ := fun {i} => i.elim
    s := fun j => j.elim
    r := fun j => j.elim
    total := hZ.eq_of_src _ _ }⟩⟩

/-- A pair of objects has a decomposed sum. -/
theorem hasDecompositions_bool : HasDecompositions N Bool := fun a => by
  obtain ⟨S⟩ := HasFiniteDirectSums.nonempty_binaryDirectSum (a true) (a false)
  refine ⟨S.pt, ⟨{
    ι := fun j => match j with | true => S.ι₁ | false => S.ι₂
    π := fun j => match j with | true => S.π₁ | false => S.π₂
    ιπ := fun j => match j with | true => S.ιπ₁ | false => S.ιπ₂
    isZero_ιπ := fun {i j} h => match i, j, h with
      | true, false, _ => S.isZero_ι₁_π₂
      | false, true, _ => S.isZero_ι₂_π₁
      | true, true, h => absurd rfl h
      | false, false, h => absurd rfl h
    s := fun j => match j with
      | true => S.biconeIso.inv ≫ S.bicone.fst
      | false => S.biconeIso.inv ≫ S.bicone.snd
    r := fun j => match j with
      | true => S.bicone.inl ≫ S.biconeIso.hom
      | false => S.bicone.inr ≫ S.biconeIso.hom
    total := ?_ }⟩⟩
  have := congrArg (fun m => S.biconeIso.inv ≫ m ≫ S.biconeIso.hom)
    (IsBilimit.binary_total S.isBilimit)
  simpa [Fintype.sum_bool, Preadditive.add_comp, Preadditive.comp_add] using this

end Reduction

end HigherFusion
