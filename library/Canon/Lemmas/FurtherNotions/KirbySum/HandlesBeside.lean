/-
Two families of 1-handles as one family, in the category of morphisms with feet.
-/
import Canon.Lemmas.FurtherNotions.KirbyPlug.Exchange

/-!
# Two families of handles side by side

The category of morphisms with the feet of `N` handles (`FurtherNotions.KirbyPlug.handles`) and that of
morphisms with the feet of `M` handles both map to the category of morphisms with the feet of
`N + M` handles: the handles of the first family become the first `N` ones and those of the second
family the last `M` ones.  If all handles are put in, the tensor product of a morphism of the first
category and one of the second becomes the tensor product of the two results.

## Main definitions

* `FurtherNotions.KirbyPlug.leftHandles`: the handles of the first family.
* `FurtherNotions.KirbyPlug.rightHandles`: the handles of the second family.

## Main results

* `FurtherNotions.KirbyPlug.contract_tensor`: the handles of both families are put in.
* `FurtherNotions.KirbyPlug.exists_map_append`: the two functors, with the feet of all handles.
-/

open CategoryTheory MonoidalCategory

universe w v u

noncomputable section

namespace FurtherNotions.KirbyPlug

open Enlargement

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

section

variable [Preadditive C] [MonoidalPreadditive C] {R : Rings θ} {W X Y Z : Footed R}

/-- The part with both feet of a tensor product with a morphism without feet on the right is the
tensor product of the part with both feet with that morphism. -/
theorem top_tensorHom_ofBase (f : W ⟶ X) (g : Y.base ⟶ Z.base) :
    Footed.top (f ⊗ₘ (Footed.ofBase g : Y ⟶ Z)) = Footed.top f ⊗ₘ g := by
  simp [MonoidalCategory.tensorHom_def]

/-- The part with both feet of a tensor product with a morphism without feet on the left is the
tensor product of that morphism with the part with both feet. -/
theorem top_ofBase_tensorHom (f : W.base ⟶ X.base) (g : Y ⟶ Z) :
    Footed.top ((Footed.ofBase f : W ⟶ X) ⊗ₘ g) = f ⊗ₘ Footed.top g := by
  simp [MonoidalCategory.tensorHom_def]

end

variable (hθ : TensorCat.IsRibbon θ) {R : Rings θ}

section

variable (E : Enlargement.{w} R) {X Y X' Y' : C}

/-- A handle is put in to the left of a morphism without feet. -/
theorem topHom_tensor_toFooted (f : (E.footed hθ).Hom X Y) (g : E.Hom X' Y') :
    topHom hθ E ((E.footed hθ).tensor f ((toFooted hθ E).map g)) =
      E.tensor (topHom hθ E f) g :=
  top_tensorHom_ofBase (R := E.rings) (W := ⟨⟨X⟩⟩) (X := ⟨⟨Y⟩⟩) (Y := ⟨⟨X'⟩⟩) (Z := ⟨⟨Y'⟩⟩) f g

/-- A handle is put in to the right of a morphism without feet. -/
theorem topHom_toFooted_tensor (f : E.Hom X Y) (g : (E.footed hθ).Hom X' Y') :
    topHom hθ E ((E.footed hθ).tensor ((toFooted hθ E).map f) g) =
      E.tensor f (topHom hθ E g) :=
  top_ofBase_tensorHom (R := E.rings) (W := ⟨⟨X⟩⟩) (X := ⟨⟨Y⟩⟩) (Y := ⟨⟨X'⟩⟩) (Z := ⟨⟨Y'⟩⟩) f g

end

variable (R) in
/-- Combinations of morphisms without feet. -/
def withoutFeet : (N : ℕ) → Map (linear R (ULift.{u} ℤ)) (handles hθ R N)
  | 0 => Map.id _
  | N + 1 => (withoutFeet N).comp (toFooted hθ (handles hθ R N))

variable (R) in
/-- The handles of the first family. -/
def leftHandles (N : ℕ) : (M : ℕ) → Map (handles hθ R N) (handles hθ R (N + M))
  | 0 => Map.id _
  | M + 1 => (leftHandles N M).comp (toFooted hθ (handles hθ R (N + M)))

variable (R) in
/-- The handles of the second family. -/
def rightHandles (N : ℕ) : (M : ℕ) → Map (handles hθ R M) (handles hθ R (N + M))
  | 0 => withoutFeet hθ R N
  | M + 1 => (rightHandles N M).footed hθ

variable {N M : ℕ}

/-- The first foot of the handle `j` of the first family is the first foot of the handle `j` of
all handles. -/
theorem leftHandles_firstFoot (j : Fin N) (P : C) :
    (leftHandles hθ R N M).functor.map (firstFoot P j) = firstFoot P (j.castAdd M) := by
  induction M with
  | zero => rfl
  | succ M ih =>
    exact (congrArg (toFooted hθ (handles hθ R (N + M))).functor.map ih).trans
      (firstFoot_castSucc P _).symm

/-- The second foot of the handle `j` of the first family is the second foot of the handle `j` of
all handles. -/
theorem leftHandles_secondFoot (j : Fin N) (P : C) :
    (leftHandles hθ R N M).functor.map (secondFoot P j) = secondFoot P (j.castAdd M) := by
  induction M with
  | zero => rfl
  | succ M ih =>
    exact (congrArg (toFooted hθ (handles hθ R (N + M))).functor.map ih).trans
      (secondFoot_castSucc P _).symm

/-- The first foot of the handle `j` of the second family is the first foot of the handle `N + j`
of all handles. -/
theorem rightHandles_firstFoot (j : Fin M) (P : C) :
    (rightHandles hθ R N M).functor.map (firstFoot P j) = firstFoot P (j.natAdd N) := by
  induction M with
  | zero => exact j.elim0
  | succ M ih =>
    induction j using Fin.lastCases with
    | last =>
      rw [firstFoot_last]
      exact ((rightHandles hθ R N M).footed_firstLast hθ P).trans (firstFoot_last P).symm
    | cast j =>
      rw [firstFoot_castSucc]
      refine ((rightHandles hθ R N M).footed_toFooted hθ _).trans ?_
      exact (congrArg (toFooted hθ (handles hθ R (N + M))).functor.map (ih j)).trans
        (firstFoot_castSucc P _).symm

/-- The second foot of the handle `j` of the second family is the second foot of the handle `N + j`
of all handles. -/
theorem rightHandles_secondFoot (j : Fin M) (P : C) :
    (rightHandles hθ R N M).functor.map (secondFoot P j) = secondFoot P (j.natAdd N) := by
  induction M with
  | zero => exact j.elim0
  | succ M ih =>
    induction j using Fin.lastCases with
    | last =>
      rw [secondFoot_last]
      exact ((rightHandles hθ R N M).footed_secondLast hθ P).trans (secondFoot_last P).symm
    | cast j =>
      rw [secondFoot_castSucc]
      refine ((rightHandles hθ R N M).footed_toFooted hθ _).trans ?_
      exact (congrArg (toFooted hθ (handles hθ R (N + M))).functor.map (ih j)).trans
        (secondFoot_castSucc P _).symm

variable {X Y X' Y' : C}

/-- All handles are put in to the left of a morphism without feet. -/
theorem contract_tensor_withoutFeet (f : (handles hθ R N).Hom X Y)
    (g : (linear R (ULift.{u} ℤ)).Hom X' Y') :
    contract ((handles hθ R N).tensor f ((withoutFeet hθ R N).map g)) =
      (linear R (ULift.{u} ℤ)).tensor (contract f) g := by
  induction N with
  | zero => rfl
  | succ N ih =>
    exact (congrArg contract (topHom_tensor_toFooted hθ (handles hθ R N) f
      ((withoutFeet hθ R N).map g))).trans (ih _)

/-- **The handles of both families are put in**: the tensor product of a morphism with the feet of
the first family and one with the feet of the second family becomes the tensor product of the two
results. -/
theorem contract_tensor (f : (handles hθ R N).Hom X Y) (g : (handles hθ R M).Hom X' Y') :
    contract ((handles hθ R (N + M)).tensor ((leftHandles hθ R N M).map f)
        ((rightHandles hθ R N M).map g)) =
      (linear R (ULift.{u} ℤ)).tensor (contract f) (contract g) := by
  induction M with
  | zero => exact contract_tensor_withoutFeet hθ f g
  | succ M ih =>
    refine (congrArg contract (topHom_toFooted_tensor hθ (handles hθ R (N + M))
      ((leftHandles hθ R N M).map f) ((rightHandles hθ R N (M + 1)).map g))).trans ?_
    refine (congrArg (fun t => contract ((handles hθ R (N + M)).tensor
      ((leftHandles hθ R N M).map f) t)) ((rightHandles hθ R N M).topHom_footed hθ g)).trans ?_
    exact ih _

variable {hθ}

/-- The handles of two families are the first and the last handles of one family, and the tensor
product of a morphism with the feet of the first family and one with the feet of the second family
is contracted factor by factor. -/
theorem exists_map_append (N M : ℕ) :
    ∃ (F : Map (handles hθ R N) (handles hθ R (N + M)))
      (G : Map (handles hθ R M) (handles hθ R (N + M))),
      (∀ P j, F.functor.map (firstFoot P j) = firstFoot P (Fin.castAdd M j)) ∧
      (∀ P j, F.functor.map (secondFoot P j) = secondFoot P (Fin.castAdd M j)) ∧
      (∀ P j, G.functor.map (firstFoot P j) = firstFoot P (Fin.natAdd N j)) ∧
      (∀ P j, G.functor.map (secondFoot P j) = secondFoot P (Fin.natAdd N j)) ∧
      ∀ {X Y X' Y' : C} (f : (handles hθ R N).Hom X Y) (g : (handles hθ R M).Hom X' Y'),
        contract ((handles hθ R (N + M)).tensor (F.map f) (G.map g)) =
          (linear R (ULift.{u} ℤ)).tensor (contract f) (contract g) :=
  ⟨leftHandles hθ R N M, rightHandles hθ R N M, fun P j => leftHandles_firstFoot hθ j P,
    fun P j => leftHandles_secondFoot hθ j P, fun P j => rightHandles_firstFoot hθ j P,
    fun P j => rightHandles_secondFoot hθ j P, contract_tensor hθ⟩

end FurtherNotions.KirbyPlug

end
