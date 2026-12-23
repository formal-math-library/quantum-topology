/-
The unit of the completed product: the completed finite sums of one line.
-/
import Canon.Lemmas.DeligneMonoidal.UnitObject
import Canon.Lemmas.HandleCalculus.CompletedMonoidal.Tensor

/-!
# The unit category of the completed product

`Completed.unitCat k` is the idempotent completion of the finite sums of the line, the category
with one object and the scalars as its endomorphisms.  The single object generates it, and the
family `y ↦ 1 ⊠ y` is dense in `unitCat k ⊠ C`.
-/

universe v' t u

open CategoryTheory Bicategory Limits TensorCat
open CategoryTheory.FinSemisimpleLinCat.Deligne (Line)

namespace HandleCalculus.CompletedTensor.Completed

variable (k : Type u) [Field k]

/-- The unit category. -/
noncomputable def unitCat : TwoVect.{u, u, u + 1} k :=
  ⟨{ carrier := SplitCompletion (FinSum (Line.{u, u + 1} k)) }⟩

/-- The functor of the line into the unit category. -/
noncomputable def lineEmbedding : Line.{u, u + 1} k ⥤ Ob (unitCat k) :=
  FinSum.embedding _ ⋙ SplitCompletion.embedding (FinSum (Line.{u, u + 1} k))

/-- The object `1` of the unit category. -/
noncomputable abbrev one : Ob (unitCat k) := (lineEmbedding k).obj Line.pt

theorem exists_sum_one (z : Ob (unitCat k)) :
    ∃ (n : ℕ) (into : Fin n → (z ⟶ one k)) (back : Fin n → (one k ⟶ z)),
      ∑ i, into i ≫ back i = 𝟙 z := by
  revert z
  change ∀ z : SplitCompletion (FinSum (Line.{u, u + 1} k)), ∃ (n : ℕ)
    (into : Fin n → (z ⟶ (SplitCompletion.embedding _).obj ((FinSum.embedding _).obj Line.pt)))
    (back : Fin n → ((SplitCompletion.embedding _).obj ((FinSum.embedding _).obj Line.pt) ⟶ z)),
      ∑ i, into i ≫ back i = 𝟙 z
  intro z
  obtain ⟨i, r, hir⟩ := SplitCompletion.exists_retract z
  let M := (SplitCompletion.toKar z).X
  obtain ⟨p, s, h⟩ := FinSum.exists_sum_eq_id M
  let F := SplitCompletion.embedding (FinSum (Line.{u, u + 1} k))
  refine ⟨M.length, fun j => i ≫ F.map (p j), fun j => F.map (s j) ≫ r, ?_⟩
  have hF : ∑ j, F.map (p j) ≫ F.map (s j) = 𝟙 (F.obj M) := by
    simp only [← F.map_comp, ← F.map_sum, h, F.map_id]
  calc ∑ j, (i ≫ F.map (p j)) ≫ F.map (s j) ≫ r
      = i ≫ (∑ j, F.map (p j) ≫ F.map (s j)) ≫ r := by
        rw [Preadditive.sum_comp, Preadditive.comp_sum]
        exact Finset.sum_congr rfl fun j _ => by simp only [Category.assoc]
    _ = 𝟙 z := by rw [hF, Category.id_comp, hir]

/-- The line generates: a single point is dense in the unit category. -/
theorem isLinearDense_one :
    IsLinearDense k (Functor.fromPUnit.{u} (Line.pt : Line.{u, u + 1} k) ⋙ lineEmbedding k) :=
  (FinSemisimpleLinCat.Deligne.isLinearDense_one k).comp
    (SplitCompletion.isLinearDense_embedding.{u, u, u + 1} k _)

variable {k}

section Lift

variable {T : Type t} [Category.{v'} T] [Preadditive T] [Linear k T] [HasFiniteBiproducts T]
  [IsIdempotentComplete T] (F : Line.{u, u + 1} k ⥤ T) [F.Additive]

/-- The extension of a functor of the line to the unit category. -/
noncomputable def unitLift : Ob (unitCat k) ⥤ T :=
  SplitCompletion.lift (FinSum.lift F)

instance unitLift_additive : (unitLift F).Additive :=
  SplitCompletion.lift_additive _

instance unitLift_linear [F.Linear k] : (unitLift F).Linear k :=
  SplitCompletion.lift_linear _

end Lift

/-- The extension to the unit category of a functor of the line with linear functors as values is
bilinear. -/
theorem isBilinearCurried_unitLift {C D : TwoVect.{u, u, u + 1} k}
    (F : Line.{u, u + 1} k ⥤ Ob C ⥤ Ob D) [F.Additive] [F.Linear k]
    (hadd : ∀ a, (F.obj a).Additive) (hlin : ∀ a, (F.obj a).Linear k) :
    IsBilinearCurried k (unitLift F) := by
  change IsBilinearCurried k
    (SplitCompletion.lift (FinSum.lift F) : SplitCompletion _ ⥤ Ob C ⥤ Ob D)
  refine SplitCompletion.isBilinearCurried_of_embedding _ ?_
  rw [SplitCompletion.embedding_comp_lift]
  exact isBilinearCurried_of_single _ hadd hlin

variable (C : TwoVect.{u, u, u + 1} k)

/-- The family `y ↦ 1 ⊠ y`. -/
noncomputable abbrev pureLeft : Ob C ⥤ Ob (prodObj (unitCat k) C) :=
  tens ((Functor.const (Ob C)).obj (one k)) (𝟭 (Ob C))

/-- The family `y ↦ 1 ⊠ y` is dense. -/
theorem denseLeft : IsLinearDense k (pureLeft C) := by
  have hd := isLinearDense_prod (C := unitCat k) (D := C)
    (isLinearDense_one k) (IsLinearDense.id (k := k) (C := Ob C))
  intro E _ _ _ F G _ _ _ _
  refine ⟨fun α β h => hd.ext fun ⟨⟨⟨⟩⟩, y⟩ => congrArg (fun t => NatTrans.app t y) h, fun τ => ?_⟩
  refine ⟨hd.lift { app := fun p => τ.app p.2, naturality := ?_ }, ?_⟩
  · rintro ⟨⟨⟨⟩⟩, y⟩ ⟨⟨⟨⟩⟩, y'⟩ f
    have e : (box (unitCat k) C).map
        (((Functor.fromPUnit (Line.pt : Line.{u, u + 1} k) ⋙ lineEmbedding k).prod
          (𝟭 (Ob C))).map f) = (pureLeft C).map f.2 :=
      congrArg (box (unitCat k) C).map (Prod.ext ((lineEmbedding k).map_id Line.pt) rfl)
    exact ((congrArg (fun t => F.map t ≫ _) e).trans (τ.naturality f.2)).trans
      (congrArg (fun t => _ ≫ G.map t) e).symm
  · ext y
    exact hd.lift_app _ (⟨⟨⟩⟩, y)

end HandleCalculus.CompletedTensor.Completed
