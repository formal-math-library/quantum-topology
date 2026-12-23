/-
Morphisms in which all the feet of a set of 1-handles have been put in.
-/
import Canon.Lemmas.FurtherNotions.KirbyPlug.Handles

/-!
# Handles that are put in

A morphism of `C` is a morphism with the feet of `N` handles (`FurtherNotions.KirbyPlug.handles`) in
many ways: the handles of any set `J` may have been used to make it.  Composites and tensor products
of such morphisms are taken in `C`, if no handle is used twice.  So a morphism in which the two feet
of every handle stand side by side is contracted handle by handle.

## Main definitions

* `FurtherNotions.KirbyPlug.used J f`: the morphism `f`, made with the handles of `J`.

## Main results

* `FurtherNotions.KirbyPlug.used_comp`, `FurtherNotions.KirbyPlug.used_tensorHom`.
* `FurtherNotions.KirbyPlug.firstFoot_tensorHom_secondFoot`: the two feet of a handle side by side.
* `FurtherNotions.KirbyPlug.contract_used_univ`: the contraction of a morphism made with all handles.
-/

open CategoryTheory MonoidalCategory Set

universe v u

noncomputable section

namespace FurtherNotions.KirbyPlug

open Enlargement

namespace Footed

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {R : Rings θ} [Preadditive C] [MonoidalPreadditive C]
  {W X Y Z : Footed R}

/-- A morphism made with the two feet of the handle. -/
def ofTop (f : X.base ⟶ Y.base) : X ⟶ Y := homMk 0 0 0 f

/-- A morphism with both feet is composed with a morphism without feet behind it. -/
theorem ofTop_comp_ofBase (f : X.base ⟶ Y.base) (g : Y.base ⟶ Z.base) :
    (ofTop f : X ⟶ Y) ≫ (ofBase g : Y ⟶ Z) = ofTop (f ≫ g) := by
  refine hom_ext ?_ ?_ ?_ ?_ <;> simp [ofTop]

/-- A morphism with both feet is composed with a morphism without feet in front of it. -/
theorem ofBase_comp_ofTop (f : X.base ⟶ Y.base) (g : Y.base ⟶ Z.base) :
    (ofBase f : X ⟶ Y) ≫ (ofTop g : Y ⟶ Z) = ofTop (f ≫ g) := by
  refine hom_ext ?_ ?_ ?_ ?_ <;> simp [ofTop]

/-- A morphism with both feet beside a morphism without feet on the right. -/
theorem ofTop_tensorHom_ofBase (f : W.base ⟶ X.base) (g : Y.base ⟶ Z.base) :
    (ofTop f : W ⟶ X) ⊗ₘ (ofBase g : Y ⟶ Z) = ofTop (f ⊗ₘ g) := by
  refine hom_ext ?_ ?_ ?_ ?_ <;> simp [ofTop, MonoidalCategory.tensorHom_def]

/-- A morphism with both feet beside a morphism without feet on the left. -/
theorem ofBase_tensorHom_ofTop (f : W.base ⟶ X.base) (g : Y.base ⟶ Z.base) :
    (ofBase f : W ⟶ X) ⊗ₘ (ofTop g : Y ⟶ Z) = ofTop (f ⊗ₘ g) := by
  refine hom_ext ?_ ?_ ?_ ?_ <;> simp [ofTop, MonoidalCategory.tensorHom_def]

end Footed

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {hθ : TensorCat.IsRibbon θ} {R : Rings θ}

open Classical in
/-- The morphism `f` of `C`, made with the feet of the handles of `J`. -/
def used : {N : ℕ} → Set (Fin N) → {X Y : (handles hθ R N).Obj} → (X.base ⟶ Y.base) → (X ⟶ Y)
  | 0, _, _, _, f => incl f
  | N + 1, J, X, Y, f =>
    if Fin.last N ∈ J then
      Footed.ofTop (X := (⟨⟨X.base⟩⟩ : Footed (handles hθ R N).rings)) (Y := ⟨⟨Y.base⟩⟩)
        (used (Fin.castSucc ⁻¹' J) f)
    else
      Footed.ofBase (X := (⟨⟨X.base⟩⟩ : Footed (handles hθ R N).rings)) (Y := ⟨⟨Y.base⟩⟩)
        (used (Fin.castSucc ⁻¹' J) f)

section

variable {N : ℕ}

section

variable {X Y : (handles hθ R (N + 1)).Obj} {J : Set (Fin (N + 1))} (f : X.base ⟶ Y.base)

/-- If the last handle is used, the morphism is the part with both of its feet. -/
theorem used_of_mem (h : Fin.last N ∈ J) : (used J f : X ⟶ Y) =
    Footed.ofTop (X := (⟨⟨X.base⟩⟩ : Footed (handles hθ R N).rings)) (Y := ⟨⟨Y.base⟩⟩)
      (used (Fin.castSucc ⁻¹' J) f) :=
  if_pos h

/-- If the last handle is not used, the morphism is the part without its feet. -/
theorem used_of_notMem (h : Fin.last N ∉ J) : (used J f : X ⟶ Y) =
    Footed.ofBase (X := (⟨⟨X.base⟩⟩ : Footed (handles hθ R N).rings)) (Y := ⟨⟨Y.base⟩⟩)
      (used (Fin.castSucc ⁻¹' J) f) :=
  if_neg h

end

variable {W X Y Z : (handles hθ R N).Obj}

/-- A morphism that is made without handles is the given one. -/
theorem used_empty (f : X.base ⟶ Y.base) : (used ∅ f : X ⟶ Y) = incl f := by
  induction N with
  | zero => rfl
  | succ N ih =>
    exact (used_of_notMem f (notMem_empty _)).trans (congrArg (Footed.ofBase
      (X := (⟨⟨X.base⟩⟩ : Footed (handles hθ R N).rings)) (Y := ⟨⟨Y.base⟩⟩))
      (ih (X := (⟨X.base⟩ : (handles hθ R N).Obj)) (Y := ⟨Y.base⟩) f))

/-- The composite of two morphisms with different handles is made with all of these handles. -/
theorem used_comp {J J' : Set (Fin N)} (h : Disjoint J J') (f : X.base ⟶ Y.base)
    (g : Y.base ⟶ Z.base) : (used J f : X ⟶ Y) ≫ (used J' g : Y ⟶ Z) = used (J ∪ J') (f ≫ g) := by
  induction N with
  | zero => exact incl_comp f g
  | succ N ih =>
    have key := ih (X := (⟨X.base⟩ : (handles hθ R N).Obj)) (Y := ⟨Y.base⟩) (Z := ⟨Z.base⟩)
      (h.preimage Fin.castSucc) f g
    by_cases hJ : Fin.last N ∈ J
    · refine (congrArg₂ (fun a b => a ≫ b) (used_of_mem f hJ)
        (used_of_notMem g (disjoint_left.1 h hJ))).trans (Eq.trans ?_ (used_of_mem (f ≫ g)
          (mem_union_left J' hJ)).symm)
      exact (Footed.ofTop_comp_ofBase _ _).trans (congrArg Footed.ofTop key)
    by_cases hJ' : Fin.last N ∈ J'
    · refine (congrArg₂ (fun a b => a ≫ b) (used_of_notMem f hJ) (used_of_mem g hJ')).trans
        (Eq.trans ?_ (used_of_mem (f ≫ g) (mem_union_right J hJ')).symm)
      exact (Footed.ofBase_comp_ofTop _ _).trans (congrArg Footed.ofTop key)
    · refine (congrArg₂ (fun a b => a ≫ b) (used_of_notMem f hJ) (used_of_notMem g hJ')).trans
        (Eq.trans ?_ (used_of_notMem (f ≫ g) (by simp [hJ, hJ'])).symm)
      exact (Footed.ofBase_comp _ _).trans (congrArg Footed.ofBase key)

/-- The tensor product of two morphisms with different handles is made with all of these handles. -/
theorem used_tensorHom {J J' : Set (Fin N)} (h : Disjoint J J') (f : W.base ⟶ X.base)
    (g : Y.base ⟶ Z.base) :
    (used J f : W ⟶ X) ⊗ₘ (used J' g : Y ⟶ Z) = used (J ∪ J') (f ⊗ₘ g) := by
  induction N with
  | zero => exact incl_tensorHom f g
  | succ N ih =>
    have key := ih (W := (⟨W.base⟩ : (handles hθ R N).Obj)) (X := ⟨X.base⟩) (Y := ⟨Y.base⟩)
      (Z := ⟨Z.base⟩) (h.preimage Fin.castSucc) f g
    by_cases hJ : Fin.last N ∈ J
    · refine (congrArg₂ (fun a b => a ⊗ₘ b) (used_of_mem f hJ)
        (used_of_notMem g (disjoint_left.1 h hJ))).trans (Eq.trans ?_ (used_of_mem (f ⊗ₘ g)
          (mem_union_left J' hJ)).symm)
      exact (Footed.ofTop_tensorHom_ofBase _ _).trans (congrArg Footed.ofTop key)
    by_cases hJ' : Fin.last N ∈ J'
    · refine (congrArg₂ (fun a b => a ⊗ₘ b) (used_of_notMem f hJ) (used_of_mem g hJ')).trans
        (Eq.trans ?_ (used_of_mem (f ⊗ₘ g) (mem_union_right J hJ')).symm)
      exact (Footed.ofBase_tensorHom_ofTop _ _).trans (congrArg Footed.ofTop key)
    · refine (congrArg₂ (fun a b => a ⊗ₘ b) (used_of_notMem f hJ) (used_of_notMem g hJ')).trans
        (Eq.trans ?_ (used_of_notMem (f ⊗ₘ g) (by simp [hJ, hJ'])).symm)
      exact (Footed.ofBase_tensorHom _ _).trans (congrArg Footed.ofBase key)

/-- A morphism without handles in front changes no handles. -/
theorem incl_comp_used (J : Set (Fin N)) (f : X.base ⟶ Y.base) (g : Y.base ⟶ Z.base) :
    (incl f : X ⟶ Y) ≫ (used J g : Y ⟶ Z) = used J (f ≫ g) := by
  rw [← used_empty, used_comp (empty_disjoint J), empty_union]

/-- A morphism without handles behind changes no handles. -/
theorem used_comp_incl (J : Set (Fin N)) (f : X.base ⟶ Y.base) (g : Y.base ⟶ Z.base) :
    (used J f : X ⟶ Y) ≫ (incl g : Y ⟶ Z) = used J (f ≫ g) := by
  rw [← used_empty, used_comp (disjoint_empty J), union_empty]

/-- Strands on the left change no handles. -/
theorem whiskerLeft_used (J : Set (Fin N)) (X : (handles hθ R N).Obj) (f : Y.base ⟶ Z.base) :
    X ◁ (used J f : Y ⟶ Z) = used J (X.base ◁ f) := by
  rw [← id_tensorHom, ← incl_id, ← used_empty, used_tensorHom (empty_disjoint J),
    empty_union, id_tensorHom]

/-- Strands on the right change no handles. -/
theorem used_whiskerRight (J : Set (Fin N)) (f : X.base ⟶ Y.base) (Z : (handles hθ R N).Obj) :
    (used J f : X ⟶ Y) ▷ Z = used J (f ▷ Z.base) := by
  rw [← tensorHom_id, ← incl_id, ← used_empty, used_tensorHom (disjoint_empty J),
    union_empty, tensorHom_id]

end

/-- **The two feet of a handle side by side** are strands that run through a ring. -/
theorem firstFoot_tensorHom_secondFoot {N : ℕ} (j : Fin N) (P : C) :
    (λ_ (𝟙_ (handles hθ R N).Obj)).inv ≫ (firstFoot P j ⊗ₘ secondFoot P j) =
      used {j} (η_ P Pᘁ ≫ R.ring P ▷ Pᘁ) := by
  induction N with
  | zero => exact j.elim0
  | succ N ih =>
    induction j using Fin.lastCases with
    | last =>
      rw [firstFoot_last, secondFoot_last]
      refine (Footed.firstFoot_tensorHom_secondFoot (handles hθ R N).rings ⟨P⟩).trans
        (Eq.trans (congrArg Footed.ofTop ?_)
          (used_of_mem (X := 𝟙_ _) (Y := ⟨P ⊗ Pᘁ⟩) _ (mem_singleton _)).symm)
      have e : Fin.castSucc ⁻¹' {Fin.last N} = (∅ : Set (Fin N)) := by
        ext j
        simp
      rw [e, used_empty, ← incl_comp, ← incl_whiskerRight]
      rfl
    | cast j =>
      have e : Fin.castSucc ⁻¹' {j.castSucc} = ({j} : Set (Fin N)) := by
        ext i
        simp
      have h := congrArg (toFooted hθ (handles hθ R N)).functor.map (ih j)
      rw [Functor.map_comp, Map.functor_map_tensorHom] at h
      rw [firstFoot_castSucc, secondFoot_castSucc]
      refine Eq.trans ?_ (h.trans (Eq.trans ?_
        (used_of_notMem (X := 𝟙_ _) (Y := ⟨P ⊗ Pᘁ⟩) _ j.castSucc_ne_last.symm).symm))
      · exact congrArg (· ≫ _) (Map.functor_map_incl (toFooted hθ (handles hθ R N)) (X := 𝟙_ _)
          (Y := 𝟙_ _ ⊗ 𝟙_ _) (λ_ (𝟙_ C)).inv).symm
      · rw [e]
        rfl

/-- The contraction of a morphism made with all handles. -/
theorem contract_used_univ {N : ℕ} {X Y : C} (f : X ⟶ Y) :
    contract (used univ f : (⟨X⟩ : (handles hθ R N).Obj) ⟶ ⟨Y⟩) =
      (linear R (ULift.{u} ℤ)).of f := by
  induction N with
  | zero => rfl
  | succ N ih =>
    refine (congrArg contract (used_of_mem (X := ⟨X⟩) (Y := ⟨Y⟩) f (mem_univ _))).trans ?_
    exact ih

end FurtherNotions.KirbyPlug

end
