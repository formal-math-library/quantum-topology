/-
Direct sums of the 1-morphisms of a base change.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.BaseChange.HomObject
import Canon.Lemmas.TensorCat.VecG.Fusion

/-!
# Direct sums in a base change

The 1-morphisms between values of a base change are retracts of multiples of values.  If idempotents
split, they have direct sums, because the values and their multiples have them.

## Main results

* `FurtherProofs.MultifusionClassification.IsBaseChange.hasFiniteBiproducts`: the 1-morphisms
  between values of a base change of a multifusion 2-category have direct sums if idempotents split.
-/

universe v u

open CategoryTheory Bicategory HigherFusion TensorCat Limits

namespace FurtherProofs.MultifusionClassification

/-- An idempotent complete category has direct sums if every finite family of objects is a family of
complementary summands of an object. -/
theorem hasFiniteBiproducts_of_orthogonal {C : Type u} [Category.{v} C] [Preadditive C]
    [IsIdempotentComplete C]
    (h : ∀ (n : ℕ) (f : Fin n → C), ∃ (P : C) (i : ∀ j, f j ⟶ P) (p : ∀ j, P ⟶ f j),
      (∀ j, i j ≫ p j = 𝟙 _) ∧ ∀ j j', j ≠ j' → i j ≫ p j' = 0) : HasFiniteBiproducts C :=
  ⟨fun n => ⟨fun f => by
    obtain ⟨P, i, p, h₁, h₀⟩ := h n f
    have key (j : Fin n) : i j ≫ ∑ j', p j' ≫ i j' = i j := by
      rw [Preadditive.comp_sum, Finset.sum_eq_single j]
      · rw [reassoc_of% h₁ j]
      · intro j' _ hj
        rw [reassoc_of% h₀ j j' hj.symm, zero_comp]
      · simp
    obtain ⟨Q, a, b, hab, hba⟩ := IsIdempotentComplete.idempotents_split P (∑ j, p j ≫ i j) (by
      simp only [Preadditive.sum_comp, Category.assoc, key])
    let B : Bicone f :=
      { pt := Q
        π := fun j => a ≫ p j
        ι := fun j => i j ≫ b
        ι_π := fun j j' => by
          rw [Category.assoc, ← Category.assoc b, ← Category.assoc, hba, key]
          split_ifs with hj
          · subst hj
            exact h₁ j
          · exact h₀ j j' hj }
    have hB : ∑ j, B.π j ≫ B.ι j = a ≫ (∑ j, p j ≫ i j) ≫ b := by
      simp only [B, Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
    refine HasBiproduct.mk ⟨B, isBilimitOfTotal B (hB.trans ?_)⟩
    rw [← hba, Category.assoc, hab, Category.comp_id]
    exact hab⟩⟩

variable {k : Type u} [Field k] {E : Type (u + 1)} [Category.{u} E] [Preadditive E] [Linear k E]
  [MonoidalCategory E] [SymmetricCategory E] (t : SuperFiberFunctor k E)
  {X : CentralCat.{u, u} k (Fin 1) E} {Y : CentralCat.{u, u} k (Fin 1) (SuperVec k).1}

/-- The 1-morphisms between values of a base change of a multifusion 2-category to super vector
spaces have direct sums if their idempotents split. -/
theorem IsBaseChange.hasFiniteBiproducts (hX : X.toGrayCat.IsMultifusion)
    {Φ : X ⟶ restricted t.functor Y} (hΦ : IsBaseChange Φ) (x y : X.toGrayCat.hom 0 0)
    (h : IsIdempotentComplete
      ((Φ.functor.obj 0 0 x : Y.toGrayCat.hom 0 0) ⟶ Φ.functor.obj 0 0 y)) :
    HasFiniteBiproducts
      ((Φ.functor.obj 0 0 x : Y.toGrayCat.hom 0 0) ⟶ Φ.functor.obj 0 0 y) := by
  have := (hX.isFiniteSemisimpleTwoCategory.isFiniteSemisimple x y).1.toHasFiniteBiproducts
  have : IsFusion k (SuperVec k).1 := VecG.isFusion
  have : HasFiniteBiproducts (SuperVec k).1 := IsLocallyFinite.hasFiniteBiproducts k _
  refine hasFiniteBiproducts_of_orthogonal fun n g => ?_
  choose f s r using fun j => hΦ.exists_retract (g j)
  let F := (Φ.functor.fn 0 0).map x y
  let J := centralAct Y (Φ.functor.obj 0 0 y)
  refine ⟨F.obj (⨁ f) ≫ J.obj (⨁ s),
    fun j => (r j).some.i ≫ F.map (biproduct.ι f j) ▷ _ ≫ _ ◁ J.map (biproduct.ι s j),
    fun j => _ ◁ J.map (biproduct.π s j) ≫ F.map (biproduct.π f j) ▷ _ ≫ (r j).some.r,
    fun j => ?_, fun j j' hj => ?_⟩
  · have h₁ : J.map (biproduct.ι s j) ≫ J.map (biproduct.π s j) = 𝟙 _ := by
      rw [← J.map_comp, biproduct.ι_π_self, J.map_id]
    have h₂ : F.map (biproduct.ι f j) ≫ F.map (biproduct.π f j) = 𝟙 _ := by
      rw [← F.map_comp, biproduct.ι_π_self, F.map_id]
    simp only [Category.assoc]
    rw [← whiskerLeft_comp_assoc, h₁, whiskerLeft_id, Category.id_comp,
      ← comp_whiskerRight_assoc, h₂, id_whiskerRight, Category.id_comp, (r j).some.retract]
  · have h₁ : J.map (biproduct.ι s j) ≫ J.map (biproduct.π s j') = 0 := by
      rw [← J.map_comp, biproduct.ι_π_ne _ hj, J.map_zero]
    have h₀ := LocallyLinear.whiskerLeft_smul (k := k) (F.obj (⨁ f)) (0 : k)
      (0 : J.obj (s j) ⟶ J.obj (s j'))
    rw [zero_smul, zero_smul] at h₀
    simp only [Category.assoc]
    rw [← whiskerLeft_comp_assoc, h₁, h₀, zero_comp, comp_zero, comp_zero]

end FurtherProofs.MultifusionClassification
