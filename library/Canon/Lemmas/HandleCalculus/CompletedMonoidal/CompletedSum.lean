/-
The completed tensor product of two linear categories, with the extension of bilinear functors.
-/
import Canon.Lemmas.HandleCalculus.CompletedMonoidal.SplitCompletion
import Canon.TensorCat.DeligneIdempotent

/-!
# The Cauchy completion of the linear product

For `k`-linear categories `C` and `D` the category `CompletedSum k C D` is the idempotent completion
of the lists of pairs.  A bilinear functor `B` with values in a category with finite biproducts and
split idempotents extends to `CompletedSum.extend B`, equal to `B` on pure tensors; the target may
be a category of functors, so trilinear functors extend too.
-/

open CategoryTheory CategoryTheory.Limits TensorCat TensorProduct

universe w v v' u₁ u₂ u' u₃

namespace HandleCalculus.CompletedTensor

/-- The idempotent completion of the lists of pairs of objects. -/
abbrev CompletedSum (k : Type w) [Field k] (C : Type u₁) [Category.{v} C] [Preadditive C]
    [Linear k C] (D : Type u₂) [Category.{v} D] [Preadditive D] [Linear k D] :=
  SplitCompletion (DeligneSum k C D)

namespace CompletedSum

variable (k : Type w) [Field k] (C : Type u₁) [Category.{v} C] [Preadditive C] [Linear k C]
  (D : Type u₂) [Category.{v} D] [Preadditive D] [Linear k D]

/-- The functor `(x, y) ↦ x ⊠ y`. -/
noncomputable def box : C × D ⥤ CompletedSum k C D :=
  DeligneSum.box k C D ⋙ SplitCompletion.embedding (DeligneSum k C D)

/-- The functor `x ↦ y ↦ x ⊠ y`. -/
noncomputable def boxCurried : C ⥤ D ⥤ CompletedSum k C D :=
  Functor.curry.obj (box k C D)

instance boxCurried_bilinear : IsBilinearCurried k (boxCurried k C D) where
  add_left f f' y :=
    (congrArg (SplitCompletion.embedding (DeligneSum k C D)).map
      (IsBilinearCurried.add_left (k := k) (B := DeligneSum.boxCurried k C D) f f' y)).trans
        (SplitCompletion.embedding (DeligneSum k C D)).map_add
  smul_left a f y :=
    (congrArg (SplitCompletion.embedding (DeligneSum k C D)).map
      (IsBilinearCurried.smul_left (k := k) (B := DeligneSum.boxCurried k C D) a f y)).trans
        ((SplitCompletion.embedding (DeligneSum k C D)).map_smul _ _)
  add_right x _ _ g g' :=
    (congrArg (SplitCompletion.embedding (DeligneSum k C D)).map
      (IsBilinearCurried.add_right (k := k) (B := DeligneSum.boxCurried k C D) x g g')).trans
        (SplitCompletion.embedding (DeligneSum k C D)).map_add
  smul_right x _ _ a g :=
    (congrArg (SplitCompletion.embedding (DeligneSum k C D)).map
      (IsBilinearCurried.smul_right (k := k) (B := DeligneSum.boxCurried k C D) x a g)).trans
        ((SplitCompletion.embedding (DeligneSum k C D)).map_smul _ _)

/-- The completion of the lists of pairs is the completed product. -/
theorem isKaroubiDeligneProduct_box : IsKaroubiDeligneProduct k (box k C D) where
  hasFiniteBiproducts := inferInstance
  isIdempotentComplete := inferInstance
  exists_homEquiv X X' Y Y' := by
    obtain ⟨e, he⟩ := (DeligneSum.isDeligneProduct_box k C D).exists_homEquiv X X' Y Y'
    let F := SplitCompletion.embedding (DeligneSum k C D)
    exact ⟨e.trans (LinearEquiv.ofBijective (F.mapLinearMap k)
      ⟨F.map_injective, F.map_surjective⟩), fun f g => congrArg F.map (he f g)⟩
  exists_retract Z := by
    obtain ⟨i, r, hir⟩ := SplitCompletion.exists_retract Z
    let M := (SplitCompletion.toKar Z).X
    obtain ⟨p, s, h⟩ := FinSum.exists_sum_eq_id M
    let F := SplitCompletion.embedding (DeligneSum k C D)
    refine ⟨M.length, fun j => (M.X j).1, fun j => (M.X j).2, fun j => i ≫ F.map (p j),
      fun j => F.map (s j) ≫ r, ?_⟩
    have hF : ∑ j, F.map (p j) ≫ F.map (s j) = 𝟙 (F.obj M) := by
      simp only [← F.map_comp, ← F.map_sum, h, F.map_id]
    calc ∑ j, (i ≫ F.map (p j)) ≫ F.map (s j) ≫ r
        = i ≫ (∑ j, F.map (p j) ≫ F.map (s j)) ≫ r := by
          rw [Preadditive.sum_comp, Preadditive.comp_sum]
          exact Finset.sum_congr rfl fun j _ => by simp only [Category.assoc]
      _ = 𝟙 Z := by rw [hF, Category.id_comp, hir]

variable {k C D} {E : Type u'} [Category.{v'} E] [Preadditive E] [Linear k E]
  [HasFiniteBiproducts E] [IsIdempotentComplete E] (B : C ⥤ D ⥤ E) [IsBilinearCurried k B]

/-- The extension of a bilinear functor to the completion. -/
noncomputable def extend : CompletedSum k C D ⥤ E :=
  SplitCompletion.lift (DeligneSum.extend (k := k) B)

instance extend_additive : (extend (k := k) B).Additive :=
  SplitCompletion.lift_additive _

instance extend_linear : (extend (k := k) B).Linear k :=
  SplitCompletion.lift_linear _

/-- The extension restricts to `B`. -/
theorem box_comp_extend : box k C D ⋙ extend (k := k) B = Functor.uncurry.obj B := by
  change DeligneSum.box k C D ⋙ SplitCompletion.embedding (DeligneSum k C D) ⋙
      SplitCompletion.lift (DeligneSum.extend (k := k) B) = _
  rw [SplitCompletion.embedding_comp_lift, DeligneSum.box_comp_extend]

/-- The extension at a pair of morphisms. -/
theorem extend_map_box {x x' : C} {y y' : D} (f : x ⟶ x') (g : y ⟶ y') :
    (extend (k := k) B).map ((box k C D).map (Prod.mkHom f g)) =
      (B.map f).app y ≫ (B.obj x').map g :=
  (Functor.congr_hom (box_comp_extend (k := k) B) (X := (x, y)) (Y := (x', y'))
    (Prod.mkHom f g)).trans ((Category.id_comp _).trans (Category.comp_id _))

end CompletedSum

/-- The extension of a trilinear functor is bilinear. -/
theorem isBilinearCurried_completedExtend {k : Type w} [Field k] {A : Type u₁} [Category.{v} A]
    [Preadditive A] [Linear k A] {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D]
    {C : Type u₃} [Category.{v} C] [Preadditive C] [Linear k C] {E : Type u'} [Category.{v'} E]
    [Preadditive E] [Linear k E] [HasFiniteBiproducts E] [IsIdempotentComplete E]
    (B : A ⥤ D ⥤ C ⥤ E) [IsBilinearCurried k B] (hadd : ∀ x y, ((B.obj x).obj y).Additive)
    (hlin : ∀ x y, ((B.obj x).obj y).Linear k) :
    IsBilinearCurried k (CompletedSum.extend (k := k) B) := by
  refine SplitCompletion.isBilinearCurried_of_embedding _ ?_
  rw [CompletedSum.extend, SplitCompletion.embedding_comp_lift]
  exact isBilinearCurried_extend B hadd hlin

namespace CompletedSum

variable (k : Type w) [Field k] {C : Type (v + 1)} [Category.{v} C] [Preadditive C] [Linear k C]
  {D : Type (v + 1)} [Category.{v} D] [Preadditive D] [Linear k D]

/-- The pure tensors are dense for linear functors. -/
theorem isLinearDense_box : IsLinearDense k (box k C D) :=
  (DeligneSum.isLinearDense_box k).comp (SplitCompletion.isLinearDense_embedding.{w, v, v + 1} k _)

variable {k}

/-- The pure tensors of two dense families are dense. -/
theorem isLinearDense_prod {I : Type u₁} [Category.{v'} I] {J : Type u₂} [Category.{v'} J]
    {P : I ⥤ C} {Q : J ⥤ D} (hP : IsLinearDense k P) (hQ : IsLinearDense k Q) :
    IsLinearDense k (P.prod Q ⋙ box k C D) :=
  have : IsBilinearCurried k (Functor.curry.obj (box k C D)) := boxCurried_bilinear k C D
  (isLinearDense_box k).prod hP hQ

end CompletedSum

end HandleCalculus.CompletedTensor
