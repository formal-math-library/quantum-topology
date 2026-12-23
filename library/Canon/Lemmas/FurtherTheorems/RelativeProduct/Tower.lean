import Canon.Lemmas.FurtherTheorems.RelativeProduct.Restrict
import Canon.Lemmas.TensorCat.LocalModule.MonoidalLinear
import Canon.Published.LocalModule.Map

/-!
# Condensation in stages

Let `A` be a commutative algebra in a braided monoidal category `P`, and `B` a commutative algebra
in the category of local modules over `A`.  The underlying object of `B` is a commutative algebra in
`P`, and its local modules are those over `B`.

* `FurtherTheorems.RelativeProduct.stage B`: the functor from local modules over `B` to those over its
  underlying algebra; it is an equivalence.
* `FurtherTheorems.RelativeProduct.stageBraided B`: the equivalence is braided.
-/

universe w v u

open CategoryTheory MonoidalCategory Limits MonObj TensorCat TensorCat.LocalMod
  Published.LocalModule
open scoped Obj

namespace FurtherTheorems.RelativeProduct

variable {P : Type u} [Category.{v} P] [MonoidalCategory P] [BraidedCategory P]
  [HasCoequalizers P] [∀ X : P, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : P, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- The forgetful functor from local modules is lax braided. -/
@[instance_reducible]
noncomputable def forgetLaxBraided (A : P) [MonObj A] [IsCommMonObj A] :
    (forget A).LaxBraided where
  braided M N := tensorπ_braiding M N

attribute [local instance] forgetLaxBraided

variable {A : P} [MonObj A] [IsCommMonObj A]

/-- The algebra structure of the underlying object of an algebra of local modules. -/
@[instance_reducible]
noncomputable def underlyingMonObj (B : LocalMod A) [MonObj B] : MonObj B.X :=
  inferInstanceAs (MonObj ((forget A).obj B))

attribute [local instance] underlyingMonObj

/-- The underlying algebra of a commutative algebra of local modules is commutative. -/
theorem isCommMonObj_underlying (B : LocalMod A) [MonObj B] [IsCommMonObj B] :
    IsCommMonObj B.X :=
  inferInstanceAs (IsCommMonObj ((forget A).obj B))

variable {B : LocalMod A} [MonObj B]

/-- A local module over an algebra of local modules, as a local module over its underlying
algebra. -/
noncomputable abbrev stageObj (M : LocalMod B) : LocalMod B.X where
  X := M.X.X
  act := tensorπ M.X B ≫ M.act.1
  act_one := ((map (forget A) B).obj M).act_one
  act_mul := ((map (forget A) B).obj M).act_mul
  act_local := ((map (forget A) B).obj M).act_local

variable (B)

/-- The local modules over an algebra of local modules, as local modules over its underlying
algebra. -/
noncomputable def stage : LocalMod B ⥤ LocalMod B.X where
  obj M := stageObj M
  map f := ⟨f.1.1, ((map (forget A) B).map f).2⟩

/-- The unit of the algebra `B`, as a morphism from `A`. -/
noncomputable def baseUnit : A ⟶ B.X := (η[B] : 𝟙_ (LocalMod A) ⟶ B).1

variable {B}

/-- The algebra `A` acts on a module over `B` through the unit of `B`. -/
theorem act_eq_stage_act (M : LocalMod B) :
    M.X.act = M.X.X ◁ baseUnit B ≫ (stageObj M).act := by
  have h : (M.X ◁ η[B] ≫ M.act).1 = (ρ_ M.X).hom.1 := congrArg Subtype.val M.act_one
  rw [← tensorπ_rightUnitor M.X, ← h, comp_val, tensorπ_whiskerLeft_assoc]
  rfl

/-- The algebra `A` acts on the algebra `B` through its unit. -/
theorem act_eq_baseUnit_mul : B.act = B.X ◁ baseUnit B ≫ μ[B.X] := by
  have h : (B ◁ η[B] ≫ μ[B]).1 = (ρ_ B).hom.1 := congrArg Subtype.val (MonObj.mul_one B)
  rw [← tensorπ_rightUnitor B, ← h, comp_val, tensorπ_whiskerLeft_assoc]
  rfl

/-- The unit of the algebra `B` is a morphism of algebras from `A`. -/
instance isMonHom_baseUnit : IsMonHom (baseUnit B) where
  one_hom := rfl
  mul_hom := by
    have h : μ[A] ≫ baseUnit B = baseUnit B ▷ A ≫ B.act := (η[B] : 𝟙_ (LocalMod A) ⟶ B).2
    rw [h, act_eq_baseUnit_mul, MonoidalCategory.tensorHom_def, Category.assoc]

instance stage_faithful : (stage B).Faithful where
  map_injective h := hom_ext (hom_ext (congrArg (fun f => f.1) h))

instance stage_full : (stage B).Full where
  map_surjective {M N} g := by
    obtain ⟨g, hg⟩ : { f : M.X.X ⟶ N.X.X //
      (stageObj M).act ≫ f = f ▷ B.X ≫ (stageObj N).act } := g
    have h1 : M.X.act ≫ g = g ▷ A ≫ N.X.act := by
      rw [act_eq_stage_act M, act_eq_stage_act N, Category.assoc, hg, whisker_exchange_assoc]
    let g' : M.X ⟶ N.X := ⟨g, h1⟩
    refine ⟨⟨g', hom_ext ?_⟩, rfl⟩
    rw [← cancel_epi (tensorπ M.X B), comp_val, comp_val, tensorπ_whiskerRight_assoc,
      ← Category.assoc]
    exact hg

section Tensor

variable [HasCoequalizers (LocalMod A)]
  [∀ X : LocalMod A, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : LocalMod A, PreservesColimitsOfSize.{0, 0} (tensorRight X)] [IsCommMonObj B]

attribute [local instance] isCommMonObj_underlying

/-- The projection onto the tensor product over `B`, on the underlying objects. -/
noncomputable def stageπ (M N : LocalMod B) : M.X.X ⊗ N.X.X ⟶ (M ⊗ N).X.X :=
  tensorπ M.X N.X ≫ (tensorπ M N).1

/-- The projection does not see on which factor the underlying algebra of `B` acts. -/
theorem stageπ_condition (M N : LocalMod B) :
    (stageObj M).act ▷ N.X.X ≫ stageπ M N =
      (α_ M.X.X B.X N.X.X).hom ≫ M.X.X ◁ ((β_ B.X N.X.X).hom ≫ (stageObj N).act) ≫ stageπ M N := by
  have h := congrArg Subtype.val (tensorπ_condition M N)
  simp only [comp_val] at h
  have h1 : (stageObj M).act ▷ N.X.X ≫ stageπ M N =
      tensorπ M.X B ▷ N.X.X ≫ tensorπ (M.X ⊗ B) N.X ≫ (M.act ▷ N.X).1 ≫ (tensorπ M N).1 := by
    rw [stageπ, tensorπ_whiskerRight_assoc, comp_whiskerRight, Category.assoc]
  have hβ : tensorπ B N.X ≫ (β_ B N.X).hom.1 = (β_ B.X N.X.X).hom ≫ tensorπ N.X B :=
    tensorπ_braiding B N.X
  rw [h1, h, tensorπ_associator_assoc, tensorπ_whiskerLeft_assoc, comp_val, stageπ,
    ← whiskerLeft_comp_assoc, reassoc_of% hβ]

/-- The underlying algebra of `B` acts on the tensor product over `B` through the second factor. -/
theorem stageπ_act (M N : LocalMod B) :
    stageπ M N ▷ B.X ≫ (stageObj (M ⊗ N)).act =
      (α_ M.X.X N.X.X B.X).hom ≫ M.X.X ◁ (stageObj N).act ≫ stageπ M N := by
  have h := congrArg Subtype.val (tensorπ_act M N)
  simp only [comp_val] at h
  rw [stageπ, comp_whiskerRight, Category.assoc, ← tensorπ_whiskerRight_assoc, h,
    tensorπ_associator_assoc, tensorπ_whiskerLeft_assoc, ← whiskerLeft_comp_assoc]

/-- Two morphisms out of the tensor product over `B` that agree on the underlying tensor product
are equal. -/
theorem stageπ_hom_ext {M N : LocalMod B} {Z : LocalMod A} {f g : (M ⊗ N).X ⟶ Z}
    (h : stageπ M N ≫ f.1 = stageπ M N ≫ g.1) : f = g := by
  rw [← cancel_epi (tensorπ M N)]
  apply hom_ext
  rw [← cancel_epi (tensorπ M.X N.X), comp_val, comp_val]
  simpa only [stageπ, Category.assoc] using h

/-- A morphism to a local module over `A` that does not see on which factor the underlying algebra
of `B` acts, and that commutes with the actions of `A`, factors through the tensor product over
`B`. -/
theorem exists_stageπ_comp_eq {M N : LocalMod B} {Z : LocalMod A} (q : M.X.X ⊗ N.X.X ⟶ Z.X)
    (h : (stageObj M).act ▷ N.X.X ≫ q =
      (α_ M.X.X B.X N.X.X).hom ≫ M.X.X ◁ ((β_ B.X N.X.X).hom ≫ (stageObj N).act) ≫ q)
    (hA : q ▷ A ≫ Z.act = (α_ M.X.X N.X.X A).hom ≫ M.X.X ◁ N.X.act ≫ q) :
    ∃ g : (M ⊗ N).X ⟶ Z, stageπ M N ≫ g.1 = q := by
  have h1 : M.X.act ▷ N.X.X ≫ q =
      (α_ M.X.X A N.X.X).hom ≫ M.X.X ◁ ((β_ A N.X.X).hom ≫ N.X.act) ≫ q := by
    rw [act_eq_stage_act M, act_eq_stage_act N, comp_whiskerRight, Category.assoc, h,
      associator_naturality_middle_assoc, ← whiskerLeft_comp_assoc,
      BraidedCategory.braiding_naturality_left_assoc]
  let q₁ : M.X ⊗ N.X ⟶ Z := ⟨tensorDesc q h1, by
    rw [← cancel_epi (tensorπ M.X N.X ▷ A), tensorπ_act_assoc, tensorπ_desc,
      ← comp_whiskerRight_assoc, tensorπ_desc, hA]⟩
  have hq₁ : tensorπ M.X N.X ≫ q₁.1 = q := tensorπ_desc _ h1
  have h2 : M.act ▷ N.X ≫ q₁ =
      (α_ M.X B N.X).hom ≫ M.X ◁ ((β_ B N.X).hom ≫ N.act) ≫ q₁ := by
    apply hom_ext
    have hβ : tensorπ B N.X ≫ (β_ B N.X).hom.1 = (β_ B.X N.X.X).hom ≫ tensorπ N.X B :=
      tensorπ_braiding B N.X
    rw [← cancel_epi (tensorπ (M.X ⊗ B) N.X), ← cancel_epi (tensorπ M.X B ▷ N.X.X)]
    simp only [comp_val]
    rw [tensorπ_whiskerRight_assoc, hq₁, ← comp_whiskerRight_assoc, h, tensorπ_associator_assoc,
      tensorπ_whiskerLeft_assoc, hq₁, comp_val, ← whiskerLeft_comp_assoc, reassoc_of% hβ]
  refine ⟨tensorDesc q₁ h2, ?_⟩
  have h3 : (tensorπ M N).1 ≫ (tensorDesc q₁ h2).1 = q₁.1 :=
    congrArg Subtype.val (tensorπ_desc q₁ h2)
  rw [stageπ, Category.assoc, h3, hq₁]

variable (B)

/-- The underlying object of a local module over `B` is lax monoidal. -/
@[instance_reducible]
noncomputable def stageForgetLaxMonoidal : (stage B ⋙ forget B.X).LaxMonoidal :=
  inferInstanceAs (forget B ⋙ forget A).LaxMonoidal

attribute [local instance] stageForgetLaxMonoidal

/-- The tensor product over `B` is the one over its underlying algebra. -/
theorem isLaxLift_stage : IsLaxLift (stage B) := by
  refine .mk stageπ_condition stageπ_act (fun M N => ?_) ?_
  · let T : LocalMod B.X := stageObj M ⊗ stageObj N
    let q : M.X.X ⊗ N.X.X ⟶ T.X := tensorπ (stageObj M) (stageObj N)
    have hq : Epi q := inferInstanceAs (Epi (tensorπ (stageObj M) (stageObj N)))
    have hT : q ▷ B.X ≫ T.act = (α_ M.X.X N.X.X B.X).hom ≫ M.X.X ◁ (stageObj N).act ≫ q :=
      tensorπ_act (stageObj M) (stageObj N)
    have hqA : q ▷ A ≫ (restrict (baseUnit B) T).act =
        (α_ M.X.X N.X.X A).hom ≫ M.X.X ◁ N.X.act ≫ q := by
      rw [act_eq_stage_act N, ← whisker_exchange_assoc, hT]
      simp
    obtain ⟨g, hg⟩ := exists_stageπ_comp_eq (Z := restrict (baseUnit B) T) q
      (tensorπ_condition (stageObj M) (stageObj N)) hqA
    obtain ⟨f, hf, hfq⟩ : ∃ f : T.X ⟶ (M ⊗ N).X.X,
        f = descTensor (compTensor (stage B) M N) (stageπ_condition M N) ∧ q ≫ f = stageπ M N :=
      ⟨_, rfl, tensorπ_descTensor _ _⟩
    have hfB : T.act ≫ f = f ▷ B.X ≫ (stageObj (M ⊗ N)).act := by
      rw [← cancel_epi (q ▷ B.X), reassoc_of% hT, hfq, ← comp_whiskerRight_assoc, hfq, stageπ_act]
    let f' : restrict (baseUnit B) T ⟶ (M ⊗ N).X := ⟨f, by
      rw [act_eq_stage_act (M ⊗ N), Category.assoc, hfB, whisker_exchange_assoc]⟩
    have hi : IsIso f := by
      refine ⟨⟨g.1, ?_, ?_⟩⟩
      · rw [← cancel_epi q, reassoc_of% hfq, hg, Category.comp_id]
      · have h : g ≫ f' = 𝟙 (M ⊗ N).X := stageπ_hom_ext (by
          rw [comp_val, reassoc_of% hg, id_val, Category.comp_id]
          exact hfq)
        exact congrArg Subtype.val h
    exact hf ▸ hi
  · change IsIso ((λ_ B.X).inv ≫ η[B.X] ▷ B.X ≫ μ[B.X])
    rw [MonObj.one_mul, Iso.inv_hom_id]
    infer_instance

/-- The functor to the local modules over the underlying algebra is braided. -/
@[instance_reducible]
noncomputable def stageBraided : (stage B).Braided :=
  (isLaxLift_stage B).braided fun M N => by
    have h1 : (tensorπ M N).1 ≫ (β_ M N).hom.1.1 = (β_ M.X N.X).hom.1 ≫ (tensorπ N M).1 :=
      congrArg Subtype.val (tensorπ_braiding M N)
    have h2 : tensorπ M.X N.X ≫ (β_ M.X N.X).hom.1 = (β_ M.X.X N.X.X).hom ≫ tensorπ N.X M.X :=
      tensorπ_braiding M.X N.X
    change (tensorπ M.X N.X ≫ (tensorπ M N).1) ≫ (β_ M N).hom.1.1 =
      (β_ M.X.X N.X.X).hom ≫ tensorπ N.X M.X ≫ (tensorπ N M).1
    rw [Category.assoc, h1, reassoc_of% h2]

end Tensor

section EssSurj

variable [IsCommMonObj B]

attribute [local instance] isCommMonObj_underlying

/-- The action of the underlying algebra of `B` does not see on which factor `A` acts. -/
theorem act_restrict_condition (N : LocalMod B.X) :
    (restrict (baseUnit B) N).act ▷ B.X ≫ N.act =
      (α_ N.X A B.X).hom ≫ N.X ◁ ((β_ A B.X).hom ≫ B.act) ≫ N.act := by
  rw [act_eq_baseUnit_mul (B := B), ← BraidedCategory.braiding_naturality_left_assoc,
    IsCommMonObj.mul_comm, whiskerLeft_comp, Category.assoc, N.act_mul, comp_whiskerRight]
  simp

/-- The action of the algebra `B` on a local module over its underlying algebra. -/
noncomputable def ofStageAct (N : LocalMod B.X) :
    restrict (baseUnit B) N ⊗ B ⟶ restrict (baseUnit B) N :=
  ⟨tensorDesc N.act (act_restrict_condition N), by
    rw [← cancel_epi (tensorπ (restrict (baseUnit B) N) B ▷ A), tensorπ_act_assoc, tensorπ_desc,
      ← comp_whiskerRight_assoc, tensorπ_desc, act_eq_baseUnit_mul (B := B), whiskerLeft_comp,
      Category.assoc, N.act_mul, ← whisker_exchange_assoc]
    simp⟩

@[reassoc (attr := simp)]
theorem tensorπ_ofStageAct (N : LocalMod B.X) :
    tensorπ (restrict (baseUnit B) N) B ≫ (ofStageAct N).1 = N.act :=
  tensorπ_desc _ (act_restrict_condition N)

/-- A local module over the underlying algebra of `B` is a local module over `B`. -/
noncomputable abbrev ofStage (N : LocalMod B.X) : LocalMod B where
  X := restrict (baseUnit B) N
  act := ofStageAct N
  act_one := by
    apply hom_ext
    rw [← cancel_epi (tensorπ (restrict (baseUnit B) N) (𝟙_ (LocalMod A))), comp_val,
      tensorπ_whiskerLeft_assoc, tensorπ_ofStageAct, tensorπ_rightUnitor]
    rfl
  act_mul := by
    apply hom_ext
    rw [← cancel_epi (tensorπ (restrict (baseUnit B) N) (B ⊗ B)), ← cancel_epi (N.X ◁ tensorπ B B)]
    simp only [comp_val]
    rw [tensorπ_whiskerLeft_assoc, tensorπ_ofStageAct,
      tensorπ_associator_inv_assoc (restrict (baseUnit B) N) B B, tensorπ_whiskerRight_assoc,
      tensorπ_ofStageAct, ← comp_whiskerRight_assoc, tensorπ_ofStageAct, ← N.act_mul,
      ← whiskerLeft_comp_assoc]
    rfl
  act_local := by
    apply hom_ext
    have h1 : tensorπ (restrict (baseUnit B) N) B ≫ (β_ (restrict (baseUnit B) N) B).hom.1 =
        (β_ N.X B.X).hom ≫ tensorπ B (restrict (baseUnit B) N) := tensorπ_braiding _ _
    have h2 : tensorπ B (restrict (baseUnit B) N) ≫ (β_ B (restrict (baseUnit B) N)).hom.1 =
        (β_ B.X N.X).hom ≫ tensorπ (restrict (baseUnit B) N) B := tensorπ_braiding _ _
    rw [← cancel_epi (tensorπ (restrict (baseUnit B) N) B), comp_val, comp_val, reassoc_of% h1,
      reassoc_of% h2, tensorπ_ofStageAct, N.act_local]

instance stage_essSurj : (stage B).EssSurj where
  mem_essImage N := ⟨ofStage N, ⟨isoMk (Iso.refl N.X) (by
    change (tensorπ (restrict (baseUnit B) N) B ≫ (ofStageAct N).1) ≫ 𝟙 _ = 𝟙 _ ▷ _ ≫ N.act
    simp)⟩⟩

instance stage_isEquivalence : (stage B).IsEquivalence where

end EssSurj

section Linear

variable [Preadditive P] [MonoidalPreadditive P]

instance stage_additive : (stage B).Additive where

instance stage_linear (k : Type w) [Semiring k] [Linear k P] [MonoidalLinear k P] :
    (stage B).Linear k where

end Linear

end FurtherTheorems.RelativeProduct
