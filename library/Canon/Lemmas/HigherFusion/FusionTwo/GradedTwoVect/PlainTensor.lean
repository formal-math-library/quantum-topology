/-
The structural cells of the tensor product of graded 2-vector spaces are plain.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.GradedTwoVect.Plain

/-!
# Plain cells of the tensor product

The structural 2-morphisms of the convolution product with pentagonator one are plain.

## Main results

* `HigherFusion.GradedTwoVect.isPlain_reindex_counit`: the counit of a reindexing is plain.
-/

universe w₁ v₁ u₁ u v

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans Classical

noncomputable section

namespace HigherFusion.GradedTwoVect

variable {k : Type u} [Field k] {G : Type v}

section Reindexing

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {F H K L : C ⥤ᵖ GradedTwoVect k G}

instance isPlain_app_comp {σ τ ρ : F ⟶ H} (η : σ ⟶ τ) (θ : τ ⟶ ρ) (a : C)
    [IsPlain (η.as.app a)] [IsPlain (θ.as.app a)] : IsPlain ((η ≫ θ).as.app a) :=
  isPlain_comp (η.as.app a) (θ.as.app a)

instance isPlain_app_id (σ : F ⟶ H) (a : C) :
    IsPlain ((𝟙 σ : σ ⟶ σ).as.app a) :=
  isPlain_id (σ.app a)

instance isPlain_app_whiskerLeft (σ : F ⟶ H) {τ τ' : H ⟶ K} (η : τ ⟶ τ') (a : C)
    [IsPlain (η.as.app a)] : IsPlain ((σ ◁ η).as.app a) :=
  isPlain_whiskerLeft (σ.app a) (η.as.app a)

instance isPlain_app_whiskerRight {σ σ' : F ⟶ H} (η : σ ⟶ σ') (τ : H ⟶ K) (a : C)
    [IsPlain (η.as.app a)] : IsPlain ((η ▷ τ).as.app a) :=
  isPlain_whiskerRight (η.as.app a) (τ.app a)

instance isPlain_app_associator_hom (σ : F ⟶ H) (τ : H ⟶ K) (ρ : K ⟶ L) (a : C) :
    IsPlain ((α_ σ τ ρ).hom.as.app a) :=
  isPlain_associator (σ.app a) (τ.app a) (ρ.app a)

instance isPlain_app_associator_inv (σ : F ⟶ H) (τ : H ⟶ K) (ρ : K ⟶ L) (a : C) :
    IsPlain ((α_ σ τ ρ).inv.as.app a) :=
  isPlain_inv (α_ (σ.app a) (τ.app a) (ρ.app a))

instance isPlain_app_leftUnitor_hom (σ : F ⟶ H) (a : C) : IsPlain ((λ_ σ).hom.as.app a) :=
  isPlain_leftUnitor (σ.app a)

instance isPlain_app_leftUnitor_inv (σ : F ⟶ H) (a : C) : IsPlain ((λ_ σ).inv.as.app a) :=
  isPlain_inv (λ_ (σ.app a))

instance isPlain_app_rightUnitor_hom (σ : F ⟶ H) (a : C) : IsPlain ((ρ_ σ).hom.as.app a) :=
  isPlain_rightUnitor (σ.app a)

instance isPlain_app_rightUnitor_inv (σ : F ⟶ H) (a : C) : IsPlain ((ρ_ σ).inv.as.app a) :=
  isPlain_inv (ρ_ (σ.app a))

variable
  {e : SummandEquivs F H} {φ : BasisEquivs F H} (R : IsReindexing F H e φ)

instance isPlain_reindex_naturality {a b : C} (f : a ⟶ b) :
    IsPlain (R.toEquivalence.hom.naturality f).hom :=
  isPlain_monoIso _ _ _

instance isPlain_reindex_inv_naturality {a b : C} (f : a ⟶ b) :
    IsPlain (R.toEquivalence.inv.naturality f).hom :=
  isPlain_monoIso _ _ _

instance isPlain_reindex_unit (a : C) : IsPlain (R.toEquivalence.unit.hom.as.app a) :=
  isPlain_monoIso (R.unitEquiv a) (R.unitEquiv_src a) (R.unitEquiv_tgt a)

instance isPlain_reindex_unit_inv (a : C) : IsPlain (R.toEquivalence.unit.inv.as.app a) :=
  isPlain_inv (monoIso (R.unitEquiv a) (fun _ => 1) (R.unitEquiv_src a) (R.unitEquiv_tgt a))

instance isPlain_reindex_counit (a : C) : IsPlain (R.toEquivalence.counit.hom.as.app a) := by
  have h : ∀ b, IsPlain (R.symm.unitIso.hom.as.app b) := fun b =>
    isPlain_monoIso (R.symm.unitEquiv b) (R.symm.unitEquiv_src b) (R.symm.unitEquiv_tgt b)
  have h' : ∀ b, IsPlain (R.symm.unitIso.inv.as.app b) := fun b =>
    isPlain_inv (monoIso (R.symm.unitEquiv b) (fun _ => 1) (R.symm.unitEquiv_src b)
      (R.symm.unitEquiv_tgt b))
  have h₁ : ∀ b, IsPlain (R.unitIso.inv.as.app b) := fun b => isPlain_reindex_unit_inv R b
  simp only [IsReindexing.toEquivalence, Bicategory.Equivalence.mkOfAdjointifyCounit,
    adjointifyCounit, rightZigzagIso, bicategoricalIsoComp, BicategoricalCoherence.iso,
    Iso.trans_hom, Iso.symm_hom, Iso.symm_inv, Iso.refl_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom]
  dsimp
  repeat' first
    | exact h _
    | exact h' _
    | exact h₁ _
    | exact isPlain_app_id _ _
    | exact isPlain_app_associator_inv _ _ _ _
    | exact isPlain_app_leftUnitor_hom _ _
    | exact isPlain_app_rightUnitor_inv _ _
    | apply isPlain_app_whiskerLeft
    | apply isPlain_app_whiskerRight
    | apply isPlain_app_comp

instance isPlain_reindex_counit_inv (a : C) :
    IsPlain (R.toEquivalence.counit.inv.as.app a) := by
  let E : R.toEquivalence.inv.app a ≫ R.toEquivalence.hom.app a ≅ 𝟙 (H.obj a) :=
    { hom := R.toEquivalence.counit.hom.as.app a
      inv := R.toEquivalence.counit.inv.as.app a
      hom_inv_id := congrArg (fun m => m.as.app a) R.toEquivalence.counit.hom_inv_id
      inv_hom_id := congrArg (fun m => m.as.app a) R.toEquivalence.counit.inv_hom_id }
  have : IsPlain E.hom := isPlain_reindex_counit R a
  exact isPlain_inv E

end Reindexing

/-! ### The tensor product -/

section Tensor

variable [Monoid G] {A B C D A' B' C' A'' B'' : GradedTwoVect k G}

instance isPlain_tensor₂ {f f' : A ⟶ A'} {g g' : B ⟶ B'} (η : f ⟶ f') (θ : g ⟶ g')
    [hη : IsPlain η] [hθ : IsPlain θ] : IsPlain (tensor₂ η θ) := by
  obtain ⟨e, hs, ht, rfl⟩ := hη
  obtain ⟨e', hs', ht', rfl⟩ := hθ
  rw [tensor₂_monoHom]
  exact isPlain_monoHom_of_eq_one _ _ _ _ fun _ => mul_one 1

instance isPlain_tensor_map₂ {P Q : GradedTwoVect k G × GradedTwoVect k G} {p q : P ⟶ Q}
    (η : p ⟶ q) [IsPlain η.1] [IsPlain η.2] : IsPlain ((tensor k G).map₂ η) :=
  isPlain_tensor₂ η.1 η.2

instance isPlain_tensor_map₂' {P Q : GradedTwoVect k G × GradedTwoVect k G} {p q : P ⟶ Q}
    (η : p ⟶ q) [IsPlain η.1] [IsPlain η.2] :
    IsPlain ((tensorAssociator k G).tensor.map₂ η) :=
  isPlain_tensor_map₂ η

instance isPlain_tensorHomIso {f f' : A ⟶ A'} {g g' : B ⟶ B'} (e₁ : f ≅ f') (e₂ : g ≅ g')
    [IsPlain e₁.hom] [IsPlain e₂.hom] :
    IsPlain ((tensorAssociator k G).tensorHomIso e₁ e₂).hom :=
  isPlain_tensor₂ e₁.hom e₂.hom

instance isPlain_tensor_mapId (P : GradedTwoVect k G × GradedTwoVect k G) :
    IsPlain ((tensor k G).mapId P).hom :=
  isPlain_monoIso _ _ _

instance isPlain_tensor_mapId' (P : GradedTwoVect k G × GradedTwoVect k G) :
    IsPlain ((tensorAssociator k G).tensor.mapId P).hom :=
  isPlain_tensor_mapId P

instance isPlain_tensor_mapComp {P Q R : GradedTwoVect k G × GradedTwoVect k G} (p : P ⟶ Q)
    (q : Q ⟶ R) : IsPlain ((tensor k G).mapComp p q).hom :=
  isPlain_monoIso _ _ _

instance isPlain_tensor_mapComp' {P Q R : GradedTwoVect k G × GradedTwoVect k G} (p : P ⟶ Q)
    (q : Q ⟶ R) : IsPlain ((tensorAssociator k G).tensor.mapComp p q).hom :=
  isPlain_tensor_mapComp p q

instance isPlain_tensorIdIso (A B : GradedTwoVect k G) :
    IsPlain ((tensorAssociator k G).tensorIdIso A B).hom := by
  rw [tensorIdIso_eq]
  exact isPlain_monoIso _ _ _

instance isPlain_tensorator (f : A ⟶ A') (f' : A' ⟶ A'') (g : B ⟶ B') (g' : B' ⟶ B'') :
    IsPlain (tensorator (tensorAssociator k G).tensor f f' g g').hom := by
  rw [tensorator_eq]
  exact isPlain_monoIso _ _ _

instance isPlain_assocNat (f : A ⟶ A') (g : B ⟶ B') (h : C ⟶ C') :
    IsPlain ((tensorAssociator k G).assocNat f g h).hom := by
  rw [assocNat_eq]
  exact isPlain_monoIso _ _ _

instance isPlain_assocInvNat (f : A ⟶ A') (g : B ⟶ B') (h : C ⟶ C') :
    IsPlain ((tensorAssociator k G).assocInvNat f g h).hom :=
  isPlain_reindex_inv_naturality (isReindexing_assoc k G) _

instance isPlain_assocUnitIso (A B C : GradedTwoVect k G) :
    IsPlain ((tensorAssociator k G).assocUnitIso A B C).hom :=
  isPlain_reindex_unit (isReindexing_assoc k G) _

instance isPlain_assocCounitIso (A B C : GradedTwoVect k G) :
    IsPlain ((tensorAssociator k G).assocCounitIso A B C).hom :=
  isPlain_reindex_counit (isReindexing_assoc k G) _

instance isPlain_whiskerTensorLeft (A : GradedTwoVect k G) {f : B ⟶ B'} {g : B' ⟶ B}
    (e : 𝟙 B ≅ f ≫ g) [IsPlain e.hom] :
    IsPlain ((tensorAssociator k G).whiskerTensorLeft A e).hom := by
  unfold TensorAssociator.whiskerTensorLeft
  infer_instance

instance isPlain_whiskerTensorRight {f : B ⟶ B'} {g : B' ⟶ B} (e : 𝟙 B ≅ f ≫ g)
    [IsPlain e.hom] (A : GradedTwoVect k G) :
    IsPlain ((tensorAssociator k G).whiskerTensorRight e A).hom := by
  unfold TensorAssociator.whiskerTensorRight
  infer_instance

instance isPlain_tensorRightIso3 {a b c d b' c' : GradedTwoVect k G} {x₁ : a ⟶ b} {x₂ : b ⟶ c}
    {x₃ : c ⟶ d} {y₁ : a ⟶ b'} {y₂ : b' ⟶ c'} {y₃ : c' ⟶ d}
    (e : x₁ ≫ x₂ ≫ x₃ ≅ y₁ ≫ y₂ ≫ y₃) [IsPlain e.hom] (A : GradedTwoVect k G) :
    IsPlain ((tensorAssociator k G).tensorRightIso3 e A).hom := by
  unfold TensorAssociator.tensorRightIso3
  infer_instance

instance isPlain_tensorLeftIso3 (A : GradedTwoVect k G) {a b c d b' c' : GradedTwoVect k G}
    {x₁ : a ⟶ b} {x₂ : b ⟶ c} {x₃ : c ⟶ d} {y₁ : a ⟶ b'} {y₂ : b' ⟶ c'} {y₃ : c' ⟶ d}
    (e : x₁ ≫ x₂ ≫ x₃ ≅ y₁ ≫ y₂ ≫ y₃) [IsPlain e.hom] :
    IsPlain ((tensorAssociator k G).tensorLeftIso3 A e).hom := by
  unfold TensorAssociator.tensorLeftIso3
  infer_instance

instance isPlain_tensorInterchange (f : A ⟶ A') (g : B ⟶ B') :
    IsPlain ((tensorAssociator k G).tensorInterchange f g).hom := by
  unfold TensorAssociator.tensorInterchange
  infer_instance

/-- Adjunctions with plain units and counits. -/
class IsPlainAdjunction {f : A ⟶ B} {g : B ⟶ A} (adj : Bicategory.Adjunction f g) : Prop where
  unit : IsPlain adj.unit
  counit : IsPlain adj.counit

instance isPlainAdjunction_id (A : GradedTwoVect k G) :
    IsPlainAdjunction (Bicategory.Adjunction.id A) :=
  ⟨isPlain_inv (ρ_ (𝟙 A)), isPlain_rightUnitor (𝟙 A)⟩

instance isPlainAdjunction_assoc (A B C : GradedTwoVect k G) :
    IsPlainAdjunction ((tensorAssociator k G).assocAdjunction A B C) :=
  ⟨isPlain_assocUnitIso A B C, isPlain_assocCounitIso A B C⟩

instance isPlainAdjunction_comp {f : A ⟶ B} {g : B ⟶ A} {f' : B ⟶ C} {g' : C ⟶ B}
    (adj : Bicategory.Adjunction f g) (adj' : Bicategory.Adjunction f' g')
    [h : IsPlainAdjunction adj] [h' : IsPlainAdjunction adj'] :
    IsPlainAdjunction (adj.comp adj') := by
  have := h.unit; have := h.counit; have := h'.unit; have := h'.counit
  constructor
  · simp only [Bicategory.Adjunction.comp, Bicategory.Adjunction.compUnit]
    infer_instance
  · simp only [Bicategory.Adjunction.comp, Bicategory.Adjunction.compCounit]
    infer_instance

instance isPlainAdjunction_tensor {f : A ⟶ A'} {g : A' ⟶ A} {f' : B ⟶ B'} {g' : B' ⟶ B}
    (adj : Bicategory.Adjunction f g) (adj' : Bicategory.Adjunction f' g')
    [h : IsPlainAdjunction adj] [h' : IsPlainAdjunction adj'] :
    IsPlainAdjunction ((tensorAssociator k G).tensorAdjunction adj adj') := by
  have := h.unit; have := h.counit; have := h'.unit; have := h'.counit
  constructor
  · simp only [TensorAssociator.tensorAdjunction, Pseudofunctor.mapAdjunction,
      Bicategory.Adjunction.prod]
    infer_instance
  · simp only [TensorAssociator.tensorAdjunction, Pseudofunctor.mapAdjunction,
      Bicategory.Adjunction.prod]
    infer_instance

instance isPlain_conjugateIsoEquiv {l₁ l₂ : A ⟶ B} {r₁ r₂ : B ⟶ A}
    (adj₁ : Bicategory.Adjunction l₁ r₁) (adj₂ : Bicategory.Adjunction l₂ r₂)
    [h₁ : IsPlainAdjunction adj₁] [h₂ : IsPlainAdjunction adj₂] (e : l₂ ≅ l₁) [IsPlain e.hom] :
    IsPlain (conjugateIsoEquiv adj₁ adj₂ e).hom := by
  have := h₁.counit; have := h₂.unit
  change IsPlain (conjugateEquiv adj₁ adj₂ e.hom)
  rw [conjugateEquiv_apply']
  infer_instance

end Tensor

end HigherFusion.GradedTwoVect

end
