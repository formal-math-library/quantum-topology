import Canon.Lemmas.Bicategory.OverUnder
import Canon.Lemmas.HigherFusion.FusionTwo.WeakHom.EndTensor
import Mathlib.CategoryTheory.Monoidal.Free.Coherence
import Mathlib.CategoryTheory.Widesubcategory

/-!
# Squares with identities as sides

A square with identities as sides is invertible
(`CategoryTheory.Pseudofunctor.OverEnd.exists_thin_inv`).  For a monoidal homomorphism between Gray
monoids, such squares between ends form a monoidal category, `CategoryTheory.Bicategory.Ends.Thin`.
-/

universe w u w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory FurtherProofs.MultifusionClassification

namespace CategoryTheory.Pseudofunctor.OverEnd

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] [Strict A] {D : Type u₂} [Bicategory.{w₂, v₂} D]
  [Strict D] {F : A ⥤ᵖ D}

/-- The squares whose sides are identities. -/
def thin (F : A ⥤ᵖ D) : MorphismProperty F.OverEnd :=
  fun e _ f => arr f.fst = idArr e.src ∧ arr f.snd = idArr e.tgt

instance : (thin F).IsMultiplicative where
  id_mem e := ⟨rfl, rfl⟩
  comp_mem {e e' e''} f g hf hg := by
    refine ⟨(arr_comp_eq f.fst g.fst).trans ?_, (arr_comp_eq f.snd g.snd).trans ?_⟩
    · rw [hg.1, hcomp_id, hf.1]
    · rw [hg.2, hcomp_id, hf.2]

/-- A square whose sides are identities has a right inverse. -/
theorem exists_comp_eq_id {e e' : F.OverEnd} {f : e ⟶ e'} (hf : thin F f) :
    ∃ g : e' ⟶ e, thin F g ∧ f ≫ g = 𝟙 e := by
  obtain ⟨a, x, m⟩ := e
  obtain ⟨a', x', m'⟩ := e'
  obtain ⟨u, v, i⟩ := f
  obtain ⟨h₁, h₂⟩ := hf
  change arr u = arr (𝟙 a) at h₁
  change arr v = arr (𝟙 x) at h₂
  cases h₁
  cases h₂
  obtain ⟨j, hj⟩ := F.exists_compOver_left (IsEquivalence.id _) i (F.idOver m) (λ_ (𝟙 _)) (λ_ (𝟙 _))
  exact ⟨⟨𝟙 _, 𝟙 _, j⟩, ⟨rfl, rfl⟩, hom_ext_overCell hj
    ⟨Strict.id_comp _, congrArg Iso.hom (Strict.leftUnitor_eqToIso _)⟩
    ⟨Strict.id_comp _, congrArg Iso.hom (Strict.leftUnitor_eqToIso _)⟩⟩

/-- A square whose sides are identities is invertible. -/
theorem exists_thin_inv {e e' : F.OverEnd} {f : e ⟶ e'} (hf : thin F f) :
    ∃ g : e' ⟶ e, thin F g ∧ f ≫ g = 𝟙 e ∧ g ≫ f = 𝟙 e' := by
  obtain ⟨g, hg, h⟩ := exists_comp_eq_id hf
  obtain ⟨f', -, h'⟩ := exists_comp_eq_id hg
  have : f = f' := by rw [← Category.comp_id f, ← h', ← Category.assoc, h, Category.id_comp]
  exact ⟨g, hg, h, this ▸ h'⟩

end CategoryTheory.Pseudofunctor.OverEnd

namespace CategoryTheory.Pseudofunctor.OverEnd

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] [Strict A] {D : Type u₂} [Bicategory.{w₂, v₂} D]
  [Strict D] {F : A ⥤ᵖ D}

/-- A square with identities as sides, as an isomorphism of the category of such squares. -/
@[simps hom]
noncomputable def thinIso {e e' : F.OverEnd} (f : e ⟶ e') (hf : thin F f) :
    (⟨e⟩ : WideSubcategory (thin F)) ≅ ⟨e'⟩ where
  hom := ⟨f, hf⟩
  inv := ⟨(exists_thin_inv hf).choose, (exists_thin_inv hf).choose_spec.1⟩
  hom_inv_id := WideSubcategory.hom_ext _ (exists_thin_inv hf).choose_spec.2.1
  inv_hom_id := WideSubcategory.hom_ext _ (exists_thin_inv hf).choose_spec.2.2

end CategoryTheory.Pseudofunctor.OverEnd

namespace CategoryTheory.Bicategory.Ends

open Pseudofunctor.OverEnd MonoidalBicategory.IsGray

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']
  {S : MonoidalBicategory M} {S' : MonoidalBicategory M'} [S.IsGray] [S'.IsGray]
  {H : MonoidalHomomorphism S S'}

/-- Tensor products of squares with identities as sides are such squares. -/
theorem thin_tensorHom {e₁ e₁' e₂ e₂' : Ends H} {f : e₁ ⟶ e₁'} {g : e₂ ⟶ e₂'}
    (hf : thin _ f) (hg : thin _ g) : thin _ (tensorHom f g) := by
  obtain ⟨a₁, x₁, m₁⟩ := e₁
  obtain ⟨a₁', x₁', m₁'⟩ := e₁'
  obtain ⟨a₂, x₂, m₂⟩ := e₂
  obtain ⟨a₂', x₂', m₂'⟩ := e₂'
  obtain ⟨u₁, v₁, i₁⟩ := f
  obtain ⟨u₂, v₂, i₂⟩ := g
  obtain ⟨h₁, h₂⟩ := hf
  obtain ⟨h₃, h₄⟩ := hg
  change arr u₁ = arr (𝟙 a₁) at h₁
  change arr v₁ = arr (𝟙 x₁) at h₂
  change arr u₂ = arr (𝟙 a₂) at h₃
  change arr v₂ = arr (𝟙 x₂) at h₄
  cases h₁
  cases h₂
  cases h₃
  cases h₄
  exact ⟨congrArg arr (exists_tensorIdIso S' _ _).choose,
    congrArg arr (exists_tensorIdIso S _ _).choose⟩

variable [Strict M] [Strict M']

variable (H) in
/-- The category of ends and squares with identities as sides. -/
abbrev Thin := WideSubcategory (thin H.toMonoidalHomomorphismData.toPseudofunctor)

noncomputable instance : MonoidalCategoryStruct (Thin H) where
  tensorObj e e' := ⟨tensorObj e.obj e'.obj⟩
  whiskerLeft e _ _ f := ⟨tensorHom (𝟙 e.obj) f.hom, thin_tensorHom ⟨rfl, rfl⟩ f.property⟩
  whiskerRight f e := ⟨tensorHom f.hom (𝟙 e.obj), thin_tensorHom f.property ⟨rfl, rfl⟩⟩
  tensorHom f g := ⟨tensorHom f.hom g.hom, thin_tensorHom f.property g.property⟩
  tensorUnit := ⟨unit H⟩
  associator e₁ e₂ e₃ := thinIso (assocHom e₁.obj e₂.obj e₃.obj)
    ⟨arr_assocApp S' _ _ _, arr_assocApp S _ _ _⟩
  leftUnitor e := thinIso (leftHom e.obj) ⟨arr_lApp S' _, arr_lApp S _⟩
  rightUnitor e := thinIso (rightHom e.obj) ⟨arr_rApp S' _, arr_rApp S _⟩

/-- The triangle of ends, with the right unitor on the other side. -/
theorem assocHom_leftHom (e₁ e₂ : Ends H) :
    assocHom e₁ (unit H) e₂ ≫ tensorHom (𝟙 e₁) (leftHom e₂) =
      tensorHom (rightHom e₁) (𝟙 e₂) := by
  obtain ⟨g, hg, h, -⟩ := exists_thin_inv (f := rightHom e₁) ⟨arr_rApp S' _, arr_rApp S _⟩
  have h' : g = rightInv e₁ := by
    rw [← Category.id_comp g, ← rightInv_rightHom, Category.assoc, h, Category.comp_id]
  subst h'
  rw [← Category.comp_id (tensorHom (rightHom e₁) _), ← triangle, ← Category.assoc,
    tensorHom_comp _ _ _ _ (.inl hg), h, Category.comp_id, tensorHom_id, Category.id_comp]

noncomputable instance : MonoidalCategory (Thin H) :=
  .ofTensorHom
    (id_tensorHom_id := fun e e' => WideSubcategory.hom_ext _ (tensorHom_id e.obj e'.obj))
    (id_tensorHom := fun _ _ _ _ => rfl)
    (tensorHom_id := fun _ _ => rfl)
    (tensorHom_comp_tensorHom := fun f₁ f₂ g₁ g₂ => WideSubcategory.hom_ext _
      (tensorHom_comp f₁.hom g₁.hom f₂.hom g₂.hom (.inr f₂.property)))
    (associator_naturality := fun f₁ f₂ f₃ => WideSubcategory.hom_ext _
      (assocHom_naturality f₁.hom f₂.hom f₃.hom))
    (leftUnitor_naturality := fun f => WideSubcategory.hom_ext _ (leftHom_naturality f.hom))
    (rightUnitor_naturality := fun f => WideSubcategory.hom_ext _ (rightHom_naturality f.hom))
    (pentagon := fun e₁ e₂ e₃ e₄ => WideSubcategory.hom_ext _
      (pentagon e₁.obj e₂.obj e₃.obj e₄.obj))
    (triangle := fun e₁ e₂ => WideSubcategory.hom_ext _ (assocHom_leftHom e₁.obj e₂.obj))

end CategoryTheory.Bicategory.Ends
