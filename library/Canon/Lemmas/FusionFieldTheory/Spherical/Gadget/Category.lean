/-
Pairs of objects joined by a morphism out of a tensor product with a fixed object.
-/
import Canon.Lemmas.TensorCat.Dual.MonadAlgebra
import Canon.TensorCat.TC.Cells
import Mathlib.CategoryTheory.Limits.Comma
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.AbelianImages

/-!
# The category of arrows out of a tensor product with a fixed object

For an object `A` of a finite tensor category `C`, the category `Pairs C A` of triples
`(m₀, m₁, A ⊗ m₀ ⟶ m₁)` is a finite linear abelian category: limits and colimits are formed in
the two components, and the triple `(Z, A ⊗ Z, 𝟙)` plus `(0, Z, 0)` of a projective generator `Z`
is a projective generator.
-/

namespace FusionFieldTheory.Coherence

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

universe w

variable {k : Type w} [Field k] {C : Type (w + 1)} [Category.{w} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

/-- The category of triples `(m₀, m₁, A ⊗ m₀ ⟶ m₁)`. -/
def Pairs (C : Type (w + 1)) [Category.{w} C] [MonoidalCategory C] (A : C) : Type (w + 1) :=
  Comma (tensorLeft A) (𝟭 C)

namespace Pairs

variable {A : C}

/-- Triples form a category, with the pairs of compatible morphisms. -/
instance category : Category.{w} (Pairs C A) :=
  inferInstanceAs (Category (Comma (tensorLeft A) (𝟭 C)))

/-- The first component. -/
def fst : Pairs C A ⥤ C := Comma.fst (tensorLeft A) (𝟭 C)

/-- The second component. -/
def snd : Pairs C A ⥤ C := Comma.snd (tensorLeft A) (𝟭 C)

variable [MonoidalPreadditive C] in
/-- The morphisms of triples, as pairs of morphisms. -/
def homSubgroup (X Y : Pairs C A) : AddSubgroup ((X.left ⟶ Y.left) × (X.right ⟶ Y.right)) where
  carrier := {f | A ◁ f.1 ≫ Y.hom = X.hom ≫ f.2}
  zero_mem' := show A ◁ (0 : X.left ⟶ Y.left) ≫ Y.hom = X.hom ≫ 0 by simp
  add_mem' {f g} hf hg := show A ◁ (f.1 + g.1) ≫ Y.hom = X.hom ≫ (f.2 + g.2) by
    rw [MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp, Preadditive.comp_add, hf, hg]
  neg_mem' {f} hf := show A ◁ (-f.1) ≫ Y.hom = X.hom ≫ (-f.2) by
    rw [show A ◁ (-f.1) = -(A ◁ f.1) from (tensorLeft A).map_neg, Preadditive.neg_comp,
      Preadditive.comp_neg, hf]

variable [MonoidalPreadditive C] in
/-- A morphism of triples is its pair of components. -/
def homEquiv (X Y : Pairs C A) : (X ⟶ Y) ≃ homSubgroup X Y where
  toFun f := ⟨(f.left, f.right), f.w⟩
  invFun f := ⟨f.1.1, f.1.2, f.2⟩

variable [MonoidalPreadditive C]

/-- Morphisms of triples add componentwise. -/
instance preadditive : Preadditive (Pairs C A) where
  homGroup X Y := (homEquiv X Y).addCommGroup
  add_comp _ _ _ f f' g := CommaMorphism.ext (Preadditive.add_comp ..) (Preadditive.add_comp ..)
  comp_add _ _ _ f g g' := CommaMorphism.ext (Preadditive.comp_add ..) (Preadditive.comp_add ..)

variable [MonoidalLinear k C]

/-- The scalar multiple of a morphism of triples. -/
def smulHom {X Y : Pairs C A} (c : k) (f : X ⟶ Y) : X ⟶ Y :=
  ⟨c • f.left, c • f.right, by
    have h : A ◁ f.left ≫ Y.hom = X.hom ≫ f.right := f.w
    change A ◁ (c • f.left) ≫ Y.hom = X.hom ≫ (c • f.right)
    rw [MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul, h]⟩

/-- Morphisms of triples are multiplied by scalars componentwise. -/
instance linear : Linear k (Pairs C A) where
  homModule X Y :=
    { smul := smulHom
      one_smul := fun f => CommaMorphism.ext (one_smul k _) (one_smul k _)
      mul_smul := fun c c' f => CommaMorphism.ext (mul_smul c c' _) (mul_smul c c' _)
      smul_zero := fun c => CommaMorphism.ext (smul_zero c) (smul_zero c)
      smul_add := fun c f g => CommaMorphism.ext (smul_add c _ _) (smul_add c _ _)
      add_smul := fun c c' f => CommaMorphism.ext (add_smul c c' _) (add_smul c c' _)
      zero_smul := fun f => CommaMorphism.ext (zero_smul k _) (zero_smul k _) }
  smul_comp _ _ _ c f g := CommaMorphism.ext (Linear.smul_comp ..) (Linear.smul_comp ..)
  comp_smul _ _ _ f c g := CommaMorphism.ext (Linear.comp_smul ..) (Linear.comp_smul ..)

/-- The first component is additive. -/
instance fst_additive : (fst : Pairs C A ⥤ C).Additive := ⟨rfl⟩

/-- The second component is additive. -/
instance snd_additive : (snd : Pairs C A ⥤ C).Additive := ⟨rfl⟩

omit [Preadditive C] [MonoidalPreadditive C] in
/-- Two morphisms of triples with equal components are equal. -/
theorem hom_ext {X Y : Pairs C A} {f g : X ⟶ Y} (h₀ : fst.map f = fst.map g)
    (h₁ : snd.map f = snd.map g) : f = g :=
  CommaMorphism.ext h₀ h₁

/-- The triple `(x, A ⊗ x, 𝟙) ⊕ (0, y, 0)` as the triple `(x, (A ⊗ x) ⊞ y, inl)`. -/
noncomputable def free [HasBinaryBiproducts C] (x y : C) : Pairs C A :=
  { left := x, right := (A ⊗ x) ⊞ y, hom := biprod.inl }

/-- Morphisms out of a free triple. -/
noncomputable def freeDesc [HasBinaryBiproducts C] {x y : C} {X : Pairs C A}
    (f : x ⟶ X.left) (g : y ⟶ X.right) : free x y ⟶ X :=
  ⟨f, biprod.desc (A ◁ f ≫ X.hom) g, (biprod.inl_desc _ _).symm⟩

/-- The category of triples is a finite linear abelian category. -/
theorem isFiniteAbelian (hC : IsFiniteAbelian k C)
    [PreservesFiniteColimits (tensorLeft A)] : IsFiniteAbelian k (Pairs C A) := by
  obtain ⟨abC, hab⟩ := hC.abelian
  subst hab
  have := hC.enoughProjectives
  have : HasFiniteLimits (Pairs C A) := ⟨fun J _ _ =>
    inferInstanceAs (HasLimitsOfShape J (Comma (tensorLeft A) (𝟭 C)))⟩
  have : HasFiniteColimits (Pairs C A) := ⟨fun J _ _ =>
    inferInstanceAs (HasColimitsOfShape J (Comma (tensorLeft A) (𝟭 C)))⟩
  have : PreservesFiniteLimits (fst : Pairs C A ⥤ C) := ⟨fun J _ _ => ⟨fun {F} =>
    preservesLimit_of_preserves_limit_cone
      (Comma.coneOfPreservesIsLimit (L := tensorLeft A) (R := 𝟭 C) F (limit.isLimit _)
        (limit.isLimit _)) (limit.isLimit _)⟩⟩
  have : PreservesFiniteLimits (snd : Pairs C A ⥤ C) := ⟨fun J _ _ => ⟨fun {F} =>
    preservesLimit_of_preserves_limit_cone
      (Comma.coneOfPreservesIsLimit (L := tensorLeft A) (R := 𝟭 C) F (limit.isLimit _)
        (limit.isLimit _)) (limit.isLimit _)⟩⟩
  have : PreservesFiniteColimits (fst : Pairs C A ⥤ C) := ⟨fun J _ _ =>
    inferInstanceAs (PreservesColimitsOfShape J (Comma.fst (tensorLeft A) (𝟭 C)))⟩
  have : PreservesFiniteColimits (snd : Pairs C A ⥤ C) := ⟨fun J _ _ =>
    inferInstanceAs (PreservesColimitsOfShape J (Comma.snd (tensorLeft A) (𝟭 C)))⟩
  have : ∀ {X Y : Pairs C A} (f : X ⟶ Y), IsIso (Abelian.coimageImageComparison f) :=
    fun {X Y} f => by
      have e₀ : IsIso (fst.map (Abelian.coimageImageComparison f)) :=
        ((MorphismProperty.isomorphisms C).arrow_mk_iso_iff
          (Abelian.PreservesCoimageImageComparison.iso fst f)).2
          (inferInstance : IsIso (Abelian.coimageImageComparison (fst.map f)))
      have e₁ : IsIso (snd.map (Abelian.coimageImageComparison f)) :=
        ((MorphismProperty.isomorphisms C).arrow_mk_iso_iff
          (Abelian.PreservesCoimageImageComparison.iso snd f)).2
          (inferInstance : IsIso (Abelian.coimageImageComparison (snd.map f)))
      exact (Comma.isoMk (@asIso _ _ _ _ _ e₀) (@asIso _ _ _ _ _ e₁)
        (Abelian.coimageImageComparison f).w).isIso_hom
  let : Abelian (Pairs C A) := Abelian.ofCoimageImageComparisonIsIso
  obtain ⟨Z, hZ, hdet⟩ := exists_projective_detecting_isZero (C := C)
    hC.hasFiniteLength hC.finite_simples
  have : Projective Z := hZ
  have : Projective (free Z Z : Pairs C A) := ⟨fun {E X} f e he => by
    let e₀ : E.left ⟶ X.left := e.left
    let e₁ : E.right ⟶ X.right := e.right
    have h₀ : Epi e₀ := fst.map_epi e
    have h₁ : Epi e₁ := snd.map_epi e
    let f₀ : Z ⟶ X.left := f.left
    let f₁ : Z ⟶ X.right := biprod.inr ≫ f.right
    refine ⟨freeDesc (Projective.factorThru f₀ e₀) (Projective.factorThru f₁ e₁), ?_⟩
    have h := Projective.factorThru_comp f₀ e₀
    refine hom_ext h ?_
    change biprod.desc (A ◁ Projective.factorThru f₀ e₀ ≫ E.hom)
      (Projective.factorThru f₁ e₁) ≫ e₁ = f.right
    apply biprod.hom_ext'
    · rw [biprod.inl_desc_assoc]
      have hw : A ◁ e₀ ≫ X.hom = E.hom ≫ e₁ := e.w
      have hf : A ◁ f₀ ≫ X.hom = biprod.inl ≫ f.right := f.w
      rw [Category.assoc, ← hw, ← MonoidalCategory.whiskerLeft_comp_assoc, h, hf]
    · rw [biprod.inr_desc_assoc]
      exact Projective.factorThru_comp f₁ e₁⟩
  refine IsFiniteAbelian.of_projective_detecting k ?_ (free Z Z) fun X hX => ?_
  · intro X Y
    have := hC.finite_hom X.left Y.left
    have := hC.finite_hom X.right Y.right
    let φ : (X ⟶ Y) →ₗ[k] (X.left ⟶ Y.left) × (X.right ⟶ Y.right) :=
      { toFun := fun f => (f.left, f.right)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact Module.Finite.of_injective φ fun f g h =>
      CommaMorphism.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
  · rw [IsZero.iff_id_eq_zero]
    refine hom_ext ((IsZero.iff_id_eq_zero _).1 (hdet X.left fun g => ?_))
      ((IsZero.iff_id_eq_zero _).1 (hdet X.right fun g => ?_))
    · exact congrArg CommaMorphism.left (hX (freeDesc g 0))
    · have h := congrArg (fun m => biprod.inr ≫ m) (congrArg CommaMorphism.right
        (hX (freeDesc 0 g)))
      exact (biprod.inr_desc _ _).symm.trans (h.trans comp_zero)

end Pairs

end FusionFieldTheory.Coherence
