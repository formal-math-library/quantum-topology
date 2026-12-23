import Canon.FurtherTheorems.FreeOrthogonal

/-!
# Casts between corepresentations

The structure isomorphisms of the monoidal category of finite-dimensional unitary corepresentations
have cast matrices, which identify equal dimensions.  Two parallel morphisms of this kind are equal,
so a functor whose comparison morphisms are casts is monoidal.

## Main definitions

* `FurtherTheorems.CompactQuantumGroup.FdCorep.IsCast`: the matrix of a morphism is a cast.

## Main results

* `FurtherTheorems.CompactQuantumGroup.FdCorep.coreMonoidalOfCast`: the monoidal structure.
-/

noncomputable section

open CategoryTheory MonoidalCategory Matrix

universe u

namespace FurtherTheorems.CompactQuantumGroup.FdCorep

variable {A : Type u} [CStarAlgebra A] {Δ : A →⋆ₐ[ℂ] CStarMinTensor A A} {U V W X : FdCorep Δ}

/-- The matrix of the morphism identifies two equal dimensions. -/
def IsCast (f : V ⟶ W) : Prop := ∃ h : V.dim = W.dim, f.1 = castMat h

/-- Parallel casts are equal. -/
theorem IsCast.unique {f g : V ⟶ W} (hf : IsCast f) (hg : IsCast g) : f = g := by
  obtain ⟨h, hf⟩ := hf
  obtain ⟨h', hg⟩ := hg
  exact Subtype.ext (hf.trans hg.symm)

/-- Identities are casts. -/
theorem isCast_id (V : FdCorep Δ) : IsCast (𝟙 V) := ⟨rfl, castMat_rfl.symm⟩

/-- Composites of casts are casts. -/
theorem IsCast.comp {f : U ⟶ V} {g : V ⟶ W} (hf : IsCast f) (hg : IsCast g) :
    IsCast (f ≫ g) := by
  obtain ⟨h, hf⟩ := hf
  obtain ⟨h', hg⟩ := hg
  refine ⟨h.trans h', ?_⟩
  change g.1 * f.1 = _
  rw [hf, hg, castMat_mul_castMat]

/-- Tensor products of casts are casts. -/
theorem IsCast.tensorHom {f : U ⟶ V} {g : W ⟶ X} (hf : IsCast f) (hg : IsCast g) :
    IsCast (f ⊗ₘ g) := by
  obtain ⟨h, hf⟩ := hf
  obtain ⟨h', hg⟩ := hg
  refine ⟨congrArg₂ (· * ·) h h', ?_⟩
  change finKron f.1 g.1 = _
  rw [hf, hg, castMat_finKron_castMat]
  rfl

/-- A cast tensored with an identity on the left. -/
theorem IsCast.whiskerLeft (U : FdCorep Δ) {f : V ⟶ W} (hf : IsCast f) : IsCast (U ◁ f) :=
  (isCast_id U).tensorHom hf

/-- A cast tensored with an identity on the right. -/
theorem IsCast.whiskerRight {f : V ⟶ W} (hf : IsCast f) (U : FdCorep Δ) : IsCast (f ▷ U) :=
  hf.tensorHom (isCast_id U)

/-- Associators are casts. -/
theorem isCast_associator (U V W : FdCorep Δ) : IsCast (α_ U V W).hom :=
  ⟨mul_assoc U.dim V.dim W.dim, rfl⟩

/-- Left unitors are casts. -/
theorem isCast_leftUnitor (V : FdCorep Δ) : IsCast (λ_ V).hom := ⟨one_mul V.dim, rfl⟩

/-- Right unitors are casts. -/
theorem isCast_rightUnitor (V : FdCorep Δ) : IsCast (ρ_ V).hom := ⟨mul_one V.dim, rfl⟩

/-- A functor is monoidal when its comparison morphisms are natural casts and it sends the structure
isomorphisms to casts. -/
def coreMonoidalOfCast {C : Type*} [Category* C] [MonoidalCategory C] (F : C ⥤ FdCorep Δ)
    (ε : 𝟙_ (FdCorep Δ) ≅ F.obj (𝟙_ C)) (μ : ∀ X Y, F.obj X ⊗ F.obj Y ≅ F.obj (X ⊗ Y))
    (hε : IsCast ε.hom) (hμ : ∀ X Y, IsCast (μ X Y).hom)
    (hl : ∀ {X Y : C} (f : X ⟶ Y) (Z : C),
      F.map f ▷ F.obj Z ≫ (μ Y Z).hom = (μ X Z).hom ≫ F.map (f ▷ Z))
    (hr : ∀ {X Y : C} (Z : C) (f : X ⟶ Y),
      F.obj Z ◁ F.map f ≫ (μ Z Y).hom = (μ Z X).hom ≫ F.map (Z ◁ f))
    (ha : ∀ X Y Z : C, IsCast (F.map (α_ X Y Z).hom)) (hL : ∀ X : C, IsCast (F.map (λ_ X).hom))
    (hR : ∀ X : C, IsCast (F.map (ρ_ X).hom)) : F.CoreMonoidal where
  εIso := ε
  μIso := μ
  μIso_hom_natural_left := hl
  μIso_hom_natural_right := hr
  associativity X Y Z := IsCast.unique
    (((hμ X Y).whiskerRight _).comp ((hμ (X ⊗ Y) Z).comp (ha X Y Z)))
    ((isCast_associator _ _ _).comp (((hμ Y Z).whiskerLeft _).comp (hμ X (Y ⊗ Z))))
  left_unitality X := IsCast.unique (isCast_leftUnitor _)
    ((hε.whiskerRight _).comp ((hμ _ X).comp (hL X)))
  right_unitality X := IsCast.unique (isCast_rightUnitor _)
    ((hε.whiskerLeft _).comp ((hμ X _).comp (hR X)))

end FurtherTheorems.CompactQuantumGroup.FdCorep
