import Canon.Lemmas.GaloisPresentation.ResIso
import Canon.Lemmas.Bimod.ForgetLaxMonoidal

/-!
# The part of degree one of a bimodule, as a monoidal functor

Let `γ` be a grading of a linear monoidal category `𝔇` by a finite group and `𝔅` an algebra of
`𝔇`. The functor `BimodCatB.res γ 𝔅` sends a `𝔅`-`𝔅`-bimodule to the part of degree `1` of its
underlying object; it is the composite of two lax monoidal functors, the forgetful functor and
the part of degree `1`. When the part of degree `1` of `𝔅` is the unit object and `𝔅` has a
central copairing all of whose homogeneous parts have the same non-zero product, its unit
morphism and its tensorator are isomorphisms, so that it is a monoidal functor.

* `TensorCat.BimodCatB.res`, `TensorCat.BimodCatB.resLaxMonoidal`: the functor and its lax
  monoidal structure, with the formulas `res_ε_hom`, `res_μ_hom`;
* `TensorCat.BimodCatB.isIso_res_ε`, `TensorCat.BimodCatB.isIso_res_μ`: the unit morphism and the
  tensorator are isomorphisms;
* `TensorCat.BimodCatB.resMonoidal`: the monoidal structure;
* `TensorCat.BimodCatB.res_faithful`: `Res` is faithful;
* `TensorCat.Grading.unitHomOnePartLinearEquiv`: morphisms from the unit object to an object and
  to its part of degree `1`.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj

namespace TensorCat

section Aux

variable {C : Type u} [Category.{v} C]

/-- A morphism of a full subcategory with a two-sided inverse in the ambient category is an
isomorphism. -/
theorem isIso_of_hom_comp_eq_id {P : ObjectProperty C} {X Y : P.FullSubcategory} (f : X ⟶ Y)
    (g : Y.obj ⟶ X.obj) (h1 : f.hom ≫ g = 𝟙 X.obj) (h2 : g ≫ f.hom = 𝟙 Y.obj) : IsIso f :=
  ⟨⟨ObjectProperty.homMk g, ObjectProperty.hom_ext _ h1, ObjectProperty.hom_ext _ h2⟩⟩

end Aux

section OnePartUnit

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] {G : Type*} [Group G] [DecidableEq G] (γ : Grading G C)
  [IsIdempotentComplete C]

/-- Morphisms from the unit object to `X` are morphisms from the unit object to the part of
degree `1` of `X`. -/
noncomputable def Grading.unitHomOnePartLinearEquiv (X : C) :
    (𝟙_ C ⟶ X) ≃ₗ[k] (𝟙_ (γ.component 1).FullSubcategory ⟶ γ.onePartFunctor.obj X) where
  toFun f := ObjectProperty.homMk (f ≫ γ.onePartπ X)
  invFun g := g.hom ≫ γ.onePartι X
  map_add' f g := by
    apply ObjectProperty.hom_ext
    exact Preadditive.add_comp _ _ _ _ _ _
  map_smul' r f := by
    apply ObjectProperty.hom_ext
    exact Linear.smul_comp _ _ _ _ _ _
  left_inv f := by
    change (f ≫ γ.onePartπ X) ≫ γ.onePartι X = f
    rw [Category.assoc, γ.comp_onePartπ_ι γ.unit_mem]
  right_inv g := by
    apply ObjectProperty.hom_ext
    have h := γ.onePartι_π X
    exact (Category.assoc _ _ _).trans
      ((congrArg (fun t => g.hom ≫ t) h).trans (Category.comp_id _))

end OnePartUnit

section Res

variable {k : Type w} [Field k] {𝔇 : Type u} [Category.{v} 𝔇] [Preadditive 𝔇] [Linear k 𝔇]
  [MonoidalCategory 𝔇] [MonoidalPreadditive 𝔇] [MonoidalLinear k 𝔇] [HasCoequalizers 𝔇]
  [∀ X : 𝔇, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : 𝔇, PreservesColimitsOfSize.{0, 0} (tensorRight X)] [IsIdempotentComplete 𝔇]
  {G : Type*} [Group G] [Fintype G] [DecidableEq G] (γ : Grading G 𝔇) (𝔅 : Mon 𝔇)

/-- The functor `Res`: the part of degree `1` of the underlying object of a bimodule. -/
noncomputable def BimodCatB.res : BimodCatB 𝔅 ⥤ (γ.component 1).FullSubcategory :=
  BimodCatB.forget 𝔅 ⋙ γ.onePartFunctor

/-- `Res` is lax monoidal, as a composite of two lax monoidal functors. -/
@[instance_reducible]
noncomputable def BimodCatB.resLaxMonoidal : (BimodCatB.res γ 𝔅).LaxMonoidal :=
  letI := BimodCatB.forgetLaxMonoidal 𝔅
  letI := γ.onePartLaxMonoidal
  inferInstanceAs (BimodCatB.forget 𝔅 ⋙ γ.onePartFunctor).LaxMonoidal

omit [MonoidalPreadditive 𝔇] [Fintype G] in
/-- The unit morphism of `Res` is the unit of the algebra followed by the projection onto the
part of degree `1`. -/
theorem BimodCatB.res_ε_hom :
    (letI := BimodCatB.resLaxMonoidal γ 𝔅
     Functor.LaxMonoidal.ε (BimodCatB.res γ 𝔅)).hom = η[𝔅.X] ≫ γ.onePartπ 𝔅.X := by
  change γ.onePartπ (𝟙_ 𝔇) ≫ γ.onePartι (𝟙_ 𝔇) ≫ η[𝔅.X] ≫ γ.onePartπ 𝔅.X = _
  rw [γ.onePartπ_ι_assoc, γ.proj_one_unit, Category.id_comp]

omit [MonoidalPreadditive 𝔇] [Fintype G] in
/-- The tensorator of `Res`: the tensor product of the parts of degree `1` maps to the part of
degree `1` of the tensor product over the algebra. -/
theorem BimodCatB.res_μ_hom (N N' : BimodCatB 𝔅) :
    (letI := BimodCatB.resLaxMonoidal γ 𝔅
     Functor.LaxMonoidal.μ (BimodCatB.res γ 𝔅) N N').hom =
      (γ.onePartι N.X ⊗ₘ γ.onePartι N'.X) ≫ BimodCatB.π N N' ≫ γ.onePartπ (N ⊗ N').X := by
  change ((γ.onePartι N.X ⊗ₘ γ.onePartι N'.X) ≫ γ.onePartπ (N.X ⊗ N'.X)) ≫
    γ.onePartι (N.X ⊗ N'.X) ≫ BimodCatB.π N N' ≫ γ.onePartπ (N ⊗ N').X = _
  rw [Category.assoc, γ.comp_onePartπ_ι_assoc (γ.onePart_tensor_mem N.X N'.X)]

omit [MonoidalPreadditive 𝔇] [Fintype G] in
/-- The unit morphism of `Res` is an isomorphism when the part of degree `1` of the algebra is
the unit object. -/
theorem BimodCatB.isIso_res_ε (ε₀ : 𝔅.X ⟶ 𝟙_ 𝔇) (h1 : η[𝔅.X] ≫ ε₀ = 𝟙 (𝟙_ 𝔇))
    (h2 : ε₀ ≫ η[𝔅.X] = γ.proj 1 𝔅.X) :
    letI := BimodCatB.resLaxMonoidal γ 𝔅
    IsIso (Functor.LaxMonoidal.ε (BimodCatB.res γ 𝔅)) := by
  let _ := BimodCatB.resLaxMonoidal γ 𝔅
  refine isIso_of_hom_comp_eq_id _ (γ.onePartι 𝔅.X ≫ ε₀) ?_ ?_
  · rw [BimodCatB.res_ε_hom]
    change (η[𝔅.X] ≫ γ.onePartπ 𝔅.X) ≫ γ.onePartι 𝔅.X ≫ ε₀ = 𝟙 (𝟙_ 𝔇)
    rw [Category.assoc, γ.onePartπ_ι_assoc, ← h2, Category.assoc, h1, Category.comp_id, h1]
  · rw [BimodCatB.res_ε_hom]
    change (γ.onePartι 𝔅.X ≫ ε₀) ≫ η[𝔅.X] ≫ γ.onePartπ 𝔅.X = 𝟙 (γ.onePart 𝔅.X)
    rw [Category.assoc, reassoc_of% h2, γ.proj_onePartπ, γ.onePartι_π]

/-- The tensorator of `Res` is an isomorphism. -/
theorem BimodCatB.isIso_res_μ (b : 𝟙_ 𝔇 ⟶ 𝔅.X ⊗ 𝔅.X)
    (hc : (λ_ 𝔅.X).inv ≫ b ▷ 𝔅.X ≫ (α_ 𝔅.X 𝔅.X 𝔅.X).hom ≫ 𝔅.X ◁ μ[𝔅.X] =
      (ρ_ 𝔅.X).inv ≫ 𝔅.X ◁ b ≫ (α_ 𝔅.X 𝔅.X 𝔅.X).inv ≫ μ[𝔅.X] ▷ 𝔅.X)
    (ε₀ : 𝔅.X ⟶ 𝟙_ 𝔇) (h1 : η[𝔅.X] ≫ ε₀ = 𝟙 (𝟙_ 𝔇)) (h2 : ε₀ ≫ η[𝔅.X] = γ.proj 1 𝔅.X)
    (c : k) (hc0 : c ≠ 0)
    (hGS : ∀ a : G, b ≫ γ.proj a 𝔅.X ▷ 𝔅.X ≫ μ[𝔅.X] = c • η[𝔅.X]) (N N' : BimodCatB 𝔅) :
    letI := BimodCatB.resLaxMonoidal γ 𝔅
    IsIso (Functor.LaxMonoidal.μ (BimodCatB.res γ 𝔅) N N') := by
  let _ := BimodCatB.resLaxMonoidal γ 𝔅
  refine isIso_of_hom_comp_eq_id _ (c⁻¹ • (γ.onePartι (N ⊗ N').X ≫
    BimodCatB.splitting b hc N N' ≫ (γ.onePartπ N.X ⊗ₘ γ.onePartπ N'.X))) ?_ ?_
  · rw [BimodCatB.res_μ_hom]
    exact BimodCatB.res_tensorator_comp_inv γ 𝔅 b hc ε₀ h1 h2 c hc0 hGS N N'
  · rw [BimodCatB.res_μ_hom]
    exact BimodCatB.res_tensorator_inv_comp γ 𝔅 b hc c hc0 hGS N N'

/-- The monoidal structure of `Res`. -/
@[instance_reducible]
noncomputable def BimodCatB.resMonoidal (b : 𝟙_ 𝔇 ⟶ 𝔅.X ⊗ 𝔅.X)
    (hc : (λ_ 𝔅.X).inv ≫ b ▷ 𝔅.X ≫ (α_ 𝔅.X 𝔅.X 𝔅.X).hom ≫ 𝔅.X ◁ μ[𝔅.X] =
      (ρ_ 𝔅.X).inv ≫ 𝔅.X ◁ b ≫ (α_ 𝔅.X 𝔅.X 𝔅.X).inv ≫ μ[𝔅.X] ▷ 𝔅.X)
    (ε₀ : 𝔅.X ⟶ 𝟙_ 𝔇) (h1 : η[𝔅.X] ≫ ε₀ = 𝟙 (𝟙_ 𝔇)) (h2 : ε₀ ≫ η[𝔅.X] = γ.proj 1 𝔅.X)
    (c : k) (hc0 : c ≠ 0)
    (hGS : ∀ a : G, b ≫ γ.proj a 𝔅.X ▷ 𝔅.X ≫ μ[𝔅.X] = c • η[𝔅.X]) :
    (BimodCatB.res γ 𝔅).Monoidal :=
  letI := BimodCatB.resLaxMonoidal γ 𝔅
  haveI := BimodCatB.isIso_res_ε γ 𝔅 ε₀ h1 h2
  haveI := BimodCatB.isIso_res_μ γ 𝔅 b hc ε₀ h1 h2 c hc0 hGS
  Functor.Monoidal.ofLaxMonoidal _

omit [HasCoequalizers 𝔇] [∀ X : 𝔇, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : 𝔇, PreservesColimitsOfSize.{0, 0} (tensorRight X)] in
/-- `Res` is faithful. -/
theorem BimodCatB.res_faithful (b : 𝟙_ 𝔇 ⟶ 𝔅.X ⊗ 𝔅.X) (c : k) (hc0 : c ≠ 0)
    (hGS : ∀ a : G, b ≫ γ.proj a 𝔅.X ▷ 𝔅.X ≫ μ[𝔅.X] = c • η[𝔅.X]) :
    (BimodCatB.res γ 𝔅).Faithful where
  map_injective {N N'} f g h := by
    refine BimodCatB.hom_ext_of_proj_one_comp γ 𝔅 b c hc0 hGS f g ?_
    have hf : ∀ u : N ⟶ N', γ.onePartπ N.X ≫ γ.onePartι N.X ≫ u.hom ≫ γ.onePartπ N'.X ≫
        γ.onePartι N'.X = γ.proj 1 N.X ≫ u.hom := by
      intro u
      rw [γ.onePartπ_ι_assoc, γ.onePartπ_ι, ← γ.proj_naturality, ← Category.assoc,
        γ.proj_comp_proj, if_pos rfl]
    have h1 : γ.onePartπ N.X ≫ (γ.onePartι N.X ≫ f.hom ≫ γ.onePartπ N'.X) ≫ γ.onePartι N'.X =
        γ.onePartπ N.X ≫ (γ.onePartι N.X ≫ g.hom ≫ γ.onePartπ N'.X) ≫ γ.onePartι N'.X :=
      congrArg (fun u => γ.onePartπ N.X ≫ u.hom ≫ γ.onePartι N'.X) h
    simp only [Category.assoc] at h1
    rw [hf f, hf g] at h1
    exact h1

end Res

end TensorCat
