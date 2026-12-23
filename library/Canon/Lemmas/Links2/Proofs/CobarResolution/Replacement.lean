import Canon.Bridge.Proofs.HigherCat.CoherentMapping.Properties
import Canon.FusionFieldTheory.Proofs.Components.StrictHom
import Canon.Lemmas.Links2.CobarResolution

/-!
# The cobar construction by prisms

The cobar construction `Canon.InjectiveReplacement.obj G` has as simplices over `d` the families of
prisms on the strings of arrows under `d`. It is isomorphic to the official cobar resolution, and
the bijections between coherent transformations and strict ones agree with the official
correspondence.

## Main definitions

* `Published2.Links.CobarResolution.replacementIso`: the isomorphism of the two diagrams.

## Main results

* `Published2.Links.CobarResolution.corresponds_iff_coherentEquiv`,
  `Published2.Links.CobarResolution.corresponds_iff_coherentNatIso`,
  `Published2.Links.CobarResolution.corresponds_iff_coherentNatFunctorIso`,
  `Published2.Links.CobarResolution.corresponds_iff_familyHomEquiv`,
  `Published2.Links.CobarResolution.corresponds_iff_strictHom`: a coherent family and a natural
  transformation correspond to each other exactly when the bijection takes one to the other.
-/

open CategoryTheory Simplicial MonoidalCategory Opposite
open Published3 (cobarDiagram)
open CartesianMonoidalCategory (fst lift)

universe u

namespace Published2.Links.CobarResolution

open Published2.CobarResolution

variable {D : Type} [SmallCategory D] {F G H : D ⥤ SSet.{u}} {A K C X : SSet.{u}} {d : D}

/-! ### The two diagrams -/

/-- The value of a map on a simplex of a product. -/
def pairVal (g : C ⊗ A ⟶ X) {Δ : SimplexCategoryᵒᵖ} (c : C.obj Δ) (a : A.obj Δ) : X.obj Δ :=
  g.app Δ (c, a)

theorem pair_ext {g h : C ⊗ A ⟶ X}
    (e : ∀ {Δ} (c : C.obj Δ) (a : A.obj Δ), pairVal g c a = pairVal h c a) : g = h :=
  NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun q => e q.1 q.2)

/-- The prisms on the strings under `d` as a coherent family of maps from `D(d, -)`. -/
def familyEquiv : Canon.InjectiveReplacement.Family G d C ≃
    {φ : HigherCat.CoherentFamily
      (coyoneda.obj (op d) ⋙ uliftFunctor.{u} ⋙ Functor.const SimplexCategoryᵒᵖ) G C //
        φ.IsCoherent} where
  toFun y := ⟨fun _ σ => ofVal (fun f s c => pairVal (y.app σ f.down) c s)
      fun u f _ _ => (NatTrans.naturality_apply (y.app σ f.down) u _).symm,
    isCoherent_iff.mpr fun _ _ θ σ _ f s c =>
      congrArg (fun g => pairVal g c s) (y.app_restrict σ f.down θ).symm⟩
  invFun φ := ⟨fun _ σ a =>
      { app _ := ↾fun q => val (φ.1 _ σ) ⟨a⟩ q.2 q.1
        naturality _ _ u := ConcreteCategory.hom_ext _ _ fun q =>
          (map_val (φ.1 _ σ) u ⟨a⟩ q.2 q.1).symm },
    fun m n σ a θ => pair_ext fun c s => (isCoherent_iff.mp φ.2 m n θ σ ⟨a⟩ s c).symm⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The cobar construction by prisms is isomorphic to the cobar resolution. -/
def replacementIso (G : D ⥤ SSet.{u}) : Canon.InjectiveReplacement.obj G ≅ (cobarDiagram D).obj G :=
  NatIso.ofComponents fun _ => NatIso.ofComponents fun _ => familyEquiv.toIso

/-! ### Coherent transformations -/

theorem corresponds_iff_homEquiv {φ : {φ : HigherCat.CoherentFamily F G K // φ.IsCoherent}}
    {α : F ⊗ (Functor.const D).obj K ⟶ (cobarDiagram D).obj G} : Corresponds φ.1 α ↔
      homEquiv φ = α :=
  corresponds_iff.trans <| Subtype.ext_iff.symm.trans (homEquiv.eq_symm_apply (y := φ) (x := α))

/-- The two ways to write the product of a diagram with a simplicial set. -/
def tensorConst (F : D ⥤ SSet.{u}) (K : SSet.{u}) :
    F ⊗ (Functor.const D).obj K ≅ F ⋙ tensorRight K :=
  NatIso.ofComponents fun _ => Iso.refl _

/-- A coherent family corresponds to the natural transformation that `coherentEquiv` assigns to it,
and to no other one. -/
theorem corresponds_iff_coherentEquiv
    (φ : {φ : HigherCat.CoherentFamily F G K // φ.IsCoherent})
    (α : F ⊗ (Functor.const D).obj K ⟶ (cobarDiagram D).obj G) : Corresponds φ.1 α ↔
      (tensorConst F K).hom ≫ HigherCat.Bridge.coherentEquiv F G K φ ≫ (replacementIso G).hom = α :=
  corresponds_iff_homEquiv

/-- A simplex of the space of coherent transformations corresponds to the natural transformation
that `coherentNatIso` assigns to it, and to no other one. -/
theorem corresponds_iff_coherentNatIso {Δ : SimplexCategoryᵒᵖ}
    (φ : (HigherCat.coherentNat F G).obj Δ)
    (α : F ⊗ (Functor.const D).obj (SSet.stdSimplex.obj Δ.unop) ⟶ (cobarDiagram D).obj G) :
      Corresponds φ.1 α ↔
      (tensorConst F _).hom ≫ (HigherCat.Bridge.coherentNatIso F G).hom.app Δ φ ≫
        (replacementIso G).hom = α :=
  corresponds_iff_homEquiv

/-- A simplex of the space of coherent transformations corresponds to the natural transformation
that `coherentNatFunctorIso` assigns to it, and to no other one. -/
theorem corresponds_iff_coherentNatFunctorIso {Δ : SimplexCategoryᵒᵖ}
    (φ : ((HigherCat.Bridge.coherentNatFunctor G).obj (op F)).obj Δ)
    (α : F ⊗ (Functor.const D).obj (SSet.stdSimplex.obj Δ.unop) ⟶ (cobarDiagram D).obj G) :
      Corresponds φ.1 α ↔
      (tensorConst F _).hom ≫
        ((HigherCat.Bridge.coherentNatFunctorIso G).hom.app (op F)).app Δ φ ≫
          (replacementIso G).hom = α :=
  corresponds_iff_homEquiv

/-- A vertex of the space of coherent transformations corresponds to the natural transformation
`strictHom`, and to no other one. -/
theorem corresponds_iff_strictHom (φ : (HigherCat.coherentNat F G) _⦋0⦌)
    (α : F ⊗ (Functor.const D).obj Δ[0] ⟶ (cobarDiagram D).obj G) : Corresponds φ.1 α ↔
      fst F _ ≫ FusionFieldTheory.strictHom φ ≫ (replacementIso G).hom = α := by
  refine (corresponds_iff_coherentNatIso φ α).trans (Eq.congr_left ?_)
  rw [← FusionFieldTheory.ofHom_strictHom]
  rfl

/-! ### Families of prisms -/

/-- The elements of `C`, paired with the identity of `d`. -/
def atIdentity (d : D) (C : SSet.{u}) : C ⟶
    (coyoneda.obj (op d) ⋙ uliftFunctor.{u} ⋙ Functor.const SimplexCategoryᵒᵖ).obj d ⊗ C :=
  lift { app _ := ↾fun _ => ⟨𝟙 d⟩ } (𝟙 C)

/-- By Yoneda's lemma, a natural transformation from `D(d, -) × C` is determined by its values at
the identity of `d`. -/
theorem atIdentity_injective
    {α β : (coyoneda.obj (op d) ⋙ uliftFunctor.{u} ⋙ Functor.const SimplexCategoryᵒᵖ) ⊗
      (Functor.const D).obj C ⟶ H}
    (h : atIdentity d C ≫ α.app d = atIdentity d C ≫ β.app d) : α = β := by
  refine NatTrans.ext (funext fun e => pair_ext fun f c => ?_)
  have key (γ : (coyoneda.obj (op d) ⋙ uliftFunctor.{u} ⋙ Functor.const SimplexCategoryᵒᵖ) ⊗
      (Functor.const D).obj C ⟶ H) : pairVal (γ.app e) f c =
        (H.map f.down).app _ ((atIdentity d C ≫ γ.app d).app _ c) := by
    refine Eq.trans ?_ (congrArg (fun g => pairVal g (ULift.up (𝟙 d)) c) (γ.naturality f.down))
    exact congrArg (fun f => pairVal (γ.app e) (ULift.up f) c) (Category.id_comp f.down).symm
  rw [key, key, h]

/-- A family of prisms under `d` with parameters in `C` is a coherent family of maps from `D(d, -)`.
It corresponds to a natural transformation exactly when this one has the map that `Family.homEquiv`
assigns to the prisms as its values at the identity of `d`. -/
theorem corresponds_iff_familyHomEquiv (y : Canon.InjectiveReplacement.Family G d C)
    (α : (coyoneda.obj (op d) ⋙ uliftFunctor.{u} ⋙ Functor.const SimplexCategoryᵒᵖ) ⊗
      (Functor.const D).obj C ⟶ (cobarDiagram D).obj G) : Corresponds (familyEquiv y).1 α ↔
        Canon.InjectiveReplacement.Family.homEquiv y ≫ (replacementIso G).hom.app d =
          atIdentity d C ≫ α.app d := by
  have key : Canon.InjectiveReplacement.Family.homEquiv y ≫ (replacementIso G).hom.app d =
      atIdentity d C ≫ (homEquiv (familyEquiv y)).app d := by
    refine SSet.hom_ext fun Δ => ConcreteCategory.hom_ext _ _ fun c => Subtype.ext <|
      funext fun n => funext fun σ => hom_ext fun f s t => ?_
    exact congrArg (fun a => pairVal (y.app σ a) (C.map (SSet.stdSimplex.objEquiv t).op c) s)
      (Category.id_comp f.down).symm
  rw [corresponds_iff_homEquiv, key]
  exact ⟨fun h => h ▸ rfl, atIdentity_injective⟩

end Published2.Links.CobarResolution
