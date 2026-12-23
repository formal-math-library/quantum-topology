/-
Strict cells in the homotopy 2-category of a fold Segal space.
-/
import Canon.Lemmas.FurtherNotions.Proofs.CoherentLabels.StrictComposites
import Canon.FurtherNotions.CoherentPresentation

/-!
# Strict cells in the homotopy 2-category

A map from a multi-simplicial space to an n-fold Segal space sends strict morphisms and strict
2-morphisms to 1- and 2-morphisms of the homotopy 2-category. A strict triangle gives an isomorphism
of the composite of its short sides with its long side, naturally, and a strict 3-simplex relates
the associator to the isomorphisms of its faces.

## Main definitions and results

* `Supplements.CoherentPresentation.strictOne`, `strictTwo`: the images of strict cells.
* `Supplements.CoherentPresentation.triangleIso`: the isomorphism of a strict triangle.
* `Supplements.CoherentPresentation.triangleIso_naturality`, `triangleIso_assoc`
-/

universe u

open CategoryTheory CategoryTheory.Prod Simplicial Bicategory CobordismLurie HigherCat
open HigherCat.NUpleSimplicialSpace BraidedDualizability.BrTensModel
open Canon.MultiSimplicialSpace (Hom faceMap mapCell₁ cell Simplices identity IsComposite)

namespace Supplements.CoherentPresentation

variable {n : ℕ} {X G : NUpleSimplicialSpace.{u} (n + 2)} (hX : IsNFoldSegal X) (φ : G ⟶ X)
  {x y z t : G.Obj}

/-- The image of an object in the homotopy 2-category. -/
abbrev strictObj (x : G.Obj) : HomotopyBicategory X hX :=
  ⟨objMap φ x⟩

/-- The 1-morphism of a strict morphism. -/
noncomputable abbrev strictOne (f : (Hom x y).Object) : strictObj hX φ x ⟶ strictObj hX φ y :=
  HomotopyBicategory.homMk (objMap (homToMap φ x y) f)

/-- The 2-morphism of a strict 2-morphism. -/
noncomputable abbrev strictTwo {f f' : (Hom x y).Object} (F : (Hom f f').Object) :
    strictOne hX φ f ⟶ strictOne hX φ f' :=
  twoMorphism (objMap (homToMap (homToMap φ x y) f f') F)

/-- The identity of a strict morphism gives the identity. -/
theorem strictTwo_identity (f : (Hom x y).Object) :
    strictTwo hX φ (identity f) = 𝟙 (strictOne hX φ f) :=
  strictHom_identity hX φ f

/-- A strict composite gives the composite. -/
theorem strictTwo_comp {f₀ f₁ f₂ : (Hom x y).Object} {F : (Hom f₀ f₁).Object}
    {F' : (Hom f₁ f₂).Object} {F'' : (Hom f₀ f₂).Object} {σ : Simplices (Hom x y) 2}
    (hσ : IsComposite F F' F'' σ) :
    strictTwo hX φ F ≫ strictTwo hX φ F' = strictTwo hX φ F'' :=
  strictHom_comp hX φ hσ

variable {f f' : (Hom x y).Object} {g g' : (Hom y z).Object} {h h' : (Hom x z).Object}
  {σ σ' : Simplices G 2}

/-- The long side of a strict triangle is the composite of its short sides, up to this
isomorphism. -/
noncomputable def triangleIso (hσ : IsComposite f g h σ) :
    strictOne hX φ f ≫ strictOne hX φ g ≅ strictOne hX φ h :=
  strictComp hX φ (objMap_triFace₂_triObj σ hσ) (objMap_triFace₀_triObj σ hσ)
    (objMap_triFace₁_triObj σ hσ)

/-- The isomorphisms of strict triangles are natural. -/
theorem triangleIso_naturality (hσ : IsComposite f g h σ) (hσ' : IsComposite f' g' h' σ')
    {η : (Hom f f').Object} {θ : (Hom g g').Object} {ζ : (Hom h h').Object}
    (ω : (Hom σ σ').Object) (h₂ : mapCell₁ (faceMap G 2) ω.1 = cell η)
    (h₀ : mapCell₁ (faceMap G 0) ω.1 = cell θ) (h₁ : mapCell₁ (faceMap G 1) ω.1 = cell ζ) :
    (strictTwo hX φ η ▷ strictOne hX φ g ≫ strictOne hX φ f' ◁ strictTwo hX φ θ) ≫
        (triangleIso hX φ hσ').hom =
      (triangleIso hX φ hσ).hom ≫ strictTwo hX φ ζ := by
  obtain ⟨v, -, k₂, k₀, k₁⟩ := exists_triHom (triObj _ hσ) (triObj _ hσ') ω h₂ h₀ h₁
  refine Eq.trans ?_ (strictComp_naturality hX φ (objMap_triFace₂_triObj _ _)
    (objMap_triFace₀_triObj _ _) (objMap_triFace₁_triObj _ _) (objMap_triFace₂_triObj _ _)
    (objMap_triFace₀_triObj _ _) (objMap_triFace₁_triObj _ _) v k₂ k₀ k₁)
  refine congrArg (· ≫ (triangleIso hX φ hσ').hom) ?_
  exact ((((isSegalDiagram_simplexDiagram hX).compFunctor _ _ _).map_comp
    (_ ×ₘ 𝟙 _) (𝟙 _ ×ₘ _)).symm.trans
      (congrArg _ (CategoryTheory.Prod.hom_ext (Category.comp_id _) (Category.id_comp _))))

/-- The isomorphisms at the faces of a strict 3-simplex are compatible with the associator. -/
theorem triangleIso_assoc {k : (Hom z t).Object} {gk : (Hom y t).Object} {hk : (Hom x t).Object}
    {σ₃ σ₀ σ₁ σ₂ : Simplices G 2} (h₃ : IsComposite f g h σ₃) (h₀ : IsComposite g k gk σ₀)
    (h₁ : IsComposite h k hk σ₁) (h₂ : IsComposite f gk hk σ₂) (τ : Simplices G 3)
    (e₃ : objMap (faceMap G 3) τ = σ₃) (e₀ : objMap (faceMap G 0) τ = σ₀)
    (e₁ : objMap (faceMap G 1) τ = σ₁) (e₂ : objMap (faceMap G 2) τ = σ₂) :
    (triangleIso hX φ h₃).hom ▷ strictOne hX φ k ≫ (triangleIso hX φ h₁).hom =
      (α_ (strictOne hX φ f) (strictOne hX φ g) (strictOne hX φ k)).hom ≫
        strictOne hX φ f ◁ (triangleIso hX φ h₀).hom ≫ (triangleIso hX φ h₂).hom :=
  strictComp_assoc hX φ τ (s₃ := triObj _ h₃) (s₀ := triObj _ h₀) (s₁ := triObj _ h₁)
    (s₂ := triObj _ h₂) e₃ e₀ e₁ e₂ (objMap_triFace₂_triObj _ _) (objMap_triFace₀_triObj _ _)
    (objMap_triFace₁_triObj _ _) (objMap_triFace₂_triObj _ _) (objMap_triFace₀_triObj _ _)
    (objMap_triFace₁_triObj _ _) (objMap_triFace₂_triObj _ _) (objMap_triFace₀_triObj _ _)
    (objMap_triFace₁_triObj _ _) (objMap_triFace₂_triObj _ _) (objMap_triFace₀_triObj _ _)
    (objMap_triFace₁_triObj _ _)

end Supplements.CoherentPresentation
