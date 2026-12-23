import Canon.Lemmas.ComplementaryLemmas.CartesianStructure.Products
import Canon.Lemmas.CobordismProgram.Models.LocalisationProducts
import Canon.Lemmas.SatakeTheory.Unique.Cobar.FinalCriterion

/-!
# Product cones in a localisation

Let `L : N A ⟶ C` be a localisation to a quasicategory at a class of morphisms that is stable
under finite products.  Morphisms `p i : x ⟶ a i` whose map to the product is in the class go to a
product cone, and every finite family of vertices of `C` has a product cone.

## Main results

* `InfinityCat.ProductLocalization.isProductCone_edgeFan_of_exists_lift`: a criterion.
* `InfinityCat.ProductLocalization.isProductCone_edgeFan_imageEdge`: products up to the class.
* `InfinityCat.ProductLocalization.isProductCone_edgeFan_imageEdge_iff_isIso`: exactly when their
  map to the product becomes invertible, morphisms go to a product cone.
* `InfinityCat.ProductLocalization.exists_isProductCone_edgeFan`: finite products exist.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite SSet
open InfinityCat.DiscreteDiagram
open InfinityCat.MapEdge (cls component)

noncomputable section

namespace InfinityCat.ProductLocalization

section Criterion

variable {C : SSet.{u}} [Quasicategory C] {ι : Type}

/-- **A criterion for product cones**: edges `e j : x ⟶ a j` form a product cone as soon as every
family of transformations to the constant maps at the `a j` factors through them, and in the
homotopy category an endomorphism of `x` over them is the identity. -/
theorem isProductCone_edgeFan_of_exists_lift {x : C _⦋0⦌} {a : ι → C _⦋0⦌} (e : ∀ j, Edge x (a j))
    (hex : ∀ {Z : SSet.{u}} (P : Z ⟶ C) (ℓ : ι → (Z ⊗ Δ[1] ⟶ C)), (∀ j, ι₀ ≫ ℓ j = P) →
      (∀ j, ι₁ ≫ ℓ j = SSet.const (a j)) → ∃ g : Z ⊗ Δ[1] ⟶ C, ι₀ ≫ g = P ∧
        ι₁ ≫ g = SSet.const x ∧ ∀ j, IsComposite g (edgeTransformation Z (e j)) (ℓ j))
    (huniq : ∀ g : Edge x x, (∀ j, Truncated.HomotopyCategory.homMk g.toTruncated ≫
        Truncated.HomotopyCategory.homMk (e j).toTruncated =
      Truncated.HomotopyCategory.homMk (e j).toTruncated) →
      Truncated.HomotopyCategory.homMk g.toTruncated = 𝟙 _) :
    IsProductCone (ComplementaryLemmas.edgeFan e) := by
  let K : SSet.{u} := sset (ULift.{u} ι)
  obtain ⟨h, h₀, h₁, he⟩ := exists_cone fun s : ULift.{u} ι => e s.down
  refine (ComplementaryLemmas.isProductCone_edgeFan_iff_isFinalCone h₀ h₁ he).2 ?_
  let Z := coneSpace (hom fun s : ULift.{u} ι => a s.down)
  let U : (K ⊗ Z) ⊗ Δ[1] ⟶ C := coneSpaceCylinder (𝟙 Z)
  have U₀ : ι₀ ≫ U = snd K Z ≫ pullback.snd _ _ := by
    rw [ι₀_coneSpaceCylinder, Category.id_comp]
  have U₁ : ι₁ ≫ U = fst K Z ≫ hom _ := ι₁_coneSpaceCylinder _
  let at' (j : ι) : Z ⟶ K ⊗ Z := lift (SSet.const (ULift.up j)) (𝟙 Z)
  obtain ⟨f, f₀, f₁, hf⟩ := hex (Z := Z) (pullback.snd _ _) (fun j => at' j ▷ Δ[1] ≫ U)
    (fun j => by rw [ι₀_comp_assoc, U₀, lift_snd_assoc, Category.id_comp])
    (fun j => by
      rw [ι₁_comp_assoc, U₁, lift_fst_assoc, const_comp]
      exact congrArg SSet.const (hom_app_zero _ _))
  choose σ σ₂ σ₀ σ₁ using hf
  let T : (K ⊗ Z) ⊗ Δ[2] ⟶ C :=
    { app := fun n => ↾fun w => (σ w.1.1.down).app n (w.1.2, w.2)
      naturality := fun m n φ => by
        ext w
        exact congrArg (fun t => t (w.1.2, w.2)) ((σ w.1.1.down).naturality φ) }
  have hcomp : ∀ s : ULift.{u} ι, SSet.yonedaEquiv.symm (e s.down).edge =
      lift (SSet.const s) (𝟙 Δ[1]) ≫ h := fun s => by
    rw [← he s]
    exact Equiv.symm_apply_apply _ _
  refine SatakeTheory.isFinalCone_of_factor h h₀ h₁ f f₀ f₁
    ((MapEdge.cls_comp_cls_iff _ _ _ _ _ _ _ _ _).2 ⟨T, ?_, ?_, ?_⟩) fun c hc hx => ?_
  · ext n ⟨⟨s, z⟩, t⟩
    exact congrArg (fun φ => φ.app n (z, t)) (σ₂ s.down)
  · ext n ⟨⟨s, z⟩, t⟩
    exact (congrArg (fun φ => φ.app n (z, t)) (σ₀ s.down)).trans
      (congrArg (fun φ => φ.app n t) (hcomp s))
  · ext n ⟨⟨s, z⟩, t⟩
    exact congrArg (fun φ => φ.app n (z, t)) (σ₁ s.down)
  · let g : Edge x x := (component f f₀ f₁ c).ofEq hx (SSet.const_app_vertex x c)
    have face : ∀ (i : Fin 3) (j : ι),
        C.δ i (SSet.yonedaEquiv (lift (SSet.const c) (𝟙 (Δ[2] : SSet.{u})) ≫ σ j)) =
          SSet.yonedaEquiv (lift (SSet.const c) (𝟙 Δ[1]) ≫ Z ◁ SSet.stdSimplex.δ i ≫ σ j) :=
      fun i j => by
        rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, comp_lift_assoc, comp_const, Category.comp_id,
          lift_whiskerLeft_assoc, Category.id_comp]
    have leg : ∀ j : ι, lift (SSet.const c) (𝟙 Δ[1]) ≫ at' j ▷ Δ[1] ≫ U =
        SSet.yonedaEquiv.symm (e j).edge := fun j => by
      have hU : lift (𝟙 K) (SSet.const c) ▷ Δ[1] ≫ U = h := (coneCylinder_app (𝟙 Z) c).symm.trans hc
      rw [hcomp ⟨j⟩, ← hU, lift_whiskerRight_assoc, lift_whiskerRight_assoc, comp_lift, comp_lift,
        comp_const, comp_const, Category.comp_id, Category.comp_id]
    have tri : ∀ j : ι, Nonempty (Edge.CompStruct g (e j) (e j)) := fun j => by
      have d₂ := (face 2 j).trans (congrArg
        (fun φ => SSet.yonedaEquiv (lift (SSet.const c) (𝟙 Δ[1]) ≫ φ)) (σ₂ j))
      have d₀ := (face 0 j).trans (congrArg
        (fun φ => SSet.yonedaEquiv (lift (SSet.const c) (𝟙 Δ[1]) ≫ φ)) (σ₀ j))
      have d₁ := (face 1 j).trans (congrArg
        (fun φ => SSet.yonedaEquiv (lift (SSet.const c) (𝟙 Δ[1]) ≫ φ)) (σ₁ j))
      rw [edgeTransformation, lift_snd_assoc, Category.id_comp, Equiv.apply_symm_apply] at d₀
      rw [leg, Equiv.apply_symm_apply] at d₁
      exact ⟨Edge.CompStruct.mk _ d₂ d₀ d₁⟩
    have hg : Truncated.HomotopyCategory.homMk g.toTruncated = 𝟙 _ := huniq g fun j =>
      (TwoCells.nonempty_compStruct_iff g (e j) (e j)).1 (tri j)
    obtain ⟨I⟩ := SSet.nonempty_invStruct_of_isIso_homMk g (hg ▸ inferInstance)
    exact isInvertibleEdge_of_edge_eq (f := g) rfl ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩

end Criterion

section Localisation

variable {A : Type (u + 1)} [Category.{u} A] {C : SSet.{u + 1}} {L : nerve A ⟶ C}

variable (L) in
/-- The functor to the homotopy category of `C` that a map from the nerve of a category to `C`
gives. -/
def imageFunctor : A ⥤ ((truncation 2).obj C).HomotopyCategory where
  obj a := Truncated.HomotopyCategory.mk (L.app _ (nerveEquiv.symm a))
  map f := Truncated.HomotopyCategory.homMk (imageEdge L f).toTruncated
  map_id a := by
    refine (congrArg (fun e => Truncated.HomotopyCategory.homMk (SSet.Edge.toTruncated e))
      (SSet.Edge.ext (congrArg SSet.Edge.edge ((congrArg (·.map L) (nerve.edgeMk_id a)).trans
        (SSet.Edge.map_id (X := nerve _) _ L))))).trans ?_
    exact Truncated.HomotopyCategory.homMk_id (V := (truncation 2).obj C) _
  map_comp f g := (Truncated.HomotopyCategory.homMk_comp_homMk
    (((nerve.nonempty_compStruct_iff _ _ _).2 (rfl : f ≫ g = f ≫ g)).some.map L).toTruncated).symm

variable [Quasicategory C] {W : MorphismProperty A}

/-- The functor to the homotopy category of a localisation is a localisation. -/
theorem isLocalization_imageFunctor
    (hL : IsLocalizationAt (fun e => W (e : ComposableArrows A 1).hom) L) :
    (imageFunctor L).IsLocalization W :=
  CobordismGeneral.Localisation.isLocalization_of_isLocalizationAt W L hL _ fun _ => rfl

variable [HasFiniteProducts A] [W.ContainsIdentities] [W.IsStableUnderFiniteProducts]
  [W.RespectsIso] {ι : Type} [Finite ι] {a : ι → A} {x : A}

/-- **Products up to the class go to product cones.** -/
theorem isProductCone_edgeFan_imageEdge
    (hL : IsLocalizationAt (fun e => W (e : ComposableArrows A 1).hom) L) (p : ∀ i, x ⟶ a i)
    (hp : W (Pi.lift p)) : IsProductCone (ComplementaryLemmas.edgeFan fun i => imageEdge L (p i)) := by
  obtain ⟨m, ⟨τ⟩⟩ := Finite.exists_equiv_fin ι
  let σ : Fin m ≃ ι := τ.symm
  have hσ : W (Pi.lift fun j => p (σ j)) := by
    have e : Pi.lift (fun j => p (σ j)) = Pi.lift p ≫ (Pi.reindex σ a).inv :=
      Pi.hom_ext _ _ fun j => by
        rw [Pi.lift_π, Category.assoc]
        exact ((congrArg (Pi.lift p ≫ ·) (Pi.reindex_inv_π σ a j)).trans (Pi.lift_π p (σ j))).symm
    exact e ▸ (MorphismProperty.cancel_right_of_respectsIso W _ _).2 hp
  refine isProductCone_edgeFan_of_exists_lift _ (fun P ℓ s t => ?_)
    fun g hg => eq_id_of_comp_eq hL _ hσ g fun j => hg _
  obtain ⟨g, g₀, g₁, hg⟩ := exists_lift_of_mem hL _ hσ P (fun j => ℓ (σ j)) (fun _ => s _)
    fun _ => t _
  refine ⟨g, g₀, g₁, fun i => ?_⟩
  obtain ⟨j, rfl⟩ := σ.surjective i
  exact hg j

/-- Morphisms of a category with finite products go to a product cone exactly when their map to
the product becomes invertible. -/
theorem isProductCone_edgeFan_imageEdge_iff_isIso
    (hL : IsLocalizationAt (fun e => W (e : ComposableArrows A 1).hom) L) (p : ∀ i, x ⟶ a i) :
    IsProductCone (ComplementaryLemmas.edgeFan fun i => imageEdge L (p i)) ↔
      IsIso ((imageFunctor L).map (Pi.lift p)) := by
  let G := imageFunctor L
  have hπ : IsProductCone (ComplementaryLemmas.edgeFan fun i => imageEdge L (Pi.π a i)) :=
    isProductCone_edgeFan_imageEdge hL _ (by
      rw [show Pi.lift (Pi.π a) = 𝟙 (∏ᶜ a) from Pi.hom_ext _ _ fun j => by simp]
      exact W.id_mem _)
  have hp : ∀ i, G.map (p i) = G.map (Pi.lift p) ≫ G.map (Pi.π a i) := fun i => by
    rw [← G.map_comp, Pi.lift_π]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · refine isIso_of_yoneda_map_bijective _ fun z => ?_
    have b₁ := ComplementaryLemmas.CartesianStructure.bijective_of_isProductCone h z
    have b₂ := ComplementaryLemmas.CartesianStructure.bijective_of_isProductCone hπ z
    refine (Function.Bijective.of_comp_iff' b₂ _).1 ?_
    refine (congrArg Function.Bijective (funext fun f => funext fun i => ?_)).mp b₁
    exact (congrArg (f ≫ ·) (hp i)).trans (Category.assoc _ _ _).symm
  · let s : G.obj x ≅ G.obj (∏ᶜ a) := asIso ((imageFunctor L).map (Pi.lift p))
    exact ComplementaryLemmas.CartesianStructure.isProductCone_fan_of_iso s (fun i => Iso.refl _)
      (fun i => (hp i).trans (congrArg (G.map (Pi.lift p) ≫ ·) (Category.comp_id _).symm)) hπ

/-- **A localisation of a category with finite products has finite products.** -/
theorem exists_isProductCone_edgeFan
    (hL : IsLocalizationAt (fun e => W (e : ComposableArrows A 1).hom) L) (b : ι → C _⦋0⦌) :
    ∃ (x : C _⦋0⦌) (e : ∀ i, Edge x (b i)), IsProductCone (ComplementaryLemmas.edgeFan e) := by
  let G := imageFunctor L
  have : G.IsLocalization W := isLocalization_imageFunctor hL
  have := CategoryTheory.Localization.essSurj G W
  let a : ι → A := fun i => G.objPreimage (Truncated.HomotopyCategory.mk (b i))
  let t : ∀ i, G.obj (a i) ≅ Truncated.HomotopyCategory.mk (b i) := fun i => G.objObjPreimageIso _
  choose e he using fun i => TwoCells.exists_homMk_eq (G.map (Pi.π a i) ≫ (t i).hom)
  refine ⟨L.app _ (nerveEquiv.symm (∏ᶜ a)), e, ?_⟩
  refine ComplementaryLemmas.CartesianStructure.isProductCone_fan_of_iso (Iso.refl _) t
    (fun i => (he i).trans (Category.id_comp _).symm)
    ((isProductCone_edgeFan_imageEdge_iff_isIso hL (Pi.π a)).2 ?_)
  rw [show Pi.lift (Pi.π a) = 𝟙 (∏ᶜ a) from Pi.hom_ext _ _ fun j => by simp]
  infer_instance

end Localisation

end InfinityCat.ProductLocalization

end
