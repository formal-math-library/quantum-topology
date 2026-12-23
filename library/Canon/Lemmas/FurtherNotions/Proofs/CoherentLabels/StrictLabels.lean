/-
Strict cells of a bicategory are labelled by a pseudofunctor.
-/
import Canon.Lemmas.Bicategory.UnitConstraint
import Canon.Lemmas.FurtherNotions.Proofs.CoherentLabels.StrictCells
import Canon.Lemmas.StatementNotions.HomotopyBicategory.EquivalentObjects

/-!
# Strict cells of a bicategory in a double simplicial space

The cells of a bicategory can appear as strict cells of a double simplicial space `H` in which
composites, whiskerings and associators are triangles and tetrahedra with prescribed faces. A map
from `H` to a 2-fold Segal space `V` then labels cells of `V` by a pseudofunctor to the homotopy
2-category, as soon as identity 1-morphisms label arrows equivalent to identities.

## Main definitions and results

* `Supplements.CoherentPresentation.StrictLabels 𝓑 H`: strict cells labelled by `𝓑`.
* `Supplements.CoherentPresentation.StrictLabels.isPseudofunctor`
-/

universe w' w v u

open CategoryTheory Bicategory Canon Canon.MultiSimplicialSpace

namespace Supplements.CoherentPresentation

/-- Cells of a bicategory `𝓑` in a multi-simplicial space of dimension at least two, with the
composites of `𝓑`: triangles and tetrahedra with exactly the prescribed faces. -/
structure StrictLabels (𝓑 : Type u) [Bicategory.{w', w} 𝓑] {n : ℕ}
    (H : MultiSimplicialSpace.{v} (n + 2)) where
  /-- The cell of an object. -/
  obj : 𝓑 → H.Object
  /-- The cell of a 1-morphism. -/
  map {a b : 𝓑} : (a ⟶ b) → (Hom (obj a) (obj b)).Object
  /-- The cell of a 2-morphism. -/
  map₂ {a b : 𝓑} {f g : a ⟶ b} : (f ⟶ g) → (Hom (map f) (map g)).Object
  /-- Identity 2-morphisms label degenerate cells. -/
  identity_map {a b : 𝓑} (f : a ⟶ b) : identity (map f) = map₂ (𝟙 f)
  /-- Vertical composites label composites. -/
  exists_vcomp {a b : 𝓑} {f g h : a ⟶ b} (η : f ⟶ g) (θ : g ⟶ h) :
    ∃ σ, IsComposite (map₂ η) (map₂ θ) (map₂ (η ≫ θ)) σ
  /-- The triangle of a composite. -/
  comp {a b c : 𝓑} (f : a ⟶ b) (g : b ⟶ c) : H.Simplices 2
  /-- The faces of the triangle of a composite. -/
  isComposite_comp {a b c : 𝓑} (f : a ⟶ b) (g : b ⟶ c) :
    IsComposite (map f) (map g) (map (f ≫ g)) (comp f g)
  /-- Horizontal composites of 2-morphisms label cells between triangles. -/
  exists_whisker {a b c : 𝓑} {f f' : a ⟶ b} {g g' : b ⟶ c} (η : f ⟶ f') (θ : g ⟶ g') :
    ∃ ω : (Hom (comp f g) (comp f' g')).Object,
      mapCell₁ (faceMap _ 2) ω.1 = cell (map₂ η) ∧ mapCell₁ (faceMap _ 0) ω.1 = cell (map₂ θ) ∧
        mapCell₁ (faceMap _ 1) ω.1 = cell (map₂ (η ▷ g ≫ f' ◁ θ))
  /-- Associators label the cells between the two triangles of a threefold composite. -/
  exists_associator {a b c d : 𝓑} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    ∃ σ : H.Simplices 3, Object.map (faceMap H 3) σ = comp f g ∧
      Object.map (faceMap H 0) σ = comp g h ∧ Object.map (faceMap H 1) σ = comp (f ≫ g) h ∧
        ∃ ω : (Hom (comp f (g ≫ h)) (Object.map (faceMap H 2) σ)).Object,
          mapCell₁ (faceMap _ 2) ω.1 = cell (map₂ (𝟙 f)) ∧
            mapCell₁ (faceMap _ 0) ω.1 = cell (map₂ (𝟙 (g ≫ h))) ∧
              mapCell₁ (faceMap _ 1) ω.1 = cell (map₂ (α_ f g h).inv)

open HigherCat HigherCat.NUpleSimplicialSpace CobordismLurie

/-- Equal composites of face operators give equal faces. -/
theorem face_face {n N : ℕ} {X : MultiSimplicialSpace.{v} (n + 1)} {i k : Fin (N + 2)}
    {j l : Fin (N + 3)} (h : SimplexCategory.δ i ≫ SimplexCategory.δ j =
      SimplexCategory.δ k ≫ SimplexCategory.δ l) (σ : X.Simplices (N + 2)) :
    face i (face j σ) = face k (face l σ) := by
  have e : ∀ (i : Fin (N + 2)) (j : Fin (N + 3)), face i (face j σ) =
      Object.map (X.slice.map (SimplexCategory.δ i ≫ SimplexCategory.δ j).op) σ := fun i j => by
    rw [op_comp, X.slice.map_comp]
    rfl
  rw [e, e, h]

namespace StrictLabels

variable {𝓑 : Type u} [Bicategory.{w', w} 𝓑] {n : ℕ} {H : MultiSimplicialSpace.{v} (n + 2)}
  (K : StrictLabels 𝓑 H) {V : NUpleSimplicialSpace.{v} (n + 2)} (hV : IsNFoldSegal V) (ψ : H ⟶ V)

/-- The cells of `V` labelled by `𝓑`, as cells of its homotopy 2-category. -/
noncomputable abbrev struct : PrelaxFunctorStruct 𝓑 (HomotopyBicategory V hV) where
  obj a := strictObj hV ψ (K.obj a)
  map f := strictOne hV ψ (K.map f)
  map₂ η := strictTwo hV ψ (K.map₂ η)

/-- The identity 2-morphisms label identities. -/
theorem struct_map₂_id {a b : 𝓑} (f : a ⟶ b) :
    (K.struct hV ψ).map₂ (𝟙 f) = 𝟙 ((K.struct hV ψ).map f) :=
  (congrArg (strictTwo hV ψ) (K.identity_map f)).symm.trans (strictTwo_identity hV ψ (K.map f))

/-- Vertical composites label composites. -/
theorem struct_map₂_comp {a b : 𝓑} {f g h : a ⟶ b} (η : f ⟶ g) (θ : g ⟶ h) :
    (K.struct hV ψ).map₂ (η ≫ θ) = (K.struct hV ψ).map₂ η ≫ (K.struct hV ψ).map₂ θ :=
  (strictTwo_comp hV ψ (K.exists_vcomp η θ).choose_spec).symm

/-- The labels are functors on the categories of 1-morphisms. -/
noncomputable def prelaxFunctor : PrelaxFunctor 𝓑 (HomotopyBicategory V hV) where
  toPrelaxFunctorStruct := K.struct hV ψ
  map₂_id f := K.struct_map₂_id hV ψ f
  map₂_comp η θ := K.struct_map₂_comp hV ψ η θ

/-- A composite of 1-morphisms labels the composite, up to isomorphism. -/
noncomputable def mapComp {a b c : 𝓑} (f : a ⟶ b) (g : b ⟶ c) :
    (K.prelaxFunctor hV ψ).map f ≫ (K.prelaxFunctor hV ψ).map g ≅
      (K.prelaxFunctor hV ψ).map (f ≫ g) :=
  triangleIso hV ψ (K.isComposite_comp f g)

/-- The comparisons of composites are natural. -/
theorem mapComp_naturality {a b c : 𝓑} {f f' : a ⟶ b} {g g' : b ⟶ c} (η : f ⟶ f')
    (θ : g ⟶ g') :
    ((K.prelaxFunctor hV ψ).map₂ η ▷ (K.prelaxFunctor hV ψ).map g ≫
        (K.prelaxFunctor hV ψ).map f' ◁ (K.prelaxFunctor hV ψ).map₂ θ) ≫
        (K.mapComp hV ψ f' g').hom =
      (K.mapComp hV ψ f g).hom ≫ (K.prelaxFunctor hV ψ).map₂ (η ▷ g ≫ f' ◁ θ) := by
  obtain ⟨ω, h₂, h₀, h₁⟩ := K.exists_whisker η θ
  exact triangleIso_naturality hV ψ (K.isComposite_comp f g) (K.isComposite_comp f' g') ω
    h₂ h₀ h₁

/-- The comparisons of composites are compatible with the associators. -/
theorem mapComp_assoc {a b c d : 𝓑} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (K.mapComp hV ψ f g).hom ▷ (K.prelaxFunctor hV ψ).map h ≫ (K.mapComp hV ψ (f ≫ g) h).hom =
      (α_ _ _ _).hom ≫ (K.prelaxFunctor hV ψ).map f ◁ (K.mapComp hV ψ g h).hom ≫
        (K.mapComp hV ψ f (g ≫ h)).hom ≫ (K.prelaxFunctor hV ψ).map₂ (α_ f g h).inv := by
  obtain ⟨σ, e₃, e₀, e₁, ω, h₂, h₀, h₁⟩ := K.exists_associator f g h
  have hσ : IsComposite (K.map f) (K.map (g ≫ h)) (K.map ((f ≫ g) ≫ h)) (face 2 σ) :=
    ⟨(face_face (SimplexCategory.δ_comp_δ_self (i := 2)) σ).trans
        ((congrArg (face 2) e₃).trans (K.isComposite_comp f g).1),
      (face_face (SimplexCategory.δ_comp_δ (i := 0) (j := 1) (by decide)) σ).trans
        ((congrArg (face 1) e₀).trans (K.isComposite_comp g h).2.2),
      (face_face (SimplexCategory.δ_comp_δ_self (i := 1)).symm σ).trans
        ((congrArg (face 1) e₁).trans (K.isComposite_comp (f ≫ g) h).2.2)⟩
  have key := triangleIso_naturality hV ψ (K.isComposite_comp f (g ≫ h)) hσ ω h₂ h₀ h₁
  have hl : (K.prelaxFunctor hV ψ).map₂ (𝟙 f) ▷ (K.prelaxFunctor hV ψ).map (g ≫ h) ≫
      (K.prelaxFunctor hV ψ).map f ◁ (K.prelaxFunctor hV ψ).map₂ (𝟙 (g ≫ h)) = 𝟙 _ := by
    rw [PrelaxFunctor.map₂_id, PrelaxFunctor.map₂_id, id_whiskerRight, whiskerLeft_id,
      Category.comp_id]
  have key' := (Category.id_comp _).symm.trans ((congrArg (· ≫ _) hl).symm.trans key)
  refine (triangleIso_assoc hV ψ (K.isComposite_comp f g) (K.isComposite_comp g h)
    (K.isComposite_comp (f ≫ g) h) hσ σ e₃ e₀ e₁ rfl).trans ?_
  exact congrArg (fun q => (α_ ((K.prelaxFunctor hV ψ).map f) ((K.prelaxFunctor hV ψ).map g)
    ((K.prelaxFunctor hV ψ).map h)).hom ≫
      (K.prelaxFunctor hV ψ).map f ◁ (K.mapComp hV ψ g h).hom ≫ q) key'

/-- **Strict cells are labelled by a pseudofunctor.** Along a map `ψ` to a fold Segal space the
strict cells that a bicategory labels are the values of a pseudofunctor to its homotopy 2-category
when the images of identity 1-morphisms are isomorphic to identities. -/
theorem exists_pseudofunctor
    (h : ∀ a, Nonempty (strictOne hV ψ (K.map (𝟙 a)) ≅ 𝟙 (strictObj hV ψ (K.obj a)))) :
    ∃ F : 𝓑 ⥤ᵖ HomotopyBicategory V hV, F.toPrelaxFunctorStruct = K.struct hV ψ := by
  refine ((K.prelaxFunctor hV ψ).exists_pseudofunctor
    (fun f g => (K.mapComp hV ψ f g).symm) (fun {a b c} f {g h} η => ?_)
    (fun {a b c} {f g} η h => ?_) (fun {a b c d} f g h => ?_) h).imp
      fun F hF => congrArg PrelaxFunctor.toPrelaxFunctorStruct hF
  · have key := K.mapComp_naturality hV ψ (𝟙 f) η
    simp only [PrelaxFunctor.map₂_id, id_whiskerRight, Category.id_comp] at key
    simp [key]
  · have key := K.mapComp_naturality hV ψ η (𝟙 h)
    simp only [PrelaxFunctor.map₂_id, whiskerLeft_id, Category.comp_id] at key
    simp [key]
  · have key := K.mapComp_assoc hV ψ f g h
    rw [← cancel_mono ((K.prelaxFunctor hV ψ).map₂ (α_ f g h).inv), ← PrelaxFunctor.map₂_comp,
      Iso.hom_inv_id, PrelaxFunctor.map₂_id]
    simp [← key]

variable {H : MultiSimplicialSpace.{v} 2} (K : StrictLabels (n := 0) 𝓑 H)
  {V : NUpleSimplicialSpace.{v} 2} (hV : IsNFoldSegal V) (ψ : H ⟶ V)

/-- An identity 1-morphism that labels an arrow equivalent to an identity labels a 1-morphism
isomorphic to an identity. -/
theorem nonempty_strictOne_iso {a : 𝓑}
    (h : IsEquivalentObj (V.homSpace (objMap ψ (K.obj a)) (objMap ψ (K.obj a)))
      (objMap (m := 0 + 1) (homToMap ψ _ _) (K.map (𝟙 a))) (V.idHom (objMap ψ (K.obj a)))) :
    Nonempty (strictOne (n := 0) hV ψ (K.map (𝟙 a)) ≅ 𝟙 (strictObj (n := 0) hV ψ (K.obj a))) := by
  have key := StatementNotions.HomotopyBicategory.nonempty_homMk_iso (hW := hV)
    (strictObj (n := 0) hV ψ (K.obj a)) (strictObj (n := 0) hV ψ (K.obj a)) (Quot.sound h)
  have e : 𝟙 (strictObj (n := 0) hV ψ (K.obj a)) =
      HomotopyBicategory.homMk (n := 0) (V.idHom (objMap ψ (K.obj a))) := by
    rw [← HomotopyBicategory.arrow_id (n := 0)]
    rfl
  rw [e]
  with_reducible_and_instances exact key

/-- Along a map `ψ` to a 2-fold Segal space the strict cells of a double simplicial space that a
bicategory labels are the values of a pseudofunctor to the homotopy 2-category when the images of
identity 1-morphisms are equivalent to identities. -/
theorem isPseudofunctor
    (h : ∀ a, IsEquivalentObj (V.homSpace (objMap ψ (K.obj a)) (objMap ψ (K.obj a)))
      (objMap (m := 0 + 1) (homToMap ψ _ _) (K.map (𝟙 a)))
        (V.idHom (objMap ψ (K.obj a)))) :
    IsPseudofunctor hV (fun a => objMap ψ (K.obj a))
      (fun f => objMap (m := 0 + 1) (homToMap ψ _ _) (K.map f))
      (fun η => objMap (homToMap (homToMap ψ _ _) _ _) (K.map₂ η)) := by
  have h' := fun a => K.nonempty_strictOne_iso hV ψ (h a)
  unfold IsPseudofunctor labels
  with_reducible_and_instances exact K.exists_pseudofunctor (n := 0) hV ψ h'

end StrictLabels

end Supplements.CoherentPresentation
