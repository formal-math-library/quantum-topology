import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.Squares
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.Triangles
import Canon.Lemmas.Bicategory.HomomorphismUnitTwist

/-!
# Hexagons over an object

A hexagon is an invertible 2-morphism between two composites of three 1-morphisms. We read its
modification law, its images under pseudofunctors and its naturality in terms of triangles over an
object. The two ways around a hexagon are compared by `hexTurn`.

## Main results

* `FurtherProofs.EmergentFermions.respects_of_squareComm_hexagon`: the modification law.
* `FurtherProofs.EmergentFermions.respects_tensorIso33`: the tensor of two hexagons.
* `FurtherProofs.EmergentFermions.respects_lNat_hexagon`: naturality of the left unitor.
-/

universe w w₁ v v₁ u u₁

open CategoryTheory Bicategory HigherFusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

open Checks.MonoidalBicategory

section Turn

variable {B : Type u} [Bicategory.{w, v} B] {a b c d b' c' e : B} {x₁ : a ⟶ b} {x₂ : b ⟶ c}
  {x₃ : c ⟶ d} {y₁ : a ⟶ b'} {y₂ : b' ⟶ c'} {y₃ : c' ⟶ d}

/-- A 1-morphism followed by the two paths of a hexagon. -/
def hexTurn (u : e ⟶ a) (θ : x₁ ≫ x₂ ≫ x₃ ≅ y₁ ≫ y₂ ≫ y₃) :
    ((u ≫ x₁) ≫ x₂) ≫ x₃ ≅ ((u ≫ y₁) ≫ y₂) ≫ y₃ :=
  α_ (u ≫ x₁) x₂ x₃ ≪≫ α_ u x₁ (x₂ ≫ x₃) ≪≫ whiskerLeftIso u θ ≪≫
    (α_ u y₁ (y₂ ≫ y₃)).symm ≪≫ (α_ (u ≫ y₁) y₂ y₃).symm

/-- A triangle followed by the two paths of a hexagon. -/
theorem carries_hexTurn {s t : B} {f : s ⟶ t} {p : s ⟶ a} {q : t ⟶ a} (φ : f ≫ q ≅ p)
    (θ : x₁ ≫ x₂ ≫ x₃ ≅ y₁ ≫ y₂ ≫ y₃) :
    Carries (triPost (triPost (triPost φ x₁) x₂) x₃) (triPost (triPost (triPost φ y₁) y₂) y₃)
      (hexTurn q θ) (hexTurn p θ) := by
  simp only [Carries, triPost, hexTurn, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom]
  calc
    _ = 𝟙 _ ⊗≫ ((f ≫ q) ◁ θ.hom ≫ φ.hom ▷ (y₁ ≫ y₂ ≫ y₃)) ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by
      rw [whisker_exchange]
      bicategory

variable {a₁ b₁ c₁ d₁ b₁' c₁' : B} {z₁ : a₁ ⟶ b₁} {z₂ : b₁ ⟶ c₁} {z₃ : c₁ ⟶ d₁} {w₁ : a₁ ⟶ b₁'}
  {w₂ : b₁' ⟶ c₁'} {w₃ : c₁' ⟶ d₁} {σ : x₁ ≫ x₂ ≫ x₃ ≅ y₁ ≫ y₂ ≫ y₃}
  {τ : z₁ ≫ z₂ ≫ z₃ ≅ w₁ ≫ w₂ ≫ w₃}

/-- The modification law of a hexagon, in terms of triangles. -/
theorem respects_of_squareComm_hexagon {u₁ : a ⟶ a₁} {u₂ : b ⟶ b₁} {u₃ : c ⟶ c₁} {u₄ : d ⟶ d₁}
    {v₂ : b' ⟶ b₁'} {v₃ : c' ⟶ c₁'} {s₁ : u₁ ≫ z₁ ≅ x₁ ≫ u₂} {s₂ : u₂ ≫ z₂ ≅ x₂ ≫ u₃}
    {s₃ : u₃ ≫ z₃ ≅ x₃ ≫ u₄} {t₁ : u₁ ≫ w₁ ≅ y₁ ≫ v₂} {t₂ : v₂ ≫ w₂ ≅ y₂ ≫ v₃}
    {t₃ : v₃ ≫ w₃ ≅ y₃ ≫ u₄}
    (h : SquareComm (pasteNat s₁ (pasteNat s₂ s₃)) (pasteNat t₁ (pasteNat t₂ t₃)) σ.hom τ.hom) :
    Respects
      (triComp (triPost (triPost s₁.symm z₂) z₃) (triComp (triPost s₂.symm z₃) s₃.symm))
      (triComp (triPost (triPost t₁.symm w₂) w₃ ≪≫ hexTurn u₁ τ.symm)
        (triComp (triPost t₂.symm w₃) t₃.symm)) σ.hom := by
  have h' : σ.hom ▷ u₄ ≫ (pasteNat t₁ (pasteNat t₂ t₃)).inv ≫ u₁ ◁ τ.inv =
      (pasteNat s₁ (pasteNat s₂ s₃)).inv := by
    unfold SquareComm at h
    rw [← cancel_epi (pasteNat s₁ (pasteNat s₂ s₃)).hom, ← reassoc_of% h]
    simp
  unfold Respects
  calc
    _ = (σ.hom ▷ u₄ ≫ (pasteNat t₁ (pasteNat t₂ t₃)).inv ≫ u₁ ◁ τ.inv) ⊗≫ 𝟙 _ := by
      simp only [triComp, triPost, hexTurn, pasteNat, Iso.trans_hom, Iso.symm_hom,
        whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv,
        whiskerRightIso_inv]
      bicategory
    _ = _ := by
      rw [h']
      simp only [triComp, triPost, pasteNat, Iso.trans_hom, Iso.symm_hom,
        whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_inv, Iso.symm_inv, whiskerLeftIso_inv,
        whiskerRightIso_inv]
      bicategory

end Turn

section Image

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {D : Type u} [Bicategory.{w, v} D] (F : B ⥤ᵖ D)
  {a b c d b' c' t : B} {x₁ : a ⟶ b} {x₂ : b ⟶ c} {x₃ : c ⟶ d} {y₁ : a ⟶ b'} {y₂ : b' ⟶ c'}
  {y₃ : c' ⟶ d}

/-- The image of a hexagon. -/
def mapHex (θ : x₁ ≫ x₂ ≫ x₃ ≅ y₁ ≫ y₂ ≫ y₃) :
    F.map x₁ ≫ F.map x₂ ≫ F.map x₃ ≅ F.map y₁ ≫ F.map y₂ ≫ F.map y₃ :=
  whiskerLeftIso (F.map x₁) (F.mapComp x₂ x₃).symm ≪≫ (F.mapComp x₁ (x₂ ≫ x₃)).symm ≪≫
    F.map₂Iso θ ≪≫ F.mapComp y₁ (y₂ ≫ y₃) ≪≫ whiskerLeftIso (F.map y₁) (F.mapComp y₂ y₃)

variable {F}

/-- The image of a hexagon respects the images of triangles if the hexagon respects the
triangles. -/
theorem respects_mapHex {θ : x₁ ≫ x₂ ≫ x₃ ≅ y₁ ≫ y₂ ≫ y₃} {p₁ : a ⟶ t} {p₂ : b ⟶ t} {p₃ : c ⟶ t}
    {p₄ : d ⟶ t} {q₂ : b' ⟶ t} {q₃ : c' ⟶ t} {φ₁ : x₁ ≫ p₂ ≅ p₁} {φ₂ : x₂ ≫ p₃ ≅ p₂}
    {φ₃ : x₃ ≫ p₄ ≅ p₃} {ψ₁ : y₁ ≫ q₂ ≅ p₁} {ψ₂ : y₂ ≫ q₃ ≅ q₂} {ψ₃ : y₃ ≫ p₄ ≅ q₃}
    (h : Respects (triComp φ₁ (triComp φ₂ φ₃)) (triComp ψ₁ (triComp ψ₂ ψ₃)) θ.hom) :
    Respects (triComp (mapTri F φ₁) (triComp (mapTri F φ₂) (mapTri F φ₃)))
      (triComp (mapTri F ψ₁) (triComp (mapTri F ψ₂) (mapTri F ψ₃))) (mapHex F θ).hom := by
  have h₁ := (mapTri_triComp F φ₁ (triComp φ₂ φ₃)).comp
    ((mapTri_triComp F φ₂ φ₃).whiskerLeft (mapTri F φ₁))
  have h₂ := (mapTri_triComp F ψ₁ (triComp ψ₂ ψ₃)).comp
    ((mapTri_triComp F ψ₂ ψ₃).whiskerLeft (mapTri F ψ₁))
  refine Respects.of_comp_left h₁ ?_
  have e : ((F.mapComp x₁ (x₂ ≫ x₃)).hom ≫ F.map x₁ ◁ (F.mapComp x₂ x₃).hom) ≫ (mapHex F θ).hom =
      F.map₂ θ.hom ≫ (F.mapComp y₁ (y₂ ≫ y₃)).hom ≫ F.map y₁ ◁ (F.mapComp y₂ y₃).hom := by
    simp [mapHex]
  rw [e]
  exact h.map.comp h₂

end Image

section Image

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {D : Type u} [Bicategory.{w, v} D] {F G : B ⥤ᵖ D}
  (η : F ⟶ G) {a b c d b' c' t : B} {x₁ : a ⟶ b} {x₂ : b ⟶ c} {x₃ : c ⟶ d} {y₁ : a ⟶ b'}
  {y₂ : b' ⟶ c'} {y₃ : c' ⟶ d}

/-- The naturality squares of a transformation respect the images of a hexagon. -/
theorem legsComm_mapHex (θ : x₁ ≫ x₂ ≫ x₃ ≅ y₁ ≫ y₂ ≫ y₃) :
    LegsComm (sqVPaste (η.naturality x₁) (sqVPaste (η.naturality x₂) (η.naturality x₃)))
      (sqVPaste (η.naturality y₁) (sqVPaste (η.naturality y₂) (η.naturality y₃)))
      (mapHex F θ).hom (mapHex G θ).hom := by
  have h {b c : B} (x₁ : a ⟶ b) (x₂ : b ⟶ c) (x₃ : c ⟶ d) :
      LegsComm (sqVPaste (η.naturality x₁) (sqVPaste (η.naturality x₂) (η.naturality x₃)))
        (η.naturality (x₁ ≫ x₂ ≫ x₃))
        (whiskerLeftIso (F.map x₁) (F.mapComp x₂ x₃).symm ≪≫ (F.mapComp x₁ (x₂ ≫ x₃)).symm).hom
        (whiskerLeftIso (G.map x₁) (G.mapComp x₂ x₃).symm ≪≫
          (G.mapComp x₁ (x₂ ≫ x₃)).symm).hom := by
    have := ((LegsComm.refl (η.naturality x₁)).sqVPaste (η.naturality_sqVPaste x₂ x₃)).comp
      (η.naturality_sqVPaste x₁ (x₂ ≫ x₃))
    simpa using this
  have := ((h x₁ x₂ x₃).comp (η.naturality_naturality θ.hom)).comp ((h y₁ y₂ y₃).inv _ _)
  simpa [mapHex] using this

variable (F) in
/-- The image of a hexagon, between the comparisons of its two paths. -/
theorem mapHex_eq (θ : x₁ ≫ x₂ ≫ x₃ ≅ y₁ ≫ y₂ ≫ y₃) :
    mapHex F θ = (F.mapComp₃ x₁ x₂ x₃).symm ≪≫ F.map₂Iso θ ≪≫ F.mapComp₃ y₁ y₂ y₃ := by
  ext
  simp [mapHex, Pseudofunctor.mapComp₃]

end Image

variable {M : Type u} [Bicategory.{w, v} M] {S : TensorAssociator M} {U : TensorUnit S}
  {a b c d b' c' t : M} {x₁ : a ⟶ b} {x₂ : b ⟶ c} {x₃ : c ⟶ d} {y₁ : a ⟶ b'} {y₂ : b' ⟶ c'}
  {y₃ : c' ⟶ d}

variable (S) in
/-- The tensor of two hexagons respects the tensors of their triangles. -/
theorem respects_tensorIso33 {p₁ : a ⟶ t} {p₂ : b ⟶ t} {p₃ : c ⟶ t} {p₄ : d ⟶ t} {q₂ : b' ⟶ t}
    {q₃ : c' ⟶ t} {φ₁ : x₁ ≫ p₂ ≅ p₁} {φ₂ : x₂ ≫ p₃ ≅ p₂} {φ₃ : x₃ ≫ p₄ ≅ p₃} {ψ₁ : y₁ ≫ q₂ ≅ p₁}
    {ψ₂ : y₂ ≫ q₃ ≅ q₂} {ψ₃ : y₃ ≫ p₄ ≅ q₃} {θ : x₁ ≫ x₂ ≫ x₃ ≅ y₁ ≫ y₂ ≫ y₃}
    {e f g k f' g' s : M} {z₁ : e ⟶ f} {z₂ : f ⟶ g} {z₃ : g ⟶ k} {w₁ : e ⟶ f'} {w₂ : f' ⟶ g'}
    {w₃ : g' ⟶ k} {r₁ : e ⟶ s} {r₂ : f ⟶ s} {r₃ : g ⟶ s} {r₄ : k ⟶ s} {s₂ : f' ⟶ s} {s₃ : g' ⟶ s}
    {φ₁' : z₁ ≫ r₂ ≅ r₁} {φ₂' : z₂ ≫ r₃ ≅ r₂} {φ₃' : z₃ ≫ r₄ ≅ r₃} {ψ₁' : w₁ ≫ s₂ ≅ r₁}
    {ψ₂' : w₂ ≫ s₃ ≅ s₂} {ψ₃' : w₃ ≫ r₄ ≅ s₃} {θ' : z₁ ≫ z₂ ≫ z₃ ≅ w₁ ≫ w₂ ≫ w₃}
    (h : Respects (triComp φ₁ (triComp φ₂ φ₃)) (triComp ψ₁ (triComp ψ₂ ψ₃)) θ.hom)
    (h' : Respects (triComp φ₁' (triComp φ₂' φ₃')) (triComp ψ₁' (triComp ψ₂' ψ₃')) θ'.hom) :
    Respects (triComp (tensorTri S φ₁ φ₁') (triComp (tensorTri S φ₂ φ₂') (tensorTri S φ₃ φ₃')))
      (triComp (tensorTri S ψ₁ ψ₁') (triComp (tensorTri S ψ₂ ψ₂') (tensorTri S ψ₃ ψ₃')))
      (S.tensorIso33 θ θ').hom := by
  have H := respects_prod h h'
  simp only [← triComp_prod] at H
  exact respects_mapHex (F := S.tensor) H

/-- The comparison of three 1-morphisms tensored with `X`. -/
theorem mapComp₃_tensorLeftBy (X : M) (x₁ : a ⟶ b) (x₂ : b ⟶ c) (x₃ : c ⟶ d) :
    ((tensorLeftBy S X).mapComp₃ x₁ x₂ x₃).symm =
      (whiskerLeftIso _ (tensorator S.tensor (𝟙 X) (𝟙 X) x₂ x₃) ≪≫
        tensorator S.tensor (𝟙 X) _ x₁ _) ≪≫
          S.tensorHomIso (whiskerLeftIso (𝟙 X) (λ_ (𝟙 X)) ≪≫ λ_ (𝟙 X)) (Iso.refl _) := by
  have h {a b c : M} (f : a ⟶ b) (g : b ⟶ c) : ((tensorLeftBy S X).mapComp f g).symm =
      tensorator S.tensor (𝟙 X) (𝟙 X) f g ≪≫ S.tensorHomIso (λ_ (𝟙 X)) (Iso.refl _) := by
    refine Eq.trans ?_ (mapTri_tensorLeftBy (Iso.refl (f ≫ g)))
    ext
    exact ((congrArg _ ((tensorLeftBy S X).map₂_id _)).trans (Category.comp_id _)).symm
  have h' : S.tensorHom (𝟙 X) x₁ ◁ (S.tensorHomIso (λ_ (𝟙 X)) (Iso.refl (x₂ ≫ x₃))).hom ≫
      (tensorator S.tensor (𝟙 X) (𝟙 X) x₁ (x₂ ≫ x₃)).hom =
      (tensorator S.tensor (𝟙 X) (𝟙 X ≫ 𝟙 X) x₁ (x₂ ≫ x₃)).hom ≫
        (S.tensorHomIso (whiskerLeftIso (𝟙 X) (λ_ (𝟙 X))) (Iso.refl (x₁ ≫ x₂ ≫ x₃))).hom := by
    have := S.tensor.map₂_whisker_left (𝟙 X ×ₘ x₁)
      ((λ_ (𝟙 X)).hom ×ₘ 𝟙 (x₂ ≫ x₃) : (𝟙 X ≫ 𝟙 X) ×ₘ (x₂ ≫ x₃) ⟶ 𝟙 X ×ₘ (x₂ ≫ x₃))
    rw [← Iso.inv_comp_eq] at this
    exact this.symm.trans (congrArg (fun t => (tensorator S.tensor _ _ _ _).hom ≫ S.tensor.map₂ t)
      (Prod.ext rfl (Bicategory.whiskerLeft_id _ _)))
  ext
  change _ ◁ ((tensorLeftBy S X).mapComp x₂ x₃).symm.hom ≫
    ((tensorLeftBy S X).mapComp x₁ (x₂ ≫ x₃)).symm.hom = _
  rw [h, h]
  change S.tensorHom (𝟙 X) x₁ ◁ ((tensorator S.tensor (𝟙 X) (𝟙 X) x₂ x₃).hom ≫
    (S.tensorHomIso (λ_ (𝟙 X)) (Iso.refl (x₂ ≫ x₃))).hom) ≫
      (tensorator S.tensor (𝟙 X) (𝟙 X) x₁ (x₂ ≫ x₃)).hom ≫
        (S.tensorHomIso (λ_ (𝟙 X)) (Iso.refl (x₁ ≫ x₂ ≫ x₃))).hom = _
  rw [Bicategory.whiskerLeft_comp, Category.assoc, reassoc_of% h', ← Iso.trans_hom,
    ← tensorHomIso_trans, Iso.refl_trans]
  simp only [Iso.trans_hom, whiskerLeftIso_hom, Category.assoc]

/-- The image of a hexagon under `X ⊗ -`. -/
theorem mapHex_tensorLeftBy (X : M) (θ : x₁ ≫ x₂ ≫ x₃ ≅ y₁ ≫ y₂ ≫ y₃) :
    mapHex (tensorLeftBy S X) θ = S.tensorLeftIso3 X θ := by
  let κ : 𝟙 X ≫ 𝟙 X ≫ 𝟙 X ≅ 𝟙 X := whiskerLeftIso (𝟙 X) (λ_ (𝟙 X)) ≪≫ λ_ (𝟙 X)
  have h : S.tensorHomIso κ (Iso.refl _) ≪≫ S.tensorHomIso (Iso.refl (𝟙 X)) θ ≪≫
      (S.tensorHomIso κ (Iso.refl _)).symm = S.tensorHomIso (Iso.refl _) θ := by
    change _ ≪≫ _ ≪≫ S.tensorHomIso κ.symm (Iso.refl _).symm = _
    rw [← tensorHomIso_trans, ← tensorHomIso_trans, Iso.refl_trans, Iso.self_symm_id, Iso.refl_symm,
      Iso.trans_refl, Iso.refl_trans]
  rw [mapHex_eq, ← Iso.symm_symm_eq ((tensorLeftBy S X).mapComp₃ y₁ y₂ y₃), mapComp₃_tensorLeftBy,
    mapComp₃_tensorLeftBy]
  have e {C : Type v} [Category.{w} C] {p q r s p' q' r' s' : C} (A : p ≅ q) (B : q ≅ r) (K : r ≅ s)
    (θ : s ≅ s') (A' : p' ≅ q') (B' : q' ≅ r') (K' : r' ≅ s') (θ' : r ≅ r')
    (h : K ≪≫ θ ≪≫ K'.symm = θ') :
    ((A ≪≫ B) ≪≫ K) ≪≫ θ ≪≫ ((A' ≪≫ B') ≪≫ K').symm = A ≪≫ B ≪≫ θ' ≪≫ B'.symm ≪≫ A'.symm := by
    subst h
    ext
    simp
  exact e _ _ _ _ _ _ _ _ h


/-- The left unitor is natural at a hexagon. -/
theorem respects_lNat_hexagon (θ : x₁ ≫ x₂ ≫ x₃ ≅ y₁ ≫ y₂ ≫ y₃) :
    Respects
      (triComp (triPost (triPost (U.lNat x₁) x₂) x₃ ≪≫ hexTurn (U.lApp a) θ)
        (triComp (triPost (U.lNat x₂) x₃) (U.lNat x₃)))
      (triComp (triPost (triPost (U.lNat y₁) y₂) y₃) (triComp (triPost (U.lNat y₂) y₃) (U.lNat y₃)))
      (S.tensorLeftIso3 U.unit θ).hom := by
  have h := legsComm_mapHex U.leftUnitor.hom θ
  have e : mapHex (Pseudofunctor.id M) θ = θ := by
    ext
    change x₁ ◁ 𝟙 (x₂ ≫ x₃) ≫ 𝟙 _ ≫ θ.hom ≫ 𝟙 _ ≫ y₁ ◁ 𝟙 (y₂ ≫ y₃) = θ.hom
    simp
  rw [mapHex_tensorLeftBy, e] at h
  have h' : (S.tensorLeftIso3 U.unit θ).hom ▷ U.lApp d ≫
      (sqVPaste (U.lNat y₁) (sqVPaste (U.lNat y₂) (U.lNat y₃))).hom =
      (sqVPaste (U.lNat x₁) (sqVPaste (U.lNat x₂) (U.lNat x₃))).hom ≫ U.lApp a ◁ θ.hom := h
  unfold Respects
  calc
    _ = ((S.tensorLeftIso3 U.unit θ).hom ▷ U.lApp d ≫
      (sqVPaste (U.lNat y₁) (sqVPaste (U.lNat y₂) (U.lNat y₃))).hom) ⊗≫ 𝟙 _ := by
      simp only [triComp, triPost, sqVPaste, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
        whiskerRightIso_hom]
      bicategory
    _ = _ := by
      rw [h']
      simp only [triComp, triPost, hexTurn, sqVPaste, Iso.trans_hom, Iso.symm_hom,
        whiskerLeftIso_hom, whiskerRightIso_hom]
      bicategory

end FurtherProofs.EmergentFermions

end
