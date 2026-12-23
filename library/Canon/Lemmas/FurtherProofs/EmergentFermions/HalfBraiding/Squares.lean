import Canon.Lemmas.Bicategory.MonoidalTransformationUnit
import Canon.Lemmas.Checks.MonoidalBicategory.UnitRedundancy.Natural
import Canon.Lemmas.HigherFusion.FusionTwo.HalfBraidingNatural.Basic

/-!
# The two ways past a tensor product

A transformation `h` from `a ⊗ -` to `- ⊗ a` moves `a` past `x ⊗ y` at once or in two steps. Both
ways are natural in `x` and `y`: they are transformations `braidOnce h` and `braidTwice h` of
pseudofunctors of two variables, and the monoidality cells of a half-braiding are the components of
a modification between them.

## Main definitions

* `FurtherProofs.EmergentFermions.transOfSquares`: a transformation from its squares.
* `FurtherProofs.EmergentFermions.braidOnce`, `FurtherProofs.EmergentFermions.braidTwice`.
-/

universe w w₁ v v₁ u u₁

open CategoryTheory Bicategory HigherFusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

open Checks.MonoidalBicategory

section Squares

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {D : Type u} [Bicategory.{w, v} D]
  {F G : B ⥤ᵖ D}

/-- A strong transformation from squares that respect 2-morphisms and composites. -/
def transOfSquares (app : ∀ X, F.obj X ⟶ G.obj X)
    (n : ∀ {X Y : B} (f : X ⟶ Y), F.map f ≫ app Y ≅ app X ≫ G.map f)
    (h₂ : ∀ {X Y : B} {f g : X ⟶ Y} (η : f ⟶ g), LegsComm (n f) (n g) (F.map₂ η) (G.map₂ η))
    (h₁ : ∀ {X Y Z : B} (f : X ⟶ Y) (g : Y ⟶ Z), LegsComm (sqVPaste (n f) (n g)) (n (f ≫ g))
      (F.mapComp f g).inv (G.mapComp f g).inv) : F ⟶ G where
  app := app
  naturality := n
  naturality_naturality := h₂
  naturality_id X := by
    have h := (h₁ (𝟙 X) (𝟙 X)).comp (h₂ (λ_ (𝟙 X)).hom)
    unfold LegsComm at h
    rw [← cancel_mono (ρ_ (app X)).hom]
    refine eq_of_whiskerRight (ρ_ _ ≪≫ G.mapId X) ?_
    rw [← cancel_epi ((α_ _ _ _).hom ≫ F.map (𝟙 X) ◁ (n (𝟙 X)).hom ≫ (α_ _ _ _).inv)]
    simp only [F.map₂_left_unitor, G.map₂_left_unitor, Iso.inv_hom_id_assoc] at h
    refine Eq.trans ?_ (h.symm.trans ?_)
    · simp [sqVPaste]
    · simp only [comp_whiskerRight, leftUnitor_whiskerRight, Category.assoc]
      rw [← leftUnitor_naturality, associator_naturality_left_assoc, ← whisker_exchange_assoc,
        ← associator_inv_naturality_left_assoc]
      simp
  naturality_comp f g := by
    have h := (h₁ f g).inv (F.mapComp f g).symm (G.mapComp f g).symm
    unfold LegsComm at h
    simp only [Iso.symm_inv] at h
    rw [← h]
    simp [sqVPaste]

/-- The naturality squares of a strong transformation respect the images of a triangle. -/
theorem legsComm_mapTri (η : F ⟶ G) {X Y Z : B} {f : X ⟶ Y} {g : Y ⟶ Z} {p : X ⟶ Z}
    (θ : f ≫ g ≅ p) :
    LegsComm (sqVPaste (η.naturality f) (η.naturality g)) (η.naturality p) (mapTri F θ).hom
      (mapTri G θ).hom := by
  have h : LegsComm (sqVPaste (η.naturality f) (η.naturality g)) (η.naturality (f ≫ g))
      (F.mapComp f g).inv (G.mapComp f g).inv := η.naturality_sqVPaste f g
  exact h.comp (η.naturality_naturality θ.hom)

/-- Squares pasted along legs respect triangles if their factors do. -/
theorem legsComm_pasteNat_tri {a₀ a₁ a₂ b₀ b₁ b₂ c₀ c₁ c₂ : D} {u₀ : a₀ ⟶ b₀} {u₁ : a₁ ⟶ b₁}
    {u₂ : a₂ ⟶ b₂} {v₀ : b₀ ⟶ c₀} {v₁ : b₁ ⟶ c₁} {v₂ : b₂ ⟶ c₂} {x₁ : a₀ ⟶ a₁} {x₂ : a₁ ⟶ a₂}
    {y₁ : b₀ ⟶ b₁} {y₂ : b₁ ⟶ b₂} {z₁ : c₀ ⟶ c₁} {z₂ : c₁ ⟶ c₂} {p₀ : a₀ ⟶ c₀} {p₁ : a₁ ⟶ c₁}
    {p₂ : a₂ ⟶ c₂} {σ₁ : u₀ ≫ y₁ ≅ x₁ ≫ u₁} {σ₂ : u₁ ≫ y₂ ≅ x₂ ≫ u₂} {τ₁ : v₀ ≫ z₁ ≅ y₁ ≫ v₁}
    {τ₂ : v₁ ≫ z₂ ≅ y₂ ≫ v₂} {υ₁ : p₀ ≫ z₁ ≅ x₁ ≫ p₁} {υ₂ : p₁ ≫ z₂ ≅ x₂ ≫ p₂}
    {θ₀ : u₀ ≫ v₀ ⟶ p₀} {θ₁ : u₁ ≫ v₁ ⟶ p₁} {θ₂ : u₂ ≫ v₂ ⟶ p₂}
    (h : LegsComm (sqVPaste σ₁ τ₁) υ₁ θ₀ θ₁) (h' : LegsComm (sqVPaste σ₂ τ₂) υ₂ θ₁ θ₂) :
    LegsComm (sqVPaste (pasteNat σ₁ σ₂) (pasteNat τ₁ τ₂)) (pasteNat υ₁ υ₂) θ₀ θ₂ := by
  rw [← pasteNat_sqVPaste]
  exact h.pasteNat h'

end Squares

variable {M : Type u} [Bicategory.{w, v} M] {S : TensorAssociator M} {a : M}

/-- A triangle under `a ⊗ -` is its tensor with the unit triangle of `a`. -/
theorem mapTri_tensorLeftBy {x y z : M} {f : x ⟶ y} {g : y ⟶ z} {p : x ⟶ z} (θ : f ≫ g ≅ p) :
    mapTri (tensorLeftBy S a) θ = tensorTri S (λ_ (𝟙 a)) θ := by
  ext
  change ((S.tensor.mapComp (𝟙 a ×ₘ f) (𝟙 a ×ₘ g)).inv ≫
    S.tensor.map₂ ((ρ_ (𝟙 a)).hom ×ₘ 𝟙 (f ≫ g))) ≫ S.tensor.map₂ (𝟙 (𝟙 a) ×ₘ θ.hom) = _
  rw [Category.assoc, ← PrelaxFunctor.map₂_comp]
  refine congrArg (fun t => _ ≫ S.tensor.map₂ t) (Prod.ext ?_ (Category.id_comp _))
  exact (Category.comp_id _).trans unitors_equal.symm

/-- A triangle under `- ⊗ a` is its tensor with the unit triangle of `a`. -/
theorem mapTri_tensorRightBy {x y z : M} {f : x ⟶ y} {g : y ⟶ z} {p : x ⟶ z} (θ : f ≫ g ≅ p) :
    mapTri (tensorRightBy S a) θ = tensorTri S θ (λ_ (𝟙 a)) := by
  ext
  change ((S.tensor.mapComp (f ×ₘ 𝟙 a) (g ×ₘ 𝟙 a)).inv ≫
    S.tensor.map₂ (𝟙 (f ≫ g) ×ₘ (λ_ (𝟙 a)).hom)) ≫ S.tensor.map₂ (θ.hom ×ₘ 𝟙 (𝟙 a)) = _
  rw [Category.assoc, ← PrelaxFunctor.map₂_comp]
  exact congrArg (fun t => _ ≫ S.tensor.map₂ t)
    (Prod.ext (Category.id_comp _) (Category.comp_id _))

/-- The naturality squares of the associator respect the tensor of three triangles. -/
theorem legsComm_assocNat_tri {X Y Z X₁ Y₁ Z₁ X₂ Y₂ Z₂ : M} {f : X ⟶ X₁} {q : X₁ ⟶ X₂}
    {p : X ⟶ X₂} {f' : Y ⟶ Y₁} {q' : Y₁ ⟶ Y₂} {p' : Y ⟶ Y₂} {f'' : Z ⟶ Z₁} {q'' : Z₁ ⟶ Z₂}
    {p'' : Z ⟶ Z₂} (θ : f ≫ q ≅ p) (θ' : f' ≫ q' ≅ p') (θ'' : f'' ≫ q'' ≅ p'') :
    LegsComm (sqVPaste (S.assocNat f f' f'') (S.assocNat q q' q'')) (S.assocNat p p' p'')
      (tensorTri S (tensorTri S θ θ') θ'').hom (tensorTri S θ (tensorTri S θ' θ'')).hom := by
  rw [← mapTri_tensorLeftAssoc, ← mapTri_tensorRightAssoc]
  exact legsComm_mapTri S.associator.hom (f := (f ×ₘ f') ×ₘ f'') (p := (p ×ₘ p') ×ₘ p'')
      (g := (q ×ₘ q') ×ₘ q'') (Iso.prod (Iso.prod θ θ') θ'')

/-- The tensor of squares that respect triangles respects their tensor. -/
theorem legsComm_tensorNat_tri {a b c a' b' c' d e k d' e' k' : M} {x : a ⟶ a'} {y : b ⟶ b'}
    {z : c ⟶ c'} {u : a ⟶ b} {u₁ : b ⟶ c} {u₂ : a ⟶ c} {v : a' ⟶ b'} {v₁ : b' ⟶ c'}
    {v₂ : a' ⟶ c'} {σ : u ≫ y ≅ x ≫ v} {σ₁ : u₁ ≫ z ≅ y ≫ v₁} {σ₂ : u₂ ≫ z ≅ x ≫ v₂}
    {θ : u ≫ u₁ ≅ u₂} {θ' : v ≫ v₁ ≅ v₂} {r : d ⟶ d'} {s : e ⟶ e'} {t : k ⟶ k'} {p : d ⟶ e}
    {p₁ : e ⟶ k} {p₂ : d ⟶ k} {q : d' ⟶ e'} {q₁ : e' ⟶ k'} {q₂ : d' ⟶ k'} {τ : p ≫ s ≅ r ≫ q}
    {τ₁ : p₁ ≫ t ≅ s ≫ q₁} {τ₂ : p₂ ≫ t ≅ r ≫ q₂} {φ : p ≫ p₁ ≅ p₂} {φ' : q ≫ q₁ ≅ q₂}
    (h : LegsComm (sqVPaste σ σ₁) σ₂ θ.hom θ'.hom) (h' : LegsComm (sqVPaste τ τ₁) τ₂ φ.hom φ'.hom) :
    LegsComm (sqVPaste (S.tensorNat σ τ) (S.tensorNat σ₁ τ₁)) (S.tensorNat σ₂ τ₂)
      (tensorTri S θ φ).hom (tensorTri S θ' φ').hom :=
  LegsComm.comp (S.tensorNat_sqVPaste σ σ₁ τ τ₁) (S.tensorNat_legs h h')

/-- Identity squares compose. -/
theorem legsComm_idNat_tri {B : Type u₁} [Bicategory.{w₁, v₁} B] {x y z : B} {f : x ⟶ y}
    {g : y ⟶ z} {p : x ⟶ z} (θ : f ≫ g ≅ p) :
    LegsComm (sqVPaste (idNat f) (idNat g)) (idNat p) θ.hom θ.hom := by
  simp [LegsComm, idNat, sqVPaste]

variable (S a) in
/-- The pseudofunctor with values `(a ⊗ x) ⊗ y`. -/
abbrev braidStart : M × M ⥤ᵖ M :=
  ((tensorLeftBy S a).prod (Pseudofunctor.id M)).comp S.tensor

variable (S a) in
/-- The pseudofunctor with values `x ⊗ (y ⊗ a)`. -/
abbrev braidEnd : M × M ⥤ᵖ M :=
  ((Pseudofunctor.id M).prod (tensorRightBy S a)).comp S.tensor

section Constraints

variable {x y x' y' x'' y'' : M} (f : x ⟶ x') (g : y ⟶ y') (f' : x' ⟶ x'') (g' : y' ⟶ y'')

/-- The composition constraint of `(a ⊗ x) ⊗ y` is a tensor of triangles. -/
theorem braidStart_mapComp_inv : ((braidStart S a).mapComp (f ×ₘ g) (f' ×ₘ g')).inv =
    (tensorTri S (tensorTri S (λ_ (𝟙 a)) (Iso.refl (f ≫ f'))) (Iso.refl (g ≫ g'))).hom := by
  rw [← mapTri_tensorLeftBy]
  change _ ≫ S.tensor.map₂ (_ ×ₘ _) = _ ≫ S.tensor.map₂ (_ ×ₘ _)
  refine congrArg (fun t => _ ≫ S.tensor.map₂ t) (Prod.ext ?_ rfl)
  change _ = _ ≫ (tensorLeftBy S a).map₂ (𝟙 _)
  rw [PrelaxFunctor.map₂_id]
  exact (Category.comp_id _).symm

/-- The composition constraint of `x ⊗ (y ⊗ a)` is a tensor of triangles. -/
theorem braidEnd_mapComp_inv : ((braidEnd S a).mapComp (f ×ₘ g) (f' ×ₘ g')).inv =
    (tensorTri S (Iso.refl (f ≫ f')) (tensorTri S (Iso.refl (g ≫ g')) (λ_ (𝟙 a)))).hom := by
  rw [← mapTri_tensorRightBy]
  change _ ≫ S.tensor.map₂ (_ ×ₘ _) = _ ≫ S.tensor.map₂ (_ ×ₘ _)
  refine congrArg (fun t => _ ≫ S.tensor.map₂ t) (Prod.ext rfl ?_)
  change _ = _ ≫ (tensorRightBy S a).map₂ (𝟙 _)
  rw [PrelaxFunctor.map₂_id]
  exact (Category.comp_id _).symm

end Constraints

variable (h : tensorLeftBy S a ⟶ tensorRightBy S a)

/-- The side of the monoidality cells that passes `x ⊗ y` at once, natural in `x` and `y`. -/
def braidOnce : braidStart S a ⟶ braidEnd S a :=
  transOfSquares
    (fun X => S.assocApp a X.1 X.2 ≫ h.app (S.tensorObj X.1 X.2) ≫ S.assocApp X.1 X.2 a)
    (fun f => pasteNat (S.assocNat (𝟙 a) f.1 f.2)
      (pasteNat (h.naturality (S.tensorHom f.1 f.2)) (S.assocNat f.1 f.2 (𝟙 a))))
    (fun η => (S.assocNat_legsComm (𝟙 (𝟙 a)) η.1 η.2).pasteNat
      (LegsComm.pasteNat (h.naturality_naturality (S.tensor.map₂ η))
        (S.assocNat_legsComm η.1 η.2 (𝟙 (𝟙 a)))))
    (fun f g => by
      have h₁ := legsComm_mapTri h (tensorTri S (Iso.refl (f.1 ≫ g.1)) (Iso.refl (f.2 ≫ g.2)))
      rw [mapTri_tensorLeftBy, mapTri_tensorRightBy] at h₁
      have h₂ := legsComm_pasteNat_tri (legsComm_assocNat_tri (S := S) (λ_ (𝟙 a))
        (Iso.refl (f.1 ≫ g.1)) (Iso.refl (f.2 ≫ g.2))) (legsComm_pasteNat_tri h₁
          (legsComm_assocNat_tri (Iso.refl (f.1 ≫ g.1)) (Iso.refl (f.2 ≫ g.2)) (λ_ (𝟙 a))))
      rw [← braidStart_mapComp_inv, ← braidEnd_mapComp_inv] at h₂
      exact h₂)

/-- The side of the monoidality cells that passes `x` and then `y`, natural in `x` and `y`. -/
def braidTwice : braidStart S a ⟶ braidEnd S a :=
  transOfSquares
    (fun X => S.tensorHom (h.app X.1) (𝟙 X.2) ≫ S.assocApp X.1 a X.2 ≫
      S.tensorHom (𝟙 X.1) (h.app X.2))
    (fun f => pasteNat (S.tensorNat (h.naturality f.1) (idNat f.2))
      (pasteNat (S.assocNat f.1 (𝟙 a) f.2) (S.tensorNat (idNat f.1) (h.naturality f.2))))
    (fun η => LegsComm.pasteNat (S.tensorNat_legs (h.naturality_naturality η.1)
        (LegsComm.idNat η.2)) ((S.assocNat_legsComm η.1 (𝟙 (𝟙 a)) η.2).pasteNat
          (S.tensorNat_legs (LegsComm.idNat η.1) (h.naturality_naturality η.2))))
    (fun f g => by
      have h₁ := legsComm_mapTri h (Iso.refl (f.1 ≫ g.1))
      have h₂ := legsComm_mapTri h (Iso.refl (f.2 ≫ g.2))
      rw [mapTri_tensorLeftBy, mapTri_tensorRightBy] at h₁ h₂
      have h₃ := legsComm_pasteNat_tri
        (legsComm_tensorNat_tri (S := S) h₁ (legsComm_idNat_tri (Iso.refl (f.2 ≫ g.2))))
        (legsComm_pasteNat_tri (legsComm_assocNat_tri (Iso.refl (f.1 ≫ g.1)) (λ_ (𝟙 a))
          (Iso.refl (f.2 ≫ g.2)))
          (legsComm_tensorNat_tri (legsComm_idNat_tri (Iso.refl (f.1 ≫ g.1))) h₂))
      rw [show ((braidStart S a).mapComp f g).inv = _ from
        braidStart_mapComp_inv f.1 f.2 g.1 g.2, show ((braidEnd S a).mapComp f g).inv = _ from
        braidEnd_mapComp_inv f.1 f.2 g.1 g.2]
      exact h₃)

end FurtherProofs.EmergentFermions

end
