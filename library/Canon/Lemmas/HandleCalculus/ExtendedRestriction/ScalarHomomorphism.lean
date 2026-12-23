/-
The symmetric monoidal homomorphism to the ground ring which scales 2-cells by a weight.
-/
import Canon.Lemmas.Morita.ConstantHomomorphism

/-!
# Homomorphisms to the ground ring given by a weight

A weight of a symmetric monoidal bicategory with values in a commutative ring `k` is a function
on its 2-cells which turns both compositions and the tensor product into products and is `1` on
the constraints.  It gives a symmetric monoidal homomorphism to the Morita bicategory: every
object goes to `k`, every 1-cell to the identity bimodule and every 2-cell to the multiplication
by its weight.

## Main definitions

* `Morita.Alg2.CellWeight`: weights.
* `Morita.Alg2.scalarHom`: the homomorphism of a weight.
-/

universe w v u₁ u

open CategoryTheory Bicategory
open scoped TensorProduct Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace Morita.Alg2

set_option synthInstance.maxHeartbeats 4000000
set_option synthInstance.maxSize 5000
set_option maxHeartbeats 4000000

variable {k : Type u} [CommRing k] {M : SymMonBicat.{w, v, u₁}}

/-- The multiplication by a scalar on a bimodule, as a 2-cell. -/
def scalarCell {A B : Alg2.{u} k} (f : A ⟶ B) (c : k) : f ⟶ f :=
  BimoduleCat.Hom.mk' (c • LinearMap.id)
    ⟨fun a x => ((f.str.lsmul a).map_smul c x).symm,
      fun b x => ((f.str.rsmul b).map_smul c x).symm⟩

/-- The multiplication by `1` is the identity. -/
theorem scalarCell_one {A B : Alg2.{u} k} (f : A ⟶ B) : scalarCell f 1 = 𝟙 f :=
  hom₂_ext_apply fun x => one_smul k (x : f.carrier)

/-- The multiplication by a product is the composite. -/
theorem scalarCell_mul {A B : Alg2.{u} k} (f : A ⟶ B) (c d : k) :
    scalarCell f (c * d) = scalarCell f c ≫ scalarCell f d :=
  hom₂_ext_apply fun x => (congrArg (· • (x : f.carrier)) (mul_comm c d)).trans
    (mul_smul d c (x : f.carrier))

variable (k M) in
/-- A weight: a function on the 2-cells of `M` which turns both compositions and the tensor
product into products and is `1` on the constraints of `M`. -/
structure CellWeight where
  /-- The weight of a 2-cell. -/
  toFun : ∀ {a b : M.carrier} {f g : a ⟶ b}, (f ⟶ g) → k
  /-- An identity has weight `1`. -/
  map_id : ∀ {a b : M.carrier} (f : a ⟶ b), toFun (𝟙 f) = 1
  /-- A vertical composite has the product of the weights. -/
  map_comp : ∀ {a b : M.carrier} {f g h : a ⟶ b} (η : f ⟶ g) (θ : g ⟶ h),
    toFun (η ≫ θ) = toFun η * toFun θ
  /-- Whiskering on the left keeps the weight. -/
  map_whiskerLeft : ∀ {a b c : M.carrier} (f : a ⟶ b) {g h : b ⟶ c} (η : g ⟶ h),
    toFun (f ◁ η) = toFun η
  /-- Whiskering on the right keeps the weight. -/
  map_whiskerRight : ∀ {a b c : M.carrier} {f g : a ⟶ b} (η : f ⟶ g) (h : b ⟶ c),
    toFun (η ▷ h) = toFun η
  /-- An associator has weight `1`. -/
  map_associator : ∀ {a b c d : M.carrier} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d),
    toFun (α_ f g h).hom = 1
  /-- A left unitor has weight `1`. -/
  map_leftUnitor : ∀ {a b : M.carrier} (f : a ⟶ b), toFun (λ_ f).hom = 1
  /-- A right unitor has weight `1`. -/
  map_rightUnitor : ∀ {a b : M.carrier} (f : a ⟶ b), toFun (ρ_ f).hom = 1
  /-- A tensor product has the product of the weights. -/
  map_tensor : ∀ {x y : M.carrier × M.carrier} {f g : x ⟶ y} (η : f ⟶ g),
    toFun (M.monoidal.tensor.map₂ η) = toFun η.1 * toFun η.2
  /-- The unit constraint of the tensor product has weight `1`. -/
  map_tensorId : ∀ x : M.carrier × M.carrier, toFun (M.monoidal.tensor.mapId x).hom = 1
  /-- The composition constraint of the tensor product has weight `1`. -/
  map_tensorComp : ∀ {x y z : M.carrier × M.carrier} (f : x ⟶ y) (g : y ⟶ z),
    toFun (M.monoidal.tensor.mapComp f g).hom = 1
  /-- The naturality cells of the associator have weight `1`. -/
  map_assocNat : ∀ {X Y Z X' Y' Z' : M.carrier} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z'),
    toFun (M.monoidal.assocNat f g h).hom = 1
  /-- The unit cells of the associator have weight `1`. -/
  map_assocUnitIso : ∀ X Y Z : M.carrier, toFun (M.monoidal.assocUnitIso X Y Z).hom = 1
  /-- The pentagonator has weight `1`. -/
  map_pentagonator : ∀ A B C D : M.carrier, toFun (M.monoidal.pentagonator.app A B C D).hom = 1
  /-- The naturality cells of the left unitor have weight `1`. -/
  map_lNat : ∀ {X X' : M.carrier} (f : X ⟶ X'), toFun (M.monoidal.tensorUnit.lNat f).hom = 1
  /-- The naturality cells of the right unitor have weight `1`. -/
  map_rNat : ∀ {X X' : M.carrier} (f : X ⟶ X'), toFun (M.monoidal.tensorUnit.rNat f).hom = 1
  /-- The unit cells of the right unitor have weight `1`. -/
  map_rUnitIso : ∀ X : M.carrier, toFun (M.monoidal.tensorUnit.rUnitIso X).hom = 1
  /-- The triangle cell of the unitors has weight `1`. -/
  map_μFig : ∀ A B : M.carrier, toFun (M.monoidal.twoUnitors.μFig A B).hom = 1
  /-- The naturality cells of the braiding have weight `1`. -/
  map_bNat : ∀ {A B A' B' : M.carrier} (f : A ⟶ A') (g : B ⟶ B'),
    toFun (M.sylleptic.braiding.bNat f g).hom = 1
  /-- The first hexagonator has weight `1`. -/
  map_hexR : ∀ A B C : M.carrier, toFun (M.sylleptic.hexagonators.hexR A B C).hom = 1
  /-- The second hexagonator has weight `1`. -/
  map_hexS : ∀ A B C : M.carrier, toFun (M.sylleptic.hexagonators.hexS A B C).hom = 1
  /-- The full twist of the syllepsis has weight `1`. -/
  map_fullTwistIso : ∀ A B : M.carrier,
    toFun (M.sylleptic.syllepsis.fullTwistIso A B).hom = 1

/-- The 2-cell `η` has weight `1`. -/
class Unweighted (w : CellWeight k M) {a b : M.carrier} {f g : a ⟶ b} (η : f ⟶ g) : Prop where
  /-- The weight is `1`. -/
  eq_one : w.toFun η = 1

variable (w : CellWeight k M)

instance unweighted_id {a b : M.carrier} (f : a ⟶ b) : Unweighted w (𝟙 f) := ⟨w.map_id f⟩
instance unweighted_comp {a b : M.carrier} {f g h : a ⟶ b} (η : f ⟶ g) (θ : g ⟶ h)
    [Unweighted w η] [Unweighted w θ] : Unweighted w (η ≫ θ) :=
  ⟨by rw [w.map_comp, Unweighted.eq_one (η := η), Unweighted.eq_one (η := θ), one_mul]⟩
instance unweighted_whiskerLeft {a b c : M.carrier} (f : a ⟶ b) {g h : b ⟶ c} (η : g ⟶ h)
    [Unweighted w η] : Unweighted w (f ◁ η) :=
  ⟨(w.map_whiskerLeft f η).trans Unweighted.eq_one⟩
instance unweighted_whiskerRight {a b c : M.carrier} {f g : a ⟶ b} (η : f ⟶ g) (h : b ⟶ c)
    [Unweighted w η] : Unweighted w (η ▷ h) :=
  ⟨(w.map_whiskerRight η h).trans Unweighted.eq_one⟩
instance unweighted_associator {a b c d : M.carrier} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    Unweighted w (α_ f g h).hom := ⟨w.map_associator f g h⟩
instance unweighted_leftUnitor {a b : M.carrier} (f : a ⟶ b) : Unweighted w (λ_ f).hom :=
  ⟨w.map_leftUnitor f⟩
instance unweighted_rightUnitor {a b : M.carrier} (f : a ⟶ b) : Unweighted w (ρ_ f).hom :=
  ⟨w.map_rightUnitor f⟩
instance unweighted_inv {a b : M.carrier} {f g : a ⟶ b} (e : f ≅ g) [Unweighted w e.hom] :
    Unweighted w e.inv :=
  ⟨by
    have h : w.toFun e.hom * w.toFun e.inv = 1 :=
      (w.map_comp _ _).symm.trans ((congrArg w.toFun e.hom_inv_id).trans (w.map_id f))
    rwa [Unweighted.eq_one (w := w) (η := e.hom), one_mul] at h⟩

instance unweighted_symm {a b : M.carrier} {f g : a ⟶ b} (e : f ≅ g) [Unweighted w e.hom] :
    Unweighted w e.symm.hom := unweighted_inv w e
instance unweighted_symm_inv {a b : M.carrier} {f g : a ⟶ b} (e : f ≅ g) [Unweighted w e.hom] :
    Unweighted w e.symm.inv := ‹Unweighted w e.hom›
instance {X Y Z X' Y' Z' : M.carrier} (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    Unweighted w (M.monoidal.assocNat f g h).hom := ⟨w.map_assocNat f g h⟩
instance (X Y Z : M.carrier) : Unweighted w (M.monoidal.assocUnitIso X Y Z).hom :=
  ⟨w.map_assocUnitIso X Y Z⟩
instance (A B C D : M.carrier) : Unweighted w (M.monoidal.pentagonator.app A B C D).hom :=
  ⟨w.map_pentagonator A B C D⟩
instance {X X' : M.carrier} (f : X ⟶ X') : Unweighted w (M.monoidal.tensorUnit.lNat f).hom :=
  ⟨w.map_lNat f⟩
instance {X X' : M.carrier} (f : X ⟶ X') : Unweighted w (M.monoidal.tensorUnit.rNat f).hom :=
  ⟨w.map_rNat f⟩
instance (X : M.carrier) : Unweighted w (M.monoidal.tensorUnit.rUnitIso X).hom :=
  ⟨w.map_rUnitIso X⟩
instance (A B : M.carrier) : Unweighted w (M.monoidal.twoUnitors.μFig A B).hom :=
  ⟨w.map_μFig A B⟩
instance {A B A' B' : M.carrier} (f : A ⟶ A') (g : B ⟶ B') :
    Unweighted w (M.sylleptic.braiding.bNat f g).hom := ⟨w.map_bNat f g⟩
instance (A B C : M.carrier) : Unweighted w (M.sylleptic.hexagonators.hexR A B C).hom :=
  ⟨w.map_hexR A B C⟩
instance (A B C : M.carrier) : Unweighted w (M.sylleptic.hexagonators.hexS A B C).hom :=
  ⟨w.map_hexS A B C⟩
instance (A B : M.carrier) : Unweighted w (M.sylleptic.syllepsis.fullTwistIso A B).hom :=
  ⟨w.map_fullTwistIso A B⟩
instance preserves_scalarCell {a b : M.carrier} {f g : a ⟶ b} (η : f ⟶ g) [Unweighted w η] :
    Preserves (scalarCell (𝟙 (ground k)) (w.toFun η)) :=
  ⟨(congrArg (fun c : k => c • (1 : k)) (Unweighted.eq_one (w := w) (η := η))).trans
    (one_smul k (1 : k))⟩

/-- The pseudofunctor of a weight: every object goes to `k`, every 1-cell to the identity and
every 2-cell to the multiplication by its weight. -/
abbrev scalarPseudofunctor : M.carrier ⥤ᵖ Alg2.{u} k where
  obj _ := (ground k)
  map _ := 𝟙 (ground k)
  map₂ η := scalarCell _ (w.toFun η)
  mapId _ := Iso.refl _
  mapComp _ _ := (λ_ (𝟙 (ground k))).symm
  map₂_id f := by rw [w.map_id, scalarCell_one]
  map₂_comp η θ := by rw [w.map_comp, scalarCell_mul]
  map₂_whisker_left _ := by
    intros
    rw [w.map_whiskerLeft, id_whiskerLeft]
    simp
  map₂_whisker_right η _ := by
    rw [w.map_whiskerRight, whiskerRight_id]
    simp [Bicategory.unitors_equal, Bicategory.unitors_inv_equal]
  map₂_associator f g h := by
    rw [w.map_associator, scalarCell_one]
    exact eq_of_preserves _ _
  map₂_left_unitor f := by
    rw [w.map_leftUnitor, scalarCell_one]
    exact eq_of_preserves _ _
  map₂_right_unitor f := by
    rw [w.map_rightUnitor, scalarCell_one]
    exact eq_of_preserves _ _

/-- The source `(F, F) ⊗` of the comparison. -/
abbrev scalarSource : M.carrier × M.carrier ⥤ᵖ Alg2.{u} k :=
  ((scalarPseudofunctor w).prod (scalarPseudofunctor w)).comp (tensorAssociator k).tensor

/-- The target `F (⊗)` of the comparison. -/
abbrev scalarTarget : M.carrier × M.carrier ⥤ᵖ Alg2.{u} k :=
  M.monoidal.tensor.comp (scalarPseudofunctor w)

/-- Every 2-cell commutes with the multiplication by a scalar. -/
theorem comp_scalarCell {A B : Alg2.{u} k} {f g : A ⟶ B} (θ : f ⟶ g) (c : k) :
    θ ≫ scalarCell g c = scalarCell f c ≫ θ :=
  hom₂_ext_apply fun x => (θ.1.map_smul c x).symm

/-- A scalar whiskered on the right is the scalar of the composite. -/
theorem scalarCell_whiskerRight {A B C : Alg2.{u} k} (f : A ⟶ B) (g : B ⟶ C) (c : k) :
    scalarCell f c ▷ g = scalarCell (f ≫ g) c :=
  hom₂_ext₂ fun x y => LinearMap.congr_fun ((Bimodule.tmul f.str g.str).map_smul c x) y

/-- A scalar whiskered on the left is the scalar of the composite. -/
theorem scalarCell_whiskerLeft {A B C : Alg2.{u} k} (f : A ⟶ B) (g : B ⟶ C) (c : k) :
    f ◁ scalarCell g c = scalarCell (f ≫ g) c :=
  hom₂_ext₂ fun x y => (Bimodule.tmul f.str g.str x).map_smul c y

/-- The tensor product of two scalars is the product. -/
theorem tensorHom₂_scalarCell {A B A' B' : Alg2.{u} k} (f : A ⟶ B) (g : A' ⟶ B') (c d : k) :
    Alg2.tensorHom₂ (scalarCell f c) (scalarCell g d) =
      scalarCell (Alg2.tensorHom f g) (c * d) := by
  refine hom₂_ext (TensorProduct.ext' fun (x : f.carrier) (y : g.carrier) => ?_)
  exact TensorProduct.smul_tmul_smul c d x y

variable {x y z : M.carrier × M.carrier}

instance based_scalarSourceMap (f : x ⟶ y) : Based ((scalarSource w).map f) :=
  Based.tensorHom' (𝟙 (ground k)) (𝟙 (ground k))

instance cyclic_scalarSourceMap (f : x ⟶ y) : Cyclic ((scalarSource w).map f) :=
  Based.cyclic_tensorHom' (𝟙 (ground k)) (𝟙 (ground k))

instance based_scalarTargetMap (f : x ⟶ y) : Based ((scalarTarget w).map f) := Based.id (ground k)

instance cyclic_scalarTargetMap (f : x ⟶ y) : Cyclic ((scalarTarget w).map f) :=
  Based.cyclic_id (ground k)

instance preserves_scalarSourceMapId (p : M.carrier × M.carrier) :
    Preserves ((scalarSource w).mapId p).hom :=
  ⟨rfl⟩

instance preserves_scalarSourceMapComp (f : x ⟶ y) (g : y ⟶ z) :
    Preserves ((scalarSource w).mapComp f g).hom :=
  ⟨rfl⟩

instance preserves_scalarTargetMapId (p : M.carrier × M.carrier) :
    Preserves ((scalarTarget w).mapId p).hom :=
  ⟨(congrArg (fun c : k => c • (1 : k)) (w.map_tensorId p)).trans (one_smul k (1 : k))⟩

instance preserves_scalarTargetMapComp (f : x ⟶ y) (g : y ⟶ z) :
    Preserves ((scalarTarget w).mapComp f g).hom := by
  constructor
  change ((λ_ (𝟙 (ground k))).inv : _ ⟶ _)
    (w.toFun (M.monoidal.tensor.mapComp f g).hom • (1 : k)) = _
  rw [w.map_tensorComp, one_smul]
  exact Preserves.map_base (η := (λ_ (𝟙 (ground k))).inv)

/-- The component `k ⊗ k → k` of the comparison. -/
def scalarChiApp (p : M.carrier × M.carrier) : (scalarSource w).obj p ⟶ (scalarTarget w).obj p :=
  (tensorUnit k).lApp (ground k)

instance based_scalarChiApp (p : M.carrier × M.carrier) : Based (scalarChiApp w p) :=
  Based.lApp (ground k)

instance cyclic_scalarChiApp (p : M.carrier × M.carrier) : Cyclic (scalarChiApp w p) :=
  Based.cyclic_lApp (ground k)

/-- The naturality square of the comparison at a 1-cell. -/
def scalarChiSquare (f : x ⟶ y) :
    (scalarSource w).map f ≫ scalarChiApp w y ≅ scalarChiApp w x ≫ (scalarTarget w).map f :=
  constChiNat k

instance preserves_scalarChiSquare (f : x ⟶ y) : Preserves (scalarChiSquare w f).hom :=
  ⟨Preserves.map_base (η := (constChiNat k).hom)⟩

/-- The source of the comparison scales by the product of the weights. -/
theorem scalarSource_map₂ {f g : x ⟶ y} (η : f ⟶ g) :
    (scalarSource w).map₂ η =
      scalarCell ((scalarSource w).map f) (w.toFun η.1 * w.toFun η.2) :=
  tensorHom₂_scalarCell (𝟙 (ground k)) (𝟙 (ground k)) _ _

/-- The target of the comparison scales by the product of the weights. -/
theorem scalarTarget_map₂ {f g : x ⟶ y} (η : f ⟶ g) :
    (scalarTarget w).map₂ η =
      scalarCell ((scalarTarget w).map f) (w.toFun η.1 * w.toFun η.2) :=
  congrArg (scalarCell (𝟙 (ground k))) (w.map_tensor η)

/-- The square of the comparison commutes with scalars. -/
theorem chiNat_scalarCell (c : k) :
    scalarCell ((tensorAssociator k).tensorHom (𝟙 (ground k)) (𝟙 (ground k))) c ▷
        (tensorUnit k).lApp (ground k) ≫ (constChiNat k).hom =
      (constChiNat k).hom ≫ (tensorUnit k).lApp (ground k) ◁
        scalarCell (𝟙 (ground k)) c := by
  rw [scalarCell_whiskerRight, scalarCell_whiskerLeft, comp_scalarCell]

/-- The comparison. -/
def scalarChiHom : scalarSource w ⟶ scalarTarget w where
  app := scalarChiApp w
  naturality := scalarChiSquare w
  naturality_naturality {a b f g} η :=
    ((congrArg (fun t : (scalarSource w).map f ⟶ (scalarSource w).map f =>
        t ▷ scalarChiApp w b ≫ (scalarChiSquare w g).hom) (scalarSource_map₂ w η)).trans
      (chiNat_scalarCell _)).trans
        (congrArg (fun t : (scalarTarget w).map f ⟶ (scalarTarget w).map f =>
          (scalarChiSquare w f).hom ≫ scalarChiApp w a ◁ t) (scalarTarget_map₂ w η)).symm
  naturality_id _ := eq_of_preserves _ _
  naturality_comp _ _ := eq_of_preserves _ _

/-- The component `k → k ⊗ k` of the inverse of the comparison. -/
def scalarChiInvApp (p : M.carrier × M.carrier) :
    (scalarTarget w).obj p ⟶ (scalarSource w).obj p :=
  companion (leftEquiv (k := k) (ground k)).symm

instance based_scalarChiInvApp (p : M.carrier × M.carrier) : Based (scalarChiInvApp w p) :=
  Based.companion (leftEquiv (k := k) (ground k)).symm

instance cyclic_scalarChiInvApp (p : M.carrier × M.carrier) : Cyclic (scalarChiInvApp w p) :=
  Based.cyclic_companion (leftEquiv (k := k) (ground k)).symm

/-- The naturality square of the inverse of the comparison at a 1-cell. -/
def scalarChiInvSquare (f : x ⟶ y) :
    (scalarTarget w).map f ≫ scalarChiInvApp w y ≅
      scalarChiInvApp w x ≫ (scalarSource w).map f :=
  show 𝟙 (ground k) ≫ companion (leftEquiv (k := k) (ground k)).symm ≅
      companion (leftEquiv (k := k) (ground k)).symm ≫
        (tensorAssociator k).tensorHom (𝟙 (ground k)) (𝟙 (ground k)) from
    λ_ _ ≪≫ (ρ_ _).symm ≪≫
      whiskerLeftIso _ ((tensorAssociator k).tensorIdIso (ground k) (ground k)).symm

instance preserves_scalarChiInvSquare (f : x ⟶ y) : Preserves (scalarChiInvSquare w f).hom :=
  ⟨Preserves.map_base
    (η := (λ_ (companion (leftEquiv (k := k) (ground k)).symm) ≪≫ (ρ_ _).symm ≪≫
    whiskerLeftIso _ ((tensorAssociator k).tensorIdIso (ground k) (ground k)).symm).hom)⟩

/-- The square of the inverse of the comparison commutes with scalars. -/
theorem chiInvNat_scalarCell (f : x ⟶ y) (c : k) :
    scalarCell ((scalarTarget w).map f) c ▷ scalarChiInvApp w y ≫ (scalarChiInvSquare w f).hom =
      (scalarChiInvSquare w f).hom ≫ scalarChiInvApp w x ◁
        scalarCell ((scalarSource w).map f) c := by
  rw [scalarCell_whiskerRight, scalarCell_whiskerLeft, comp_scalarCell]

/-- The inverse of the comparison. -/
def scalarChiInv : scalarTarget w ⟶ scalarSource w where
  app := scalarChiInvApp w
  naturality := scalarChiInvSquare w
  naturality_naturality {a b f g} η :=
    ((congrArg (fun t : (scalarTarget w).map f ⟶ (scalarTarget w).map f =>
        t ▷ scalarChiInvApp w b ≫ (scalarChiInvSquare w g).hom)
          (scalarTarget_map₂ w η)).trans
      (chiInvNat_scalarCell w f _)).trans
        (congrArg (fun t : (scalarSource w).map f ⟶ (scalarSource w).map f =>
          (scalarChiInvSquare w f).hom ≫ scalarChiInvApp w a ◁ t)
            (scalarSource_map₂ w η)).symm
  naturality_id _ := eq_of_preserves _ _
  naturality_comp _ _ := eq_of_preserves _ _

/-- The comparison followed by its inverse is the identity. -/
def scalarChiUnitApp (p : M.carrier × M.carrier) :
    𝟙 ((scalarSource w).obj p) ≅ scalarChiApp w p ≫ scalarChiInvApp w p :=
  constUnitCell k

/-- The inverse followed by the comparison is the identity. -/
def scalarChiCounitApp (p : M.carrier × M.carrier) :
    scalarChiInvApp w p ≫ scalarChiApp w p ≅ 𝟙 ((scalarTarget w).obj p) :=
  constCounitCell k

instance preserves_scalarChiUnitApp (p : M.carrier × M.carrier) :
    Preserves (scalarChiUnitApp w p).hom :=
  ⟨Preserves.map_base (η := (constUnitCell k).hom)⟩

instance preserves_scalarChiCounitApp (p : M.carrier × M.carrier) :
    Preserves (scalarChiCounitApp w p).hom :=
  ⟨Preserves.map_base (η := (constCounitCell k).hom)⟩

/-- The comparison as an adjoint equivalence. -/
def scalarChi : Bicategory.Equivalence (scalarSource w) (scalarTarget w) where
  hom := scalarChiHom w
  inv := scalarChiInv w
  unit := Pseudofunctor.StrongTrans.isoMk (scalarChiUnitApp w) (fun {a b} f => by
    change (scalarSource w).map f ◁ (scalarChiUnitApp w b).hom ≫
        ((α_ _ _ _).inv ≫ (scalarChiSquare w f).hom ▷ scalarChiInvApp w b ≫
          (α_ _ _ _).hom ≫
          scalarChiApp w a ◁ (scalarChiInvSquare w f).hom ≫ (α_ _ _ _).inv) =
      ((ρ_ ((scalarSource w).map f)).hom ≫ (λ_ ((scalarSource w).map f)).inv) ≫
        (scalarChiUnitApp w a).hom ▷ (scalarSource w).map f
    exact eq_of_preserves _ _)
  counit := Pseudofunctor.StrongTrans.isoMk (scalarChiCounitApp w) (fun {a b} f => by
    change (scalarTarget w).map f ◁ (scalarChiCounitApp w b).hom ≫
        ((ρ_ ((scalarTarget w).map f)).hom ≫ (λ_ ((scalarTarget w).map f)).inv) =
      ((α_ _ _ _).inv ≫ (scalarChiInvSquare w f).hom ▷ scalarChiApp w b ≫ (α_ _ _ _).hom ≫
          scalarChiInvApp w a ◁ (scalarChiSquare w f).hom ≫ (α_ _ _ _).inv) ≫
        (scalarChiCounitApp w a).hom ▷ (scalarTarget w).map f
    exact eq_of_preserves _ _)
  left_triangle := by
    refine Iso.ext (Pseudofunctor.StrongTrans.homCategory.ext (fun p => ?_))
    change leftZigzag (scalarChiUnitApp w p).hom (scalarChiCounitApp w p).hom =
      (λ_ (scalarChiApp w p)).hom ≫ (ρ_ (scalarChiApp w p)).inv
    unfold leftZigzag
    exact eq_of_preserves _ _

open TensorComparison

/-- The associativity cell is natural. -/
theorem scalarOmega_natural :
    AssocCellNatural (S' := tensorAssociator k) (scalarChiHom w)
      (fun _ _ _ => constOmegaCell k) :=
  fun _ _ _ => by
    delta scalarChiHom scalarChiApp scalarChiSquare scalarSource scalarTarget tensorComparisonNat
      Pseudofunctor.mapSquare Pseudofunctor.comp Pseudofunctor.prod PrelaxFunctor.comp χApp χNat
      Pseudofunctor.mapComp₃ PrelaxFunctor.map₂Iso Functor.mapIso PrelaxFunctor.mapFunctor
      PrelaxFunctorStruct.comp Prefunctor.comp Function.comp
    dsimp only
    exact eq_of_preserves _ _

/-- The left unit cell is natural. -/
theorem scalarGamma_natural :
    LeftUnitCellNatural (S' := tensorAssociator k) (U := M.monoidal.tensorUnit)
      (U' := tensorUnit k) (scalarChiHom w) (𝟙 (ground k)) (fun _ => constGammaCell k) :=
  fun _ => by
    delta scalarChiHom scalarChiApp scalarChiSquare scalarSource scalarTarget tensorComparisonNat
      Pseudofunctor.mapSquare Pseudofunctor.comp Pseudofunctor.prod PrelaxFunctor.comp χApp χNat
      Pseudofunctor.mapComp₃ PrelaxFunctor.map₂Iso Functor.mapIso PrelaxFunctor.mapFunctor
      PrelaxFunctorStruct.comp Prefunctor.comp Function.comp
    dsimp only
    exact eq_of_preserves _ _

/-- The right unit cell is natural. -/
theorem scalarDelta_natural :
    RightUnitCellNatural (S' := tensorAssociator k) (U := M.monoidal.tensorUnit)
      (U' := tensorUnit k) (scalarChiHom w) (𝟙 (ground k)) (fun _ => constDeltaCell k) :=
  fun _ => by
    delta scalarChiHom scalarChiApp scalarChiSquare scalarSource scalarTarget tensorComparisonNat
      Pseudofunctor.mapSquare Pseudofunctor.comp Pseudofunctor.prod PrelaxFunctor.comp χApp χNat
      Pseudofunctor.mapComp₃ PrelaxFunctor.map₂Iso Functor.mapIso PrelaxFunctor.mapFunctor
      PrelaxFunctorStruct.comp Prefunctor.comp Function.comp
    dsimp only
    exact eq_of_preserves _ _

/-- The axiom (HTA1) of the scalar homomorphism. -/
theorem scalar_hta1 :
    HTA1 (S' := tensorAssociator k) (scalarChiHom w) (fun _ _ _ => constOmegaCell k)
      M.monoidal.pentagonator (pentagonator k) :=
  fun _ _ _ _ => by
    delta hta1Left hta1Right hta1Source hta1Target ωFig TensorAssociator.tensorIso33 scalarChiHom
      scalarChiApp scalarChiSquare scalarSource scalarTarget tensorComparisonNat
      Pseudofunctor.mapSquare Pseudofunctor.comp Pseudofunctor.prod PrelaxFunctor.comp χApp χNat
      Pseudofunctor.mapComp₃ PrelaxFunctor.map₂Iso Functor.mapIso PrelaxFunctor.mapFunctor
      PrelaxFunctorStruct.comp Prefunctor.comp Function.comp
    dsimp only
    exact eq_of_preserves _ _

/-- The axiom (HTA2) of the scalar homomorphism. -/
theorem scalar_hta2 :
    HTA2 (S' := tensorAssociator k) (U := M.monoidal.tensorUnit)
      (U' := tensorUnit k) (scalarChiHom w) (𝟙 (ground k)) (fun _ _ _ => constOmegaCell k)
      (fun _ => constGammaCell k) (fun _ => constDeltaCell k)
      M.monoidal.twoUnitors (twoUnitors k) :=
  fun _ _ => by
    delta hta2Left hta2Right hta2Source ωFig γFig δFig TensorAssociator.tensorIso33
      TensorAssociator.tensorIso13 scalarChiHom scalarChiApp scalarChiSquare scalarSource
      scalarTarget
      tensorComparisonNat
      Pseudofunctor.mapSquare Pseudofunctor.comp Pseudofunctor.prod PrelaxFunctor.comp χApp χNat
      Pseudofunctor.mapComp₃ PrelaxFunctor.map₂Iso Functor.mapIso PrelaxFunctor.mapFunctor
      PrelaxFunctorStruct.comp Prefunctor.comp Function.comp
    dsimp only
    exact eq_of_preserves _ _

/-- The braiding cell is natural. -/
theorem scalarBraid_natural :
    BraidingCellNatural (Br := M.sylleptic.toBraidedMonoidalBicategory)
      (Br' := moritaBraided k) (scalarChiHom w) (fun _ _ => constBraidCell k) :=
  fun _ _ => by
    delta scalarChiHom scalarChiApp scalarChiSquare scalarSource scalarTarget
      tensorComparisonNat Pseudofunctor.mapSquare Pseudofunctor.comp Pseudofunctor.prod
      PrelaxFunctor.comp χApp χNat Pseudofunctor.mapComp₃ PrelaxFunctor.map₂Iso Functor.mapIso
      PrelaxFunctor.mapFunctor PrelaxFunctorStruct.comp Prefunctor.comp Function.comp
    dsimp only
    exact eq_of_preserves _ _

/-- The axiom (BHA1) of the scalar homomorphism. -/
theorem scalar_bha1 (A B C : M.carrier) :
    (bha1a (Br := M.sylleptic.toBraidedMonoidalBicategory) (Br' := moritaBraided k)
      (scalarChiHom w) (fun _ _ _ => constOmegaCell k) (fun _ _ => constBraidCell k) A B C).hom =
    (bha1b (Br := M.sylleptic.toBraidedMonoidalBicategory) (Br' := moritaBraided k)
      (scalarChiHom w) (fun _ _ _ => constOmegaCell k) 
      (fun _ _ => constBraidCell k) A B C).hom := by
    delta bha1a bha1b scalarChiHom scalarChiApp scalarChiSquare scalarSource scalarTarget
      tensorComparisonNat Pseudofunctor.mapSquare Pseudofunctor.comp Pseudofunctor.prod
      PrelaxFunctor.comp χApp χNat Pseudofunctor.mapComp₃ PrelaxFunctor.map₂Iso Functor.mapIso
      PrelaxFunctor.mapFunctor PrelaxFunctorStruct.comp Prefunctor.comp Function.comp
    dsimp only
    exact eq_of_preserves _ _

/-- The axiom (BHA2) of the scalar homomorphism. -/
theorem scalar_bha2 (A B C : M.carrier) :
    (bha2a (Br := M.sylleptic.toBraidedMonoidalBicategory) (Br' := moritaBraided k)
      (scalarChiHom w) (fun _ _ _ => constOmegaCell k) (fun _ _ => constBraidCell k) A B C).hom =
    (bha2b (Br := M.sylleptic.toBraidedMonoidalBicategory) (Br' := moritaBraided k)
      (scalarChiHom w) (fun _ _ _ => constOmegaCell k) 
      (fun _ _ => constBraidCell k) A B C).hom := by
    delta bha2a bha2b ωStar scalarChiHom scalarChiApp scalarChiSquare scalarSource scalarTarget
      tensorComparisonNat Pseudofunctor.mapSquare Pseudofunctor.comp Pseudofunctor.prod
      PrelaxFunctor.comp χApp χNat Pseudofunctor.mapComp₃ PrelaxFunctor.map₂Iso Functor.mapIso
      PrelaxFunctor.mapFunctor PrelaxFunctorStruct.comp Prefunctor.comp Function.comp
    dsimp only
    exact eq_of_preserves _ _

/-- The axiom (SHA1) of the scalar homomorphism. -/
theorem scalar_sha1 :
    SyllepsisCompatible (Sy := M.sylleptic) (Sy' := moritaSylleptic k) (χ := scalarChiHom w)
      (fun _ _ => constBraidCell k) :=
  fun _ _ => by
    delta scalarChiHom scalarChiApp scalarChiSquare scalarSource scalarTarget
      tensorComparisonNat Pseudofunctor.mapSquare Pseudofunctor.comp Pseudofunctor.prod
      PrelaxFunctor.comp χApp χNat Pseudofunctor.mapComp₃ PrelaxFunctor.map₂Iso Functor.mapIso
      PrelaxFunctor.mapFunctor PrelaxFunctorStruct.comp Prefunctor.comp Function.comp
    dsimp only
    exact eq_of_preserves _ _

/-- The symmetric monoidal homomorphism scaling by a weight. -/
def scalarHom : SymmetricMonoidalHomomorphism M (symMonBicat.{u} k) where
  toPseudofunctor := scalarPseudofunctor w
  χ := scalarChi w
  ι := Bicategory.Equivalence.id (ground k)
  ω _ _ _ := constOmegaCell k
  ω_naturality := scalarOmega_natural w
  γ _ := constGammaCell k
  γ_naturality := scalarGamma_natural w
  δ _ := constDeltaCell k
  δ_naturality := scalarDelta_natural w
  hta1 := scalar_hta1 w
  hta2 := scalar_hta2 w
  u _ _ := constBraidCell k
  u_naturality := scalarBraid_natural w
  bha1 := scalar_bha1 w
  bha2 := scalar_bha2 w
  sha1 := scalar_sha1 w

end Morita.Alg2
