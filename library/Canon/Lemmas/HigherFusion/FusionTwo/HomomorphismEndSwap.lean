/-
Monoidal homomorphisms preserve the interchange of endomorphisms of the unit.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.Defs.MonoidalBicategory
import Canon.Lemmas.Bicategory.EndomorphismSquares
import Canon.Lemmas.Bicategory.QuasiInverse
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.DeloopingComparisonValues
import Canon.Lemmas.HigherFusion.FusionTwo.UnitSwapChoice

/-!
# Monoidal homomorphisms and the interchange of endomorphisms of the unit

A monoidal homomorphism `H` carries the endomorphisms of the unit to those of the image of the
unit, and so, conjugated by `ι`, to those of the unit of the target.  The naturality of `χ` and
the modifications `γ`, `δ` carry the squares of the two unitors to those of the target, so the
resulting monoidal functor carries the interchange to the interchange.

## Main results

* `HigherFusion.UnitBraiding.map_endSwap`: the functor carries `endSwap` to `endSwap`.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory EndSquare
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace HigherFusion.UnitBraiding

section Swap

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {S : TensorAssociator M} (U : TensorUnit S)
  (θ : U.lApp U.unit ≅ U.rApp U.unit) (f g : U.unit ⟶ U.unit)

/-- The first reading, as a pasting of the squares of the two unitors. -/
theorem endTensorLeftFirst_inv_eq :
    (U.endTensorLeftFirst θ f g).inv =
      (S.tensor.map₂ ((ρ_ f).inv ×ₘ (λ_ g).inv) ≫
          (S.tensor.mapComp (f ×ₘ 𝟙 U.unit) (𝟙 U.unit ×ₘ g)).hom) ▷ U.rApp U.unit ≫
        vcomp (rightSquare U f).hom (leftSquare U θ g).hom :=
  (endTensorLeftFirst_inv U θ f g).trans rfl

/-- The second reading, as a pasting of the squares of the two unitors. -/
theorem endTensorRightFirst_inv_eq :
    (U.endTensorRightFirst θ f g).inv =
      (S.tensor.map₂ ((λ_ f).inv ×ₘ (ρ_ g).inv) ≫
          (S.tensor.mapComp (𝟙 U.unit ×ₘ g) (f ×ₘ 𝟙 U.unit)).hom) ▷ U.rApp U.unit ≫
        vcomp (leftSquare U θ g).hom (rightSquare U f).hom :=
  (endTensorRightFirst_inv U θ f g).trans rfl

/-- The interchange is what carries the first reading to the second. -/
theorem endTensorLeftFirst_inv_endSwap :
    (U.endTensorLeftFirst θ f g).inv ≫ U.rApp U.unit ◁ (U.endSwap θ f g).hom =
      (U.endTensorRightFirst θ f g).inv := by
  refine Reduction.squareValue_injective (unitEquivalence U) ?_
  refine (Reduction.squareValue_comp_right (unitEquivalence U) _ _).trans ?_
  rw [endSwap_eq]
  change (U.rInvApp U.unit ◁ (U.endTensorLeftFirst θ f g).inv ≫ (α_ _ _ _).inv ≫
      (U.rCounitIso U.unit).hom ▷ (f ≫ g) ≫ (λ_ _).hom) ≫ _ =
    U.rInvApp U.unit ◁ (U.endTensorRightFirst θ f g).inv ≫ (α_ _ _ _).inv ≫
      (U.rCounitIso U.unit).hom ▷ (g ≫ f) ≫ (λ_ _).hom
  simp

end Swap

section Conjugation

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {a b : C} (e : Bicategory.Equivalence a b)

/-- The square from the conjugate of an endomorphism to the endomorphism. -/
def conjSquare (f : b ⟶ b) : (e.hom ≫ f ≫ e.inv) ≫ e.hom ⟶ e.hom ≫ f :=
  (α_ _ _ _).hom ≫ e.hom ◁ ((α_ _ _ _).hom ≫ f ◁ e.counit.hom ≫ (ρ_ f).hom)

instance (f : b ⟶ b) : IsIso (conjSquare e f) := by
  unfold conjSquare
  infer_instance

/-- The squares are natural. -/
theorem conjSquare_naturality {f g : b ⟶ b} (η : f ⟶ g) :
    (e.hom ◁ η ▷ e.inv) ▷ e.hom ≫ conjSquare e g = conjSquare e f ≫ e.hom ◁ η := by
  simp only [conjSquare]
  calc _ = 𝟙 _ ⊗≫ e.hom ◁ (η ▷ (e.inv ≫ e.hom) ≫ g ◁ e.counit.hom) ⊗≫ 𝟙 _ := by bicategory
    _ = _ := by rw [← whisker_exchange]; bicategory

/-- The squares are multiplicative. -/
theorem conjSquare_comp (f g : b ⟶ b) :
    (e.endFunctorCompIso f g).hom ▷ e.hom ≫ conjSquare e (f ≫ g) =
      vcomp (conjSquare e f) (conjSquare e g) := by
  simp only [conjSquare, vcomp, Equivalence.endFunctorCompIso, Iso.trans_hom, Iso.symm_hom,
    whiskerLeftIso_hom, whiskerRightIso_hom]
  calc _ = 𝟙 _ ⊗≫ e.hom ◁ f ◁ (e.counit.hom ▷ (g ≫ e.inv ≫ e.hom) ≫
        𝟙 b ◁ g ◁ e.counit.hom) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ e.hom ◁ f ◁ ((e.inv ≫ e.hom) ◁ g ◁ e.counit.hom ≫
        e.counit.hom ▷ (g ≫ 𝟙 b)) ⊗≫ 𝟙 _ := by rw [← whisker_exchange]
    _ = _ := by bicategory

end Conjugation

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']
  {MB : MonoidalBicategory M} {MB' : MonoidalBicategory M'} (H : MonoidalHomomorphism MB MB')

/-- The square of an identity over `ι`. -/
def oneSquare : 𝟙 MB'.tensorUnit.unit ≫ H.ι.hom ⟶ H.ι.hom ≫ H.map (𝟙 MB.tensorUnit.unit) :=
  (λ_ H.ι.hom).hom ≫ (ρ_ H.ι.hom).inv ≫ H.ι.hom ◁ (H.mapId MB.tensorUnit.unit).inv

/-- The 1-morphism `ι ⊗ ι, χ` from the square of the unit to the image of that of the unit. -/
abbrev unitPair : MB'.tensorObj MB'.tensorUnit.unit MB'.tensorUnit.unit ⟶
    H.obj (MB.tensorObj MB.tensorUnit.unit MB.tensorUnit.unit) :=
  MB'.tensor.map (H.ι.hom ×ₘ H.ι.hom) ≫ H.χ.hom.app (MB.tensorUnit.unit, MB.tensorUnit.unit)

/-- Two squares over `ι`, tensored and carried through `χ`. -/
def pairSquare {f' g' : MB'.tensorUnit.unit ⟶ MB'.tensorUnit.unit}
    {f g : MB.tensorUnit.unit ⟶ MB.tensorUnit.unit} (σ : f' ≫ H.ι.hom ⟶ H.ι.hom ≫ H.map f)
    (τ : g' ≫ H.ι.hom ⟶ H.ι.hom ≫ H.map g) :
    MB'.tensor.map (f' ×ₘ g') ≫ unitPair H ⟶
      unitPair H ≫ H.map (MB.tensor.map (f ×ₘ g)) :=
  hcomp (image MB'.tensor (σ ×ₘ τ)) (H.χ.hom.naturality (f ×ₘ g)).hom

/-- Tensored squares are natural. -/
theorem pairSquare_naturality
    {f' g' f₁' g₁' : MB'.tensorUnit.unit ⟶ MB'.tensorUnit.unit}
    {f g f₁ g₁ : MB.tensorUnit.unit ⟶ MB.tensorUnit.unit}
    {σ : f' ≫ H.ι.hom ⟶ H.ι.hom ≫ H.map f} {σ₁ : f₁' ≫ H.ι.hom ⟶ H.ι.hom ≫ H.map f₁}
    {τ : g' ≫ H.ι.hom ⟶ H.ι.hom ≫ H.map g} {τ₁ : g₁' ≫ H.ι.hom ⟶ H.ι.hom ≫ H.map g₁}
    {a : f' ⟶ f₁'} {b : f ⟶ f₁} (hσ : a ▷ H.ι.hom ≫ σ₁ = σ ≫ H.ι.hom ◁ H.map₂ b)
    {c : g' ⟶ g₁'} {d : g ⟶ g₁} (hτ : c ▷ H.ι.hom ≫ τ₁ = τ ≫ H.ι.hom ◁ H.map₂ d) :
    MB'.tensor.map₂ (a ×ₘ c) ▷ unitPair H ≫ pairSquare H σ₁ τ₁ =
      pairSquare H σ τ ≫ unitPair H ◁ H.map₂ (MB.tensor.map₂ (b ×ₘ d)) := by
  let ι₂ : (MB'.tensorUnit.unit, MB'.tensorUnit.unit) ⟶ (H.obj MB.tensorUnit.unit,
      H.obj MB.tensorUnit.unit) := H.ι.hom ×ₘ H.ι.hom
  let σ₂ : (f' ×ₘ g') ≫ ι₂ ⟶ ι₂ ≫ (H.map f ×ₘ H.map g) := σ ×ₘ τ
  let σ₃ : (f₁' ×ₘ g₁') ≫ ι₂ ⟶ ι₂ ≫ (H.map f₁ ×ₘ H.map g₁) := σ₁ ×ₘ τ₁
  let a₂ : (f' ×ₘ g') ⟶ (f₁' ×ₘ g₁') := a ×ₘ c
  let b₂ : (H.map f ×ₘ H.map g) ⟶ (H.map f₁ ×ₘ H.map g₁) := H.map₂ b ×ₘ H.map₂ d
  let bd : (f ×ₘ g) ⟶ (f₁ ×ₘ g₁) := b ×ₘ d
  have hp : a₂ ▷ ι₂ ≫ σ₃ = σ₂ ≫ ι₂ ◁ b₂ := Prod.ext hσ hτ
  have hn := H.χ.hom.naturality_naturality bd
  exact (whiskerRight_hcomp _ _ _).symm.trans ((congrArg (hcomp · _)
    ((image_whiskerRight MB'.tensor a₂ σ₃).symm.trans ((congrArg (image MB'.tensor) hp).trans
      (image_whiskerLeft MB'.tensor σ₂ b₂)))).trans
        ((hcomp_middle _ _ _).trans ((congrArg (hcomp _) hn).trans (hcomp_whiskerLeft _ _ _))))

/-- Tensored squares are multiplicative. -/
theorem pairSquare_vcomp {f' g' h' l' : MB'.tensorUnit.unit ⟶ MB'.tensorUnit.unit}
    {f g h l : MB.tensorUnit.unit ⟶ MB.tensorUnit.unit}
    (σ : f' ≫ H.ι.hom ⟶ H.ι.hom ≫ H.map f) (τ : g' ≫ H.ι.hom ⟶ H.ι.hom ≫ H.map g)
    (σ₂ : h' ≫ H.ι.hom ⟶ H.ι.hom ≫ H.map h) (τ₂ : l' ≫ H.ι.hom ⟶ H.ι.hom ≫ H.map l) :
    (MB'.tensor.mapComp (f' ×ₘ g') (h' ×ₘ l')).hom ▷ unitPair H ≫
        vcomp (pairSquare H σ τ) (pairSquare H σ₂ τ₂) =
      pairSquare H (vcomp σ σ₂ ≫ H.ι.hom ◁ (H.mapComp f h).inv)
          (vcomp τ τ₂ ≫ H.ι.hom ◁ (H.mapComp g l).inv) ≫
        unitPair H ◁ (H.map₂ (MB.tensor.mapComp (f ×ₘ g) (h ×ₘ l)).hom ≫
          (H.mapComp (MB.tensor.map (f ×ₘ g)) (MB.tensor.map (h ×ₘ l))).hom) := by
  have hn := H.χ.hom.naturality_comp (f ×ₘ g) (h ×ₘ l)
  let ι₂ : (MB'.tensorUnit.unit, MB'.tensorUnit.unit) ⟶ (H.obj MB.tensorUnit.unit,
      H.obj MB.tensorUnit.unit) := H.ι.hom ×ₘ H.ι.hom
  let p₁ : (f' ×ₘ g') ≫ ι₂ ⟶ ι₂ ≫ (H.map f ×ₘ H.map g) := σ ×ₘ τ
  let p₂ : (h' ×ₘ l') ≫ ι₂ ⟶ ι₂ ≫ (H.map h ×ₘ H.map l) := σ₂ ×ₘ τ₂
  let q : (H.map f ×ₘ H.map g) ≫ (H.map h ×ₘ H.map l) ⟶
      (H.map (f ≫ h) ×ₘ H.map (g ≫ l)) := (H.mapComp f h).inv ×ₘ (H.mapComp g l).inv
  let p₃ : ((f' ≫ h') ×ₘ (g' ≫ l')) ≫ ι₂ ⟶ ι₂ ≫ (H.map (f ≫ h) ×ₘ H.map (g ≫ l)) :=
    (vcomp σ σ₂ ≫ H.ι.hom ◁ (H.mapComp f h).inv) ×ₘ
      (vcomp τ τ₂ ≫ H.ι.hom ◁ (H.mapComp g l).inv)
  have hv : vcomp p₁ p₂ ≫ ι₂ ◁ q = p₃ := rfl
  have hc : ((MB'.tensor.mapComp (H.map f ×ₘ H.map g) (H.map h ×ₘ H.map l)).hom ▷
        H.χ.hom.app (MB.tensorUnit.unit, MB.tensorUnit.unit)) ≫
          vcomp (H.χ.hom.naturality (f ×ₘ g)).hom (H.χ.hom.naturality (h ×ₘ l)).hom =
      MB'.tensor.map₂ ((H.mapComp f h).inv ×ₘ (H.mapComp g l).inv) ▷ H.χ.hom.app
          (MB.tensorUnit.unit, MB.tensorUnit.unit) ≫
        (H.χ.hom.naturality ((f ×ₘ g) ≫ (h ×ₘ l))).hom ≫
            H.χ.hom.app (MB.tensorUnit.unit, MB.tensorUnit.unit) ◁
          (H.map₂ (MB.tensor.mapComp (f ×ₘ g) (h ×ₘ l)).hom ≫
            (H.mapComp (MB.tensor.map (f ×ₘ g)) (MB.tensor.map (h ×ₘ l))).hom) := by
    refine Eq.trans ?_ (congrArg (_ ≫ ·) hn.symm)
    refine Eq.trans ?_ (Category.assoc _ _ _)
    refine congrArg (· ≫ _) (Eq.trans ?_ (Bicategory.comp_whiskerRight _ _ _))
    exact congrArg (fun m => m ▷ H.χ.hom.app (MB.tensorUnit.unit, MB.tensorUnit.unit))
      (Iso.inv_hom_id_assoc (MB'.tensor.map₂Iso ((H.prod H.toPseudofunctor).mapComp (f ×ₘ g)
          (h ×ₘ l)))
        (MB'.tensor.mapComp (H.map f ×ₘ H.map g) (H.map h ×ₘ H.map l)).hom).symm
  exact (congrArg (_ ≫ ·) (hcomp_vcomp _ _ _ _).symm).trans
    ((whiskerRight_hcomp _ _ _).symm.trans ((congrArg (hcomp · _)
      (image_vcomp MB'.tensor p₁ p₂).symm).trans ((hcomp_middle _ _ _).trans
        ((congrArg (hcomp _) (hc.trans (Category.assoc _ _ _).symm)).trans
          ((hcomp_whiskerLeft _ _ _).trans (congrArg (· ≫ _) ((hcomp_middle _ _ _).symm.trans
            (congrArg (hcomp · _) ((image_whiskerLeft MB'.tensor _ q).symm.trans
              (congrArg (image MB'.tensor) hv))))))))))

/-- A square followed by that of an identity is the square. -/
theorem vcomp_oneSquare_right {f' : MB'.tensorUnit.unit ⟶ MB'.tensorUnit.unit}
    {f : MB.tensorUnit.unit ⟶ MB.tensorUnit.unit}
    (σ : f' ≫ H.ι.hom ⟶ H.ι.hom ≫ H.map f) :
    (ρ_ f').inv ▷ H.ι.hom ≫ vcomp σ (oneSquare H) ≫ H.ι.hom ◁
        (H.mapComp f (𝟙 MB.tensorUnit.unit)).inv =
      σ ≫ H.ι.hom ◁ H.map₂ (ρ_ f).inv := by
  simp only [vcomp, oneSquare, Pseudofunctor.mapComp_id_right_inv, Bicategory.whiskerLeft_comp]
  calc _ = 𝟙 _ ⊗≫ ((f' ≫ H.ι.hom) ◁ (H.mapId MB.tensorUnit.unit).inv ≫
      σ ▷ H.map (𝟙 MB.tensorUnit.unit)) ⊗≫
        H.ι.hom ◁ H.map f ◁ (H.mapId MB.tensorUnit.unit).hom ⊗≫ H.ι.hom ◁ H.map₂ (ρ_ f).inv := by
        bicategory
    _ = 𝟙 _ ⊗≫ σ ⊗≫ H.ι.hom ◁ H.map f ◁ ((H.mapId MB.tensorUnit.unit).inv ≫
        (H.mapId MB.tensorUnit.unit).hom) ⊗≫
        H.ι.hom ◁ H.map₂ (ρ_ f).inv := by
        rw [whisker_exchange]
        bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

/-- The square of an identity followed by a square is the square. -/
theorem vcomp_oneSquare_left {f' : MB'.tensorUnit.unit ⟶ MB'.tensorUnit.unit}
    {f : MB.tensorUnit.unit ⟶ MB.tensorUnit.unit}
    (σ : f' ≫ H.ι.hom ⟶ H.ι.hom ≫ H.map f) :
    (λ_ f').inv ▷ H.ι.hom ≫ vcomp (oneSquare H) σ ≫ H.ι.hom ◁
        (H.mapComp (𝟙 MB.tensorUnit.unit) f).inv =
      σ ≫ H.ι.hom ◁ H.map₂ (λ_ f).inv := by
  simp only [vcomp, oneSquare, Pseudofunctor.mapComp_id_left_inv, Bicategory.whiskerLeft_comp]
  calc _ = 𝟙 _ ⊗≫ σ ⊗≫ H.ι.hom ◁ ((H.mapId MB.tensorUnit.unit).inv ≫
      (H.mapId MB.tensorUnit.unit).hom) ▷ H.map f ⊗≫
        H.ι.hom ◁ H.map₂ (λ_ f).inv := by
        bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

/-- A pair of 2-morphisms, as a 2-morphism of the product. -/
abbrev cellPair {a b a₁ b₁ : M'} {x y : a ⟶ b} {x₁ y₁ : a₁ ⟶ b₁} (s : x ⟶ y) (t : x₁ ⟶ y₁) :
    ((x ×ₘ x₁ : (a, a₁) ⟶ (b, b₁)) ⟶ (y ×ₘ y₁)) :=
  s ×ₘ t

/-- `ι ⊗ ι` with the left factor first. -/
def splitLeftFirst : MB'.tensor.map (H.ι.hom ×ₘ H.ι.hom) ≅
    MB'.tensor.map (H.ι.hom ×ₘ 𝟙 MB'.tensorUnit.unit) ≫ MB'.tensor.map
        (𝟙 (H.obj MB.tensorUnit.unit) ×ₘ H.ι.hom) :=
  MB'.tensor.map₂Iso (Iso.prod (ρ_ H.ι.hom).symm (λ_ H.ι.hom).symm) ≪≫
    MB'.tensor.mapComp (H.ι.hom ×ₘ 𝟙 MB'.tensorUnit.unit) (𝟙 (H.obj MB.tensorUnit.unit) ×ₘ H.ι.hom)

/-- `ι ⊗ ι` with the right factor first. -/
def splitRightFirst : MB'.tensor.map (H.ι.hom ×ₘ H.ι.hom) ≅
    MB'.tensor.map (𝟙 MB'.tensorUnit.unit ×ₘ H.ι.hom) ≫ MB'.tensor.map
        (H.ι.hom ×ₘ 𝟙 (H.obj MB.tensorUnit.unit)) :=
  MB'.tensor.map₂Iso (Iso.prod (λ_ H.ι.hom).symm (ρ_ H.ι.hom).symm) ≪≫
    MB'.tensor.mapComp (𝟙 MB'.tensorUnit.unit ×ₘ H.ι.hom) (H.ι.hom ×ₘ 𝟙 (H.obj MB.tensorUnit.unit))

/-- The change of 1-morphism carrying the squares of the right unitor to those of the target. -/
def rightComparison : unitPair H ≫ H.map (MB.tensorUnit.rApp MB.tensorUnit.unit) ≅
    MB'.tensorUnit.rApp MB'.tensorUnit.unit ≫ H.ι.hom :=
  α_ _ _ _ ≪≫ whiskerRightIso (splitLeftFirst H) _ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso _
      (H.δ MB.tensorUnit.unit) ≪≫
    MB'.tensorUnit.rightUnitor.hom.naturality H.ι.hom

/-- The change of 1-morphism carrying the squares of the left unitor to those of the target. -/
def leftComparison : unitPair H ≫ H.map (MB.tensorUnit.lApp MB.tensorUnit.unit) ≅
    MB'.tensorUnit.lApp MB'.tensorUnit.unit ≫ H.ι.hom :=
  α_ _ _ _ ≪≫ whiskerRightIso (splitRightFirst H) _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ (H.γ MB.tensorUnit.unit).symm ≪≫ MB'.tensorUnit.leftUnitor.hom.naturality
        H.ι.hom

/-- The squares of the right unitor correspond. -/
theorem rightComparison_square {f' : MB'.tensorUnit.unit ⟶ MB'.tensorUnit.unit}
    {f : MB.tensorUnit.unit ⟶ MB.tensorUnit.unit}
    (σ : f' ≫ H.ι.hom ⟶ H.ι.hom ≫ H.map f) :
    MB'.tensor.map (f' ×ₘ 𝟙 MB'.tensorUnit.unit) ◁ (rightComparison H).hom ≫
        hcomp (rightSquare MB'.tensorUnit f').hom σ =
      hcomp (pairSquare H σ (oneSquare H)) (image H.toPseudofunctor
          (rightSquare MB.tensorUnit f).hom) ≫
        (rightComparison H).hom ▷ H.map f := by
  let A : (f' ×ₘ 𝟙 MB'.tensorUnit.unit) ≫ (H.ι.hom ×ₘ 𝟙 MB'.tensorUnit.unit) ⟶
      (H.ι.hom ×ₘ 𝟙 MB'.tensorUnit.unit) ≫ (H.map f ×ₘ 𝟙 MB'.tensorUnit.unit) :=
    cellPair σ (𝟙 (𝟙 MB'.tensorUnit.unit ≫ 𝟙 MB'.tensorUnit.unit))
  let A' : (H.map f ×ₘ 𝟙 MB'.tensorUnit.unit) ≫ (𝟙 (H.obj MB.tensorUnit.unit) ×ₘ H.ι.hom) ⟶
      (𝟙 (H.obj MB.tensorUnit.unit) ×ₘ H.ι.hom) ≫ (H.map f ×ₘ H.map (𝟙 MB.tensorUnit.unit)) :=
    cellPair ((ρ_ (H.map f)).hom ≫ (λ_ (H.map f)).inv) (oneSquare H)
  have hκ : MB'.tensor.map (f' ×ₘ 𝟙 MB'.tensorUnit.unit) ◁ (splitLeftFirst H).hom ≫
      hcomp (image MB'.tensor A) (image MB'.tensor A') =
    image MB'.tensor (cellPair σ (oneSquare H)) ≫
      (splitLeftFirst H).hom ▷ MB'.tensor.map (H.map f ×ₘ H.map (𝟙 MB.tensorUnit.unit)) := by
    refine reindex_image_hcomp MB'.tensor (p := cellPair (ρ_ H.ι.hom).inv (λ_ H.ι.hom).inv)
      (σ := cellPair σ (oneSquare H)) (A := A) (A' := A') (Prod.ext ?_ ?_)
    · change f' ◁ (ρ_ H.ι.hom).inv ≫ hcomp σ ((ρ_ (H.map f)).hom ≫ (λ_ _).inv) =
        σ ≫ (ρ_ H.ι.hom).inv ▷ H.map f
      simp only [hcomp]
      bicategory
    · change 𝟙 MB'.tensorUnit.unit ◁ (λ_ H.ι.hom).inv ≫ hcomp (𝟙 (𝟙 MB'.tensorUnit.unit ≫
        𝟙 MB'.tensorUnit.unit)) (oneSquare H) =
        oneSquare H ≫ (λ_ H.ι.hom).inv ▷ H.map (𝟙 MB.tensorUnit.unit)
      simp only [hcomp, oneSquare]
      bicategory
  refine reindex_trans (hcomp_assoc _ _ _) (reindex_trans (reindex_hcomp_right hκ _)
    (reindex_trans (hcomp_assoc _ _ _) (reindex_trans (reindex_hcomp_left _
      (ρ₁ := (MB'.tensorUnit.rightUnitor.hom.naturality (H.map f)).hom) ?_) ?_)))
  · exact H.δ_naturality f
  · have hA : image (Bicategory.Prod.sectL M' MB'.tensorUnit.unit).toPseudofunctor σ = A := by
      refine Prod.ext ?_ ?_ <;> simp only [image, A, prod_comp, CategoryTheory.prod_Hom,
        Prod.sectL_mapComp_inv, Prod.sectL_map₂, Prod.sectL_mapComp_hom]
      · exact ((Category.id_comp _).trans (Category.comp_id _))
      · exact (congrArg (_ ≫ ·) (Category.id_comp _)).trans (ρ_ (𝟙 MB'.tensorUnit.unit)).hom_inv_id
    exact (congrArg (fun m => _ ≫ hcomp _ m) (image_id σ).symm).trans
      ((trans_square MB'.tensorUnit.rightUnitor.hom σ).trans (congrArg (fun m => hcomp m _ ≫ _)
        ((image_comp _ _ σ).trans (congrArg (image MB'.tensor) hA))))

/-- The squares of the left unitor correspond. -/
theorem leftComparison_square {f' : MB'.tensorUnit.unit ⟶ MB'.tensorUnit.unit}
    {f : MB.tensorUnit.unit ⟶ MB.tensorUnit.unit}
    (σ : f' ≫ H.ι.hom ⟶ H.ι.hom ≫ H.map f) :
    MB'.tensor.map (𝟙 MB'.tensorUnit.unit ×ₘ f') ◁ (leftComparison H).hom ≫
        hcomp (MB'.tensorUnit.leftUnitor.hom.naturality f').hom σ =
      hcomp (pairSquare H (oneSquare H) σ)
          (image H.toPseudofunctor (MB.tensorUnit.leftUnitor.hom.naturality f).hom) ≫
        (leftComparison H).hom ▷ H.map f := by
  let A : (𝟙 MB'.tensorUnit.unit ×ₘ f') ≫ (𝟙 MB'.tensorUnit.unit ×ₘ H.ι.hom) ⟶
      (𝟙 MB'.tensorUnit.unit ×ₘ H.ι.hom) ≫ (𝟙 MB'.tensorUnit.unit ×ₘ H.map f) :=
    cellPair (𝟙 (𝟙 MB'.tensorUnit.unit ≫ 𝟙 MB'.tensorUnit.unit)) σ
  let A' : (𝟙 MB'.tensorUnit.unit ×ₘ H.map f) ≫ (H.ι.hom ×ₘ 𝟙 (H.obj MB.tensorUnit.unit)) ⟶
      (H.ι.hom ×ₘ 𝟙 (H.obj MB.tensorUnit.unit)) ≫ (H.map (𝟙 MB.tensorUnit.unit) ×ₘ H.map f) :=
    cellPair (oneSquare H) ((ρ_ (H.map f)).hom ≫ (λ_ (H.map f)).inv)
  have hκ : MB'.tensor.map (𝟙 MB'.tensorUnit.unit ×ₘ f') ◁ (splitRightFirst H).hom ≫
      hcomp (image MB'.tensor A) (image MB'.tensor A') =
    image MB'.tensor (cellPair (oneSquare H) σ) ≫
      (splitRightFirst H).hom ▷ MB'.tensor.map (H.map (𝟙 MB.tensorUnit.unit) ×ₘ H.map f) := by
    refine reindex_image_hcomp MB'.tensor (p := cellPair (λ_ H.ι.hom).inv (ρ_ H.ι.hom).inv)
      (σ := cellPair (oneSquare H) σ) (A := A) (A' := A') (Prod.ext ?_ ?_)
    · change 𝟙 MB'.tensorUnit.unit ◁ (λ_ H.ι.hom).inv ≫ hcomp (𝟙 (𝟙 MB'.tensorUnit.unit ≫
        𝟙 MB'.tensorUnit.unit)) (oneSquare H) =
        oneSquare H ≫ (λ_ H.ι.hom).inv ▷ H.map (𝟙 MB.tensorUnit.unit)
      simp only [hcomp, oneSquare]
      bicategory
    · change f' ◁ (ρ_ H.ι.hom).inv ≫ hcomp σ ((ρ_ (H.map f)).hom ≫ (λ_ _).inv) =
        σ ≫ (ρ_ H.ι.hom).inv ▷ H.map f
      simp only [hcomp]
      bicategory
  refine reindex_trans (hcomp_assoc _ _ _) (reindex_trans (reindex_hcomp_right hκ _)
    (reindex_trans (hcomp_assoc _ _ _) (reindex_trans (reindex_hcomp_left _
      (ρ₁ := (MB'.tensorUnit.leftUnitor.hom.naturality (H.map f)).hom)
      (reindex_symm (ε := H.γ MB.tensorUnit.unit) ?_)) ?_)))
  · exact H.γ_naturality f
  · have hA : image (Bicategory.Prod.sectR MB'.tensorUnit.unit M').toPseudofunctor σ = A := by
      refine Prod.ext ?_ ?_ <;> simp only [image, A, prod_comp, CategoryTheory.prod_Hom,
        Prod.sectR_mapComp_inv, Prod.sectR_map₂, Prod.sectR_mapComp_hom]
      · exact (congrArg (_ ≫ ·) (Category.id_comp _)).trans (ρ_ (𝟙 MB'.tensorUnit.unit)).hom_inv_id
      · exact ((Category.id_comp _).trans (Category.comp_id _))
    exact (congrArg (fun m => _ ≫ hcomp _ m) (image_id σ).symm).trans
      ((trans_square MB'.tensorUnit.leftUnitor.hom σ).trans (congrArg (fun m => hcomp m _ ≫ _)
        ((image_comp _ _ σ).trans (congrArg (image MB'.tensor) hA))))

variable (θ : MB.tensorUnit.lApp MB.tensorUnit.unit ≅ MB.tensorUnit.rApp MB.tensorUnit.unit)

/-- The identification of the unitors of the target induced by one of the source. -/
theorem exists_inducedTheta : ∃ θ' : MB'.tensorUnit.lApp MB'.tensorUnit.unit ≅ MB'.tensorUnit.rApp
    MB'.tensorUnit.unit,
    (rightComparison H).hom =
      unitPair H ◁ H.map₂ θ.inv ≫ (leftComparison H).hom ≫ θ'.hom ▷ H.ι.hom := by
  refine ⟨(H.ι.postcompEquivalence _).functor.preimageIso
    ((leftComparison H).symm ≪≫ whiskerLeftIso _ (H.map₂Iso θ) ≪≫ rightComparison H), ?_⟩
  have h : ((H.ι.postcompEquivalence _).functor.preimageIso
      ((leftComparison H).symm ≪≫ whiskerLeftIso _ (H.map₂Iso θ) ≪≫
        rightComparison H)).hom ▷ H.ι.hom = _ :=
    (H.ι.postcompEquivalence _).functor.map_preimage _
  rw [h]
  exact ((congrArg (_ ≫ ·) (Iso.hom_inv_id_assoc (leftComparison H) _)).trans
    ((whiskerLeftIso (unitPair H) (H.map₂Iso θ)).inv_hom_id_assoc _)).symm

variable {θ}
  {θ' : MB'.tensorUnit.lApp MB'.tensorUnit.unit ≅ MB'.tensorUnit.rApp MB'.tensorUnit.unit}

/-- The squares of the left unitor, read on the right one, correspond. -/
theorem leftSquare_square
    (hθ : (rightComparison H).hom =
      unitPair H ◁ H.map₂ θ.inv ≫ (leftComparison H).hom ≫ θ'.hom ▷ H.ι.hom)
    {f' : MB'.tensorUnit.unit ⟶ MB'.tensorUnit.unit}
    {f : MB.tensorUnit.unit ⟶ MB.tensorUnit.unit} (σ : f' ≫ H.ι.hom ⟶ H.ι.hom ≫ H.map f) :
    MB'.tensor.map (𝟙 MB'.tensorUnit.unit ×ₘ f') ◁ (rightComparison H).hom ≫
        hcomp (leftSquare MB'.tensorUnit θ' f').hom σ =
      hcomp (pairSquare H (oneSquare H) σ) (image H.toPseudofunctor
          (leftSquare MB.tensorUnit θ f).hom) ≫
        (rightComparison H).hom ▷ H.map f := by
  rw [hθ]
  refine reindex_trans (reindex_hcomp_left _ (reindex_image H.toPseudofunctor
    (σ₁ := (MB.tensorUnit.leftUnitor.hom.naturality f).hom) ?_))
    (reindex_trans (leftComparison_square H σ) (reindex_hcomp_right ?_ σ))
  · exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (whiskerRightIso θ f).hom_inv_id).trans (Category.comp_id _))))).symm
  · exact (whiskerLeftIso (MB'.tensor.map (𝟙 MB'.tensorUnit.unit ×ₘ f')) θ').hom_inv_id_assoc _

/-- Squares of the source and the target that `rightComparison` carries into each other. -/
def Corresponds {x' : MB'.tensorObj MB'.tensorUnit.unit MB'.tensorUnit.unit ⟶
    MB'.tensorObj MB'.tensorUnit.unit MB'.tensorUnit.unit}
    {x : MB.tensorObj MB.tensorUnit.unit MB.tensorUnit.unit ⟶
        MB.tensorObj MB.tensorUnit.unit MB.tensorUnit.unit}
    {y' : MB'.tensorUnit.unit ⟶ MB'.tensorUnit.unit} {y : MB.tensorUnit.unit ⟶ MB.tensorUnit.unit}
    (X : x' ≫ unitPair H ⟶ unitPair H ≫ H.map x)
    (T : x' ≫ MB'.tensorUnit.rApp MB'.tensorUnit.unit ⟶ MB'.tensorUnit.rApp MB'.tensorUnit.unit ≫
        y')
    (T₀ : x ≫ MB.tensorUnit.rApp MB.tensorUnit.unit ⟶ MB.tensorUnit.rApp MB.tensorUnit.unit ≫ y)
    (σ : y' ≫ H.ι.hom ⟶ H.ι.hom ≫ H.map y) : Prop :=
  x' ◁ (rightComparison H).hom ≫ hcomp T σ =
    hcomp X (image H.toPseudofunctor T₀) ≫ (rightComparison H).hom ▷ H.map y

variable {H}
variable {x' z' x₁' : MB'.tensorObj MB'.tensorUnit.unit MB'.tensorUnit.unit ⟶
    MB'.tensorObj MB'.tensorUnit.unit MB'.tensorUnit.unit}
  {x z x₁ : MB.tensorObj MB.tensorUnit.unit MB.tensorUnit.unit ⟶
    MB.tensorObj MB.tensorUnit.unit MB.tensorUnit.unit}
  {y' q' : MB'.tensorUnit.unit ⟶ MB'.tensorUnit.unit}
  {y q : MB.tensorUnit.unit ⟶ MB.tensorUnit.unit}
  {X : x' ≫ unitPair H ⟶ unitPair H ≫ H.toPseudofunctor.map x}
  {T : x' ≫ MB'.tensorUnit.rApp MB'.tensorUnit.unit ⟶
    MB'.tensorUnit.rApp MB'.tensorUnit.unit ≫ y'}
  {T₀ : x ≫ MB.tensorUnit.rApp MB.tensorUnit.unit ⟶ MB.tensorUnit.rApp MB.tensorUnit.unit ≫ y}
  {σ : y' ≫ H.ι.hom ⟶ H.ι.hom ≫ H.toPseudofunctor.map y}

/-- Corresponding squares paste to corresponding squares. -/
theorem Corresponds.vcomp (h : Corresponds H X T T₀ σ)
    {Z : z' ≫ unitPair H ⟶ unitPair H ≫ H.map z}
    {R : z' ≫ MB'.tensorUnit.rApp MB'.tensorUnit.unit ⟶ MB'.tensorUnit.rApp MB'.tensorUnit.unit ≫
        q'}
    {R₀ : z ≫ MB.tensorUnit.rApp MB.tensorUnit.unit ⟶ MB.tensorUnit.rApp MB.tensorUnit.unit ≫ q}
    {τ : q' ≫ H.ι.hom ⟶ H.ι.hom ≫ H.map q}
    (h' : Corresponds H Z R R₀ τ) :
    Corresponds H (EndSquare.vcomp X Z ≫ unitPair H ◁ (H.mapComp x z).inv)
      (EndSquare.vcomp T R) (EndSquare.vcomp T₀ R₀)
      (EndSquare.vcomp σ τ ≫ H.ι.hom ◁ (H.mapComp y q).inv) := by
  unfold Corresponds at h h' ⊢
  have hi : (H.mapComp x z).inv ▷ H.map (MB.tensorUnit.rApp MB.tensorUnit.unit) ≫
      image H.toPseudofunctor (EndSquare.vcomp T₀ R₀) =
      EndSquare.vcomp (image H.toPseudofunctor T₀) (image H.toPseudofunctor R₀) ≫
        H.map (MB.tensorUnit.rApp MB.tensorUnit.unit) ◁ (H.mapComp y q).inv := by
    rw [← cancel_mono (H.map (MB.tensorUnit.rApp MB.tensorUnit.unit) ◁ (H.mapComp y q).hom),
        Category.assoc,
      image_vcomp,
      Category.assoc, ← Bicategory.whiskerLeft_comp, Iso.inv_hom_id, Bicategory.whiskerLeft_id,
      inv_hom_whiskerRight_assoc, Category.comp_id]
  rw [hcomp_whiskerLeft, hcomp_vcomp, hcomp_middle, hi, hcomp_whiskerLeft, hcomp_vcomp,
    ← Category.assoc, reindex_vcomp h h', Category.assoc, Category.assoc, whisker_exchange]

/-- Corresponding squares on 2-morphisms of their sources. -/
theorem Corresponds.precomp (h : Corresponds H X T T₀ σ) {a : x₁' ⟶ x'} {b : x₁ ⟶ x}
    {X₁ : x₁' ≫ unitPair H ⟶ unitPair H ≫ H.map x₁}
    (hX : a ▷ unitPair H ≫ X = X₁ ≫ unitPair H ◁ H.map₂ b) :
    Corresponds H X₁ (a ▷ MB'.tensorUnit.rApp MB'.tensorUnit.unit ≫
        T) (b ▷ MB.tensorUnit.rApp MB.tensorUnit.unit ≫ T₀) σ := by
  unfold Corresponds at h ⊢
  rw [whiskerRight_hcomp, whisker_exchange_assoc, h, ← Category.assoc, ← whiskerRight_hcomp,
    hX, hcomp_middle, image_whiskerRight]

variable (H)
variable (hθ : (rightComparison H).hom =
  unitPair H ◁ H.toPseudofunctor.map₂ θ.inv ≫ (leftComparison H).hom ≫ θ'.hom ▷ H.ι.hom)
variable {f' g' : MB'.tensorUnit.unit ⟶ MB'.tensorUnit.unit}
  {f g : MB.tensorUnit.unit ⟶ MB.tensorUnit.unit}
  (σ : f' ≫ H.ι.hom ⟶ H.ι.hom ≫ H.toPseudofunctor.map f)
  (τ : g' ≫ H.ι.hom ⟶ H.ι.hom ≫ H.toPseudofunctor.map g)

include hθ

/-- The first readings correspond. -/
theorem leftFirst_corresponds :
    Corresponds H (pairSquare H σ τ) (MB'.tensorUnit.endTensorLeftFirst θ' f' g').inv
      (MB.tensorUnit.endTensorLeftFirst θ f g).inv
      (vcomp σ τ ≫ H.ι.hom ◁ (H.mapComp f g).inv) := by
  rw [endTensorLeftFirst_inv_eq, endTensorLeftFirst_inv_eq]
  refine (Corresponds.vcomp (rightComparison_square H σ)
    (leftSquare_square H hθ τ)).precomp ?_
  rw [Bicategory.comp_whiskerRight, Category.assoc, ← Category.assoc (Y := _ ≫ unitPair H)]
  simp only [Category.assoc]
  rw [reassoc_of% (pairSquare_vcomp H σ (oneSquare H) (oneSquare H) τ),
    reassoc_of% (pairSquare_naturality H (vcomp_oneSquare_right H σ) (vcomp_oneSquare_left H τ))]
  simp

/-- The second readings correspond. -/
theorem rightFirst_corresponds :
    Corresponds H (pairSquare H σ τ) (MB'.tensorUnit.endTensorRightFirst θ' f' g').inv
      (MB.tensorUnit.endTensorRightFirst θ f g).inv
      (vcomp τ σ ≫ H.ι.hom ◁ (H.mapComp g f).inv) := by
  rw [endTensorRightFirst_inv_eq, endTensorRightFirst_inv_eq]
  refine (Corresponds.vcomp (leftSquare_square H hθ τ)
    (rightComparison_square H σ)).precomp ?_
  rw [Bicategory.comp_whiskerRight, Category.assoc,
    reassoc_of% (pairSquare_vcomp H (oneSquare H) τ σ (oneSquare H)),
    reassoc_of% (pairSquare_naturality H (vcomp_oneSquare_left H σ) (vcomp_oneSquare_right H τ))]
  simp

/-- The interchanges correspond under squares over `ι`. -/
theorem endSwap_square [IsIso σ] [IsIso τ] :
    (MB'.tensorUnit.endSwap θ' f' g').hom ▷ H.ι.hom ≫ vcomp τ σ ≫ H.ι.hom ◁ (H.mapComp g f).inv =
      vcomp σ τ ≫ H.ι.hom ◁ (H.mapComp f g).inv ≫
        H.ι.hom ◁ H.map₂ (MB.tensorUnit.endSwap θ f g).hom := by
  have hl := leftFirst_corresponds H hθ σ τ
  have hr := rightFirst_corresponds H hθ σ τ
  unfold Corresponds at hl hr
  rw [← endTensorLeftFirst_inv_endSwap, ← endTensorLeftFirst_inv_endSwap, hcomp_middle,
    image_whiskerLeft, hcomp_whiskerLeft, Category.assoc, whisker_exchange,
    ← reassoc_of% hl, ← hcomp_whiskerLeft, cancel_epi] at hr
  simp only [hcomp, Category.assoc, cancel_epi, cancel_mono] at hr
  exact (precompEquivalenceOfIso (MB'.tensorUnit.rUnitIso MB'.tensorUnit.unit).symm
      (MB'.tensorUnit.rCounitIso MB'.tensorUnit.unit)
    (H.obj MB.tensorUnit.unit)).functor.map_injective hr

omit hθ in
/-- **A monoidal homomorphism carries the interchange of endomorphisms of the unit to the
interchange.** -/
theorem map_endSwap (θ' : MB'.tensorUnit.lApp MB'.tensorUnit.unit ≅ MB'.tensorUnit.rApp
    MB'.tensorUnit.unit) (f g : EndMonoidal MB.tensorUnit.unit) :
    let Φ := H.endFunctor MB.tensorUnit.unit ⋙ H.ι.endFunctor
    Functor.LaxMonoidal.μ Φ f g ≫ Φ.map (MB.tensorUnit.endSwap θ f g).hom =
      (MB'.tensorUnit.endSwap θ' (Φ.obj f) (Φ.obj g)).hom ≫ Functor.LaxMonoidal.μ Φ g f := by
  intro Φ
  obtain ⟨θ₀, hθ⟩ := exists_inducedTheta H θ
  rw [endSwap_eq_endSwap MB'.tensorUnit θ₀ θ']
  have hμ : ∀ f g : EndMonoidal MB.tensorUnit.unit,
      (Functor.LaxMonoidal.μ Φ f g) ▷ H.ι.hom ≫ conjSquare H.ι (H.map (f ≫ g)) =
        vcomp (conjSquare H.ι (H.map f)) (conjSquare H.ι (H.map g)) ≫
          H.ι.hom ◁ (H.mapComp f g).inv := fun f g => by
    change ((H.ι.endFunctorCompIso (H.map f) (H.map g)).hom ≫
        H.ι.hom ◁ (H.mapComp f g).inv ▷ H.ι.inv) ▷ H.ι.hom ≫ _ = _
    rw [Bicategory.comp_whiskerRight, Category.assoc, conjSquare_naturality,
      reassoc_of% conjSquare_comp H.ι (H.map f) (H.map g)]
  refine (H.ι.postcompEquivalence MB'.tensorUnit.unit).functor.map_injective ?_
  refine (cancel_mono (conjSquare H.ι (H.map (g ≫ f)))).1 ?_
  change (Functor.LaxMonoidal.μ Φ f g ≫ H.ι.hom ◁ H.map₂ (MB.tensorUnit.endSwap θ f g).hom ▷
      H.ι.inv) ▷ H.ι.hom ≫ _ = (_ ≫ Functor.LaxMonoidal.μ Φ g f) ▷ H.ι.hom ≫ _
  exact ((congrArg (· ≫ _) (Bicategory.comp_whiskerRight _ _ _)).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (conjSquare_naturality _ _)).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hμ f g)).trans
          (Category.assoc _ _ _)))))).trans
    ((endSwap_square H hθ (conjSquare H.ι (H.map f)) (conjSquare H.ι (H.map g))).symm.trans
      ((congrArg (_ ≫ ·) (hμ g f).symm).trans ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ _) (Bicategory.comp_whiskerRight _ _ _).symm))))

end HigherFusion.UnitBraiding

end
