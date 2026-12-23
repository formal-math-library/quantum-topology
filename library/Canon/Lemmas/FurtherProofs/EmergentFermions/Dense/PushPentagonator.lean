/-
The pentagonator passes forward along a dense local equivalence.
-/
import Canon.Lemmas.Bicategory.OverUnder
import Canon.Lemmas.Checks.MonoidalBicategory.Pentagonator
import Canon.Lemmas.FurtherProofs.EmergentFermions.Dense.PentagonOver
import Canon.Lemmas.FurtherProofs.EmergentFermions.Dense.PushUnit
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.AdjointNaturality
import Canon.Lemmas.FurtherProofs.EmergentFermions.Reflect.PentagonatorOver

/-!
# The pentagonator passes forward

Let `J` be a pseudofunctor from a monoidal bicategory that is an equivalence on every category of
1-morphisms and whose values cover all objects, with an equivalence between `J x ⊗ J y` and
`J (x ⊗ y)` that is compatible with associators. Then the associator of the target has a
pentagonator that satisfies (HTA1).

## Main definitions and results

* `FurtherProofs.EmergentFermions.pentagonUnder`: the pentagon cell at images, natural for images.
* `FurtherProofs.EmergentFermions.exists_pushed_pentagonator`: the pentagonator.
-/

universe w w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory Limits MonoidalHomomorphismData
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace FurtherProofs.EmergentFermions

section Under

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M']
  {S : TensorAssociator M} {S' : TensorAssociator M'} {U : TensorUnit S} {U' : TensorUnit S'}
  (H : MonoidalHomomorphismData U U') (π : Pentagonator S)

/-- The end of the squares over the pentagon cells is an equivalence. -/
theorem isEquivalence_pentagonLastEnd (A B C D : M) :
    Bicategory.IsEquivalence (H.tensorEnd (𝟙 (H.obj A))
      (H.tensorEnd (𝟙 (H.obj B)) (H.tensorEnd (𝟙 (H.obj C)) (𝟙 (H.obj D))))) :=
  isEquivalence_tensorEnd (.id _) (isEquivalence_tensorEnd (.id _)
    (isEquivalence_tensorEnd (.id _) (.id _)))

/-- The pentagon cell at images, under that of a pentagonator. -/
def pentagonUnder (A B C D : M) :
    S'.tensorHom (S'.assocApp (H.obj A) (H.obj B) (H.obj C)) (𝟙 (H.obj D)) ≫
        S'.assocApp (H.obj A) (S'.tensorObj (H.obj B) (H.obj C)) (H.obj D) ≫
          S'.tensorHom (𝟙 (H.obj A)) (S'.assocApp (H.obj B) (H.obj C) (H.obj D)) ≅
      S'.assocApp (S'.tensorObj (H.obj A) (H.obj B)) (H.obj C) (H.obj D) ≫
        S'.assocApp (H.obj A) (H.obj B) (S'.tensorObj (H.obj C) (H.obj D)) :=
  Pseudofunctor.under₂Iso (isEquivalence_pentagonLastEnd H A B C D)
    (pentagonSourceOver (𝟙 (H.obj A)) (𝟙 (H.obj B)) (𝟙 (H.obj C)) (𝟙 (H.obj D)))
    (pentagonTargetOver (𝟙 (H.obj A)) (𝟙 (H.obj B)) (𝟙 (H.obj C)) (𝟙 (H.obj D)))
    (π.app A B C D)

/-- The pentagon cells at images lie under the pentagonator. -/
theorem overCell_pentagonUnder (A B C D : M) :
    H.toPseudofunctor.OverCell
      (pentagonSourceOver (𝟙 (H.obj A)) (𝟙 (H.obj B)) (𝟙 (H.obj C)) (𝟙 (H.obj D)))
      (pentagonTargetOver (𝟙 (H.obj A)) (𝟙 (H.obj B)) (𝟙 (H.obj C)) (𝟙 (H.obj D)))
      (pentagonUnder H π A B C D).hom (π.app A B C D).hom :=
  Pseudofunctor.overCell_under₂ (isEquivalence_pentagonLastEnd H A B C D) _ _ _

/-- The pentagon cells at images are natural for images. -/
theorem pentagonUnder_natural {A B C D A' B' C' D' : M} (f : A ⟶ A') (g : B ⟶ B') (h : C ⟶ C')
    (l : D ⟶ D') :
    S'.tensorHom (S'.tensorHom (S'.tensorHom (H.map f) (H.map g)) (H.map h)) (H.map l) ◁
          (pentagonUnder H π A' B' C' D').hom ≫
        (S'.pentagonTargetNat (H.map f) (H.map g) (H.map h) (H.map l)).hom =
      (S'.pentagonSourceNat (H.map f) (H.map g) (H.map h) (H.map l)).hom ≫
        (pentagonUnder H π A B C D).hom ▷
          S'.tensorHom (H.map f) (S'.tensorHom (H.map g) (S'.tensorHom (H.map h) (H.map l))) :=
  Pseudofunctor.OverCell.unique_under (isEquivalence_pentagonLastEnd H A' B' C' D')
    (((overCell_pentagonUnder H π A' B' C' D').whiskerLeft _).comp (overCell_pentagonTargetNat
      (idNat (H.map f)) (idNat (H.map g)) (idNat (H.map h)) (idNat (H.map l))))
    ((overCell_pentagonSourceNat (idNat (H.map f)) (idNat (H.map g)) (idNat (H.map h))
      (idNat (H.map l))).comp ((overCell_pentagonUnder H π A B C D).whiskerRight _))
    (π.naturality f g h l)

end Under

section Push

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {MB : MonoidalBicategory B}
  {N : Type u₂} [Bicategory.{w₂, v₂} N] [∀ a b : N, Preadditive (a ⟶ b)]
  {k : Type w} [Field k] [∀ a b : N, Linear k (a ⟶ b)] {MN₀ : MonoidalBicategory N}
  (hN : MN₀.IsLinear k) (hid : ∀ a b : N, IsIdempotentComplete (a ⟶ b))
  [∀ a b : N, HasFiniteBiproducts (a ⟶ b)]
  {J : B ⥤ᵖ N} [∀ a b, (J.mapFunctor a b).IsEquivalence]
  (hJ : ∀ X, ∃ c : ObjectCover J.obj X, ∑ i, c.part i = 𝟙 (𝟙 X))
  (χ : Bicategory.Equivalence ((J.prod J).comp MN₀.tensor) (MB.tensor.comp J))
  {a : Bicategory.Equivalence (tensorLeftAssoc MN₀.tensor) (tensorRightAssoc MN₀.tensor)}
  {ω : ∀ x y z, TensorComparison.AssocCell (S := MB.toTensorAssociator) (S' := ⟨MN₀.tensor, a⟩)
    χ.hom x y z}
  (hω : TensorComparison.AssocCellNatural (S := MB.toTensorAssociator) (S' := ⟨MN₀.tensor, a⟩)
    χ.hom ω)

open Checks.MonoidalBicategory

include hN hJ hid hω

/-- **The pentagonator passes forward** along a dense local equivalence. -/
theorem exists_pushed_pentagonator :
    ∃ π : Pentagonator ⟨MN₀.tensor, a⟩, TensorComparison.HTA1 (S := MB.toTensorAssociator)
      (S' := ⟨MN₀.tensor, a⟩) χ.hom ω MB.pentagonator π := by
  have := hN.toLocallyLinear
  let S' : TensorAssociator N := ⟨MN₀.tensor, a⟩
  let U' : TensorUnit S' :=
    ⟨MN₀.tensorUnit.unit, MN₀.tensorUnit.leftUnitor, MN₀.tensorUnit.rightUnitor⟩
  obtain ⟨ι⟩ := exists_unit_image hN hid hJ χ
  obtain ⟨l, r, γ, δ, hγ, hδ⟩ := exists_unitOver (SA := MB.toTensorAssociator) U' J χ _ ι
  let H : MonoidalHomomorphismData (⟨_, l, r⟩ : TensorUnit MB.toTensorAssociator) U' :=
    { toPseudofunctor := J
      χ := χ
      ι := ι
      ω := ω
      ω_naturality := hω
      γ := γ
      γ_naturality := hγ
      δ := δ
      δ_naturality := hδ }
  let R (i : ((B × B) × B) × B) : ((N × N) × N) × N :=
    (((J.obj i.1.1.1, J.obj i.1.1.2), J.obj i.1.2), J.obj i.2)
  let θ : bracketing₁ MN₀.tensor ⟶ bracketing₄ MN₀.tensor := edge₁ S' ≫ edge₂ S' ≫ edge₃ S'
  let θ' : bracketing₁ MN₀.tensor ⟶ bracketing₄ MN₀.tensor := edge₄ S' ≫ edge₅ S'
  have hR (X : ((N × N) × N) × N) : ∃ c : ObjectCover R X, c.Splits (bracketing₁ MN₀.tensor) := by
    obtain ⟨a, ha⟩ := hJ X.1.1.1
    obtain ⟨b, hb⟩ := hJ X.1.1.2
    obtain ⟨c, hc⟩ := hJ X.1.2
    obtain ⟨d, hd⟩ := hJ X.2
    have ha' : a.Splits (Pseudofunctor.id N) := ha
    have hb' : b.Splits (Pseudofunctor.id N) := hb
    have hc' : c.Splits (Pseudofunctor.id N) := hc
    have hd' : d.Splits (Pseudofunctor.id N) := hd
    exact ⟨((a.prod b).prod c).prod d, ((ha'.tensor hN hb').tensor hN hc').tensor hN hd'⟩
  have he {i j : ((B × B) × B) × B} (c : R i ⟶ R j) :
      SquareComm (θ.naturality c) (θ'.naturality c)
        (pentagonUnder H MB.pentagonator i.1.1.1 i.1.1.2 i.1.2 i.2).hom
        (pentagonUnder H MB.pentagonator j.1.1.1 j.1.1.2 j.1.2 j.2).hom := by
    let u {x y : B} (g : J.obj x ⟶ J.obj y) : x ⟶ y := (J.mapFunctor x y).objPreimage g
    let e {x y : B} (g : J.obj x ⟶ J.obj y) : g ≅ J.map (u g) :=
      ((J.mapFunctor x y).objObjPreimageIso g).symm
    exact Pseudofunctor.StrongTrans.commutes_of_retract (θ := θ) (θ' := θ')
      (Retract.ofIso (Iso.prod (Iso.prod (Iso.prod (e c.1.1.1) (e c.1.1.2)) (e c.1.2)) (e c.2)))
      (pentagonUnder_natural H MB.pentagonator (u c.1.1.1) (u c.1.1.2) (u c.1.2) (u c.2))
  obtain ⟨m, hm, hm'⟩ := exists_isoFamily_of_cover k hR (θ := θ) (θ' := θ')
    (fun i => pentagonUnder H MB.pentagonator i.1.1.1 i.1.1.2 i.1.2 i.2) he
  let π : Pentagonator S' :=
    { app A B C D := m (((A, B), C), D)
      naturality f g h l := hm (((f ×ₘ g) ×ₘ h) ×ₘ l) }
  refine ⟨π, fun A B C D => ?_⟩
  have h := overCell_pentagonUnder H MB.pentagonator A B C D
  rw [← hm' (((A, B), C), D)] at h
  exact hta1_of_overCell (P := H) (π := MB.pentagonator) (π' := π) (.id _) (.id _) (.id _) (.id _) h

end Push

end FurtherProofs.EmergentFermions

end
