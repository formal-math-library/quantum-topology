/-
Monoidal homomorphisms over others along a third are equivalent to composites.
-/
import Canon.Lemmas.Bicategory.TransformationCubes
import Canon.Lemmas.FurtherProofs.EmergentFermions.Dense.AssociativityImages
import Canon.Lemmas.FurtherProofs.EmergentFermions.Dense.TensorOver
import Canon.Lemmas.FurtherProofs.EmergentFermions.HalfBraiding.Image
import Canon.Lemmas.FurtherProofs.EmergentFermions.Uniqueness.UnitCell

/-!
# Equivalences with a composite

Let `H`, `K` and `P` be monoidal homomorphisms with an equivalence `τ` from `K` to the composite of
`H` and `P`. If the tensor comparisons and the associativity cells of `K` lie over those of `H`
along `P`, then `τ` respects tensor products: its cells are the squares over the tensor comparisons,
and the square over an associativity cell is the cube of (MBTA1).

## Main definitions and results

* `FurtherProofs.EmergentFermions.TensorOver.transformation`: the monoidal transformation.
* `FurtherProofs.EmergentFermions.TensorOver.areTensorEquivalent`
-/

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Bicategory TensorComparison MonoidalHomomorphismData
open SymBicatComp (compMonoidal)
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace FurtherProofs.EmergentFermions

section Plain

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {E : Type u₂} [Bicategory.{w₂, v₂} E] (F : B ⥤ᵖ E)

/-- A composite square along a homomorphism, with its end factored and merged again, is a pasted
square. -/
theorem compOver_symm_eq_pasteNat {o₀ o₁ o₂ q₀ q₁ n₀ : E} {r₀ r₁ r₂ : B} {x : o₀ ⟶ o₁}
    {y : o₁ ⟶ o₂} {t : o₂ ⟶ F.obj r₂} {s : o₁ ⟶ q₁} {g : q₁ ⟶ F.obj r₁} {g' : q₀ ⟶ F.obj r₀}
    {p : r₀ ⟶ r₁} {q : r₁ ⟶ r₂} {z : o₀ ⟶ q₀} {f : q₀ ⟶ q₁} {z₀ : o₀ ⟶ n₀} {c : n₀ ⟶ q₀}
    {c' : n₀ ⟶ q₁} (m : y ≫ t ≅ (s ≫ g) ≫ F.map q) (n : x ≫ s ≅ z ≫ f)
    (C : f ≫ g ≅ g' ≫ F.map p) (e : z₀ ≫ c ≅ z) (d : c ≫ f ≅ c') (n' : z₀ ≫ c' ≅ x ≫ s)
    (h : n'.inv = n.hom ≫ e.inv ▷ f ≫ (α_ _ _ _).hom ≫ z₀ ◁ d.hom) :
    (F.compOver (pasteNat n C) m ≪≫
      whiskerRightIso ((α_ z₀ c g').symm ≪≫ whiskerRightIso e g').symm (F.map (p ≫ q)) ≪≫
        α_ _ _ _ ≪≫ whiskerLeftIso z₀ (whiskerLeftIso _ (F.mapComp p q) ≪≫ α_ _ _ _ ≪≫
          whiskerLeftIso c ((α_ _ _ _).symm ≪≫ whiskerRightIso C.symm _ ≪≫ α_ _ _ _) ≪≫
            (α_ _ _ _).symm ≪≫ whiskerRightIso d _)).symm =
      pasteNat n' ((α_ _ _ _).symm ≪≫ m.symm) := by
  obtain ⟨W, hW⟩ : ∃ W : (f ≫ g) ≫ F.map q ≅ g' ≫ F.map (p ≫ q), W =
    whiskerRightIso C _ ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso _ (F.mapComp p q).symm := ⟨_, rfl⟩
  rw [← Iso.symm_eq_iff, Iso.symm_symm_eq]
  ext
  calc
    _ = 𝟙 _ ⊗≫ x ◁ m.hom ⊗≫ n.hom ▷ g ▷ F.map q ⊗≫ (z ◁ W.hom ≫ e.inv ▷ (g' ≫ F.map (p ≫ q))) ⊗≫
          z₀ ◁ c ◁ W.inv ⊗≫ z₀ ◁ d.hom ▷ g ▷ F.map q ⊗≫ 𝟙 _ := by
      simp [pasteNat, Pseudofunctor.compOver, sqVPaste, hW, bicategoricalComp]
    _ = 𝟙 _ ⊗≫ x ◁ m.hom ⊗≫ n.hom ▷ g ▷ F.map q ⊗≫ e.inv ▷ f ▷ g ▷ F.map q ⊗≫
          z₀ ◁ c ◁ (W.hom ≫ W.inv) ⊗≫ z₀ ◁ d.hom ▷ g ▷ F.map q ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; bicategory
    _ = _ := by
      rw [Iso.hom_inv_id]
      simp only [pasteNat, Iso.symm_hom, Iso.trans_inv, Iso.symm_inv, whiskerRightIso_inv,
        whiskerLeftIso_inv, h]
      bicategory

/-- The image of a square with a factored end. -/
theorem mapSquare_inv_eq {o₀ o₁ q₀ q₁ n₀ : B} {x : o₀ ⟶ o₁} {s : o₁ ⟶ q₁} {z : o₀ ⟶ q₀}
    {f : q₀ ⟶ q₁} {z₀ : o₀ ⟶ n₀} {c : n₀ ⟶ q₀} {c' : n₀ ⟶ q₁} {n : x ≫ s ≅ z ≫ f}
    {e : z₀ ≫ c ≅ z} {d : c ≫ f ≅ c'} {n' : z₀ ≫ c' ≅ x ≫ s}
    (h : n'.inv = n.hom ≫ e.inv ▷ f ≫ (α_ _ _ _).hom ≫ z₀ ◁ d.hom) :
    (F.mapSquare n').inv = (F.mapSquare n).hom ≫
      ((F.mapComp z₀ c).symm ≪≫ F.map₂Iso e).inv ▷ F.map f ≫ (α_ _ _ _).hom ≫
        F.map z₀ ◁ ((F.mapComp c f).symm ≪≫ F.map₂Iso d).hom := by
  simp [Pseudofunctor.mapSquare, h, Pseudofunctor.map₂_whisker_right,
    Pseudofunctor.map₂_whisker_left, Pseudofunctor.map₂_associator]

/-- A tensored square with a factored end. -/
theorem tensorNat_inv_eq (S : TensorAssociator E) {o₀ o₁ q₀ q₁ n₀ o₀' o₁' q₀' q₁' n₀' : E}
    {x : o₀ ⟶ o₁} {s : o₁ ⟶ q₁} {z : o₀ ⟶ q₀} {f : q₀ ⟶ q₁} {z₀ : o₀ ⟶ n₀} {c : n₀ ⟶ q₀}
    {k : n₀ ⟶ q₁} {n : x ≫ s ≅ z ≫ f} {e : z₀ ≫ c ≅ z} {d : c ≫ f ≅ k} {m : z₀ ≫ k ≅ x ≫ s}
    {x' : o₀' ⟶ o₁'} {s' : o₁' ⟶ q₁'} {z' : o₀' ⟶ q₀'} {f' : q₀' ⟶ q₁'} {z₀' : o₀' ⟶ n₀'}
    {c' : n₀' ⟶ q₀'} {k' : n₀' ⟶ q₁'} {n' : x' ≫ s' ≅ z' ≫ f'} {e' : z₀' ≫ c' ≅ z'}
    {d' : c' ≫ f' ≅ k'} {m' : z₀' ≫ k' ≅ x' ≫ s'}
    (h : m.inv = n.hom ≫ e.inv ▷ f ≫ (α_ _ _ _).hom ≫ z₀ ◁ d.hom)
    (h' : m'.inv = n'.hom ≫ e'.inv ▷ f' ≫ (α_ _ _ _).hom ≫ z₀' ◁ d'.hom) :
    (S.tensorNat m m').inv = (S.tensorNat n n').hom ≫
      (tensorator S.tensor _ _ _ _ ≪≫ S.tensorHomIso e e').inv ▷ S.tensorHom f f' ≫
        (α_ _ _ _).hom ≫ S.tensorHom z₀ z₀' ◁
          (tensorator S.tensor _ _ _ _ ≪≫ S.tensorHomIso d d').hom :=
  mapSquare_inv_eq S.tensor (x := x ×ₘ x') (s := s ×ₘ s') (z := z ×ₘ z') (f := f ×ₘ f')
    (z₀ := z₀ ×ₘ z₀') (c := c ×ₘ c') (c' := k ×ₘ k') (n := Iso.prod n n') (e := Iso.prod e e')
    (d := Iso.prod d d') (n' := Iso.prod m m') (Prod.ext h h')

/-- The naturality square of an identity is the identity over an end with this end factored. -/
theorem idNat_inv_eq {z : E} {X : B} (e : z ⟶ F.obj X) :
    (idNat e).inv = (F.idOver e).hom ≫ (ρ_ e).inv ▷ F.map (𝟙 X) ≫ (α_ _ _ _).hom ≫
      e ◁ (λ_ _ ≪≫ F.mapId X).hom := by
  simp [idNat, Pseudofunctor.idOver]

/-- A square with a composite end and the same square with this end factored. -/
theorem associator_symm_inv_eq {a b c d e : E} {x : a ⟶ b} {y : b ⟶ e} {p : a ⟶ c} {q : c ⟶ d}
    {r : d ⟶ e} (s : x ≫ y ≅ (p ≫ q) ≫ r) :
    ((α_ p q r).symm ≪≫ s.symm).inv = s.hom ≫ (Iso.refl (p ≫ q)).inv ▷ r ≫ (α_ _ _ _).hom ≫
      p ◁ (Iso.refl (q ≫ r)).hom := by
  simp

end Plain

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {M : Type u₂} [Bicategory.{w₂, v₂} M]
  {D : Type u₃} [Bicategory.{w₃, v₃} D] {SA : TensorAssociator A} {SM : TensorAssociator M}
  {SD : TensorAssociator D} {UA : TensorUnit SA} {UM : TensorUnit SM} {UD : TensorUnit SD}
  {H : MonoidalHomomorphismData UA UM} {K : MonoidalHomomorphismData UA UD}
  {P : MonoidalHomomorphismData UM UD}
  {τ : K.toPseudofunctor ⟶ H.toPseudofunctor.comp P.toPseudofunctor}

namespace TensorOver

variable (T : TensorOver H K P τ)

/-- The monoidal transformation whose tensor cells are the squares over the tensor comparisons. -/
def transformation (u : UnitModCell K.ι.hom (compMonoidal H P).ι.hom τ) :
    MonoidalTransformationData K (compMonoidal H P) where
  toStrongTrans := τ
  tensorMod a b := (α_ _ _ _).symm ≪≫ (T.square a b).symm
  tensorMod_naturality f g := (SquareComm.associator_inv _ _ _).comp
    (SquareComm.inv _ _ (squareComm_of_overCell (T.over_χ f g)))
  unitMod := u

variable (u : UnitModCell K.ι.hom (compMonoidal H P).ι.hom τ)

/-- The face of the transformation at the left end of an associativity square. -/
theorem transformation_faceLeft (a b c : A) :
    (T.transformation u).faceLeft a b c =
      (T.endOver (T.square a b) (P.toPseudofunctor.idOver (τ.app c)) ≪≫
        whiskerRightIso (P.splitLeft (τ.app a) (τ.app b) (τ.app c)).symm _ ≪≫ α_ _ _ _ ≪≫
          whiskerLeftIso _ (H.compEndLeft P a b c)).symm :=
  (compOver_symm_eq_pasteNat P.toPseudofunctor (T.square (SA.tensorObj a b) c)
    (SD.tensorNat (T.square a b) (P.toPseudofunctor.idOver (τ.app c)))
    (tensorComparisonNat P.χ.hom (H.χApp a b) (𝟙 (H.obj c)))
    (tensorator SD.tensor _ _ _ _ ≪≫ SD.tensorHomIso (Iso.refl _) (ρ_ (τ.app c)))
    (tensorator SD.tensor _ _ _ _ ≪≫ SD.tensorHomIso (Iso.refl _) (λ_ _ ≪≫ P.mapId (H.obj c)))
    (SD.tensorNat ((T.transformation u).tensorMod a b) (idNat (τ.app c)))
    (tensorNat_inv_eq SD (associator_symm_inv_eq _) (idNat_inv_eq P.toPseudofunctor _))).symm

/-- The face of the transformation at the right end of an associativity square. -/
theorem transformation_faceRight (a b c : A) :
    (T.transformation u).faceRight a b c =
      (T.endOver (P.toPseudofunctor.idOver (τ.app a)) (T.square b c) ≪≫
        whiskerRightIso (P.splitRight (τ.app a) (τ.app b) (τ.app c)).symm _ ≪≫ α_ _ _ _ ≪≫
          whiskerLeftIso _ (H.compEndRight P a b c)).symm :=
  (compOver_symm_eq_pasteNat P.toPseudofunctor (T.square a (SA.tensorObj b c))
    (SD.tensorNat (P.toPseudofunctor.idOver (τ.app a)) (T.square b c))
    (tensorComparisonNat P.χ.hom (𝟙 (H.obj a)) (H.χApp b c))
    (tensorator SD.tensor _ _ _ _ ≪≫ SD.tensorHomIso (ρ_ (τ.app a)) (Iso.refl _))
    (tensorator SD.tensor _ _ _ _ ≪≫ SD.tensorHomIso (λ_ _ ≪≫ P.mapId (H.obj a)) (Iso.refl _))
    (SD.tensorNat (idNat (τ.app a)) ((T.transformation u).tensorMod b c))
    (tensorNat_inv_eq SD (idNat_inv_eq P.toPseudofunctor _) (associator_symm_inv_eq _))).symm

/-- The transformation satisfies (MBTA1). -/
theorem transformation_mbta1 : (T.transformation u).MBTA1 := by
  refine (T.transformation u).mbta1_iff_assocCube.2 fun a b c => ?_
  let n := SD.assocNat (τ.app a) (τ.app b) (τ.app c)
  let m := τ.naturality (SA.assocApp a b c)
  let w := K.ωSquare a b c
  let w' := (compMonoidal H P).ωSquare a b c
  refine SquareComm.transpose _ w'.symm w.symm _ n m.symm <| SquareComm.transpose w m n.symm w'
    ((T.transformation u).faceLeft a b c).symm ((T.transformation u).faceRight a b c).symm ?_
  rw [T.transformation_faceLeft, T.transformation_faceRight]
  exact (squareComm_of_overCell (T.overCell_ωSquare a b c)).comp <|
    (SquareComm.whiskerRight (SquareComm.inv _ _ (conjSquare_squareComm _ _ _)) _).comp <|
      (SquareComm.associator_hom _ _ _).comp (SquareComm.whiskerLeft _ (H.compωSquare P a b c))

include T in
/-- If the cells of `K` lie over those of `H` along `P`, then `K` is equivalent to the composite of
`H` and `P`. -/
theorem areTensorEquivalent (hτ : ∀ a, Bicategory.IsEquivalence (τ.app a)) :
    AreTensorEquivalent K (compMonoidal H P) :=
  (exists_unitModCell (K' := compMonoidal H P) τ hτ
    fun a b => (α_ _ _ _).symm ≪≫ (T.square a b).symm).elim fun u =>
      ⟨T.transformation u, hτ, T.transformation_mbta1 u⟩

end TensorOver

end FurtherProofs.EmergentFermions

end
