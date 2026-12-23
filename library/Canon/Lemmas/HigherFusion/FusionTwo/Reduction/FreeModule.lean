/-
The free augmented object of a commutative monad on the unit.
-/
import Canon.CategoryTheory.Bicategory.Monad.Bimodule
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.Splitting
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.UnitSquares

/-!
# The free augmented object

A splitting of a monad passes to images under pseudofunctors and along isomorphisms of monads. For
a monad `A` on the unit that is commutative for the interchange, a splitting of `A` through `z`
with a section of the counit gives an augmentation of `𝟙 z ⊗ A`.

* `HigherFusion.Reduction.Splitting.ofMonadSplitting`, `HigherFusion.Reduction.Splitting.map`,
  `HigherFusion.Reduction.Splitting.conj`: new splittings.
* `HigherFusion.Reduction.freeAlg`: the augmented object.
-/

universe w w₁ v v₁ u u₁

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace HigherFusion.Reduction

namespace Splitting

section

variable {B : Type u} [Bicategory.{w, v} B] {X Z : B}

/-- A splitting of a monad with a section of the counit. -/
def ofMonadSplitting {p : X ⟶ X} [MonObj p] {l : X ⟶ Z} {r : Z ⟶ X} (S : MonadSplitting p l r)
    (s : 𝟙 Z ⟶ r ≫ l) (hs : s ≫ S.adj.counit = 𝟙 _) :
    Splitting (monadMul p) (monadUnit p) Z where
  F := l
  G := r
  u := S.adj.unit
  r := S.adj.counit
  s := s
  e := S.ψ
  s_r := hs
  u_e := S.unit_ψ
  mul_e := by
    refine Eq.trans ?_ (S.mul_ψ.trans (Category.assoc _ _ _).symm)
    simp [bicategoricalComp]
  zigzag := S.adj.right_triangle

variable {tX tX' : X ⟶ X} {μX : tX ≫ tX ⟶ tX} {ηX : 𝟙 X ⟶ tX} {μX' : tX' ≫ tX' ⟶ tX'}
  {ηX' : 𝟙 X ⟶ tX'}

/-- A splitting carried along an isomorphism of monads. -/
def conj (S : Splitting μX ηX Z) (φ : tX ≅ tX') (h₁ : ηX ≫ φ.hom = ηX')
    (h₂ : μX ≫ φ.hom = φ.hom ▷ tX ≫ tX' ◁ φ.hom ≫ μX') : Splitting μX' ηX' Z where
  F := S.F
  G := S.G
  u := S.u
  r := S.r
  s := S.s
  e := S.e ≪≫ φ
  s_r := S.s_r
  u_e := by rw [Iso.trans_hom, reassoc_of% S.u_e, h₁]
  mul_e := by
    rw [Iso.trans_hom, reassoc_of% S.mul_e, h₂]
    simp only [comp_whiskerRight, Bicategory.whiskerLeft_comp, Category.assoc]
    rw [← whisker_exchange_assoc (η := φ.hom) (θ := S.e.hom)]
  zigzag := S.zigzag

variable {D : Type u₁} [Bicategory.{w₁, v₁} D] (P : B ⥤ᵖ D)

/-- The image of a splitting. -/
def map (S : Splitting μX ηX Z) :
    Splitting ((P.mapComp tX tX).inv ≫ P.map₂ μX) ((P.mapId X).inv ≫ P.map₂ ηX) (P.obj Z) where
  F := P.map S.F
  G := P.map S.G
  u := (P.mapId X).inv ≫ P.map₂ S.u ≫ (P.mapComp S.F S.G).hom
  r := (P.mapComp S.G S.F).inv ≫ P.map₂ S.r ≫ (P.mapId Z).hom
  s := (P.mapId Z).inv ≫ P.map₂ S.s ≫ (P.mapComp S.G S.F).hom
  e := (P.mapComp S.F S.G).symm ≪≫ P.map₂Iso S.e
  s_r := by
    simp only [Category.assoc, Iso.hom_inv_id_assoc, ← P.map₂_comp_assoc, S.s_r, P.map₂_id,
      Category.id_comp, Iso.inv_hom_id]
  u_e := by
    simp [← P.map₂_comp, S.u_e]
  mul_e := by
    have h := congrArg P.map₂ S.mul_e
    simp [bicategoricalComp, BicategoricalCoherence.iso, P.map₂_associator, P.map₂_whisker_left,
      P.map₂_whisker_right, P.map₂_left_unitor, P.map₂_iso_inv] at h
    refine (cancel_epi ((P.mapComp S.F S.G).hom ▷ P.map (S.F ≫ S.G) ≫
      (P.map S.F ≫ P.map S.G) ◁ (P.mapComp S.F S.G).hom)).1 ?_
    conv_rhs => rw [← whisker_exchange]
    simpa [bicategoricalComp, BicategoricalCoherence.iso] using h
  zigzag := by
    have h := congrArg P.map₂ S.zigzag
    simp [bicategoricalComp, BicategoricalCoherence.iso, P.map₂_associator, P.map₂_whisker_left,
      P.map₂_whisker_right, P.map₂_left_unitor, P.map₂_right_unitor, P.map₂_iso_inv] at h
    refine (cancel_mono ((P.mapId Z).inv ▷ P.map S.G ≫ (P.mapComp (𝟙 Z) S.G).inv)).1 ?_
    refine (cancel_epi (P.map S.G ◁ (P.mapId X).hom)).1 ?_
    simpa [bicategoricalComp, BicategoricalCoherence.iso] using h

/-- The action of an image carried along an isomorphism of monads. -/
theorem act_map_conj {μY : P.obj X ⟶ P.obj X} {μ' : μY ≫ μY ⟶ μY} {η' : 𝟙 (P.obj X) ⟶ μY}
    (S : Splitting μX ηX Z) (φ : P.map tX ≅ μY)
    (h₁ : ((P.mapId X).inv ≫ P.map₂ ηX) ≫ φ.hom = η')
    (h₂ : ((P.mapComp tX tX).inv ≫ P.map₂ μX) ≫ φ.hom =
      φ.hom ▷ P.map tX ≫ μY ◁ φ.hom ≫ μ') :
    ((S.map P).conj φ h₁ h₂).act =
      P.map S.G ◁ φ.inv ≫ (P.mapComp S.G tX).inv ≫ P.map₂ S.act := by
  simp [Splitting.act, conj, map, bicategoricalComp, BicategoricalCoherence.iso,
    P.map₂_associator, P.map₂_whisker_left,
    P.map₂_whisker_right, P.map₂_left_unitor, P.map₂_iso_inv]

end

end Splitting

variable {M : Type u} [Bicategory.{w, v} M] {S : TensorAssociator M} (U : TensorUnit S)
  {A : U.unit ⟶ U.unit} (μ : A ≫ A ⟶ A) (η : 𝟙 U.unit ⟶ A) {z : M} (Sp : Splitting μ η z)
  (θ : U.lApp U.unit ≅ U.rApp U.unit)

/-- The splitting of `𝟙 I ⊗ A` given by a splitting of `A`. -/
def unitSplitting :
    Splitting ((endMonad S μ η).mul U.unit) ((endMonad S μ η).one U.unit)
      ((partialObj S.tensor U.unit).obj z) :=
  (Sp.map (partialObj S.tensor U.unit)).conj (unitMonadIso U A θ)
    (unitMonadIso_monadHom U μ η θ).1 (unitMonadIso_monadHom U μ η θ).2

/-- The action commutes with the squares. -/
theorem isNatural_unitSplitting_act :
    IsNatural (pasteSquare ((endMonad S μ η).t.naturality Sp.G) (swapSquare U A θ))
      ((endMonad S μ η).t.naturality Sp.G) (unitSplitting U μ η Sp θ).act := by
  let T := endMonad S μ η
  have h₀ : IsNatural (swapSquare U A θ) (T.t.naturality A) (unitMonadIso U A θ).inv := by
    unfold IsNatural
    simp only [swapSquare, Iso.trans_hom]
    refine ((congrArg (_ ≫ ·) ?_).trans (Category.assoc _ _ _).symm)
    refine Eq.trans ?_ (Category.assoc _ _ _).symm
    exact (((congrArg (_ ≫ ·) ((Bicategory.whiskerLeft_comp _ _ _).symm.trans
      ((congrArg (_ ◁ ·) (unitMonadIso U A θ).hom_inv_id).trans
        (Bicategory.whiskerLeft_id _ _)))).trans (Category.comp_id _))).symm
  rw [show (unitSplitting U μ η Sp θ).act = _ from Splitting.act_map_conj _ _ _ _ _]
  exact (h₀.whiskerLeft _).comp ((T.isNatural_mapComp Sp.G A).inv.comp (T.isNatural_map₂ Sp.act))

variable (hcomm : (U.endSwap θ A A).hom ≫ μ = μ)

/-- The free augmented object. -/
def freeAlg : (endMonad S μ η).Alg where
  obj := z
  aug := (unitSplitting U μ η Sp θ).aug ((endMonad S μ η).t.naturality Sp.G)
  isAlgebra := (unitSplitting U μ η Sp θ).isAlgebra _ (isNatural_unitSplitting_act U μ η Sp θ)
    (swapSquare_comm U μ η θ hcomm) ((endMonad S μ η).natural Sp.G)

/-- Seen from the forgetful 1-morphism its augmentation is the action. -/
theorem freeAlg_leftAct :
    ((endMonad S μ η).t.naturality Sp.G).hom ≫
        (freeAlg U μ η Sp θ hcomm).aug ▷ (partialObj S.tensor U.unit).map Sp.G ≫ (λ_ _).hom =
      (unitSplitting U μ η Sp θ).act :=
  (Iso.eq_inv_comp _).mp ((unitSplitting U μ η Sp θ).aug_whiskerRight _
    (isNatural_unitSplitting_act U μ η Sp θ) (swapSquare_comm U μ η θ hcomm))

end HigherFusion.Reduction
