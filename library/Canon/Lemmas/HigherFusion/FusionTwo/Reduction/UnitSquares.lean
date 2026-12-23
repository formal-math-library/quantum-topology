/-
A monad on the unit object, read on the square of the unit.
-/
import Canon.Lemmas.Bicategory.QuasiInverse
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.ActionAug
import Canon.Lemmas.HigherFusion.FusionTwo.UnitSwap

/-!
# A monad on the unit object, read on `I ⊗ I`

For a monad `A` on the unit `I` the two endomorphisms `A ⊗ 𝟙` and `𝟙 ⊗ A` of `I ⊗ I` are
isomorphic monads, both lying over `A` along the unitor. When `A` is commutative for the
interchange of endomorphisms of `I`, the interchange of `A ⊗ 𝟙` and `𝟙 ⊗ A` becomes trivial on
the multiplication.

* `HigherFusion.Reduction.leftTensor_monad`: `𝟙 Y ⊗ -` carries `a` to the monad `𝟙 Y ⊗ a`.
* `HigherFusion.Reduction.monadHom_of_squares`: monads over the same monad along an equivalence.
* `HigherFusion.Reduction.unitMonadIso`: the isomorphism `A ⊗ 𝟙 ≅ 𝟙 ⊗ A`.
* `HigherFusion.Reduction.swapSquare_comm`: commutativity.
-/

universe w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace HigherFusion.Reduction

section Bicat

variable {D : Type u} [Bicategory.{w, v} D] {X Y : D} {tX tX' : X ⟶ X} {tY : Y ⟶ Y}
  {F F' : X ⟶ Y}

/-- A monadic square carried to an isomorphic 1-morphism. -/
theorem IsMonadNatural.reindex {μX : tX ≫ tX ⟶ tX} {ηX : 𝟙 X ⟶ tX} {μY : tY ≫ tY ⟶ tY}
    {ηY : 𝟙 Y ⟶ tY} {σ : F ≫ tY ≅ tX ≫ F} (h : IsMonadNatural μX ηX μY ηY σ) (θ : F ≅ F') :
    IsMonadNatural μX ηX μY ηY (whiskerRightIso θ.symm tY ≪≫ σ ≪≫ whiskerLeftIso tX θ) := by
  constructor
  · simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
    calc _ = (F' ◁ ηY ≫ θ.inv ▷ tY) ≫ σ.hom ≫ tX ◁ θ.hom := by simp
      _ = θ.inv ▷ 𝟙 Y ≫ (F ◁ ηY ≫ σ.hom) ≫ tX ◁ θ.hom := by rw [whisker_exchange]; simp
      _ = (θ.inv ▷ 𝟙 Y ≫ (ρ_ F).hom ≫ (λ_ F).inv) ≫ (ηX ▷ F ≫ tX ◁ θ.hom) := by
          rw [h.one]; simp
      _ = _ := by rw [← whisker_exchange]; simp
  · simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom]
    calc _ = (F' ◁ μY ≫ θ.inv ▷ tY) ≫ σ.hom ≫ tX ◁ θ.hom := by simp
      _ = θ.inv ▷ (tY ≫ tY) ≫ (F ◁ μY ≫ σ.hom) ≫ tX ◁ θ.hom := by rw [whisker_exchange]; simp
      _ = θ.inv ▷ (tY ≫ tY) ≫ (α_ F tY tY).inv ≫ σ.hom ▷ tY ≫ (α_ tX F tY).hom ≫
          tX ◁ σ.hom ≫ (α_ tX tX F).inv ≫ (μX ▷ F ≫ tX ◁ θ.hom) := by rw [h.mul]; simp
      _ = (α_ F' tY tY).inv ≫ θ.inv ▷ tY ▷ tY ≫ σ.hom ▷ tY ≫ (α_ tX F tY).hom ≫
          tX ◁ ((θ.hom ≫ θ.inv) ▷ tY) ≫
          tX ◁ σ.hom ≫ (α_ tX tX F).inv ≫ ((tX ≫ tX) ◁ θ.hom ≫ μX ▷ F') := by
          rw [Iso.hom_inv_id, ← whisker_exchange]; simp
      _ = _ := by simp

/-- Equal multiplications and units. -/
theorem IsMonadNatural.congr {μX μX' : tX ≫ tX ⟶ tX} {ηX ηX' : 𝟙 X ⟶ tX}
    {μY μY' : tY ≫ tY ⟶ tY} {ηY ηY' : 𝟙 Y ⟶ tY} {σ : F ≫ tY ≅ tX ≫ F}
    (h : IsMonadNatural μX ηX μY ηY σ) (e₁ : μX = μX') (e₂ : ηX = ηX') (e₃ : μY = μY')
    (e₄ : ηY = ηY') : IsMonadNatural μX' ηX' μY' ηY' σ := by
  subst e₁ e₂ e₃ e₄
  exact h

variable {μX : tX ≫ tX ⟶ tX} {ηX : 𝟙 X ⟶ tX} {μX' : tX' ≫ tX' ⟶ tX'} {ηX' : 𝟙 X ⟶ tX'}
  {μY : tY ≫ tY ⟶ tY} {ηY : 𝟙 Y ⟶ tY} {σ : F ≫ tY ≅ tX ≫ F} {σ' : F ≫ tY ≅ tX' ≫ F}

/-- Two monads over the same one along an equivalence are related by a morphism of monads. -/
theorem monadHom_of_squares (E : Bicategory.Equivalence X Y) (hE : E.hom = F)
    (h : IsMonadNatural μX ηX μY ηY σ) (h' : IsMonadNatural μX' ηX' μY ηY σ') (φ : tX ⟶ tX')
    (hφ : σ.hom ≫ φ ▷ F = σ'.hom) :
    ηX ≫ φ = ηX' ∧ μX ≫ φ = φ ▷ tX ≫ tX' ◁ φ ≫ μX' := by
  subst hE
  constructor
  · refine eq_of_whiskerRight_equivalence E ?_
    rw [← cancel_epi ((ρ_ E.hom).hom ≫ (λ_ E.hom).inv), comp_whiskerRight,
      Category.assoc, Category.assoc, ← reassoc_of% h.one, hφ, h'.one]
  · refine eq_of_whiskerRight_equivalence E ?_
    rw [← cancel_epi ((α_ E.hom tY tY).inv ≫ σ.hom ▷ tY ≫ (α_ tX E.hom tY).hom ≫
      tX ◁ σ.hom ≫ (α_ tX tX E.hom).inv)]
    calc _ = ((α_ E.hom tY tY).inv ≫ σ.hom ▷ tY ≫ (α_ tX E.hom tY).hom ≫ tX ◁ σ.hom ≫
          (α_ tX tX E.hom).inv ≫ μX ▷ E.hom) ≫ φ ▷ E.hom := by simp
      _ = (α_ E.hom tY tY).inv ≫ σ'.hom ▷ tY ≫ (α_ tX' E.hom tY).hom ≫ tX' ◁ σ'.hom ≫
          (α_ tX' tX' E.hom).inv ≫ μX' ▷ E.hom := by
          rw [← h.mul, Category.assoc, hφ, h'.mul]
      _ = (α_ E.hom tY tY).inv ≫ σ.hom ▷ tY ≫ (α_ tX E.hom tY).hom ≫
          (φ ▷ (E.hom ≫ tY) ≫ tX' ◁ (σ.hom ≫ φ ▷ E.hom)) ≫
          (α_ tX' tX' E.hom).inv ≫ μX' ▷ E.hom := by
          rw [hφ, ← hφ]; simp
      _ = (α_ E.hom tY tY).inv ≫ σ.hom ▷ tY ≫ (α_ tX E.hom tY).hom ≫
          (φ ▷ (E.hom ≫ tY) ≫ tX' ◁ σ.hom) ≫ tX' ◁ (φ ▷ E.hom) ≫
          (α_ tX' tX' E.hom).inv ≫ μX' ▷ E.hom := by simp
      _ = _ := by rw [← whisker_exchange]; simp

/-- A conjugate by an invertible counit, whiskered back, is the original 2-morphism. -/
theorem whiskerLeft_conjugate {r : X ⟶ Y} {r' : Y ⟶ X} (u : r ≫ r' ≅ 𝟙 X) (κ : r' ≫ r ≅ 𝟙 Y)
    {h h' : Y ⟶ Y} (x : r ≫ h ⟶ r ≫ h') :
    r ◁ ((λ_ h).inv ≫ κ.inv ▷ h ≫ (α_ _ _ _).hom ≫ r' ◁ x ≫ (α_ _ _ _).inv ≫ κ.hom ▷ h' ≫
      (λ_ h').hom) = x := by
  have key : ∀ {p q : X ⟶ Y} (z : p ⟶ q), z = 𝟙 _ ⊗≫ u.inv ▷ p ⊗≫ r ◁ (r' ◁ z) ⊗≫
      u.hom ▷ q ⊗≫ 𝟙 _ := by
    intro p q z
    calc z = 𝟙 _ ⊗≫ (𝟙 X ◁ z) ⊗≫ (u.inv ≫ u.hom) ▷ q ⊗≫ 𝟙 _ := by
          rw [Iso.inv_hom_id]; bicategory
      _ = 𝟙 _ ⊗≫ (𝟙 X ◁ z ≫ u.inv ▷ q) ⊗≫ u.hom ▷ q ⊗≫ 𝟙 _ := by bicategory
      _ = _ := by rw [whisker_exchange]; bicategory
  have inj : ∀ {p q : X ⟶ Y} {z z' : p ⟶ q}, r' ◁ z = r' ◁ z' → z = z' := fun {p q z z'} e => by
    rw [key z, key z', e]
  refine inj ?_
  generalize hy : (λ_ h).inv ≫ κ.inv ▷ h ≫ (α_ _ _ _).hom ≫ r' ◁ x ≫ (α_ _ _ _).inv ≫
    κ.hom ▷ h' ≫ (λ_ h').hom = y
  calc r' ◁ r ◁ y = 𝟙 _ ⊗≫ (κ.hom ≫ κ.inv) ▷ h ⊗≫ ((r' ≫ r) ◁ y) ⊗≫ 𝟙 _ := by
        rw [Iso.hom_inv_id]; bicategory
    _ = 𝟙 _ ⊗≫ κ.hom ▷ h ⊗≫ (κ.inv ▷ h ≫ (r' ≫ r) ◁ y) ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ κ.hom ▷ h ⊗≫ y ⊗≫ κ.inv ▷ h' ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ (κ.hom ≫ κ.inv) ▷ h ⊗≫ r' ◁ x ⊗≫ (κ.hom ≫ κ.inv) ▷ h' ⊗≫ 𝟙 _ := by
        rw [← hy]; bicategory
    _ = _ := by rw [Iso.hom_inv_id]; bicategory

/-- The pasted square of two endomorphisms over the same one. -/
def overSquare {r : X ⟶ Y} {A : Y ⟶ Y} {p q : X ⟶ X} (σp : r ≫ A ≅ p ≫ r)
    (σq : r ≫ A ≅ q ≫ r) : r ≫ A ≫ A ≅ (p ≫ q) ≫ r :=
  (α_ _ _ _).symm ≪≫ whiskerRightIso σp A ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso p σq ≪≫
    (α_ _ _ _).symm

/-- Two pasted squares followed by comparisons with one endomorphism. -/
theorem overSquare_exchange {r : X ⟶ Y} {A : Y ⟶ Y} {p q s : X ⟶ X} (σp : r ≫ A ≅ p ≫ r)
    (σq : r ≫ A ≅ q ≫ r) (κ₁ : p ≫ q ≅ s) (κ₂ : q ≫ p ≅ s) :
    (((α_ _ _ _).symm ≪≫ whiskerRightIso σp A ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso p σq ≪≫
      (α_ _ _ _).symm ≪≫ whiskerRightIso κ₁ r) ≪≫
      ((α_ _ _ _).symm ≪≫ whiskerRightIso σq A ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso q σp ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso κ₂ r).symm).hom =
      (overSquare σp σq).hom ≫ (κ₁.hom ≫ κ₂.inv) ▷ r ≫ (overSquare σq σp).inv := by
  simp [overSquare]

/-- An exchange over a commutative one is trivial on the multiplication. -/
theorem exchange_mul {r : X ⟶ Y} {A : Y ⟶ Y} (E : Bicategory.Equivalence X Y) (hE : E.hom = r)
    {p t : X ⟶ X} {μA : A ≫ A ⟶ A} {μt : t ≫ t ⟶ t} (σp : r ≫ A ≅ p ≫ r)
    (σt : r ≫ A ≅ t ≫ r) (φ : p ⟶ t) (hφ : σp.hom ≫ φ ▷ r = σt.hom)
    (hμ : r ◁ μA ≫ σt.hom = (α_ r A A).inv ≫ σt.hom ▷ A ≫ (α_ t r A).hom ≫ t ◁ σt.hom ≫
      (α_ t t r).inv ≫ μt ▷ r)
    (β : A ≫ A ⟶ A ≫ A) (ι : p ≫ t ⟶ t ≫ p)
    (hι : r ◁ β = (overSquare σp σt).hom ≫ ι ▷ r ≫ (overSquare σt σp).inv)
    (hβ : β ≫ μA = μA) : φ ▷ t ≫ μt = ι ≫ t ◁ φ ≫ μt := by
  subst hE
  have hRL : (overSquare σp σt).hom ≫ (φ ▷ t ≫ μt) ▷ E.hom = E.hom ◁ μA ≫ σt.hom := by
    rw [hμ]
    simp only [overSquare, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
      Category.assoc, comp_whiskerRight]
    calc _ = (α_ E.hom A A).inv ≫ σp.hom ▷ A ≫ (α_ p E.hom A).hom ≫
          (p ◁ σt.hom ≫ φ ▷ (t ≫ E.hom)) ≫ (α_ t t E.hom).inv ≫ μt ▷ E.hom := by simp
      _ = (α_ E.hom A A).inv ≫ (σp.hom ≫ φ ▷ E.hom) ▷ A ≫ (α_ t E.hom A).hom ≫
          t ◁ σt.hom ≫ (α_ t t E.hom).inv ≫ μt ▷ E.hom := by rw [whisker_exchange]; simp
      _ = _ := by rw [hφ]
  have hLR : (overSquare σt σp).hom ≫ (t ◁ φ ≫ μt) ▷ E.hom = E.hom ◁ μA ≫ σt.hom := by
    rw [hμ]
    simp only [overSquare, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
      Category.assoc, comp_whiskerRight]
    calc _ = (α_ E.hom A A).inv ≫ σt.hom ▷ A ≫ (α_ t E.hom A).hom ≫
          t ◁ (σp.hom ≫ φ ▷ E.hom) ≫ (α_ t t E.hom).inv ≫ μt ▷ E.hom := by simp
      _ = _ := by rw [hφ]
  refine eq_of_whiskerRight_equivalence E ((cancel_epi (overSquare σp σt).hom).1 ?_)
  refine hRL.trans ?_
  conv_lhs => rw [← hβ]
  rw [Bicategory.whiskerLeft_comp, Category.assoc, hι, Category.assoc, Category.assoc, ← hLR,
    Iso.inv_hom_id_assoc, comp_whiskerRight ι]

end Bicat

variable {M : Type u} [Bicategory.{w, v} M] (S : TensorAssociator M)

section Left

variable {e : M} (a : e ⟶ e) (μ : a ≫ a ⟶ a) (η : 𝟙 e ⟶ a) (Y : M)

/-- Tensoring on the left with `Y` carries the monad `a` to the monad `𝟙 Y ⊗ a`. -/
theorem leftTensor_monad :
    ((((Bicategory.Prod.sectR Y M).toPseudofunctor.comp S.tensor).mapComp a a).inv ≫
        ((Bicategory.Prod.sectR Y M).toPseudofunctor.comp S.tensor).map₂ μ =
      (endMonad S μ η).mul Y) ∧
    ((((Bicategory.Prod.sectR Y M).toPseudofunctor.comp S.tensor).mapId e).inv ≫
        ((Bicategory.Prod.sectR Y M).toPseudofunctor.comp S.tensor).map₂ η =
      (endMonad S μ η).one Y) := by
  constructor
  · refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((S.tensor.map₂_comp _ _).symm.trans
      (congrArg S.tensor.map₂ (Prod.ext ?_ ?_))))
    · change _ ≫ 𝟙 (𝟙 Y) = (λ_ (𝟙 Y)).hom
      exact (Category.comp_id _).trans (by simp [unitors_equal])
    · exact Category.id_comp _
  · refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((S.tensor.map₂_comp _ _).symm.trans
      (congrArg S.tensor.map₂ (Prod.ext ?_ ?_))))
    · exact Category.id_comp _
    · exact Category.id_comp _

end Left

variable {S} (U : TensorUnit S) {A : U.unit ⟶ U.unit} (μ : A ≫ A ⟶ A) (η : 𝟙 U.unit ⟶ A)

/-- The component of the right unitor as an equivalence. -/
def rEquiv (X : M) : Bicategory.Equivalence (S.tensorObj X U.unit) X :=
  .mkOfAdjointifyCounit (f := U.rApp X) (g := U.rInvApp X) (U.rUnitIso X).symm (U.rCounitIso X)

variable (A) in
/-- The square of `A ⊗ 𝟙` over `A`. -/
abbrev sqRight :=
  transSquare U.rightUnitor.hom A

variable (A) in
/-- The square of `𝟙 ⊗ A` over `A`, along the right unitor. -/
def sqLeft (θ : U.lApp U.unit ≅ U.rApp U.unit) :
    U.rApp U.unit ≫ A ≅ S.tensorHom (𝟙 U.unit) A ≫ U.rApp U.unit :=
  whiskerRightIso θ.symm A ≪≫ transSquare U.leftUnitor.hom A ≪≫ whiskerLeftIso _ θ

/-- `A ⊗ 𝟙` lies over `A`. -/
theorem isMonadNatural_sqRight :
    IsMonadNatural (((partialObj S.tensor U.unit).mapComp A A).inv ≫
        (partialObj S.tensor U.unit).map₂ μ)
      (((partialObj S.tensor U.unit).mapId U.unit).inv ≫ (partialObj S.tensor U.unit).map₂ η)
      μ η (sqRight U A) :=
  (isMonadNatural_naturality U.rightUnitor.hom μ η).congr rfl rfl (Category.id_comp μ)
    (Category.id_comp η)

/-- `𝟙 ⊗ A` lies over `A`. -/
theorem isMonadNatural_sqLeft (θ : U.lApp U.unit ≅ U.rApp U.unit) :
    IsMonadNatural ((endMonad S μ η).mul U.unit) ((endMonad S μ η).one U.unit) μ η
      (sqLeft U A θ) :=
  ((isMonadNatural_naturality U.leftUnitor.hom μ η).congr (leftTensor_monad S A μ η U.unit).1
    (leftTensor_monad S A μ η U.unit).2 (Category.id_comp μ) (Category.id_comp η)).reindex θ

variable (A) in
/-- The isomorphism `A ⊗ 𝟙 ≅ 𝟙 ⊗ A`. -/
def unitMonadIso (θ : U.lApp U.unit ≅ U.rApp U.unit) :
    (partialObj S.tensor U.unit).map A ≅ S.tensorHom (𝟙 U.unit) A :=
  ((rEquiv U U.unit).postcompEquivalence _).fullyFaithfulFunctor.preimageIso
    ((sqRight U A).symm ≪≫ sqLeft U A θ)

/-- Its defining equation. -/
theorem unitMonadIso_whiskerRight (θ : U.lApp U.unit ≅ U.rApp U.unit) :
    (sqRight U A).hom ≫ (unitMonadIso U A θ).hom ▷ U.rApp U.unit = (sqLeft U A θ).hom := by
  refine (Iso.eq_inv_comp _).mp ?_
  exact ((rEquiv U U.unit).postcompEquivalence _).fullyFaithfulFunctor.map_preimage _

/-- It is an isomorphism of monads. -/
theorem unitMonadIso_monadHom (θ : U.lApp U.unit ≅ U.rApp U.unit) :
    (((partialObj S.tensor U.unit).mapId U.unit).inv ≫ (partialObj S.tensor U.unit).map₂ η) ≫
        (unitMonadIso U A θ).hom = (endMonad S μ η).one U.unit ∧
      (((partialObj S.tensor U.unit).mapComp A A).inv ≫ (partialObj S.tensor U.unit).map₂ μ) ≫
          (unitMonadIso U A θ).hom =
        (unitMonadIso U A θ).hom ▷ _ ≫ _ ◁ (unitMonadIso U A θ).hom ≫
          (endMonad S μ η).mul U.unit :=
  monadHom_of_squares (rEquiv U U.unit) rfl (isMonadNatural_sqRight U μ η)
    (isMonadNatural_sqLeft U μ η θ) _ (unitMonadIso_whiskerRight U θ)

variable (A) in
/-- The square exchanging two copies of `𝟙 ⊗ A`. -/
def swapSquare (θ : U.lApp U.unit ≅ U.rApp U.unit) :
    S.tensorHom (𝟙 U.unit) A ≫ S.tensorHom (𝟙 U.unit) A ≅
      S.tensorHom (𝟙 U.unit) A ≫ S.tensorHom (𝟙 U.unit) A :=
  whiskerRightIso (unitMonadIso U A θ).symm _ ≪≫
    mapSquare S.tensor (prodSquare (e := U.unit) A A) ≪≫
      whiskerLeftIso _ (unitMonadIso U A θ)

/-- For a commutative `A` the exchange is trivial on the multiplication. -/
theorem swapSquare_comm (θ : U.lApp U.unit ≅ U.rApp U.unit)
    (hcomm : (U.endSwap θ A A).hom ≫ μ = μ) :
    (swapSquare U A θ).inv ≫ (endMonad S μ η).mul U.unit = (endMonad S μ η).mul U.unit := by
  let e₀ := unitMonadIso U A θ
  have key := exchange_mul (rEquiv U U.unit) rfl (r := U.rApp U.unit) (A := A)
    (p := (partialObj S.tensor U.unit).map A) (t := S.tensorHom (𝟙 U.unit) A)
    (sqRight U A) (sqLeft U A θ) e₀.hom (unitMonadIso_whiskerRight U θ)
    (isMonadNatural_sqLeft U μ η θ).mul (U.endSwap θ A A).hom
    (mapSquare S.tensor (prodSquare (e := U.unit) A A)).hom ?_ hcomm
  · refine (Iso.inv_comp_eq _).mpr ?_
    have h : (swapSquare U A θ).hom ≫ (endMonad S μ η).mul U.unit = e₀.inv ▷ _ ≫
        (mapSquare S.tensor (prodSquare (e := U.unit) A A)).hom ≫ _ ◁ e₀.hom ≫
          (endMonad S μ η).mul U.unit := by
      exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))
    exact (h.trans ((congrArg (_ ≫ ·) key.symm).trans (inv_hom_whiskerRight_assoc _ _ _))).symm
  · have h := whiskerLeft_conjugate (U.rUnitIso U.unit) (U.rCounitIso U.unit)
      (U.endTensorLeftFirst θ A A ≪≫ (U.endTensorRightFirst θ A A).symm).hom
    refine Eq.trans ?_ (h.trans ?_)
    · simp [TensorUnit.endSwap]
    · let κ₁ := tensorator S.tensor A (𝟙 U.unit) (𝟙 U.unit) A ≪≫
        S.tensorHomIso (ρ_ A) (λ_ A)
      let κ₂ := tensorator S.tensor (𝟙 U.unit) A A (𝟙 U.unit) ≪≫
        S.tensorHomIso (λ_ A) (ρ_ A)
      have hκ : κ₁.hom ≫ κ₂.inv = (mapSquare S.tensor (prodSquare (e := U.unit) A A)).hom := by
        refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ?_)
        exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (S.tensor.map₂_comp _ _).symm)
      rw [← hκ]
      exact overSquare_exchange (sqRight U A) (sqLeft U A θ) κ₁ κ₂

end HigherFusion.Reduction
