/-
The action of a 1-morphism of the monoidal 2-category passes the endofunctors of the module.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.ActionHom.Comparison
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.ActionPassFunctor
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.ComparisonAssociativity
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.ExchangeComposite
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.FunctorExchangeSplit

/-!
# The action of a 1-morphism passes the endofunctors

The action of an object of `C` on a module 2-category `M` is a module 2-functor over the
endofunctors of `M`. The action of a 1-morphism is a module transformation: its squares with the
endofunctors are inverse to those of the endofunctors with it.

* `FurtherProofs.EmergentFermions.backNat_squareComm`: the inverse exchange is natural in squares.
* `FurtherProofs.EmergentFermions.isInverseSquare_actPassComparison`: the squares are inverse.
* `FurtherProofs.EmergentFermions.actPassMap`: the module transformation.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

section Plain

variable {Q : Type u₂} [Bicategory.{w₂, v₂} Q] {a b d p q : Q}

/-- An inverse square read along isomorphisms of the legs. -/
theorem isInverseSquare_changeLegs {u u₂ : a ⟶ p} {x' : p ⟶ q} {x : a ⟶ b} {v v₂ : b ⟶ q}
    {y : b ⟶ a} {y' : q ⟶ p} {η : 𝟙 a ≅ x ≫ y} {η' : 𝟙 p ≅ x' ≫ y'} {n : u ≫ x' ≅ x ≫ v}
    {Z : v ≫ y' ≅ y ≫ u} {n₂ : u₂ ≫ x' ≅ x ≫ v₂} {Z₂ : v₂ ≫ y' ≅ y ≫ u₂}
    (h : IsInverseSquare η η' n Z) {σ : u ≅ u₂} {τ : v ≅ v₂} (hn : LegsComm n n₂ σ.hom τ.hom)
    (hZ : LegsComm Z Z₂ τ.hom σ.hom) : IsInverseSquare η η' n₂ Z₂ :=
  SquareComm.of_legsComm_iso σ σ (LegsComm.idNat _) (hn.pasteNat hZ) h

/-- An inverse square is compared with a second one along isomorphisms of the inverted ends. -/
theorem squareComm_of_isInverseSquare {u : a ⟶ p} {x' : p ⟶ q} {x : a ⟶ b} {v : b ⟶ q}
    {y y₂ : b ⟶ a} {y' y₂' : q ⟶ p} {η : 𝟙 a ≅ x ≫ y} {η' : 𝟙 p ≅ x' ≫ y'} {ξ : 𝟙 a ≅ x ≫ y₂}
    {ξ' : 𝟙 p ≅ x' ≫ y₂'} {n n₂ : u ≫ x' ≅ x ≫ v} {Z : v ≫ y' ≅ y ≫ u} {W : v ≫ y₂' ≅ y₂ ≫ u}
    (hx : Bicategory.IsEquivalence x) (h : IsInverseSquare η η' n Z)
    (h' : IsInverseSquare ξ ξ' n₂ W) (hn : n = n₂) (f : y ≅ y₂) (f' : y' ≅ y₂')
    (hξ : η.hom ≫ x ◁ f.hom = ξ.hom) (hξ' : η'.hom ≫ x' ◁ f'.hom = ξ'.hom) :
    SquareComm Z W f.hom f'.hom := by
  subst hn
  have h₁ := h.conj (Iso.refl x) (Iso.refl x') f f' (ξ := ξ) (ξ' := ξ') (by simpa using hξ)
    (by simpa using hξ')
  have e : conjSquare n (Iso.refl x) (Iso.refl x') = n := by
    ext
    simp [conjSquare]
  rw [e] at h₁
  exact h₁.unique hx h' ▸ conjSquare_squareComm Z f f'

/-- A square after the comparison of an identity. -/
theorem core_passIdentity {w u : a ⟶ b} {i : b ⟶ b} {x' : b ⟶ q} {x : a ⟶ p} {v : p ⟶ q}
    (r : w ≅ u ≫ i) (e : i ≅ 𝟙 b) (n : u ≫ x' ≅ x ≫ v) {s : w ⟶ u}
    (hs : s = r.hom ≫ u ◁ e.hom ≫ (ρ_ u).hom) :
    s ▷ x' ≫ n.hom = (whiskerRightIso r x' ≪≫ α_ _ _ _ ≪≫
      whiskerLeftIso u (ρ_ x' ≪≫ (λ_ x').symm ≪≫ whiskerRightIso e.symm x').symm ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso n (𝟙 q) ≪≫ α_ _ _ _).hom ≫ x ◁ (ρ_ v).hom := by
  subst hs
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, Iso.trans_inv,
    Iso.symm_inv, whiskerRightIso_inv]
  bicategory

/-- A comparison obtained from a square commutes with the square. -/
theorem core_legsComparison {s s₁ : a ⟶ p} {t' : p ⟶ q} {t : a ⟶ b} {φ φ₁ : b ⟶ q} (r : s₁ ≅ s)
    (n : s₁ ≫ t' ≅ t ≫ φ₁) (e : φ ≅ φ₁) : LegsComm n
      (whiskerRightIso r.symm t' ≪≫ (whiskerLeftIso t e ≪≫ n.symm).symm) r.hom e.inv := by
  simp [LegsComm]

/-- The composition constraint at an identity. -/
theorem core_mapCompUnit {R : Type u₁} [Bicategory.{w₁, v₁} R] (P : R ⥤ᵖ Q) {r s : R}
    {u w : r ⟶ s} (j : w ≅ u ≫ 𝟙 s) : P.map₂ (j.hom ≫ (ρ_ u).hom) =
      (P.map₂Iso j ≪≫ P.mapComp u (𝟙 s)).hom ≫ P.map u ◁ (P.mapId s).hom ≫ (ρ_ (P.map u)).hom := by
  simp only [Iso.trans_hom, PrelaxFunctor.map₂Iso_hom, P.mapComp_id_right_hom, Category.assoc,
    PrelaxFunctor.map₂_comp, whiskerLeft_inv_hom_assoc, Iso.inv_hom_id, Category.comp_id]

/-- A square whose first leg is changed along an isomorphism. -/
theorem core_legsUnit {u u₂ : a ⟶ p} {x' : p ⟶ q} {x : a ⟶ b} {v : b ⟶ q} (n : u ≫ x' ≅ x ≫ v)
    {s : u ⟶ u₂} {r : u₂ ≅ u} (h : s ≫ r.hom = 𝟙 u) :
    LegsComm n (whiskerRightIso r x' ≪≫ n) s (𝟙 v) := by
  simp [LegsComm, ← comp_whiskerRight_assoc, h]

/-- The inverse of a square between identities, read as an isomorphism of inverted ends. -/
theorem core_unitSplit {x₁ : a ⟶ d} {x₂ : d ⟶ b} {y₀ : b ⟶ a} {y₁ : d ⟶ a} {y₂ : b ⟶ d} {i : a ⟶ a}
    (e : i ≅ 𝟙 a) {η : 𝟙 a ≅ (x₁ ≫ x₂) ≫ y₀}
    {η' : 𝟙 a ≅ (x₁ ≫ x₂ ≫ 𝟙 b) ≫ (y₂ ≫ 𝟙 d) ≫ y₁}
    {Z : 𝟙 b ≫ (y₂ ≫ 𝟙 d) ≫ y₁ ≅ y₀ ≫ i}
    (h : IsInverseSquare η η' (whiskerRightIso e _ ≪≫ λ_ _ ≪≫ whiskerLeftIso x₁ (ρ_ x₂) ≪≫
      (ρ_ (x₁ ≫ x₂)).symm) Z) :
    η.hom ≫ (x₁ ≫ x₂) ◁ (((whiskerLeftIso y₀ e ≪≫ ρ_ y₀).symm ≪≫ Z.symm ≪≫ λ_ _) ≪≫
        whiskerRightIso (ρ_ y₂) y₁).hom =
      η'.hom ≫ (x₁ ◁ (ρ_ x₂).hom) ▷ ((y₂ ≫ 𝟙 d) ≫ y₁) ≫ (x₁ ≫ x₂) ◁ (ρ_ y₂).hom ▷ y₁ := by
  let T := (α_ (x₁ ≫ x₂) (𝟙 b) ((y₂ ≫ 𝟙 d) ≫ y₁)).symm ≪≫ whiskerRightIso (whiskerRightIso e _ ≪≫
    λ_ _ ≪≫ whiskerLeftIso x₁ (ρ_ x₂) ≪≫ (ρ_ (x₁ ≫ x₂)).symm).symm _ ≪≫ α_ i _ _ ≪≫
      whiskerLeftIso i η'.symm ≪≫ idNat i ≪≫ whiskerRightIso η i ≪≫ α_ _ y₀ i
  have h₂ : (x₁ ≫ x₂) ◁ Z.inv = T.inv :=
    congrArg Iso.inv (Iso.ext h.whiskerLeft_hom : whiskerLeftIso (x₁ ≫ x₂) Z = T)
  simp only [Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, Iso.trans_inv, whiskerLeftIso_inv,
    Bicategory.whiskerLeft_comp, h₂, T, Iso.symm_inv, whiskerRightIso_inv, idNat]
  calc
    _ = 𝟙 _ ⊗≫ (η.hom ▷ 𝟙 a ≫ ((x₁ ≫ x₂) ≫ y₀) ◁ e.inv) ⊗≫ η.inv ▷ i ⊗≫ i ◁ η'.hom ⊗≫
          e.hom ▷ ((x₁ ≫ x₂ ≫ 𝟙 b) ≫ (y₂ ≫ 𝟙 d) ≫ y₁) ⊗≫ 𝟙 _ := by
      simp only [whiskerLeftIso_hom]
      bicategory
    _ = 𝟙 _ ⊗≫ e.inv ⊗≫ (η.hom ≫ η.inv) ▷ i ⊗≫ (i ◁ η'.hom ≫
          e.hom ▷ ((x₁ ≫ x₂ ≫ 𝟙 b) ≫ (y₂ ≫ 𝟙 d) ≫ y₁)) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ (e.inv ≫ e.hom) ⊗≫ η'.hom ⊗≫ 𝟙 _ := by
      rw [whisker_exchange, Iso.hom_inv_id]; bicategory
    _ = _ := by rw [Iso.inv_hom_id]; bicategory

/-- The image of a unit, with identities after the images. -/
theorem core_mapUnit {R : Type u₁} [Bicategory.{w₁, v₁} R] (F : R ⥤ᵖ Q) {r s : R} {x : r ⟶ s}
    {y : s ⟶ r} (η : 𝟙 r ≅ x ≫ y) {j : F.map (x ≫ y) ≫ 𝟙 _ ⟶ (F.map x ≫ 𝟙 _) ≫ F.map y ≫ 𝟙 _}
    (hj : j = (ρ_ _).hom ≫ (F.mapComp x y).hom ≫ (ρ_ (F.map x)).inv ▷ _ ≫
      _ ◁ (ρ_ (F.map y)).inv) :
    ((ρ_ (F.map (𝟙 r)) ≪≫ F.mapId r).inv ≫ (F.map₂ η.hom ▷ 𝟙 _ ≫ F.map (x ≫ y) ◁ 𝟙 (𝟙 _)) ≫ j) ≫
        (ρ_ (F.map x)).hom ▷ (F.map y ≫ 𝟙 _) ≫ F.map x ◁ (ρ_ (F.map y)).hom =
      (F.mapUnitIso η).hom := by
  subst hj
  simp [Pseudofunctor.mapUnitIso]

/-- Units pasted along isomorphisms. -/
theorem core_pasteUnit {x : a ⟶ b} {y : b ⟶ a} {z z₀ : b ⟶ d} {w w₀ : d ⟶ b} (η : 𝟙 a ≅ x ≫ y)
    {ζ₀ : 𝟙 b ≅ z₀ ≫ w₀} {ζ : 𝟙 b ≅ z ≫ w} {p : z₀ ⟶ z} {q : w₀ ⟶ w}
    (h : ζ₀.hom ≫ p ▷ w₀ ≫ z ◁ q = ζ.hom) :
    (pasteUnit η ζ₀).hom ≫ (x ◁ p) ▷ (w₀ ≫ y) ≫ (x ≫ z) ◁ q ▷ y = (pasteUnit η ζ).hom := by
  simp [pasteUnit, ← h]

end Plain

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {k : Type w} [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] {A : ModuleTwoCategory MC M}

section Squares

variable {E E' G G' : LinearModuleEnd k A} {b b' d d' : C} {z z' y y' : M}
  {p : E ⟶ E'} {q : b ⟶ b'} {r : z ⟶ z'} {p₁ : G ⟶ G'} {q₁ : d ⟶ d'} {r₁ : y ⟶ y'}
  {f : E ⟶ G} {f' : E' ⟶ G'} {g : b ⟶ d} {g' : b' ⟶ d'} {h : z ⟶ y} {h' : z' ⟶ y'}
  (σ : p ≫ f' ≅ f ≫ p₁) (τ : q ≫ g' ≅ g ≫ q₁) (υ : r ≫ h' ≅ h ≫ r₁)

/-- Three squares as one square of the product. -/
abbrev tripleSquare :
    ((p ×ₘ q) ×ₘ r : ((E, b), z) ⟶ ((E', b'), z')) ≫
        ((f' ×ₘ g') ×ₘ h' : ((E', b'), z') ⟶ ((G', d'), y')) ≅
      ((f ×ₘ g) ×ₘ h : ((E, b), z) ⟶ ((G, d), y)) ≫
        ((p₁ ×ₘ q₁) ×ₘ r₁ : ((G, d), y) ⟶ ((G', d'), y')) :=
  Iso.prod (Iso.prod σ τ) υ

/-- The image of three squares under an endofunctor after the action. -/
theorem evalIter_mapSquare :
    (evalIter k A).mapSquare (tripleSquare σ τ υ) = (evalModule k A).actNat σ (A.actNat τ υ) := by
  refine (Pseudofunctor.mapSquare_comp _ _ _).trans ?_
  refine (Pseudofunctor.mapSquare_comp _ _ _).trans (congrArg (evalAct k A).mapSquare ?_)
  refine Iso.ext (Prod.ext ?_ ?_)
  · change 𝟙 _ ≫ (𝟙 _ ≫ σ.hom ≫ 𝟙 _) ≫ 𝟙 _ = σ.hom
    simp
  · change (A.act.mapComp (q ×ₘ r) (g' ×ₘ h')).inv ≫
        A.act.map₂ ((𝟙 _ ≫ τ.hom ≫ 𝟙 _) ×ₘ (𝟙 _ ≫ υ.hom ≫ 𝟙 _)) ≫
          (A.act.mapComp (g ×ₘ h) (q₁ ×ₘ r₁)).hom =
      (A.act.mapComp (q ×ₘ r) (g' ×ₘ h')).inv ≫ A.act.map₂ (τ.hom ×ₘ υ.hom) ≫
          (A.act.mapComp (g ×ₘ h) (q₁ ×ₘ r₁)).hom
    simp

/-- The image of three squares under the action after an endofunctor. -/
theorem actIter_mapSquare :
    (actIter k A).mapSquare (tripleSquare σ τ υ) = A.actNat τ ((evalModule k A).actNat σ υ) := by
  refine (Pseudofunctor.mapSquare_comp _ _ _).trans ?_
  refine (Pseudofunctor.mapSquare_comp _ _ _).trans ?_
  refine (Pseudofunctor.mapSquare_comp _ _ _).trans (congrArg A.act.mapSquare ?_)
  refine Iso.ext (Prod.ext ?_ ?_)
  · change 𝟙 _ ≫ (𝟙 _ ≫ (𝟙 _ ≫ τ.hom ≫ 𝟙 _) ≫ 𝟙 _) ≫ 𝟙 _ = τ.hom
    simp
  · change ((evalAct k A).mapComp (p ×ₘ r) (f' ×ₘ h')).inv ≫
        (evalAct k A).map₂ ((𝟙 _ ≫ (𝟙 _ ≫ σ.hom ≫ 𝟙 _) ≫ 𝟙 _) ×ₘ
            (𝟙 _ ≫ (𝟙 _ ≫ υ.hom ≫ 𝟙 _) ≫ 𝟙 _)) ≫
          ((evalAct k A).mapComp (f ×ₘ h) (p₁ ×ₘ r₁)).hom =
      ((evalAct k A).mapComp (p ×ₘ r) (f' ×ₘ h')).inv ≫ (evalAct k A).map₂ (σ.hom ×ₘ υ.hom) ≫
          ((evalAct k A).mapComp (f ×ₘ h) (p₁ ×ₘ r₁)).hom
    simp

/-- The inverse exchange is natural in squares. -/
theorem backNat_squareComm :
    SquareComm (pasteNat ((evalModule k A).actNat σ (A.actNat τ υ)) (backNat p₁ q₁ r₁))
      (pasteNat (backNat p q r) (A.actNat τ ((evalModule k A).actNat σ υ)))
      (backNat f g h).hom (backNat f' g' h').hom := by
  have h := (passEquivalence k A).inv.naturality_squareComm (tripleSquare σ τ υ)
  rw [evalIter_mapSquare, actIter_mapSquare] at h
  exact h

end Squares

variable {c c' : C} (f : c ⟶ c')

/-- The action of a 1-morphism commutes with the exchange. -/
def actPassComparison (F : LinearModuleEnd k A) (m : M) :
    (actPassFunctor k A c).χApp F m ≫ (actTrans A f).app ((evalModule k A).actObj F m) ≅
      (evalModule k A).actHom (𝟙 F) ((actTrans A f).app m) ≫ (actPassFunctor k A c').χApp F m :=
  whiskerLeftIso _ (A.actHomIso (Iso.refl f) ((evalModule k A).actIdIso F m).symm) ≪≫
    (backNat (𝟙 F) f (𝟙 m)).symm

/-- The comparisons are natural. -/
theorem actPassComparison_natural : ComparisonNatural (F := actPassFunctor k A c)
    (G := actPassFunctor k A c') (t := actTrans A f) (actPassComparison f) := by
  intro F F' m m' θ x
  have h₁ : SquareComm (A.actNat (idNat f).symm (idNat ((evalModule k A).actHom θ x)))
      (A.actNat (idNat f).symm ((evalModule k A).actNat (idNat θ) (idNat x)))
      (A.actHomIso (Iso.refl f) ((evalModule k A).actIdIso F m).symm).hom
      (A.actHomIso (Iso.refl f) ((evalModule k A).actIdIso F' m').symm).hom :=
    A.toActionData.actNat_squareComm₂ (idNat f).symm (actIdIso_inv_squareComm (evalModule k A) θ x)
  exact (h₁.whiskerLeft (backNat θ (𝟙 c) x)).comp
    (SquareComm.inv _ _ (backNat_squareComm (idNat θ) (idNat f).symm (idNat x)))

variable (F G : LinearModuleEnd k A) (m : M)

/-- The square of the action of a 1-morphism with an endofunctor is inverse to that of the
endofunctor with it. -/
theorem isInverseSquare_actPassComparison : IsInverseSquare (backUnit F c m) (backUnit F c' m)
    (FarTopology.Fusion.passNat F.1 f m) (comparisonSquare (P := actPassFunctor k A c)
      (Q := actPassFunctor k A c') (t := actTrans A f) (actPassComparison f) F m) := by
  refine isInverseSquare_changeLegs (Q := M) (isInverseSquare_backNat (𝟙 F) f (𝟙 m))
    (σ := A.actHomIso (Iso.refl f) ((evalModule k A).actIdIso F m)) (τ := ρ_ _) ?_
    (core_legsComparison (Q := M) _ _ _)
  refine Eq.trans ?_ (core_passIdentity (Q := M) (A.actHomIso (ρ_ f).symm (Iso.refl _) ≪≫
    (A.actComp f (𝟙 c') (F.1.map (𝟙 m)) (𝟙 _)).symm) (A.actIdIso c' (F.1.obj m))
    (F.1.χNat f (𝟙 m)) (s := (A.actHomIso (Iso.refl f) (ρ_ (F.1.map (𝟙 m)))).hom) ?_)
  · refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ (F.1.χNat f (𝟙 m)).hom)
      ((comp_whiskerRight _ _ _).symm.trans (congrArg (· ▷ F.1.χApp c' m)
        ((A.act.map₂_comp _ _).symm.trans (congrArg A.act.map₂ (Prod.ext ?_ ?_))))))
    · exact Category.id_comp _
    · exact (Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (F.1.mapId m).hom_inv_id).trans (Category.comp_id _))
  · refine Eq.trans (congrArg A.act.map₂ (Prod.ext ?_ ?_)) (core_mapCompUnit (Q := M) A.act
      (r := (c, F.1.obj m)) (s := (c', F.1.obj m)) (u := f ×ₘ F.1.map (𝟙 m))
      (Iso.prod (ρ_ f).symm (Iso.refl _)))
    · exact (ρ_ f).inv_hom_id.symm
    · exact (Category.id_comp _).symm

/-- The exchange with the action of a 1-morphism, from the exchange at an identity. -/
theorem legsComm_passNat : LegsComm (F.1.χNat f (𝟙 m)) (FarTopology.Fusion.passNat F.1 f m)
    (A.actHomIso (Iso.refl f) (F.1.mapId m)).hom (𝟙 _) :=
  core_legsUnit (Q := M) (F.1.χNat f (𝟙 m))
    (A.actHomIso (Iso.refl f) (F.1.mapId m)).hom_inv_id

/-- The exchange of a composite of endofunctors with the action of a 1-morphism. -/
theorem passNat_tensorObj :
    FarTopology.Fusion.passNat ((OppEnd.monoidal k A).tensorObj F G).1 f m =
      pasteNat (FarTopology.Fusion.passNat F.1 f (G.1.obj m))
        (F.1.toPseudofunctor.mapSquare (FarTopology.Fusion.passNat G.1 f m)) := by
  have h₁ : LegsComm (F.1.χNat f (G.1.map (𝟙 m))) (F.1.χNat f (𝟙 (G.1.obj m)))
      (A.actHomIso (Iso.refl f) (F.1.map₂Iso (G.1.mapId m))).hom
      (F.1.map₂ (A.actHomIso (Iso.refl f) (G.1.mapId m)).hom) :=
    F.1.χ.naturality_naturality (f := f ×ₘ G.1.map (𝟙 m)) (g := f ×ₘ 𝟙 _)
      (𝟙 f ×ₘ (G.1.mapId m).hom)
  have h₃ := h₁.comp (legsComm_passNat f F (G.1.obj m))
  rw [Category.comp_id] at h₃
  have h₄ := h₃.pasteNat (F.1.toPseudofunctor.mapSquare_legsComm (legsComm_passNat f G m))
  rw [F.1.map₂_id] at h₄
  refine core_legsUnique (D := M) (s := A.actHomIso (Iso.refl f)
    (((OppEnd.monoidal k A).tensorObj F G).1.mapId m)) (t := Iso.refl _)
      (legsComm_passNat f _ m) (Eq.trans (congrArg (· ▷ _ ≫ _) ?_) h₄)
  refine Eq.trans (congrArg A.act.map₂ (Prod.ext ?_ ?_))
    (A.act.map₂_comp (f := f ×ₘ F.1.map (G.1.map (𝟙 m))) (g := f ×ₘ F.1.map (𝟙 (G.1.obj m)))
      (h := f ×ₘ 𝟙 (F.1.obj (G.1.obj m))) (𝟙 f ×ₘ F.1.map₂ (G.1.mapId m).hom)
      (𝟙 f ×ₘ (F.1.mapId (G.1.obj m)).hom))
  · exact (Category.id_comp (𝟙 f)).symm
  · rfl

/-- The image of a unit under the action of an endofunctor. -/
theorem evalModule_mapUnitIso {n : M} {x : m ⟶ n} {y : n ⟶ m} (η : 𝟙 m ≅ x ≫ y) :
    (((evalModule k A).actBy F).mapUnitIso η).hom ≫
        (ρ_ (F.1.map x)).hom ▷ (F.1.map y ≫ 𝟙 _) ≫ F.1.map x ◁ (ρ_ (F.1.map y)).hom =
      (F.1.toPseudofunctor.mapUnitIso η).hom := by
  have h : (((evalModule k A).actBy F).mapId m).inv = (ρ_ (F.1.map (𝟙 m)) ≪≫ F.1.mapId m).inv :=
    congrArg Iso.inv (Iso.ext (actBy_mapId (evalModule k A) F m) :
      ((evalModule k A).actBy F).mapId m = (evalModule k A).actIdIso F m)
  exact (congrArg (· ≫ _) (congrArg (· ≫ _) h)).trans
    (core_mapUnit (R := M) (Q := M) F.1.toPseudofunctor η (evalModule_mapComp F x y))

/-- The unit of the exchange with a composite of endofunctors is pasted. -/
theorem backUnit_exchangeSplit (c : C) :
    (backUnit ((OppEnd.monoidal k A).tensorObj F G) c m).hom ≫
        ((OppEnd.monoidal k A).tensorObj F G).1.χApp c m ◁
          (exchangeSplit (actPassFunctor k A c) F G m).hom =
      (pasteUnit (backUnit F c (G.1.obj m))
        (F.1.toPseudofunctor.mapUnitIso (backUnit G c m))).hom :=
  (core_unitSplit (Q := M) ((A.actBy c).mapId _) (isInverseSquare_inverseSquare _ _ _ _)).trans
    (core_pasteUnit (Q := M) _ (evalModule_mapUnitIso F _ (backUnit G c m)))

/-- The comparisons are associative. -/
theorem actPassComparison_assoc : ComparisonAssoc (F := actPassFunctor k A c)
    (G := actPassFunctor k A c') (t := actTrans A f) (actPassComparison f) :=
  (comparisonAssoc_iff (P := actPassFunctor k A c) (Q := actPassFunctor k A c')
    (t := actTrans A f) (actPassComparison f)).2 fun G H m =>
  squareComm_of_isInverseSquare (Q := M)
    (((OppEnd.monoidal k A).tensorObj G H).1.isEquivalence_χApp c m)
    (isInverseSquare_actPassComparison f ((OppEnd.monoidal k A).tensorObj G H) m)
    ((isInverseSquare_actPassComparison f G (H.1.obj m)).paste
      ((isInverseSquare_actPassComparison f H m).map G.1.toPseudofunctor))
    (passNat_tensorObj f G H m)
    (exchangeSplit (actPassFunctor k A c) G H m) (exchangeSplit (actPassFunctor k A c') G H m)
    (backUnit_exchangeSplit G H m c) (backUnit_exchangeSplit G H m c')

/-- The action of a 1-morphism as a module transformation over the endofunctors. -/
def actPassMap : actPassFunctor k A c ⟶ actPassFunctor k A c' :=
  transformationOfComparison (actTrans A f) (actPassComparison f) (actPassComparison_natural f)
    (actPassComparison_assoc f)

end FurtherProofs.EmergentFermions

end
