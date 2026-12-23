/-
Maps between free module 2-functors.
-/
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.UnitExtension.UnitEquation
import Canon.Lemmas.HigherFusion.FusionTwo.RegularEnd.FreeFunctor
import Canon.Lemmas.Bicategory.MonoidalTransformationUnit

/-!
# Maps between free module 2-functors

A 1-morphism `g : x ⟶ y` gives a module transformation `free x ⟶ free y` with components
`c ▷ g`. Its comparison is the inverse associativity at two identities and `g`, and its
associativity equation is the naturality of the inverted pentagonator.

* `HigherFusion.ModuleTwoCategory.freeMap`: the transformation.
* `HigherFusion.ModuleTwoCategory.freeMap_app`: its components.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory SymBicatComp
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace CategoryTheory.Bicategory

section Legs

variable {B : Type*} [Bicategory B] {a b c a' b' c' : B} {u : a ⟶ a'} {v v₀ : b ⟶ b'}
  {w w₀ : c ⟶ c'} {x : a ⟶ b} {x' : a' ⟶ b'} {y : b ⟶ c} {y' : b' ⟶ c'}

/-- A change of the middle leg of a pasting may be moved to the other square. -/
theorem pasteNat_middleLeg (n : u ≫ x' ≅ x ≫ v₀) (l : v₀ ≅ v) (q : v ≫ y' ≅ y ≫ w) :
    pasteNat (n ≪≫ whiskerLeftIso x l) q = pasteNat n (whiskerRightIso l y' ≪≫ q) := by
  ext
  simp [pasteNat]

/-- A change of the last leg of a pasting is a change of that of its second square. -/
theorem pasteNat_lastLeg (n : u ≫ x' ≅ x ≫ v) (q : v ≫ y' ≅ y ≫ w) (r : w ≅ w₀) :
    pasteNat n (q ≪≫ whiskerLeftIso y r) = pasteNat n q ≪≫ whiskerLeftIso (x ≫ y) r := by
  ext
  simp [pasteNat]

/-- Natural 2-cells stay natural when the last leg changes. -/
theorem isoNat_lastLeg {P Q : a ⟶ b} {P' Q' : a' ⟶ b'} {n : u ≫ P' ≅ P ≫ v}
    {m : u ≫ Q' ≅ Q ≫ v} {e : P ⟶ Q} {e' : P' ⟶ Q'} (r : v ≅ v₀) (h : aux2_IsoNat n m e e') :
    aux2_IsoNat (n ≪≫ whiskerLeftIso P r) (m ≪≫ whiskerLeftIso Q r) e e' := by
  unfold aux2_IsoNat at *
  simp only [Iso.trans_hom, whiskerLeftIso_hom, Category.assoc]
  rw [whisker_exchange, ← Category.assoc, h, Category.assoc]

/-- A pasting with both outer legs changed, the change pushed to the second square. -/
theorem legs_pasteNat {u₀ : a ⟶ a'} (l : u₀ ≅ u) (n : u ≫ x' ≅ x ≫ v) (q : v ≫ y' ≅ y ≫ w)
    (r : w ≅ w₀) (n' : u₀ ≫ x' ≅ x ≫ v₀) (k : v₀ ≅ v) (q' : v₀ ≫ y' ≅ y ≫ w₀)
    (hn : whiskerRightIso l x' ≪≫ n = n' ≪≫ whiskerLeftIso x k)
    (hq : whiskerRightIso k y' ≪≫ q ≪≫ whiskerLeftIso y r = q') :
    (whiskerRightIso l _ ≪≫ pasteNat n q) ≪≫ whiskerLeftIso _ r = pasteNat n' q' := by
  rw [Iso.ext (HigherFusion.pasteNat_changeLeg l n q), ← pasteNat_lastLeg, hn,
    pasteNat_middleLeg, hq]

/-- A pasting of three squares with both outer legs changed. -/
theorem legs_pasteNat₂ {u₀ : a ⟶ a'} {d d' : B} {z z₀ : d ⟶ d'} {t : c ⟶ d} {t' : c' ⟶ d'}
    (l : u₀ ≅ u) (n : u ≫ x' ≅ x ≫ v) (q : v ≫ y' ≅ y ≫ w) (p : w ≫ t' ≅ t ≫ z) (r : z ≅ z₀)
    (q' : v ≫ y' ≅ y ≫ w₀) (k : w ≅ w₀) (p' : w₀ ≫ t' ≅ t ≫ z₀)
    (hp : p ≪≫ whiskerLeftIso t r = whiskerRightIso k t' ≪≫ p')
    (hq : q ≪≫ whiskerLeftIso y k = q') :
    (whiskerRightIso l _ ≪≫ pasteNat n (pasteNat q p)) ≪≫ whiskerLeftIso _ r =
      pasteNat (whiskerRightIso l x' ≪≫ n) (pasteNat q' p') := by
  rw [Iso.ext (HigherFusion.pasteNat_changeLeg l n _), ← pasteNat_lastLeg, ← pasteNat_lastLeg,
    hp, ← pasteNat_middleLeg, hq]

/-- Changing the last leg twice. -/
theorem trans_lastLeg {v₁ : b ⟶ b'} (n : u ≫ x' ≅ x ≫ v) (r : v ≅ v₀) (r' : v₀ ≅ v₁) :
    n ≪≫ whiskerLeftIso x (r ≪≫ r') = (n ≪≫ whiskerLeftIso x r) ≪≫ whiskerLeftIso x r' := by
  ext
  simp

end Legs

/-- The naturality of a strong transformation at the two ends of a 2-isomorphism. -/
theorem naturality_changeLeg {B D : Type*} [Bicategory B] [Bicategory D] {S T : B ⥤ᵖ D}
    (θ : S ⟶ T) {a b : B} {f f' : a ⟶ b} (e : f ≅ f') :
    whiskerRightIso (S.map₂Iso e) (θ.app b) ≪≫ θ.naturality f' =
      θ.naturality f ≪≫ whiskerLeftIso (θ.app a) (T.map₂Iso e) := by
  ext
  exact θ.naturality_naturality e.hom

namespace MonoidalBicategory

variable {C : Type*} [Bicategory C] (MC : MonoidalBicategory C) (a b c : C)

/-- The source leg of the associator square at three identities. -/
def assocIdLeg : 𝟙 (MC.tensorObj (MC.tensorObj a b) c) ≅
    MC.tensorHom (MC.tensorHom (𝟙 a) (𝟙 b)) (𝟙 c) :=
  ((MC.tensor.map₂Iso (Iso.prod (MC.tensorIdIso a b) (Iso.refl (𝟙 c)))) ≪≫
    MC.tensorIdIso (MC.tensorObj a b) c).symm

/-- The target leg of the associator square at three identities. -/
def assocIdLeg' : MC.tensorHom (𝟙 a) (MC.tensorHom (𝟙 b) (𝟙 c)) ≅
    𝟙 (MC.tensorObj a (MC.tensorObj b c)) :=
  MC.tensor.map₂Iso (Iso.prod (Iso.refl (𝟙 a)) (MC.tensorIdIso b c)) ≪≫
    MC.tensorIdIso a (MC.tensorObj b c)

/-- The associator square at three identities, with identities as legs. -/
theorem assocNat_idLegs :
    whiskerRightIso (MC.assocIdLeg a b c) (MC.assocApp a b c) ≪≫
        MC.assocNat (𝟙 a) (𝟙 b) (𝟙 c) ≪≫
          whiskerLeftIso (MC.assocApp a b c) (MC.assocIdLeg' a b c) =
      (idNat (MC.assocApp a b c)).symm := by
  have h := MC.associator.hom.naturality_id ((a, b), c)
  ext
  have hS : ((tensorLeftAssoc MC.tensor).mapId ((a, b), c)).hom =
      (MC.assocIdLeg a b c).inv := rfl
  have hT : ((tensorRightAssoc MC.tensor).mapId ((a, b), c)).hom =
      (MC.assocIdLeg' a b c).hom := by
    refine Eq.trans (b := (((Pseudofunctor.id C).prod MC.tensor).comp MC.tensor).map₂
        (𝟙 ((Prod.reassoc C C C).map (𝟙 ((a, b), c)))) ≫ (MC.assocIdLeg' a b c).hom) rfl ?_
    rw [PrelaxFunctor.map₂_id]
    exact Category.id_comp _
  rw [hS, hT] at h
  refine (congrArg (fun z => (MC.assocIdLeg a b c).hom ▷ MC.assocApp a b c ≫ z) h).trans
    ((hom_inv_whiskerRight_assoc (MC.assocIdLeg a b c) _ _).trans ?_)
  simp [idNat]
  rfl

end MonoidalBicategory

end CategoryTheory.Bicategory

namespace HigherFusion

open ActionData

namespace ActionData

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (A : ActionData MC M)

/-- The action at two identities. -/
theorem actHomIso_refl {c c' : C} {m m' : M} (f : c ⟶ c') (z : m ⟶ m') :
    A.actHomIso (Iso.refl f) (Iso.refl z) = Iso.refl (A.actHom f z) := by
  ext
  exact A.act.map₂_id (f ×ₘ z)

/-- The action at composites of 2-isomorphisms. -/
theorem actHomIso_trans {c c' : C} {m m' : M} {f f₁ f₂ : c ⟶ c'} {z z₁ z₂ : m ⟶ m'}
    (α : f ≅ f₁) (β : z ≅ z₁) (α' : f₁ ≅ f₂) (β' : z₁ ≅ z₂) :
    A.actHomIso α β ≪≫ A.actHomIso α' β' = A.actHomIso (α ≪≫ α') (β ≪≫ β') := by
  ext
  exact (A.act.map₂_comp _ _).symm

/-- The inverse associativity squares at isomorphic pairs. -/
theorem assocInvNat_changeLeg {a b a' b' : C} {m m' : M} {f f₂ : a ⟶ a'} {h h₂ : b ⟶ b'}
    (α : f ≅ f₂) (β : h ≅ h₂) (z : m ⟶ m') :
    whiskerRightIso (A.actHomIso α (A.actHomIso β (Iso.refl z))) _ ≪≫
        A.assoc.inv.naturality ((f₂ ×ₘ h₂) ×ₘ z) =
      A.assoc.inv.naturality ((f ×ₘ h) ×ₘ z) ≪≫
        whiskerLeftIso _ (A.actHomIso (MC.tensor.map₂Iso (Iso.prod α β)) (Iso.refl z)) :=
  naturality_changeLeg A.assoc.inv
    (Iso.prod (Iso.prod α β) (Iso.refl z) : ((f ×ₘ h) ×ₘ z : ((a, b), m) ⟶ ((a', b'), m')) ≅
      (f₂ ×ₘ h₂) ×ₘ z)
variable {a b a' b' : C} {x y x' y' : M} {p : a ⟶ a'} {p' : b ⟶ b'} {f : a ⟶ b} {f' : a' ⟶ b'}
  {q : x ⟶ x'} {q' : y ⟶ y'} {g : x ⟶ y} {g' : x' ⟶ y'}

/-- Changing the first leg under the action changes that of the square. -/
theorem actNat_firstLeg {p₀ : a ⟶ a'} (l : p₀ ≅ p) (σ : p ≫ f' ≅ f ≫ p')
    (τ : q ≫ g' ≅ g ≫ q') :
    whiskerRightIso (A.actHomIso l (Iso.refl q)) _ ≪≫ A.actNat σ τ =
      A.actNat (whiskerRightIso l f' ≪≫ σ) τ := by
  ext
  change A.act.map₂ (l.hom ×ₘ 𝟙 q) ▷ A.act.map (f' ×ₘ g') ≫
      (A.act.mapComp (p ×ₘ q) (f' ×ₘ g')).inv ≫ A.act.map₂ (σ.hom ×ₘ τ.hom) ≫
        (A.act.mapComp (f ×ₘ g) (p' ×ₘ q')).hom =
    (A.act.mapComp (p₀ ×ₘ q) (f' ×ₘ g')).inv ≫ A.act.map₂ ((l.hom ▷ f' ≫ σ.hom) ×ₘ τ.hom) ≫
        (A.act.mapComp (f ×ₘ g) (p' ×ₘ q')).hom
  have w := A.act.map₂_whisker_right (f := p₀ ×ₘ q) (g := p ×ₘ q) (l.hom ×ₘ 𝟙 q) (f' ×ₘ g')
  rw [← cancel_epi (A.act.mapComp (p₀ ×ₘ q) (f' ×ₘ g')).hom, Iso.hom_inv_id_assoc,
    ← reassoc_of% w, ← PrelaxFunctor.map₂_comp_assoc]
  congr 2
  exact Prod.ext rfl (by simp)

/-- Changing the last legs under the action changes those of the squares. -/
theorem actNat_lastLeg {p₁ : b ⟶ b'} {q₁ : y ⟶ y'} (r : p' ≅ p₁) (s : q' ≅ q₁)
    (σ : p ≫ f' ≅ f ≫ p') (τ : q ≫ g' ≅ g ≫ q') :
    A.actNat σ τ ≪≫ whiskerLeftIso _ (A.actHomIso r s) =
      A.actNat (σ ≪≫ whiskerLeftIso f r) (τ ≪≫ whiskerLeftIso g s) := by
  ext
  change ((A.act.mapComp (p ×ₘ q) (f' ×ₘ g')).inv ≫ A.act.map₂ (σ.hom ×ₘ τ.hom) ≫
        (A.act.mapComp (f ×ₘ g) (p' ×ₘ q')).hom) ≫
      A.act.map (f ×ₘ g) ◁ A.act.map₂ (r.hom ×ₘ s.hom) =
    (A.act.mapComp (p ×ₘ q) (f' ×ₘ g')).inv ≫
      A.act.map₂ ((σ.hom ≫ f ◁ r.hom) ×ₘ (τ.hom ≫ g ◁ s.hom)) ≫
        (A.act.mapComp (f ×ₘ g) (p₁ ×ₘ q₁)).hom
  have w := A.act.map₂_whisker_left (f ×ₘ g) (g := p' ×ₘ q') (h := p₁ ×ₘ q₁) (r.hom ×ₘ s.hom)
  rw [← cancel_epi (A.act.mapComp (p ×ₘ q) (f' ×ₘ g')).hom]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← cancel_mono (A.act.mapComp (f ×ₘ g) (p₁ ×ₘ q₁)).inv]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [← w, ← PrelaxFunctor.map₂_comp]
  rfl

end ActionData

namespace ModuleTwoCategory

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] (A : ModuleTwoCategory MC M) {x y : M} (g : x ⟶ y)

/-- Inserting the ends of a 1-morphism, as a transformation. -/
def sectLMap : (Prod.sectL C x).toPseudofunctor ⟶ (Prod.sectL C y).toPseudofunctor where
  app c := 𝟙 c ×ₘ g
  naturality f := Iso.prod (idNat f) (idNat g).symm
  naturality_naturality {a b f f'} θ := Prod.ext
    (show θ ▷ 𝟙 b ≫ (idNat f').hom = (idNat f).hom ≫ 𝟙 a ◁ θ by simp [idNat])
    (show 𝟙 (𝟙 x) ▷ g ≫ (idNat g).inv = (idNat g).inv ≫ g ◁ 𝟙 (𝟙 y) by simp)
  naturality_id c := Prod.ext
    (show (idNat (𝟙 c)).hom ≫ 𝟙 c ◁ 𝟙 (𝟙 c) = 𝟙 (𝟙 c) ▷ 𝟙 c ≫ (λ_ _).hom ≫ (ρ_ _).inv by
      simp [idNat])
    (show (idNat g).inv ≫ g ◁ 𝟙 (𝟙 y) = 𝟙 (𝟙 x) ▷ g ≫ (λ_ _).hom ≫ (ρ_ _).inv by simp [idNat])
  naturality_comp {a b c} f h := Prod.ext
    (show (idNat (f ≫ h)).hom ≫ 𝟙 a ◁ 𝟙 (f ≫ h) = 𝟙 (f ≫ h) ▷ 𝟙 c ≫ (α_ _ _ _).hom ≫
        f ◁ (idNat h).hom ≫ (α_ _ _ _).inv ≫ (idNat f).hom ▷ h ≫ (α_ _ _ _).hom by
      simp [idNat])
    (show (idNat g).inv ≫ g ◁ (λ_ (𝟙 y)).inv = (λ_ (𝟙 x)).inv ▷ g ≫ (α_ _ _ _).hom ≫
        𝟙 x ◁ (idNat g).inv ≫ (α_ _ _ _).inv ≫ (idNat g).inv ▷ 𝟙 y ≫ (α_ _ _ _).hom by
      simp [idNat])

/-- The underlying transformation `c ▷ g`. -/
def freeMapTrans : A.freePseudofunctor x ⟶ A.freePseudofunctor y :=
  Pseudofunctor.StrongTrans.postWhisker (sectLMap g) A.act

theorem freeMapTrans_naturality {c d : C} (f : c ⟶ d) :
    (A.freeMapTrans g).naturality f = A.actNat (idNat f) (idNat g).symm := rfl

/-- The leg of the comparison. -/
def freeMapLeg (c d : C) :
    A.actHom (MC.tensorHom (𝟙 c) (𝟙 d)) g ≅ A.actHom (𝟙 (MC.tensorObj c d)) g :=
  A.actHomIso (MC.tensorIdIso c d) (Iso.refl g)

/-- The inverse associativity square at two identities and `g`, with an identity as leg. -/
def freeMapSquare (c d : C) : A.actHom (𝟙 c) (A.actHom (𝟙 d) g) ≫ (A.freeData y).χApp c d ≅
    (A.freeData x).χApp c d ≫ A.actHom (𝟙 (MC.tensorObj c d)) g :=
  A.assoc.inv.naturality ((𝟙 c ×ₘ 𝟙 d) ×ₘ g) ≪≫ whiskerLeftIso _ (A.freeMapLeg g c d)

/-- The comparison of `c ▷ g`. -/
def freeMapComparison (c d : C) : (A.freeData x).χApp c d ≫
      (A.freeMapTrans g).app ((regular MC).actObj c d) ≅
    A.actHom (𝟙 c) ((A.freeMapTrans g).app d) ≫ (A.freeData y).χApp c d :=
  (A.freeMapSquare g c d).symm

/-- The comparison is a modification. -/
theorem freeMap_squareComm {c c' d d' : C} (f : c ⟶ c') (h : d ⟶ d') :
    SquareComm (pasteNat ((A.freeData x).χNat f h)
        ((A.freeMapTrans g).naturality (MC.tensorHom f h)))
      (pasteNat (A.actNat (idNat f) ((A.freeMapTrans g).naturality h))
        ((A.freeData y).χNat f h))
      (A.freeMapComparison g c d).hom (A.freeMapComparison g c' d').hom := by
  let T := (MC.tensor.prod (Pseudofunctor.id M)).comp A.act
  let S := (Prod.reassoc C C M).toPseudofunctor.comp
    (((Pseudofunctor.id C).prod A.act).comp A.act)
  let Q : ((f ×ₘ h) ×ₘ 𝟙 x : ((c, d), x) ⟶ ((c', d'), x)) ≫ ((𝟙 c' ×ₘ 𝟙 d') ×ₘ g) ≅
      ((𝟙 c ×ₘ 𝟙 d) ×ₘ g) ≫ ((f ×ₘ h) ×ₘ 𝟙 y) :=
    Iso.prod (Iso.prod (idNat f) (idNat h)) (idNat g).symm
  have e : S.mapSquare Q = A.actNat (idNat f) ((A.freeMapTrans g).naturality h) := by
    refine (Pseudofunctor.mapSquare_comp _ _ Q).trans ?_
    refine (Pseudofunctor.mapSquare_comp _ _ _).trans ?_
    refine Iso.ext ?_
    simp only [Pseudofunctor.mapSquare, actNat, actComp, actHomIso, Iso.trans_hom, Iso.symm_hom,
      PrelaxFunctor.map₂Iso_hom, freeMapTrans_naturality]
    refine congrArg (fun t => _ ≫ A.act.map₂ t ≫ _) (Prod.ext ?_ ?_)
    · change 𝟙 _ ≫ (𝟙 _ ≫ (idNat f).hom ≫ 𝟙 _) ≫ 𝟙 _ = (idNat f).hom
      simp
    · change (A.act.mapComp (h ×ₘ 𝟙 x) (𝟙 d' ×ₘ g)).inv ≫
          A.act.map₂ ((𝟙 _ ≫ (idNat h).hom ≫ 𝟙 _) ×ₘ (𝟙 _ ≫ (idNat g).inv ≫ 𝟙 _)) ≫
          (A.act.mapComp (𝟙 d ×ₘ g) (h ×ₘ 𝟙 y)).hom = _
      simp
      rfl
  have hL : aux2_IsoNat (T.mapSquare Q) ((A.freeMapTrans g).naturality (MC.tensorHom f h))
      (A.freeMapLeg g c d).hom (A.freeMapLeg g c' d').hom := by
    have eT : T.mapSquare Q = A.actNat (MC.tensor.mapSquare (idNat (f ×ₘ h))) (idNat g).symm := by
      refine (Pseudofunctor.mapSquare_comp _ _ Q).trans ?_
      refine (congrArg A.act.mapSquare (?_ : _ = Iso.prod (MC.tensor.mapSquare (idNat (f ×ₘ h)))
        (idNat g).symm)).trans rfl
      refine Iso.ext (Prod.ext rfl ?_)
      change 𝟙 _ ≫ (idNat g).inv ≫ 𝟙 _ = (idNat g).inv
      simp
    rw [eT]
    exact ModuleTwoFunctor.actNat_natural A.toActionData
      (aux2_inv (e := (MC.tensor.mapId (c, d)).symm) (e' := (MC.tensor.mapId (c', d')).symm)
        (aux2_mapId MC.tensor (f ×ₘ h))) (aux2_id _)
  have hn := aux2_strongNat A.assoc.inv Q
  have := aux2_comp (aux2_whiskerLeft ((A.freeData x).χNat f h)
      (aux2_inv (e := A.freeMapLeg g c d) (e' := A.freeMapLeg g c' d') hL))
    (aux2_inv (aux2_congr rfl rfl hn))
  rw [e] at this
  exact this

/-- The first leg of the outer square. -/
theorem freeMapSquare_firstLeg (a b c : C) :
    whiskerRightIso (A.actHomIso (MC.tensorIdIso a b).symm (Iso.refl (A.actHom (𝟙 c) g))) _ ≪≫
        A.assoc.inv.naturality ((MC.tensorHom (𝟙 a) (𝟙 b) ×ₘ 𝟙 c) ×ₘ g) =
      A.freeMapSquare g (MC.tensorObj a b) c ≪≫
        whiskerLeftIso _ (A.actHomIso (MC.assocIdLeg a b c) (Iso.refl g)) := by
  have h := A.assocInvNat_changeLeg (MC.tensorIdIso a b).symm (Iso.refl (𝟙 c)) g
  rw [A.actHomIso_refl] at h
  have e : A.freeMapLeg g (MC.tensorObj a b) c ≪≫
        A.actHomIso (MC.assocIdLeg a b c) (Iso.refl g) =
      A.actHomIso (MC.tensor.map₂Iso (Iso.prod (MC.tensorIdIso a b).symm (Iso.refl (𝟙 c))))
        (Iso.refl g) := by
    refine (A.actHomIso_trans _ _ _ _).trans (congrArg₂ A.actHomIso ?_ (Iso.ext (by simp)))
    refine Iso.ext ?_
    change (MC.tensorIdIso (MC.tensorObj a b) c).hom ≫
      (MC.tensorIdIso (MC.tensorObj a b) c).inv ≫ _ = _
    exact Iso.hom_inv_id_assoc _ _
  refine h.trans ((congrArg (fun t => _ ≪≫ whiskerLeftIso _ t) e.symm).trans ?_)
  exact trans_lastLeg _ _ _

/-- The outer leg of the associator square. -/
theorem assocLegs_trans (a b c : C) :
    whiskerRightIso (A.actHomIso (MC.assocIdLeg a b c) (Iso.refl g)) _ ≪≫
        A.actNat (MC.assocNat (𝟙 a) (𝟙 b) (𝟙 c)) (idNat g) ≪≫
        whiskerLeftIso _ (A.actHomIso (MC.assocIdLeg' a b c) (Iso.refl g)) =
      ((A.freeMapTrans g).naturality (MC.assocApp a b c)).symm := by
  rw [A.toActionData.actNat_lastLeg, A.toActionData.actNat_firstLeg, MC.assocNat_idLegs]
  refine Eq.trans ?_ (A.toActionData.actNat_symm _ _).symm
  congr 1
  ext
  simp

/-- The middle leg of the target. -/
theorem freeMapSquare_middleLeg (a b c : C) :
    A.actNat (idNat (𝟙 a)) (A.assoc.inv.naturality ((𝟙 b ×ₘ 𝟙 c) ×ₘ g)) ≪≫
        whiskerLeftIso _ (A.actHomIso (Iso.refl (𝟙 a)) (A.freeMapLeg g b c)) =
      A.actNat (idNat (𝟙 a)) (A.freeMapSquare g b c) := by
  refine (A.toActionData.actNat_lastLeg _ _ _ _).trans ?_
  congr 1
  ext
  simp

/-- The last leg of the target. -/
theorem freeMapSquare_lastLeg (a b c : C) :
    A.assoc.inv.naturality ((𝟙 a ×ₘ MC.tensorHom (𝟙 b) (𝟙 c)) ×ₘ g) ≪≫
        whiskerLeftIso _ (A.actHomIso (MC.assocIdLeg' a b c) (Iso.refl g)) =
      whiskerRightIso (A.actHomIso (Iso.refl (𝟙 a)) (A.freeMapLeg g b c)) _ ≪≫
        A.freeMapSquare g a (MC.tensorObj b c) := by
  have h := A.assocInvNat_changeLeg (Iso.refl (𝟙 a)) (MC.tensorIdIso b c) g
  have e : A.actHomIso (MC.tensor.map₂Iso (Iso.prod (Iso.refl (𝟙 a)) (MC.tensorIdIso b c)))
        (Iso.refl g) ≪≫ A.freeMapLeg g a (MC.tensorObj b c) =
      A.actHomIso (MC.assocIdLeg' a b c) (Iso.refl g) :=
    (A.actHomIso_trans _ _ _ _).trans (congrArg₂ A.actHomIso rfl (Iso.ext (by simp)))
  refine ((congrArg (fun t => _ ≪≫ whiskerLeftIso _ t) e.symm).trans (trans_lastLeg _ _ _)).trans
    ((congrArg (fun t => t ≪≫ whiskerLeftIso _ (A.freeMapLeg g a (MC.tensorObj b c)))
      h.symm).trans ?_)
  exact Iso.trans_assoc _ _ _

/-- The associativity equation, as a natural 2-cell between inverted pentagonators. -/
theorem freeMap_isoNat (a b c : C) :
    aux2_IsoNat
      (pasteNat (A.freeMapSquare g (MC.tensorObj a b) c)
        ((A.freeMapTrans g).naturality (MC.assocApp a b c)).symm)
      (pasteNat (A.assocIdNat a b (A.actHom (𝟙 c) g))
        (pasteNat (A.actNat (idNat (𝟙 a)) (A.freeMapSquare g b c))
          (A.freeMapSquare g a (MC.tensorObj b c))))
      (A.freeω x a b c).hom (A.freeω y a b c).hom := by
  have hp : SquareComm (A.pentagonSourceNat (𝟙 a) (𝟙 b) (𝟙 c) g)
      (A.pentagonTargetNat (𝟙 a) (𝟙 b) (𝟙 c) g)
      (A.pentagonator a b c x).hom (A.pentagonator a b c y).hom :=
    A.pentagonator_naturality (𝟙 a) (𝟙 b) (𝟙 c) g
  have hinner := A.actNat_unit_squareComm (𝟙 a) _ _ (A.isInverseSquare_assocNat (𝟙 b) (𝟙 c) g)
  have houter := A.isInverseSquare_assocNat (𝟙 a) (MC.tensorHom (𝟙 b) (𝟙 c)) g
  have hZ := IsInverseSquare.cube (A.isEquivalence_assocApp (MC.tensorObj a b) c x)
    (A.freeωSquare_spec x a b c) (A.freeωSquare_spec y a b c)
    (A.isInverseSquare_assocNat (MC.tensorHom (𝟙 a) (𝟙 b)) (𝟙 c) g)
    (IsInverseSquare.pasteUnit_squareComm houter hinner) hp
  have hω := SquareComm.inv _ _ hZ
  let w₀ : A.actHom (MC.tensorHom (𝟙 a) (MC.tensorHom (𝟙 b) (𝟙 c))) g ≅
      A.actHom (𝟙 (MC.tensorObj a (MC.tensorObj b c))) g :=
    A.actHomIso (MC.assocIdLeg' a b c) (Iso.refl g)
  have h := isoNat_lastLeg w₀ (isoNat_changeLeg
    (A.actHomIso (MC.tensorIdIso a b).symm (Iso.refl (A.actHom (𝟙 c) g))) hω)
  refine aux2_congr (congrArg Iso.hom ?_) (congrArg Iso.hom ?_) h
  · exact legs_pasteNat _ _ _ _ _ _ _ (A.freeMapSquare_firstLeg g a b c)
      (A.assocLegs_trans g a b c)
  · exact legs_pasteNat₂ _ _ _ _ _ _ _ _ (A.freeMapSquare_lastLeg g a b c)
      (A.freeMapSquare_middleLeg g a b c)

/-- The comparison under an identity, read backwards. -/
theorem actNat_refl_symm (a b c : C) :
    A.actNat (idNat (𝟙 a)) (A.freeMapSquare g b c) =
      (A.actNat (Iso.refl (𝟙 a ≫ 𝟙 a)) (A.freeMapComparison g b c)).symm := by
  rw [idNat_id_eq_refl]
  exact (A.toActionData.actNat_symm (Iso.refl _) (A.freeMapComparison g b c)).symm

/-- The associativity equation, as a natural 2-cell of the comparisons. -/
theorem freeMap_assocIsoNat (a b c : C) :
    aux2_IsoNat
      (pasteNat (A.freeMapComparison g (MC.tensorObj a b) c).symm
        ((A.freeMapTrans g).naturality (MC.assocApp a b c)).symm)
      (pasteNat (A.assocIdNat a b (A.actHom (𝟙 c) g))
        (pasteNat (A.actNat (Iso.refl (𝟙 a ≫ 𝟙 a)) (A.freeMapComparison g b c)).symm
          (A.freeMapComparison g a (MC.tensorObj b c)).symm))
      (A.freeω x a b c).hom (A.freeω y a b c).hom :=
  aux2_congr rfl (congrArg (fun t => (pasteNat (A.assocIdNat a b (A.actHom (𝟙 c) g))
    (pasteNat t _)).hom) (A.actNat_refl_symm g a b c)) (A.freeMap_isoNat g a b c)

/-- **The map of free module 2-functors.** -/
def freeMap : A.freeFunctor x ⟶ A.freeFunctor y where
  trans := A.freeMapTrans g
  comparison := A.freeMapComparison g
  comparison_naturality := A.freeMap_squareComm g
  assoc_axiom a b c := assocPrism_of_isoNat _ _ _ _ _ _ _ (A.freeMap_assocIsoNat g a b c)
  unit_axiom c := (A.freeFunctor x).unit_axiom_of_assoc_axiom c (G := A.freeFunctor y)
    (A.freeMapTrans g) (A.freeMapComparison g)
    (fun f h => A.freeMap_squareComm g f h)
    fun a b c => assocPrism_of_isoNat _ _ _ _ _ _ _ (A.freeMap_assocIsoNat g a b c)

@[simp]
theorem freeMap_app (c : C) : (A.freeMap g).trans.app c = A.actHom (𝟙 c) g := rfl

end ModuleTwoCategory

end HigherFusion
