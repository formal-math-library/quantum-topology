/-
The half-braiding at a tensor product of actions is natural.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.CentralCell.JoinSplit
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.NaturalSquareProduct
import Canon.Lemmas.FurtherProofs.EmergentFermions.Centre.SplitNatural
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.CrossJoin

/-!
# Half-braidings at tensor products of actions are natural

Let `M` be a module 2-category over `C` and let `Y` be a half-braided object among the endofunctors
of `M` over the endofunctors of `M` over `C`. The half-braiding `Y ((a ⊗ b) ▷ m) ⟶ (a ⊗ b) ▷ Y m`
is composed of those at `a` and `b`, naturally in `a`, `b` and `m`. Therefore the associativity
cells of the endofunctor `Y` with the inverse half-braiding at the actions are natural.

* `FurtherProofs.EmergentFermions.crossJoin_naturality`: the comparison is natural.
* `FurtherProofs.EmergentFermions.restCell_naturality`: the associativity cells are natural.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

section Plain

variable {P : Type u₁} [Bicategory.{w₁, v₁} P] {D : Type u₂} [Bicategory.{w₂, v₂} D] {G : P ⥤ᵖ D}
  {X Y Z W : P}

/-- Two composites of squares over isomorphic composites, as a cube. -/
theorem core_underTranspose {x y z w : D} {h : G.obj X ⟶ x} {h' : G.obj Y ⟶ y} {h'' : G.obj Z ⟶ z}
    {l : G.obj W ⟶ w} {u : X ⟶ Y} {v : Y ⟶ Z} {p : X ⟶ W} {q : W ⟶ Z} {u' : x ⟶ y} {v' : y ⟶ z}
    {p' : x ⟶ w} {q' : w ⟶ z} {N : G.map u ≫ h' ≅ h ≫ u'} {M : G.map v ≫ h'' ≅ h' ≫ v'}
    {K : G.map p ≫ l ≅ h ≫ p'} {L : G.map q ≫ h'' ≅ l ≫ q'} {J : u ≫ v ≅ p ≫ q}
    {J' : u' ≫ v' ≅ p' ≫ q'}
    (H : LegsComm (underComp G N M) (underComp G K L) (G.map₂ J.hom) J'.hom) :
    SquareComm (pasteNat (G.mapSquare J) L)
      (pasteNat N J') K.hom M.hom := by
  unfold LegsComm at H
  unfold SquareComm
  have H' := congrArg (fun z => (α_ _ _ _).inv ≫ (G.mapComp u v).inv ▷ h'' ≫ z ≫ (α_ _ _ _).inv) H
  simp only [underComp, Bicategory.sqVPaste, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
    whiskerLeftIso_hom, Category.assoc, inv_hom_whiskerRight_assoc, Iso.inv_hom_id_assoc,
    Iso.hom_inv_id, Category.comp_id] at H'
  simp only [pasteNat, Pseudofunctor.mapSquare, Iso.trans_hom,
    Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, PrelaxFunctor.map₂Iso_hom,
    comp_whiskerRight, Category.assoc]
  exact H'.symm

/-- Squares pasted in a grid, when each column is compared with one square. -/
theorem core_pasteColumns {a₀ a₁ a₂ b₀ b₁ b₂ c₀ c₁ c₂ : D} {u₀ : a₀ ⟶ b₀} {u₁ : a₁ ⟶ b₁}
    {u₂ : a₂ ⟶ b₂} {v₀ : b₀ ⟶ c₀} {v₁ : b₁ ⟶ c₁} {v₂ : b₂ ⟶ c₂} {x₁ : a₀ ⟶ a₁}
    {x₂ : a₁ ⟶ a₂} {y₁ : b₀ ⟶ b₁} {y₂ : b₁ ⟶ b₂} {z₁ : c₀ ⟶ c₁} {z₂ : c₁ ⟶ c₂}
    {σ₁ : u₀ ≫ y₁ ≅ x₁ ≫ u₁} {σ₂ : u₁ ≫ y₂ ≅ x₂ ≫ u₂} {τ₁ : v₀ ≫ z₁ ≅ y₁ ≫ v₁}
    {τ₂ : v₁ ≫ z₂ ≅ y₂ ≫ v₂} {w₀ : a₀ ⟶ c₀} {w₁ : a₁ ⟶ c₁} {w₂ : a₂ ⟶ c₂} {n₁ : w₀ ≫ z₁ ≅ x₁ ≫ w₁}
    {n₂ : w₁ ≫ z₂ ≅ x₂ ≫ w₂} {s : u₀ ≫ v₀ ⟶ w₀} {r r' : u₁ ≫ v₁ ⟶ w₁} {t : u₂ ≫ v₂ ⟶ w₂}
    (h₁ : LegsComm (sqVPaste σ₁ τ₁) n₁ s r) (h₂ : LegsComm (sqVPaste σ₂ τ₂) n₂ r' t) (hr : r = r') :
    LegsComm (sqVPaste (pasteNat σ₁ σ₂)
        (pasteNat τ₁ τ₂))
      (pasteNat n₁ n₂) s t := by
  subst hr
  rw [← pasteNat_sqVPaste]
  exact h₁.pasteNat h₂

/-- A composite of squares over a composite is pasted from them. -/
theorem core_underLegs {x y z : D} {h : G.obj X ⟶ x} {h' : G.obj Y ⟶ y} {h'' : G.obj Z ⟶ z}
    {u : X ⟶ Y} {v : Y ⟶ Z} {u' : x ⟶ y} {v' : y ⟶ z} (N : G.map u ≫ h' ≅ h ≫ u')
    (M : G.map v ≫ h'' ≅ h' ≫ v') :
    LegsComm (underComp G N M) (sqVPaste N M) (G.mapComp u v).hom (𝟙 _) := by
  simp [LegsComm, underComp]

/-- The image of a 2-morphism out of a composite is natural. -/
theorem core_imageNatural (T : P ⥤ᵖ D) {p p' : X ⟶ Y} {q : Y ⟶ Z} {r r' : X ⟶ Z} {α : p ⟶ p'}
    {β : p ≫ q ⟶ r} {β' : p' ≫ q ⟶ r'} {γ : r ⟶ r'} (h : α ▷ q ≫ β' = β ≫ γ) :
    T.map₂ α ▷ T.map q ≫ (T.mapComp p' q).inv ≫ T.map₂ β' =
      ((T.mapComp p q).inv ≫ T.map₂ β) ≫ T.map₂ γ := by
  rw [Category.assoc, ← T.map₂_comp, ← h]
  simp [T.map₂_whisker_right]

/-- The image of a composite of three, composed from the left. -/
theorem core_imageLeg (T : P ⥤ᵖ D) {p : X ⟶ Y} {q : Y ⟶ Z} {r : Z ⟶ W} {t : X ⟶ Z} {z : X ⟶ W}
    (s : p ≫ q ⟶ t) (e : t ≫ r ⟶ z) :
    ((T.map p ◁ (T.mapComp q r).hom ≫ (α_ _ _ _).inv) ≫
        (((T.mapComp p q).inv ≫ T.map₂ s) ▷ T.map r ≫ T.map t ◁ 𝟙 (T.map r))) ≫
        (T.mapComp t r).inv ≫ T.map₂ e =
      (T.mapComp p (q ≫ r)).inv ≫ T.map₂ ((α_ _ _ _).inv ≫ s ▷ r ≫ e) := by
  have h := T.mapComp_assoc_left_inv p q r
  have h' : (α_ _ _ _).inv ≫ (T.mapComp p q).inv ▷ T.map r ≫ (T.mapComp (p ≫ q) r).inv =
      T.map p ◁ (T.mapComp q r).inv ≫ (T.mapComp p (q ≫ r)).inv ≫ T.map₂ (α_ p q r).inv := by
    rw [h, Iso.inv_hom_id_assoc]
  have h'' := congrArg (fun z => T.map p ◁ (T.mapComp q r).hom ≫ z ≫ (T.mapComp (p ≫ q) r).hom ≫
    T.map₂ s ▷ T.map r ≫ (T.mapComp t r).inv ≫ T.map₂ e) h'
  simpa [T.map₂_whisker_right] using h''

/-- A composite of three, composed from the left. -/
theorem core_composeLeg {p : X ⟶ Y} {q : Y ⟶ Z} {r : Z ⟶ W} {t : X ⟶ Z} {z : X ⟶ W}
    (s : p ≫ q ⟶ t) (e : t ≫ r ⟶ z) :
    ((p ◁ 𝟙 (q ≫ r) ≫ (α_ _ _ _).inv) ≫ (s ▷ r ≫ t ◁ 𝟙 r)) ≫ e =
      (α_ _ _ _).inv ≫ s ▷ r ≫ e := by
  simp

/-- A 2-morphism before a last factor may be moved behind it. -/
theorem core_exchangeLast {x y z w : D} {p : x ⟶ y} {q : y ⟶ z} {r : z ⟶ w} {t t' : x ⟶ z}
    {v v' : x ⟶ w} {μ ν : p ≫ q ⟶ t} {s : t ⟶ t'} {e : t ≫ r ⟶ v} {e' : t' ≫ r ⟶ v'} {γ : v ⟶ v'}
    (hμ : μ = ν) (h : s ▷ r ≫ e' = e ≫ γ) :
    (α_ p q r).inv ≫ (μ ≫ s) ▷ r ≫ e' = (α_ p q r).inv ≫ ν ▷ r ≫ e ≫ γ := by
  subst hμ
  simp [h]

/-- The composition constraint of a composite of two pseudofunctors, before a 2-morphism. -/
theorem core_compLeg {E : Type*} [Bicategory E] (H : D ⥤ᵖ E) {f : X ⟶ Y} {g : Y ⟶ Z} {e : X ⟶ Z}
    (η : f ≫ g ⟶ e) : ((G.comp H).mapComp f g).inv ≫ (G.comp H).map₂ η =
      (H.mapComp (G.map f) (G.map g)).inv ≫ H.map₂ ((G.mapComp f g).inv ≫ G.map₂ η) :=
  (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (H.map₂_comp _ _).symm)

end Plain

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {a a' b b' c c' : C} {m m' : M}

section Action

variable (A : ModuleTwoCategory MC M)

/-- Acting after one another is natural in the 1-morphism of the module. -/
theorem splitAt_naturality (f : c ⟶ c') {w w' : m ⟶ m'} (σ : w ⟶ w') :
    (A.actBy c).map₂ σ ▷ A.actHom f (𝟙 m') ≫ (splitAt A f w').hom =
      (splitAt A f w).hom ≫ A.act.map₂ (a := (c, m)) (b := (c', m')) (𝟙 f ×ₘ σ) :=
  core_imageNatural (P := C × M) A.act (X := (c, m)) (Y := (c, m')) (Z := (c', m'))
    (p := 𝟙 c ×ₘ w) (p' := 𝟙 c ×ₘ w') (q := f ×ₘ 𝟙 m') (r := f ×ₘ w) (r' := f ×ₘ w')
    (α := 𝟙 (𝟙 c) ×ₘ σ) (β := (λ_ f).hom ×ₘ (ρ_ w).hom) (β' := (λ_ f).hom ×ₘ (ρ_ w').hom)
    (γ := 𝟙 f ×ₘ σ) (Prod.ext (by simp) (by simp))

/-- Three 1-morphisms act after one another, joined from the left. -/
theorem nestSplit_hom (f : a ⟶ a') (g : b ⟶ b') (w : m ⟶ m') :
    (α_ _ _ _).inv ≫ (((A.actBy a).mapComp (A.actHom (𝟙 b) w) (A.actHom g (𝟙 m'))).inv ≫
        (A.actBy a).map₂ (splitAt A g w).hom) ▷ A.actHom f (𝟙 (A.actObj b' m')) ≫
        (splitAt A f (A.actHom g w)).hom = (nestSplit A f g w).hom := by
  rw [← nestSplit_eq]
  exact core_exchangeLast (D := M)
    (congrArg Iso.hom (A.actBy_mapComp a (A.actHom (𝟙 b) w) (A.actHom g (𝟙 m'))))
    (splitAt_naturality A f (splitAt A g w).hom)

/-- The associativity inverts its inverse. -/
theorem isInverseSquare_actInvNat (f : a ⟶ a') (g : b ⟶ b') (x : m ⟶ m') :
    IsInverseSquare (actCounit A a b m).symm (actCounit A a' b' m').symm (actInvNat A f g x)
      (A.assocNat f g x) :=
  SquareComm.inv _ _ (assocCounit_squareComm f g x)

end Action

variable {k : Type w} [Field k] [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)]
  {A : ModuleTwoCategory MC M} [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, Linear k (a ⟶ b)]
  [A.IsLinear k] (X : HalfBraided (OppEnd.monoidal k (evalModule k A)))

/-- The half-braidings at two factors are natural in the object of the module. -/
abbrev pairObject (a b : C) (x : m ⟶ m') :=
  pasteNat (crossObject X a ((A.actBy b).map x))
    ((A.actBy a).mapSquare (crossObject X b x))

/-- The half-braidings at two factors are natural in the second one. -/
abbrev pairSecond (a : C) (g : b ⟶ b') (m : M) :=
  pasteNat (crossObject X a ((actTrans A g).app m))
    ((A.actBy a).mapSquare (crossAction X g m))

/-- The half-braidings at two factors are natural in the first one. -/
abbrev pairFirst (f : a ⟶ a') (b : C) (m : M) :=
  pasteNat (crossAction X f (A.actObj b m))
    ((actTrans A f).naturality (crossApp X b m)).symm

/-- The half-braiding at a tensor product is split naturally in the object of the module. -/
theorem crossJoin_object (a b : C) (x : m ⟶ m') :
    SquareComm
      (pasteNat
        (X.obj.1.toPseudofunctor.mapSquare (assocInvIdNat A a b x))
        (crossObject X (MC.tensorObj a b) x))
      (pasteNat (pairObject X a b x)
        (assocInvIdNat A a b (X.obj.1.map x)))
      (crossJoin X a b m).hom (crossJoin X a b m').hom :=
  (natSquare_naturality k (evalModule k A) X.braiding (pairPass k A a b) x).comp
    ((squareComm_splitIso k (evalModule k A)
      (X.braiding.monoidality ((comm k A).obj a) ((comm k A).obj b)) x).whiskerRight
        (assocInvIdNat A a b (X.obj.1.map x)))

/-- The half-braiding at a tensor product is split naturally in the acting objects. -/
theorem crossJoin_hom (f : a ⟶ a') (g : b ⟶ b') (m : M) :
    SquareComm
      (pasteNat
        (X.obj.1.toPseudofunctor.mapSquare (joinNat A f g m))
        (crossAction X (MC.tensorHom f g) m))
      (pasteNat
        (underComp (P := M) (D := M) X.obj.1.toPseudofunctor (pairSecond X a g m)
          (pairFirst X f b' m)) (joinNat A f g (X.obj.1.obj m)))
      (crossJoin X a b m).hom (crossJoin X a' b' m).hom := by
  have h := natSquare_map₂ k (evalModule k A) X.braiding (pairPassNat k A f g).hom m
  rw [natSquare_eq_underComp, natSquare_eq_underComp] at h
  have h₁ := core_underTranspose (P := M) (D := M) (J := joinNat A f g m)
    (J' := joinNat A f g (X.obj.1.obj m)) h
  exact h₁.comp ((tensorSquare_split k (evalModule k A) X.braiding ((comm k A).map f)
    ((comm k A).map g) m).whiskerRight (joinNat A f g (X.obj.1.obj m)))

/-- The half-braiding at the actions is pasted from its naturality in either variable. -/
theorem legsComm_crossNat_split (f : c ⟶ c') (x : m ⟶ m') :
    LegsComm (sqVPaste (crossObject X c x) (crossAction X f m')) (crossNat X f x)
      ((X.obj.1.mapComp _ _).inv ≫ X.obj.1.map₂ (splitAt A f x).hom)
      (splitAt A f (X.obj.1.map x)).hom :=
  OppEnd.core_legsConj (Q := M) (X.obj.1.map₂Iso (actOrder f x) ≪≫ X.obj.1.mapComp _ _).symm
    (actOrder f (X.obj.1.map x)).symm (sqVPaste (crossObject X c x) (crossAction X f m'))

/-- The half-braidings at two factors, with both variables of the second one. -/
theorem legsComm_pairSecond (a : C) (g : b ⟶ b') (x : m ⟶ m') :
    LegsComm (sqVPaste (pairObject X a b x) (pairSecond X a g m'))
      (pasteNat (crossObject X a (A.actHom g x))
        ((A.actBy a).mapSquare (crossNat X g x)))
      ((X.obj.1.mapComp _ _).inv ≫ X.obj.1.map₂ (((A.actBy a).mapComp _ _).inv ≫
        (A.actBy a).map₂ (splitAt A g x).hom))
      (((A.actBy a).mapComp _ _).inv ≫ (A.actBy a).map₂ (splitAt A g (X.obj.1.map x)).hom) := by
  have h₁ := LegsComm.comp ((X.braiding.app ((comm k A).obj a)).hom.trans.naturality_sqVPaste
    ((A.actBy b).map x) ((actTrans A g).app m'))
    ((X.braiding.app ((comm k A).obj a)).hom.trans.naturality_naturality (splitAt A g x).hom)
  have h₂ := ((A.actBy a).mapSquare_sqVPaste (crossObject X b x) (crossAction X g m')).comp
    ((A.actBy a).mapSquare_legsComm (legsComm_crossNat_split X g x))
  exact core_pasteColumns (D := M)
    (LegsComm.of_eq h₁ (core_compLeg (P := M) (D := M) (G := A.actBy a)
      X.obj.1.toPseudofunctor (splitAt A g x).hom) rfl) h₂
    (core_compLeg (P := M) (D := M) (G := X.obj.1.toPseudofunctor) (A.actBy a) (splitAt A g x).hom)

/-- The half-braidings at two factors are pasted from their naturality in the three variables. -/
theorem legsComm_pairNat (f : a ⟶ a') (g : b ⟶ b') (x : m ⟶ m') :
    LegsComm (sqVPaste (pairObject X a b x)
        (underComp (P := M) (D := M) X.obj.1.toPseudofunctor (pairSecond X a g m')
          (pairFirst X f b' m')))
      (pasteNat (crossNat X f (A.actHom g x))
        (A.actNat (idNat f) (crossNat X g x)))
      ((X.obj.1.mapComp _ _).inv ≫ X.obj.1.map₂ (nestSplit A f g x).hom)
      (nestSplit A f g (X.obj.1.map x)).hom := by
  have h₁ := core_pasteColumns (D := M) (legsComm_crossNat_split X f (A.actHom g x))
    (legsComm_actSlide A f (crossNat X g x)) rfl
  have h₂ := (legsComm_pairSecond X a g x).sqVPaste (LegsComm.refl (pairFirst X f b' m'))
  have h₃ := sqVPaste_assoc_legs (pairObject X a b x) (pairSecond X a g m') (pairFirst X f b' m')
  have h₄ : LegsComm (underComp (P := M) (D := M) X.obj.1.toPseudofunctor (pairSecond X a g m')
          (pairFirst X f b' m')) (sqVPaste (pairSecond X a g m') (pairFirst X f b' m'))
      (X.obj.1.mapComp _ _).hom (𝟙 _) :=
    core_underLegs (P := M) (D := M) (pairSecond X a g m') (pairFirst X f b' m')
  refine LegsComm.of_eq
    ((((LegsComm.sqVPaste_left (pairObject X a b x) h₄).comp h₃).comp h₂).comp h₁) ?_ ?_
  · rw [← nestSplit_hom]
    exact core_imageLeg (P := M) (D := M) X.obj.1.toPseudofunctor _ _
  · rw [← nestSplit_hom]
    exact core_composeLeg (P := M) _ _

/-- **The half-braiding at a tensor product is split naturally.** -/
theorem crossJoin_naturality (f : a ⟶ a') (g : b ⟶ b') (x : m ⟶ m') :
    SquareComm
      (pasteNat
        (X.obj.1.toPseudofunctor.mapSquare (actInvNat A f g x))
        (crossNat X (MC.tensorHom f g) x))
      (pasteNat
        (pasteNat (crossNat X f (A.actHom g x))
          (A.actNat (idNat f) (crossNat X g x))) (actInvNat A f g (X.obj.1.map x)))
      (crossJoin X a b m).hom (crossJoin X a' b' m').hom := by
  have h₁ := core_pasteColumns (D := M)
    ((X.obj.1.toPseudofunctor.mapSquare_sqVPaste (assocInvIdNat A a b x) (joinNat A f g m')).comp
      (X.obj.1.toPseudofunctor.mapSquare_legsComm (legsComm_joinAbove A f g x)))
    (legsComm_crossNat_split X (MC.tensorHom f g) x) rfl
  have h₂ := core_pasteColumns (D := M) (legsComm_pairNat X f g x)
    (legsComm_joinAbove A f g (X.obj.1.map x)) rfl
  exact SquareComm.of_legsComm_iso
    ((X.obj.1.mapComp _ _).symm ≪≫ X.obj.1.map₂Iso (nestSplit A f g x))
    (splitAt A (MC.tensorHom f g) (X.obj.1.map x)) h₁ h₂
    ((crossJoin_object X a b x).sqVPaste (crossJoin_hom X f g m'))

/-- The inverse half-braiding inverts the naturality squares. -/
theorem isInverseSquare_crossUnit (f : c ⟶ c') (x : m ⟶ m') :
    IsInverseSquare (crossUnit X c m) (crossUnit X c' m') (crossNat X f x)
      ((restData X).χNat f x) := by
  have h := squareComm_modAppIso (crossEquivalence X).unit (f ×ₘ x : (c, m) ⟶ (c', m'))
  rw [naturality_comp_eq_pasteNat, naturality_id_eq_idNat'] at h
  exact h

/-- **The associativity cells are natural.** -/
theorem restCell_naturality (f : a ⟶ a') (g : b ⟶ b') (x : m ⟶ m') :
    A.actHom (MC.tensorHom f g) ((restData X).map x) ◁ (restCell X a' b' m').hom ≫
        (pasteNat (A.assocNat f g ((restData X).map x))
          (pasteNat (A.actNat (idNat f) ((restData X).χNat g x))
            ((restData X).χNat f (A.actHom g x)))).hom =
      (pasteNat ((restData X).χNat (MC.tensorHom f g) x)
          ((restData X).toPseudofunctor.mapSquare (A.assocNat f g x))).hom ≫
        (restCell X a b m).hom ▷ (restData X).map (A.actHom f (A.actHom g x)) :=
  inverseCell_squareComm (isEquivalence_crossJoin X a b m) (isEquivalence_crossJoin X a' b' m')
    (IsInverseSquare.paste (IsInverseSquare.paste (isInverseSquare_crossUnit X f (A.actHom g x))
      (A.actNat_unit_squareComm f _ _ (isInverseSquare_crossUnit X g x)))
      (isInverseSquare_actInvNat A f g (X.obj.1.map x)))
    (IsInverseSquare.paste
      (IsInverseSquare.map X.obj.1.toPseudofunctor (isInverseSquare_actInvNat A f g x))
      (isInverseSquare_crossUnit X (MC.tensorHom f g) x))
    (crossJoin_naturality X f g x)

end FurtherProofs.EmergentFermions

end
