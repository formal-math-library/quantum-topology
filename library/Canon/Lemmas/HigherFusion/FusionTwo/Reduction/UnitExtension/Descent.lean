/-
Module transformations descend along locally fully faithful module 2-functors.
-/
import Canon.HigherFusion.FusionTwo.ModuleWhiskering
import Canon.Lemmas.Bicategory.MonoidalTransformationUnit
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.SplitModuleTransformation
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.UnitExtension.UnitEquation

/-!
# Descent of module transformations

A module transformation moves along an invertible modification of its underlying transformation.
If `G` is fully faithful on categories of 1-morphisms, a module transformation between `F ; G` and
`F' ; G` over the image of a transformation `t : F ⟶ F'` gives one over `t`.

* `HigherFusion.ModuleTwoFunctor.Transformation.transport`: change of underlying transformation.
* `HigherFusion.ModuleTwoFunctor.exists_transformation_of_postWhisker`: descent.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃ w₄ v₄ u₄

open CategoryTheory Bicategory SymBicatComp
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace CategoryTheory.Bicategory

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {D : Type u₂} [Bicategory.{w₂, v₂} D]

/-- A locally faithful pseudofunctor reflects commuting squares. -/
theorem SquareComm.of_map (K : B ⥤ᵖ D) {a b a' b' : B} [(K.mapFunctor a b').Faithful]
    {u : a ⟶ a'} {v : b ⟶ b'} {P Q : a ⟶ b} {P' Q' : a' ⟶ b'} {n : u ≫ P' ≅ P ≫ v}
    {m : u ≫ Q' ≅ Q ≫ v} {e : P ⟶ Q} {e' : P' ⟶ Q'}
    (h : SquareComm (K.mapSquare n) (K.mapSquare m) (K.map₂ e) (K.map₂ e')) :
    SquareComm n m e e' := by
  unfold SquareComm at *
  refine (K.mapFunctor a b').map_injective ?_
  have e₁ : K.map₂ (u ◁ e' ≫ m.hom) = (K.mapComp u P').hom ≫
      (K.map u ◁ K.map₂ e' ≫ (K.mapSquare m).hom) ≫ (K.mapComp Q v).inv := by
    simp [Pseudofunctor.mapSquare, Pseudofunctor.map₂_whisker_left]
  have e₂ : K.map₂ (n.hom ≫ e ▷ v) = (K.mapComp u P').hom ≫
      ((K.mapSquare n).hom ≫ K.map₂ e ▷ K.map v) ≫ (K.mapComp Q v).inv := by
    simp [Pseudofunctor.mapSquare, Pseudofunctor.map₂_whisker_right]
  exact e₁.trans ((congrArg (fun t => (K.mapComp u P').hom ≫ t ≫ (K.mapComp Q v).inv) h).trans
    e₂.symm)

/-- A commuting invertible 2-cell is cancelled from the right of a composite. -/
theorem SquareComm.of_comp_isIso {a b a' b' : B} {u : a ⟶ a'} {v : b ⟶ b'} {x y z : a ⟶ b}
    {x' y' z' : a' ⟶ b'} {n₁ : u ≫ x' ≅ x ≫ v} {n₂ : u ≫ y' ≅ y ≫ v} {n₃ : u ≫ z' ≅ z ≫ v}
    {σ : x ⟶ y} {σ' : x' ⟶ y'} {τ : y ⟶ z} {τ' : y' ⟶ z'} [IsIso τ] [IsIso τ']
    (h₂ : SquareComm n₂ n₃ τ τ') (h : SquareComm n₁ n₃ (σ ≫ τ) (σ' ≫ τ')) :
    SquareComm n₁ n₂ σ σ' :=
  SquareComm.of_comp_right (τ := asIso τ) (τ' := asIso τ') h₂ h

end CategoryTheory.Bicategory

namespace HigherFusion.ModuleTwoFunctor

open ModuleTwoFunctorData ActionData

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {N : Type u₃} [Bicategory.{w₃, v₃} N]
  {P : Type u₄} [Bicategory.{w₄, v₄} P]
  {A : ModuleTwoCategory MC M} {B : ModuleTwoCategory MC N} {D : ModuleTwoCategory MC P}

section Transport

variable {F G : ModuleTwoFunctor A B} (θ : Transformation F G)
  {t : F.toPseudofunctor ⟶ G.toPseudofunctor} (e : θ.trans ≅ t)

/-- The comparison moved along a modification. -/
def transportComparison (c : C) (m : M) :
    F.χApp c m ≫ t.app (A.actObj c m) ≅ B.actHom (𝟙 c) (t.app m) ≫ G.χApp c m :=
  whiskerLeftIso (F.χApp c m) (Reduction.modAppIso e (A.actObj c m)).symm ≪≫
    θ.comparison c m ≪≫
      whiskerRightIso (B.actHomIso (Iso.refl (𝟙 c)) (Reduction.modAppIso e m)) (G.χApp c m)

/-- The moved comparison is a modification. -/
theorem transportComparison_naturality {c c' : C} {m m' : M} (f : c ⟶ c') (x : m ⟶ m') :
    SquareComm (pasteNat (F.χNat f x) (t.naturality (A.actHom f x)))
      (pasteNat (B.actNat (idNat f) (t.naturality x)) (G.χNat f x))
      (transportComparison θ e c m).hom (transportComparison θ e c' m').hom := by
  have hg : ∀ {m m' : M} (x : m ⟶ m'), SquareComm (θ.trans.naturality x) (t.naturality x)
      (Reduction.modAppIso e m).hom (Reduction.modAppIso e m').hom :=
    fun x => e.hom.as.naturality x
  exact ((SquareComm.inv (Reduction.modAppIso e (A.actObj c m))
      (Reduction.modAppIso e (A.actObj c' m')) (hg (A.actHom f x))).whiskerLeft (F.χNat f x)).comp <|
    SquareComm.comp (θ.comparison_naturality f x) <|
      (B.actNat_squareComm₂ (idNat f) (hg x)).whiskerRight (G.χNat f x)

/-- The moved comparison satisfies the associativity equation. -/
theorem transportComparison_assoc (a b : C) (m : M) :
    F.χApp (MC.tensorObj a b) m ◁ (t.naturality (A.assocApp a b m)).inv ⊗≫
      (F.ω a b m).hom ▷ t.app (A.actObj a (A.actObj b m)) ⊗≫
      (B.assocApp a b (F.obj m) ≫ B.actHom (𝟙 a) (F.χApp b m)) ◁
        (transportComparison θ e a (A.actObj b m)).hom ⊗≫
      B.assocApp a b (F.obj m) ◁
        (B.actNat (Iso.refl (𝟙 a ≫ 𝟙 a)) (transportComparison θ e b m)).hom ▷
          G.χApp a (A.actObj b m) =
    𝟙 _ ⊗≫
      (transportComparison θ e (MC.tensorObj a b) m).hom ▷ G.map (A.assocApp a b m) ⊗≫
      B.actHom (𝟙 (MC.tensorObj a b)) (t.app m) ◁ (G.ω a b m).hom ⊗≫
      (B.assocIdNat a b (t.app m)).hom ▷
        (B.actHom (𝟙 a) (G.χApp b m) ≫ G.χApp a (A.actObj b m)) ⊗≫ 𝟙 _ := by
  let ι := Iso.refl (𝟙 a ≫ 𝟙 a)
  let g := fun n => (Reduction.modAppIso e n).inv
  have hcmp : ∀ (c : C) (m : M), SquareComm (transportComparison θ e c m) (θ.comparison c m)
      (B.actHomIso (Iso.refl (𝟙 c)) (Reduction.modAppIso e m)).inv (g (A.actObj c m)) := by
    intro c m
    simp [SquareComm, transportComparison, g]
  have hg : ∀ {n n' : M} (y : n ⟶ n'), SquareComm (t.naturality y) (θ.trans.naturality y)
      (g n) (g n') :=
    fun y => e.inv.as.naturality y
  have key := core_prism_transfer (F.ω a b m) (G.ω a b m)
    (t.naturality (A.assocApp a b m)) (transportComparison θ e (MC.tensorObj a b) m)
    (transportComparison θ e a (A.actObj b m)) (B.actNat ι (transportComparison θ e b m))
    (B.assocIdNat a b (t.app m))
    (θ.trans.naturality (A.assocApp a b m)) (θ.comparison (MC.tensorObj a b) m)
    (θ.comparison a (A.actObj b m)) (B.actNat ι (θ.comparison b m))
    (B.assocIdNat a b (θ.trans.app m)) (θ.assoc_axiom a b m) (hg (A.assocApp a b m))
    (hcmp _ m) (hcmp a _) (B.actNat_squareComm₂ ι (hcmp b m))
    (B.assocIdNat_legsComm a b (Reduction.modAppIso e m).inv)
  exact (cancel_mono (whiskerLeftIso (B.assocApp a b (F.obj m)) (whiskerRightIso
    (whiskerRightIso (B.actHomIso (Iso.refl (𝟙 a))
        (B.actHomIso (Iso.refl (𝟙 b)) (Reduction.modAppIso e m).symm))
      (B.actHom (𝟙 a) (G.χApp b m))) (G.χApp a (A.actObj b m)))).hom).1 key

/-- A module transformation moved along a modification of its underlying transformation. -/
def Transformation.transport : Transformation F G where
  trans := t
  comparison := transportComparison θ e
  comparison_naturality f x := transportComparison_naturality θ e f x
  assoc_axiom := transportComparison_assoc θ e
  unit_axiom m := F.unit_axiom_of_assoc_axiom m (G := G) t (transportComparison θ e)
    (fun f x => transportComparison_naturality θ e f x) (transportComparison_assoc θ e)

end Transport

section Descent

variable {F F' : ModuleTwoFunctor A B} (G : ModuleTwoFunctor B D)
  [∀ n n' : N, (G.mapFunctor n n').Full] [∀ n n' : N, (G.mapFunctor n n').Faithful]
  (t : F.toPseudofunctor ⟶ F'.toPseudofunctor)

/-- A comparison over `G` is the image of exactly one comparison. -/
theorem exists_preimage_comparison (c : C) (m : M)
    (T : compχApp F G c m ≫ G.map (t.app (A.actObj c m)) ≅
      D.actHom (𝟙 c) (G.map (t.app m)) ≫ compχApp F' G c m) :
    ∃ κ : F.χApp c m ≫ t.app (A.actObj c m) ≅ B.actHom (𝟙 c) (t.app m) ≫ F'.χApp c m,
      T.symm = pasteNat (G.χNat (𝟙 c) (t.app m)) (G.toPseudofunctor.mapSquare κ.symm) := by
  obtain ⟨g, ⟨η⟩, ⟨ε⟩⟩ := G.isEquivalence_χApp c (F.obj m)
  let W : G.χApp c (F.obj m) ≫ G.map (F.χApp c m) ≫ G.map (t.app (A.actObj c m)) ≅
      G.χApp c (F.obj m) ≫ G.map (B.actHom (𝟙 c) (t.app m)) ≫ G.map (F'.χApp c m) :=
    (α_ _ _ _).symm ≪≫ T ≪≫ (α_ _ _ _).symm ≪≫
      whiskerRightIso (G.χNat (𝟙 c) (t.app m)) (G.map (F'.χApp c m)) ≪≫ α_ _ _ _
  let E := (Bicategory.Equivalence.mkOfAdjointifyCounit η ε).precompEquivalence
    (G.obj (F'.obj (A.actObj c m)))
  let Y := E.fullyFaithfulFunctor.preimageIso W
  have hY : G.χApp c (F.obj m) ◁ Y.hom = W.hom := E.fullyFaithfulFunctor.map_preimage W.hom
  let K := Functor.FullyFaithful.ofFullyFaithful (G.mapFunctor (B.actObj c (F.obj m))
    (F'.obj (A.actObj c m)))
  let X := G.mapComp (F.χApp c m) (t.app (A.actObj c m)) ≪≫ Y ≪≫
    (G.mapComp (B.actHom (𝟙 c) (t.app m)) (F'.χApp c m)).symm
  refine ⟨K.preimageIso X, Iso.ext ?_⟩
  have hK : G.map₂ (K.preimageIso X).inv = X.inv := K.map_preimage X.inv
  have hS : (G.toPseudofunctor.mapSquare (K.preimageIso X).symm).hom = Y.inv := by
    change (G.mapComp _ _).inv ≫ G.map₂ (K.preimageIso X).inv ≫ (G.mapComp _ _).hom = _
    rw [hK]
    simp [X]
  have hY' : G.χApp c (F.obj m) ◁ Y.inv = W.inv :=
    congrArg Iso.inv (Iso.ext hY : whiskerLeftIso _ Y = W)
  simp only [pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom, hS,
    hY']
  simp [W, Iso.trans_inv]
  erw [Iso.trans_inv, Iso.trans_inv, Iso.trans_inv]
  erw [Category.assoc, Category.assoc, Iso.hom_inv_id_assoc, hom_inv_whiskerRight_assoc,
    Iso.inv_hom_id_assoc]

variable {κ : ∀ (c : C) (m : M),
    F.χApp c m ≫ t.app (A.actObj c m) ≅ B.actHom (𝟙 c) (t.app m) ≫ F'.χApp c m}
  {cmp : ∀ (c : C) (m : M), compχApp F G c m ≫ G.map (t.app (A.actObj c m)) ≅
    D.actHom (𝟙 c) (G.map (t.app m)) ≫ compχApp F' G c m}
  (hκ : ∀ c m, (cmp c m).symm =
    pasteNat (G.χNat (𝟙 c) (t.app m)) (G.toPseudofunctor.mapSquare (κ c m).symm))

include hκ

omit [∀ n n' : N, (G.mapFunctor n n').Full] in
/-- The preimage of a comparison is a modification if the comparison is. -/
theorem comparison_naturality_of_preimage {c c' : C} {m m' : M} (f : c ⟶ c') (x : m ⟶ m')
    (hn : SquareComm
      (pasteNat (compχNat F G f x) (G.toPseudofunctor.mapSquare (t.naturality (A.actHom f x))))
      (pasteNat (D.actNat (idNat f) (G.toPseudofunctor.mapSquare (t.naturality x)))
        (compχNat F' G f x))
      (cmp c m).hom (cmp c' m').hom) :
    SquareComm (pasteNat (F.χNat f x) (t.naturality (A.actHom f x)))
      (pasteNat (B.actNat (idNat f) (t.naturality x)) (F'.χNat f x))
      (κ c m).hom (κ c' m').hom := by
  let K := G.toPseudofunctor
  have hI : ∀ c m, G.χApp c (F.obj m) ◁ (K.mapSquare (κ c m).symm).inv =
      (α_ _ _ _).inv ≫ (cmp c m).hom ≫ (α_ _ _ _).inv ≫
        (G.χNat (𝟙 c) (t.app m)).hom ▷ G.map (F'.χApp c m) ≫ (α_ _ _ _).hom := by
    intro c m
    have h := congrArg Iso.inv (hκ c m)
    rw [Iso.symm_inv] at h
    rw [h]
    simp [pasteNat]
    simp [K]
    erw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
      Iso.hom_inv_id_assoc, inv_hom_whiskerRight_assoc, Iso.inv_hom_id, Category.comp_id]
  have h₁ := aux2_comp (aux2_inv (e := α_ _ _ _) (e' := α_ _ _ _)
      (aux2_assoc (G.χNat f (F.map x)) (K.mapSquare (F.χNat f x))
        (K.mapSquare (t.naturality (A.actHom f x))))) (aux2_comp hn
    (aux2_comp (aux2_inv (e := α_ _ _ _) (e' := α_ _ _ _)
        (aux2_assoc (D.actNat (idNat f) (K.mapSquare (t.naturality x))) (G.χNat f (F'.map x))
          (K.mapSquare (F'.χNat f x))))
      (aux2_comp (aux2_whiskerRight (K.mapSquare (F'.χNat f x))
          (χNat_move G f (t.naturality x)))
        (aux2_assoc _ _ _))))
  rw [← hI c m, ← hI c' m'] at h₁
  have h₂ := aux2_comp (aux2_mapComp K (F.χNat f x) (t.naturality (A.actHom f x)))
    (aux2_comp (SquareComm.of_isEquivalence_whiskerLeft (G.isEquivalence_χApp c (F.obj m)) _ h₁)
      (aux2_inv (aux2_mapComp K (B.actNat (idNat f) (t.naturality x)) (F'.χNat f x))))
  have hX : ∀ c m, (K.mapComp (F.χApp c m) (t.app (A.actObj c m))).hom ≫
      (K.mapSquare (κ c m).symm).inv ≫
        (K.mapComp (B.actHom (𝟙 c) (t.app m)) (F'.χApp c m)).inv = K.map₂ (κ c m).hom := by
    intro c m
    change _ ≫ (((K.mapComp _ _).inv ≫ K.map₂ (κ c m).hom) ≫ (K.mapComp _ _).hom) ≫ _ = _
    simp
  rw [hX, hX] at h₂
  exact SquareComm.of_map K h₂

omit [∀ n n' : N, (G.mapFunctor n n').Full] in
/-- The preimage of a comparison satisfies the associativity equation if the comparison does. -/
theorem comparison_assoc_of_preimage (a b : C) (m : M)
    (ha : aux2_IsoNat
      (pasteNat (cmp (MC.tensorObj a b) m).symm
        (G.toPseudofunctor.mapSquare (t.naturality (A.assocApp a b m))).symm)
      (pasteNat (D.assocIdNat a b (G.map (t.app m)))
        (pasteNat (D.actNat (Iso.refl (𝟙 a ≫ 𝟙 a)) (cmp b m)).symm
          (cmp a (A.actObj b m)).symm))
      (compω F G a b m).hom (compω F' G a b m).hom) :
    aux2_IsoNat
      (pasteNat (κ (MC.tensorObj a b) m).symm (t.naturality (A.assocApp a b m)).symm)
      (pasteNat (B.assocIdNat a b (t.app m))
        (pasteNat (B.actNat (Iso.refl (𝟙 a ≫ 𝟙 a)) (κ b m)).symm (κ a (A.actObj b m)).symm))
      (F.ω a b m).hom (F'.ω a b m).hom := by
  let K := G.toPseudofunctor
  have eS : ∀ {y y' z z' : P} {q : y ⟶ y'} {q' : z ⟶ z'} {g : y ⟶ z} {g' : y' ⟶ z'}
      (n : g ≫ q' ≅ q ≫ g'),
      (D.actNat (Iso.refl (𝟙 a ≫ 𝟙 a)) n).symm = D.actNat (idNat (𝟙 a)) n.symm := fun n => by
    rw [idNat_id_eq_refl]
    ext
    simp [actNat, actHomIso]
  have eS' : (B.actNat (Iso.refl (𝟙 a ≫ 𝟙 a)) (κ b m)).symm =
      B.actNat (idNat (𝟙 a)) (κ b m).symm := by
    rw [idNat_id_eq_refl]
    ext
    simp [actNat, actHomIso]
  have hω := isoNat_changeLeg
    (D.actHomIso (MC.tensorIdIso a b).symm (Iso.refl (G.map (t.app m))))
    (G.ω_naturality (𝟙 a) (𝟙 b) (t.app m) : aux2_IsoNat _ _ (G.ω a b (F.obj m)).hom
      (G.ω a b (F'.obj m)).hom)
  let n₁ := G.χNat (𝟙 (MC.tensorObj a b)) (t.app m)
  let q₁ := K.mapSquare (B.assocIdNat a b (t.app m))
  let q₂ := K.mapSquare (B.actNat (idNat (𝟙 a)) (κ b m).symm)
  let q₃ := K.mapSquare (κ a (A.actObj b m)).symm
  let p₁ := D.actNat (idNat (𝟙 a)) (G.χNat (𝟙 b) (t.app m))
  let p₂ := D.actNat (idNat (𝟙 a)) (K.mapSquare (κ b m).symm)
  let n₂ := G.χNat (𝟙 a) (B.actHom (𝟙 b) (t.app m))
  let n₃ := G.χNat (𝟙 a) (t.app (A.actObj b m))
  have hR₄ := aux2_comp
    (aux2_whiskerLeft p₁ (aux2_comp (aux2_inv (e := α_ _ _ _) (e' := α_ _ _ _)
        (aux2_assoc n₂ q₂ q₃)) (aux2_comp
      (aux2_whiskerRight q₃ (aux2_inv (e := G.χNat (𝟙 a) (F.χApp b m))
        (e' := G.χNat (𝟙 a) (F'.χApp b m)) (χNat_move G (𝟙 a) (κ b m).symm)))
      (aux2_assoc p₂ n₃ q₃))))
    (aux2_comp (aux2_inv (e := α_ _ _ _) (e' := α_ _ _ _) (aux2_assoc p₁ p₂ (pasteNat n₃ q₃)))
      (aux2_whiskerRight (pasteNat n₃ q₃) (isoNat_merge D a (G.χNat (𝟙 b) (t.app m))
        (K.mapSquare (κ b m).symm))))
  have hR := aux2_comp (aux2_inv (e := α_ _ _ _) (e' := α_ _ _ _)
      (aux2_assoc n₁ q₁ (pasteNat q₂ q₃))) (aux2_comp
    (aux2_whiskerRight (pasteNat q₂ q₃)
      (aux2_congr (χNat_tensorId_leg G a b (t.app m)) (pasteNat_changeLeg _ _ _) hω))
    (aux2_comp (aux2_assoc _ _ _) (aux2_whiskerLeft _
      (aux2_comp (aux2_assoc p₁ n₂ (pasteNat q₂ q₃)) hR₄))))
  rw [eS, hκ, hκ, hκ] at ha
  have h₁ := SquareComm.of_comp_left (σ := α_ _ _ _) (σ' := α_ _ _ _)
    (aux2_assoc n₁ (K.mapSquare (κ (MC.tensorObj a b) m).symm)
      (K.mapSquare (t.naturality (A.assocApp a b m))).symm) ha
  have h₂ := SquareComm.of_isEquivalence_whiskerLeft
    (G.isEquivalence_χApp (MC.tensorObj a b) (F.obj m)) _ (SquareComm.of_comp_isIso hR h₁)
  have mc3 := aux2_comp (aux2_mapComp K (B.assocIdNat a b (t.app m))
      (pasteNat (B.actNat (idNat (𝟙 a)) (κ b m).symm) (κ a (A.actObj b m)).symm))
    (aux2_whiskerLeft q₁ (aux2_mapComp K (B.actNat (idNat (𝟙 a)) (κ b m).symm)
      (κ a (A.actObj b m)).symm))
  rw [← Pseudofunctor.mapSquare_symm] at h₂
  have h₃ := aux2_comp (aux2_mapComp K (κ (MC.tensorObj a b) m).symm
      (t.naturality (A.assocApp a b m)).symm)
    (aux2_comp h₂ (aux2_inv (e := K.mapComp₃ _ _ _) (e' := K.mapComp₃ _ _ _) mc3))
  rw [eS']
  refine SquareComm.of_map K ?_
  simp [K, Pseudofunctor.mapComp₃] at h₃
  exact h₃

omit hκ

/-- **Descent of a module transformation.** A module transformation over the image of `t` under a
locally fully faithful module 2-functor gives one over `t`. -/
theorem exists_transformation_of_postWhisker (T : F.comp G ⟶ F'.comp G)
    (e : T.trans ≅ Pseudofunctor.StrongTrans.postWhisker t G.toPseudofunctor) :
    ∃ θ : F ⟶ F', θ.trans = t := by
  let T' := Transformation.transport T e
  choose κ hκ using fun c m => exists_preimage_comparison G t c m (T'.comparison c m)
  have hn : ∀ {c c' : C} {m m' : M} (f : c ⟶ c') (x : m ⟶ m'),
      SquareComm (pasteNat (F.χNat f x) (t.naturality (A.actHom f x)))
        (pasteNat (B.actNat (idNat f) (t.naturality x)) (F'.χNat f x))
        (κ c m).hom (κ c' m').hom :=
    fun f x => comparison_naturality_of_preimage G t hκ f x (T'.comparison_naturality f x)
  have ha := fun a b m => assocPrism_of_isoNat (F.ω a b m) (F'.ω a b m)
    (t.naturality (A.assocApp a b m)) (κ (MC.tensorObj a b) m) (κ a (A.actObj b m))
    (B.actNat (Iso.refl (𝟙 a ≫ 𝟙 a)) (κ b m)) (B.assocIdNat a b (t.app m))
    (comparison_assoc_of_preimage G t hκ a b m
      (isoNat_of_assocPrism (compω F G a b m) (compω F' G a b m)
        (T'.trans.naturality (A.assocApp a b m)) (T'.comparison (MC.tensorObj a b) m)
        (T'.comparison a (A.actObj b m))
        (D.actNat (Iso.refl (𝟙 a ≫ 𝟙 a)) (T'.comparison b m))
        (D.assocIdNat a b (T'.trans.app m)) (T'.assoc_axiom a b m)))
  exact ⟨{ trans := t
           comparison := κ
           comparison_naturality := hn
           assoc_axiom := ha
           unit_axiom := fun m => F.unit_axiom_of_assoc_axiom m (G := F') t κ hn ha }, rfl⟩

end Descent

end HigherFusion.ModuleTwoFunctor
