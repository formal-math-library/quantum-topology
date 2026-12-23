/-
The endofunctor of a module 2-category given by a half-braided endofunctor.
-/
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.CrossInverse
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.CrossJoinNatural
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.CrossJoinTriple
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.InverseCell
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.JoinedAssociativity

/-!
# The module functor of a half-braided endofunctor

Let `M` be a module 2-category over `C` and let `Y` be a half-braided object among the endofunctors
of `M` over the endofunctors of `M` over `C`. The cells `restCell` satisfy the associativity
equation of a module 2-functor, because the half-braiding at the actions of the objects of `C`
inverts them. So `Y` is an endofunctor of `M` over `C`.

* `FurtherProofs.EmergentFermions.liftAlong_eq`: a square over an inverse associativity along a
  1-morphism is pasted from a naturality square and the square over the inverse associativity.
* `FurtherProofs.EmergentFermions.overCell_restJoin`: joining three actions lies over itself.
* `FurtherProofs.EmergentFermions.restCell_axiom`: the associativity equation.
* `FurtherProofs.EmergentFermions.restObj`: the endofunctor over `C`.
* `FurtherProofs.EmergentFermions.backCross`: its exchange with the actions is the half-braiding.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

section Plain

variable {Q : Type u₁} [Bicategory.{w₁, v₁} Q] {a b p q : Q} {u u₂ : a ⟶ p} {x' : p ⟶ q}
  {x : a ⟶ b} {v v₂ : b ⟶ q} {y : b ⟶ a} {y' : q ⟶ p} {η : 𝟙 a ≅ x ≫ y} {η' : 𝟙 p ≅ x' ≫ y'}
  {n : u ≫ x' ≅ x ≫ v} {Z : v ≫ y' ≅ y ≫ u} {n₂ : u₂ ≫ x' ≅ x ≫ v₂} {Z₂ : v₂ ≫ y' ≅ y ≫ u₂}
  {σ : u ⟶ u₂} {τ : v ⟶ v₂}

/-- Commuting 2-morphisms between the legs of inverse squares commute with the squares. -/
theorem core_legsOfInverse (hy : IsEquivalence y') (h : IsInverseSquare η η' n Z)
    (h₂ : IsInverseSquare η η' n₂ Z₂) (hl : LegsComm Z Z₂ τ σ) : LegsComm n n₂ σ τ := by
  have hn : Z.inv ≫ τ ▷ y' = y ◁ σ ≫ Z₂.inv := by
    unfold LegsComm at hl
    rw [Iso.inv_comp_eq, ← Category.assoc, ← hl]
    simp
  refine hy.whiskerRight_injective ?_
  simp only [comp_whiskerRight, h.whiskerRight_hom, h₂.whiskerRight_hom]
  simp only [idNat, Iso.trans_hom, Iso.symm_hom]
  calc
    _ = 𝟙 _ ⊗≫ (σ ▷ (x' ≫ y') ≫ u₂ ◁ η'.inv) ⊗≫ η.hom ▷ u₂ ⊗≫ x ◁ Z₂.inv ⊗≫ 𝟙 _ := by bicategory
    _ = 𝟙 _ ⊗≫ u ◁ η'.inv ⊗≫ (𝟙 a ◁ σ ≫ η.hom ▷ u₂) ⊗≫ x ◁ Z₂.inv ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; bicategory
    _ = 𝟙 _ ⊗≫ u ◁ η'.inv ⊗≫ η.hom ▷ u ⊗≫ x ◁ (y ◁ σ ≫ Z₂.inv) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; bicategory
    _ = _ := by rw [← hn]; bicategory

/-- The inverse of a composite of squares over a homomorphism. -/
theorem core_inverseComp {P : Type u₂} [Bicategory.{w₂, v₂} P] (T : P ⥤ᵖ Q) {X Y Z : P}
    {o₁ o₂ o₃ : Q} {x₁ : o₁ ⟶ T.obj X} {x₂ : o₂ ⟶ T.obj Y} {x₃ : o₃ ⟶ T.obj Z} {y₁ : T.obj X ⟶ o₁}
    {y₂ : T.obj Y ⟶ o₂} {y₃ : T.obj Z ⟶ o₃} {η₁ : 𝟙 o₁ ≅ x₁ ≫ y₁} {η₂ : 𝟙 o₂ ≅ x₂ ≫ y₂}
    {η₃ : 𝟙 o₃ ≅ x₃ ≫ y₃} {f : X ⟶ Y} {g : Y ⟶ Z} {u : o₁ ⟶ o₂} {v : o₂ ⟶ o₃}
    {n : u ≫ x₂ ≅ x₁ ≫ T.map f} {m : v ≫ x₃ ≅ x₂ ≫ T.map g} {N : T.map f ≫ y₂ ≅ y₁ ≫ u}
    {K : T.map g ≫ y₃ ≅ y₂ ≫ v} (h : IsInverseSquare η₁ η₂ n N) (h' : IsInverseSquare η₂ η₃ m K) :
    IsInverseSquare η₁ η₃ (T.compOver n m) (underComp T N K) :=
  isInverseSquare_changeLegs (h.vPaste h') (σ := Iso.refl _) (τ := (T.mapComp f g).symm)
    (Pseudofunctor.OverCell.compOver_legsComm n m)
    (LegsComm.inv (T.mapComp f g) (Iso.refl _) (core_underLegs N K))

end Plain

section Lift

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {N : Type u₃} [Bicategory.{w₃, v₃} N]
  {A : ModuleTwoCategory MC M} {B : ModuleTwoCategory MC N} {F : ModuleTwoFunctorData A B}
  (ω : ∀ a b m, F.AssocCell a b m) (a b : C) {n : N} {m : M} (x : n ⟶ F.obj m)

/-- The ends `a ▷ (b ▷ x ≫ χ) ≫ χ` and `a ▷ (b ▷ x) ≫ (a ▷ χ ≫ χ)` of squares. -/
abbrev splitEnd :
    B.actHom (𝟙 a) (B.actHom (𝟙 b) x ≫ F.χApp b m) ≫ F.χApp a (A.actObj b m) ≅
      B.actHom (𝟙 a) (B.actHom (𝟙 b) x) ≫ B.actHom (𝟙 a) (F.χApp b m) ≫
        F.χApp a (A.actObj b m) :=
  whiskerRightIso (B.mergeRight a (B.actHom (𝟙 b) x) (F.χApp b m)).symm _ ≪≫ α_ _ _ _

/-- The square along a 1-morphism is pasted from the naturality of the inverse associativity. -/
theorem liftAlong_eq : liftAlong ω a b x =
    conjSquare (pasteNat (assocInvIdNat B a b x).symm (liftOver ω a b m))
      (splitEnd (A := A) (F := F) a b x).symm (Iso.refl _) := by
  have e : assocOver ω a b x = conjSquare (pasteNat (B.assocIdNat a b x).symm (ω a b m).symm)
      (Iso.refl _) (splitEnd (A := A) (F := F) a b x).symm := by
    ext
    simp [assocOver, conjSquare, splitEnd]
  refine (congrArg (Bicategory.mateSquare (F.mapUnitIso (A.assocUnit a b m)) (actCounit B a b n))
    e).trans ((eq_conjSquare_of_squareComm (SquareComm.mateSquare _ _
      (Bicategory.conjSquare_squareComm (pasteNat (B.assocIdNat a b x).symm (ω a b m).symm)
        (Iso.refl _) (splitEnd (A := A) (F := F) a b x).symm))).trans
      (congrArg (fun z => Bicategory.conjSquare z (splitEnd (A := A) (F := F) a b x).symm
        (Iso.refl _)) ?_))
  refine (pasteNat_mateSquare (B.assocUnit a b (F.obj m)) (actCounit B a b (F.obj m))
    (actAdjunction B a b (F.obj m)).left_triangle _ (actCounit B a b n)
    (B.assocIdNat a b x).symm (ω a b m).symm).symm.trans ?_
  rw [assocInvIdNat_symm_eq_mateSquare]
  rfl

end Lift

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {k : Type w} [Field k]
  [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)] {A : ModuleTwoCategory MC M}
  [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, Linear k (a ⟶ b)] [A.IsLinear k]
  (X : HalfBraided (OppEnd.monoidal k (evalModule k A)))

/-- The half-braiding at the action of a 1-morphism inverts the structure. -/
theorem isInverseSquare_crossAction {c c' : C} (f : c ⟶ c') (m : M) :
    IsInverseSquare (restUnit X c m) (restUnit X c' m) (idSquare (restData X) f m)
      (crossAction X f m) :=
  isInverseSquare_changeLegs (Q := M) (isInverseSquare_crossNat X f (𝟙 m))
    (σ := A.actHomIso (Iso.refl f) (X.obj.1.mapId m)) (τ := Iso.refl _)
    (LegsComm.of_eq (LegsComm.inv (A.actHomIso (Iso.refl f) (X.obj.1.mapId m)).symm (Iso.refl _)
      ((overCell_idSquare_χNat (restData X) f m).of_eq rfl (X.obj.1.map₂_id _))) rfl rfl)
    (legsComm_crossNat X f m)

/-- The unit of the half-braidings at two actions. -/
abbrev restPair (a b : C) (m : M) :=
  pasteUnit ((A.actBy a).mapUnitIso (restUnit X b m)) (restUnit X a (A.actObj b m))

/-- The unit of the half-braidings at three actions. -/
abbrev restTriple (a b c : C) (m : M) :=
  pasteUnit ((A.actBy a).mapUnitIso (restPair X b c m)) (restUnit X a (A.actObj b (A.actObj c m)))

/-- Joining the last two of three actions inverts the structure. -/
theorem isInverseSquare_crossLast (a b c : C) (m : M) :
    IsInverseSquare (restTriple X a b c m) (restPair X a (MC.tensorObj b c) m)
      (actOver (restData X) (𝟙 a) (liftOver (F := restData X) (restCell X) b c m))
      (pasteNat (crossObject X a ((pairTrans A b c).app m))
        ((A.actBy a).mapSquare (crossJoin X b c m))) := by
  have h := IsInverseSquare.paste ((isInverseSquare_crossJoin X b c m).map (A.actBy a))
    (isInverseSquare_crossNat X (𝟙 a) ((pairTrans A b c).app m))
  rw [crossNat_id] at h
  exact core_inverseCongr (Q := M) h (congrArg
    (fun z => pasteNat z ((restData X).χNat (𝟙 a) ((pairTrans A b c).app m)))
    (A.actBy_mapSquare a (liftOver (F := restData X) (restCell X) b c m)).symm)

/-- Joining the first two of three actions inverts the structure. -/
theorem isInverseSquare_joinAlong (a b c : C) (m : M) :
    IsInverseSquare (restTriple X a b c m) (restPair X (MC.tensorObj a b) c m)
      (liftAlong (F := restData X) (restCell X) a b ((restData X).χApp c m))
      (joinAlong X a b c m) := by
  have h₀ : IsInverseSquare ((A.actBy a).mapUnitIso ((A.actBy b).mapUnitIso (restUnit X c m)))
      ((A.actBy (MC.tensorObj a b)).mapUnitIso (restUnit X c m))
      (assocInvIdNat A a b ((restData X).χApp c m)).symm
      (assocInvIdNat A a b (crossApp X c m)).symm := by
    rw [← Pseudofunctor.mapUnitIso_comp (A.actBy b) (A.actBy a) (restUnit X c m)]
    exact isInverseSquare_naturality (pairTrans A a b) (restUnit X c m)
  have e : splitEnd (A := A) (F := restData X) a b ((restData X).χApp c m) =
      whiskerRightIso ((A.actBy a).mapComp ((A.actBy b).map ((restData X).χApp c m))
        ((restData X).χApp b (A.actObj c m))) _ ≪≫ α_ _ _ _ :=
    congrArg (fun z => whiskerRightIso z _ ≪≫ α_ _ _ _)
      (congrArg Iso.symm (A.actBy_mapComp a ((A.actBy b).map ((restData X).χApp c m))
        ((restData X).χApp b (A.actObj c m)))).symm
  exact core_inverseCongr (Q := M) ((h₀.paste (isInverseSquare_crossJoin X a b (A.actObj c m))).conj
    (whiskerRightIso ((A.actBy a).mapComp ((A.actBy b).map ((restData X).χApp c m))
        ((restData X).χApp b (A.actObj c m))) _ ≪≫ α_ _ _ _).symm (Iso.refl _)
    (α_ _ _ _ ≪≫ whiskerLeftIso _ ((A.actBy a).mapComp _ _).symm) (Iso.refl _)
    (core_mergeUnits (A.actBy a) ((A.actBy b).mapUnitIso (restUnit X c m))
      (restUnit X b (A.actObj c m)) (restUnit X a (A.actObj b (A.actObj c m))))
    (core_unitRefl (Q := M) _))
    ((liftAlong_eq (F := restData X) (restCell X) a b ((restData X).χApp c m)).trans
      (congrArg (fun z => conjSquare _ z.symm _) e))

/-- **Joining three actions lies over itself.** -/
theorem overCell_restJoin (a b c : C) (m : M) :
    (restData X).OverCell
      ((restData X).compOver
        (liftAlong (F := restData X) (restCell X) a b ((restData X).χApp c m))
        ((restData X).compOver
          (liftOver (F := restData X) (restCell X) (MC.tensorObj a b) c m)
          (idSquare (restData X) (MC.assocApp a b c) m)))
      ((restData X).compOver
        (actOver (restData X) (𝟙 a) (liftOver (F := restData X) (restCell X) b c m))
        (liftOver (F := restData X) (restCell X) a (MC.tensorObj b c) m))
      (joinCell A a b c (X.obj.1.obj m)).hom (joinCell A a b c m).hom :=
  core_legsOfInverse (Q := M) (isEquivalence_crossApp X (MC.tensorObj a (MC.tensorObj b c)) m)
    (core_inverseComp (Q := M) (P := M) X.obj.1.toPseudofunctor
      (isInverseSquare_joinAlong X a b c m)
      (core_inverseComp (Q := M) (P := M) X.obj.1.toPseudofunctor
        (isInverseSquare_crossJoin X (MC.tensorObj a b) c m)
        (isInverseSquare_crossAction X (MC.assocApp a b c) m)))
    (core_inverseComp (Q := M) (P := M) X.obj.1.toPseudofunctor
      (isInverseSquare_crossLast X a b c m) (isInverseSquare_crossJoin X a (MC.tensorObj b c) m))
    (legsComm_crossJoin X a b c m)

/-- **The associativity cells satisfy the associativity equation of a module 2-functor.** -/
theorem restCell_axiom : (restData X).AssocAxiom (fun a b m => restCell X a b m) :=
  assocAxiom_of_joinCell (F := restData X) (restCell X) fun a b c m => overCell_restJoin X a b c m

/-- The endofunctor of the module category given by a half-braided endofunctor. -/
def restObj : LinearModuleEnd k A :=
  ⟨functorOfAssoc (restData X) (fun a b m => restCell X a b m)
    (fun f g x => restCell_naturality X f g x) (restCell_axiom X), X.obj.2⟩

/-- The exchange of the endofunctor with the action of an object is the half-braiding. -/
def backCross (c : C) (m : M) : backApp (restObj X) c m ≅ crossApp X c m :=
  inverseCell ((restObj X).1.isEquivalence_χApp c m) (restUnit X c m) (backUnit (restObj X) c m)
    (Iso.refl _)

end FurtherProofs.EmergentFermions

end
