/-
The unit equation of a module transformation follows from the associativity equation.
-/
import Canon.HigherFusion.FusionTwo.LinearModule
import Canon.Lemmas.HigherFusion.FusionTwo.Module.EvaluationUnit
import Canon.Lemmas.HigherFusion.FusionTwo.Module.PrismCancel
import Canon.Lemmas.HigherFusion.FusionTwo.Module.WhiskerAxioms
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.PointwiseSplit.MonadSquares
import Canon.Lemmas.HigherFusion.FusionTwo.RegularEnd.FreeFunctor.Cells

/-!
# The unit equation of module transformations

The unit equations of two module 2-functors and the associativity equation of a transformation
between them at `(a, I, m)` give the unit equation at `m` acted on by `a`. For `a = I` the action
is faithful on 2-morphisms, so the unit equation is not a separate condition.

* `HigherFusion.ModuleTwoFunctor.unit_axiom_of_assoc_axiom`: the implication.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃

open CategoryTheory Bicategory SymBicatComp
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace CategoryTheory.Bicategory

variable {B : Type u₂} [Bicategory.{w₂, v₂} B]

/-- A modification law pasted with a square along an equivalence on the right can be cancelled. -/
theorem SquareComm.of_isEquivalence_whiskerRight {a b c a' b' c' : B} {u : a ⟶ a'} {v : b ⟶ b'}
    {w : c ⟶ c'}
    {P Q : a ⟶ b} {P' Q' : a' ⟶ b'} {z : b ⟶ c} {z' : b' ⟶ c'} (hz : IsEquivalence z')
    {n : u ≫ P' ≅ P ≫ v} {m : u ≫ Q' ≅ Q ≫ v} {e : P ⟶ Q} {e' : P' ⟶ Q'}
    (q : v ≫ z' ≅ z ≫ w) (h : SquareComm (pasteNat n q) (pasteNat m q) (e ▷ z) (e' ▷ z')) :
    SquareComm n m e e' := by
  refine hz.whiskerRight_injective ?_
  unfold SquareComm at h
  simp only [pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom,
    Category.assoc] at h
  rw [← cancel_mono ((α_ Q v z').hom ≫ Q ◁ q.hom ≫ (α_ Q z w).inv),
    ← cancel_epi (α_ u P' z').inv]
  calc
    _ = u ◁ e' ▷ z' ≫ (α_ u Q' z').inv ≫ m.hom ▷ z' ≫ (α_ Q v z').hom ≫ Q ◁ q.hom ≫
          (α_ Q z w).inv := by bicategory
    _ = 𝟙 _ ⊗≫ n.hom ▷ z' ⊗≫ (P ◁ q.hom ≫ e ▷ (z ≫ w)) ⊗≫ 𝟙 _ := by
      rw [h]; bicategory
    _ = _ := by
      rw [whisker_exchange]; bicategory

end CategoryTheory.Bicategory

namespace HigherFusion

open ActionData

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {N : Type u₂} [Bicategory.{w₂, v₂} N] (B : ModuleTwoCategory MC N)

/-- The unit acts faithfully on 2-morphisms. -/
theorem ModuleTwoCategory.map₂_unit_injective {n n' : N} {f g : n ⟶ n'} {x y : f ⟶ g}
    (h : (B.actBy MC.tensorUnit.unit).map₂ x = (B.actBy MC.tensorUnit.unit).map₂ y) : x = y := by
  refine (Bicategory.isEquivalence_app B.unit n).whiskerLeft_injective ?_
  have hx := B.unit.hom.naturality_naturality x
  have hy := B.unit.hom.naturality_naturality y
  rw [h] at hx
  exact (cancel_epi (B.unit.hom.naturality f).hom).1 (hx.symm.trans hy)

/-- The action of the unit reflects commuting squares. -/
theorem ModuleTwoCategory.isoNat_of_actNat_unit {a b a' b' : N} {u : a ⟶ a'} {v : b ⟶ b'}
    {P Q : a ⟶ b} {P' Q' : a' ⟶ b'} {n : u ≫ P' ≅ P ≫ v} {m : u ≫ Q' ≅ Q ≫ v}
    {e : P ⟶ Q} {e' : P' ⟶ Q'}
    (h : aux2_IsoNat (B.actNat (idNat (𝟙 MC.tensorUnit.unit)) n)
      (B.actNat (idNat (𝟙 MC.tensorUnit.unit)) m) (B.actHom₂ (𝟙 (𝟙 MC.tensorUnit.unit)) e)
      (B.actHom₂ (𝟙 (𝟙 MC.tensorUnit.unit)) e')) :
    aux2_IsoNat n m e e' := by
  let K := B.actBy MC.tensorUnit.unit
  rw [← B.actBy_mapSquare, ← B.actBy_mapSquare] at h
  unfold aux2_IsoNat at *
  refine B.map₂_unit_injective ?_
  have e₁ : K.map₂ (u ◁ e' ≫ m.hom) = (K.mapComp u P').hom ≫
      (K.map u ◁ K.map₂ e' ≫ (K.mapSquare m).hom) ≫ (K.mapComp Q v).inv := by
    simp [Pseudofunctor.mapSquare, Pseudofunctor.map₂_whisker_left]
  have e₂ : K.map₂ (n.hom ≫ e ▷ v) = (K.mapComp u P').hom ≫
      ((K.mapSquare n).hom ≫ K.map₂ e ▷ K.map v) ≫ (K.mapComp Q v).inv := by
    simp [Pseudofunctor.mapSquare, Pseudofunctor.map₂_whisker_right]
  exact e₁.trans ((congrArg (fun t => (K.mapComp u P').hom ≫ t ≫ (K.mapComp Q v).inv) h).trans
    e₂.symm)

namespace ModuleTwoFunctor

open ModuleTwoFunctorData

variable {M : Type u₃} [Bicategory.{w₃, v₃} M] {A : ModuleTwoCategory MC M} {B}
  (F : ModuleTwoFunctor A B) (a : C) (m : M)

/-- The cells of the unit equation before the action of `γ`. -/
def unitPre : (F.χApp (MC.tensorObj a MC.tensorUnit.unit) m ≫
      F.map (A.assocApp a MC.tensorUnit.unit m)) ≫ F.map (A.actHom (𝟙 a) (A.unitApp m)) ≅
    B.assocApp a MC.tensorUnit.unit (F.obj m) ≫
      B.actHom (𝟙 a) (F.χApp MC.tensorUnit.unit m ≫ F.map (A.unitApp m)) ≫ F.χApp a m :=
  whiskerRightIso (F.ω a MC.tensorUnit.unit m) _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso (B.assocApp a MC.tensorUnit.unit (F.obj m))
      (α_ _ _ _ ≪≫ whiskerLeftIso _ (F.χNat (𝟙 a) (A.unitApp m)).symm ≪≫ (α_ _ _ _).symm ≪≫
        whiskerRightIso (B.actComp (𝟙 a) (𝟙 a) (F.χApp MC.tensorUnit.unit m)
          (F.map (A.unitApp m)) ≪≫ B.actHomIso (λ_ (𝟙 a)) (Iso.refl _)) (F.χApp a m))

/-- The cells of the unit equation after the action of `γ`. -/
def unitPost : B.assocApp a MC.tensorUnit.unit (F.obj m) ≫
      B.actHom (𝟙 a) (B.unitApp (F.obj m)) ≫ F.χApp a m ≅
    B.actHom (MC.tensorUnit.rApp a) (𝟙 (F.obj m)) ≫ F.χApp a m :=
  (α_ _ _ _).symm ≪≫ whiskerRightIso (B.mu a (F.obj m)).symm (F.χApp a m)

/-- The other side of the unit equation. -/
def unitSide : (F.χApp (MC.tensorObj a MC.tensorUnit.unit) m ≫
      F.map (A.assocApp a MC.tensorUnit.unit m)) ≫ F.map (A.actHom (𝟙 a) (A.unitApp m)) ≅
    B.actHom (MC.tensorUnit.rApp a) (𝟙 (F.obj m)) ≫ F.χApp a m :=
  α_ _ _ _ ≪≫ whiskerLeftIso _ ((F.toPseudofunctor.mapComp _ _).symm ≪≫
      F.map₂Iso (A.mu a m).symm) ≪≫ (F.χNat (MC.tensorUnit.rApp a) (𝟙 m)).symm ≪≫
    whiskerRightIso (B.actHomIso (Iso.refl (MC.tensorUnit.rApp a)) (F.toPseudofunctor.mapId m))
      (F.χApp a m)

/-- The unit equation, solved for the action of `γ`. -/
theorem whisker_γ_inv :
    B.assocApp a MC.tensorUnit.unit (F.obj m) ◁ B.actHom₂ (𝟙 (𝟙 a)) (F.γ m).inv ▷ F.χApp a m =
      (F.unitPre a m).inv ≫ (F.unitSide a m).hom ≫ (F.unitPost a m).inv := by
  rw [← cancel_epi (F.unitPre a m).hom, Iso.hom_inv_id_assoc,
    ← cancel_mono (F.unitPost a m).hom, Category.assoc, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]
  have e : B.act.map₂ (f := (𝟙 a ≫ 𝟙 a) ×ₘ (F.χApp MC.tensorUnit.unit m ≫ F.map (A.unitApp m)))
      (g := 𝟙 a ×ₘ B.unitApp (F.obj m)) ((λ_ (𝟙 a)).hom ×ₘ (F.γ m).inv) =
      B.act.map₂ (f := (𝟙 a ≫ 𝟙 a) ×ₘ (F.χApp MC.tensorUnit.unit m ≫ F.map (A.unitApp m)))
        (g := 𝟙 a ×ₘ (F.χApp MC.tensorUnit.unit m ≫ F.map (A.unitApp m)))
        ((λ_ (𝟙 a)).hom ×ₘ 𝟙 _) ≫ B.actHom₂ (𝟙 (𝟙 a)) (F.γ m).inv := by
    rw [← PrelaxFunctor.map₂_comp]
    simp
  have h := F.unit_axiom a m
  simp only [unitPre, unitPost, unitSide, ActionData.actHomIso, Iso.trans_hom, Iso.symm_hom,
    whiskerRightIso_hom, whiskerLeftIso_hom, PrelaxFunctor.map₂Iso_hom, Iso.prod_hom,
    bicategoricalComp, BicategoricalCoherence.iso, e] at h ⊢
  simp only [Category.assoc, whiskerLeft_comp, comp_whiskerRight, Category.id_comp] at h ⊢
  simpa [e] using h

section Transformation

variable {G : ModuleTwoFunctor A B} (t : F.toPseudofunctor ⟶ G.toPseudofunctor)
  (κ : ∀ (c : C) (m : M),
    F.χApp c m ≫ t.app (A.actObj c m) ≅ B.actHom (𝟙 c) (t.app m) ≫ G.χApp c m)

/-- The square of a transformation at an identity against the unitors. -/
theorem isoNat_naturality_id :
    aux2_IsoNat (t.naturality (𝟙 m)).symm (idNat (t.app m)) (F.mapId m).hom (G.mapId m).hom := by
  unfold aux2_IsoNat
  rw [← cancel_epi (t.naturality (𝟙 m)).hom, Iso.symm_hom, Iso.hom_inv_id_assoc,
    reassoc_of% t.naturality_id m]
  simp [idNat]

/-- The square of the right unitor at an identity. -/
theorem rNat_id (a : C) :
    (whiskerRightIso (MC.tensorIdIso a MC.tensorUnit.unit).symm (MC.tensorUnit.rApp a) ≪≫
      MC.tensorUnit.rNat (𝟙 a)).hom = (idNat (MC.tensorUnit.rApp a)).symm.hom := by
  have h := MC.tensorUnit.rightUnitor.hom.naturality_id a
  have h' : (MC.tensorUnit.rNat (𝟙 a)).hom =
      (MC.tensorIdIso a MC.tensorUnit.unit).hom ▷ MC.tensorUnit.rApp a ≫
        (λ_ (MC.tensorUnit.rApp a)).hom ≫ (ρ_ (MC.tensorUnit.rApp a)).inv := by
    refine Eq.trans ?_ (h.trans ?_)
    · exact (Category.comp_id _).symm.trans
        (congrArg (fun z => _ ≫ z) (Bicategory.whiskerLeft_id _ _).symm)
    · refine congrArg (fun z => z ▷ _ ≫ _) ?_
      change MC.tensor.map₂ (𝟙 _) ≫ _ = _
      rw [PrelaxFunctor.map₂_id]
      exact Category.id_comp _
  simp [idNat, h']

variable (hn : ∀ {c c' : C} {m m' : M} (f : c ⟶ c') (x : m ⟶ m'),
    SquareComm (pasteNat (F.χNat f x) (t.naturality (A.actHom f x)))
      (pasteNat (B.actNat (idNat f) (t.naturality x)) (G.χNat f x))
      (κ c m).hom (κ c' m').hom)
  (ha : ∀ (a b : C) (m : M),
    F.χApp (MC.tensorObj a b) m ◁ (t.naturality (A.assocApp a b m)).inv ⊗≫
      (F.ω a b m).hom ▷ t.app (A.actObj a (A.actObj b m)) ⊗≫
      (B.assocApp a b (F.obj m) ≫ B.actHom (𝟙 a) (F.χApp b m)) ◁
        (κ a (A.actObj b m)).hom ⊗≫
      B.assocApp a b (F.obj m) ◁
        (B.actNat (Iso.refl (𝟙 a ≫ 𝟙 a)) (κ b m)).hom ▷ G.χApp a (A.actObj b m) =
    𝟙 _ ⊗≫
      (κ (MC.tensorObj a b) m).hom ▷ G.map (A.assocApp a b m) ⊗≫
      B.actHom (𝟙 (MC.tensorObj a b)) (t.app m) ◁ (G.ω a b m).hom ⊗≫
      (B.assocIdNat a b (t.app m)).hom ▷
        (B.actHom (𝟙 a) (G.χApp b m) ≫ G.χApp a (A.actObj b m)) ⊗≫ 𝟙 _)

include hn ha

/-- The unit equation holds after acting by every object. -/
theorem isoNat_actBy_γ_inv :
    aux2_IsoNat
      (B.actNat (idNat (𝟙 a))
        (pasteNat (κ MC.tensorUnit.unit m).symm (t.naturality (A.unitApp m)).symm))
      (B.actNat (idNat (𝟙 a)) (B.unitNat (t.app m)))
      (B.actHom₂ (𝟙 (𝟙 a)) (F.γ m).inv) (B.actHom₂ (𝟙 (𝟙 a)) (G.γ m).inv) := by
  let U := MC.tensorUnit.unit
  have hω := isoNat_of_assocPrism (F.ω a U m) (G.ω a U m)
    (t.naturality (A.assocApp a U m)) (κ (MC.tensorObj a U) m) (κ a (A.actObj U m))
    (B.actNat (Iso.refl (𝟙 a ≫ 𝟙 a)) (κ U m)) (B.assocIdNat a U (t.app m)) (ha a U m)
  have eS : (B.actNat (Iso.refl (𝟙 a ≫ 𝟙 a)) (κ U m)).symm =
      B.actNat (idNat (𝟙 a)) (κ U m).symm := by
    rw [actNat_symm, idNat_id_eq_refl]; rfl
  rw [eS] at hω
  have move : ∀ {c c' : C} {n n' : M} (f : c ⟶ c') (x : n ⟶ n'), aux2_IsoNat
      (pasteNat (κ c n).symm (t.naturality (A.actHom f x)).symm)
      (pasteNat (B.actNat (idNat f) (t.naturality x)).symm (κ c' n').symm)
      (F.χNat f x).inv (G.χNat f x).inv :=
    fun {c c' n n'} f x => SquareComm.transpose _ _ _ _ (κ c n).symm (κ c' n').symm
      (aux2_inv (hn f x))
  have move₁ := move (𝟙 a) (A.unitApp m)
  rw [actNat_symm] at move₁
  have pre : aux2_IsoNat _ _ (F.unitPre a m).hom (G.unitPre a m).hom :=
    aux2_comp (aux2_whiskerRight (t.naturality (A.actHom (𝟙 a) (A.unitApp m))).symm hω)
      (aux2_comp (aux2_assoc _ _ _) (aux2_whiskerLeft _
        (aux2_comp (aux2_assoc _ _ _) (aux2_comp (aux2_whiskerLeft _ move₁)
          (aux2_comp (aux2_inv (aux2_assoc _ _ _))
            (aux2_whiskerRight _
              (aux2_congr (by rw [idNat_id_eq_refl]; rfl) rfl
                (isoNat_merge B a (κ U m).symm (t.naturality (A.unitApp m)).symm))))))))
  have hmu := isoNat_changeLeg
    (B.actHomIso (MC.tensorIdIso a U).symm (Iso.refl (t.app m)))
    (B.mu_naturality (𝟙 a) (t.app m) : aux2_IsoNat _ _ (B.mu a (F.obj m)).hom
      (B.mu a (G.obj m)).hom)
  have hpost : aux2_IsoNat _ _ (F.unitPost a m).hom (G.unitPost a m).hom :=
    aux2_comp (aux2_inv (aux2_assoc (B.assocIdNat a U (t.app m))
        (B.actNat (idNat (𝟙 a)) (B.unitNat (t.app m))) (κ a m).symm))
      (aux2_whiskerRight _ (aux2_inv (aux2_congr rfl (pasteNat_changeLeg _ _ _) hmu)))
  have move₂ := move (MC.tensorUnit.rApp a) (𝟙 m)
  rw [actNat_symm] at move₂
  have eid : aux2_IsoNat
      (B.actNat (idNat (MC.tensorUnit.rApp a)).symm (t.naturality (𝟙 m)).symm)
      (whiskerRightIso (B.actHomIso (MC.tensorIdIso a U).symm (Iso.refl (t.app m))) _ ≪≫
        B.actNat (MC.tensorUnit.rNat (𝟙 a)) (idNat (t.app m)))
      (B.act.map₂ (𝟙 (MC.tensorUnit.rApp a) ×ₘ (F.mapId m).hom))
      (B.act.map₂ (𝟙 (MC.tensorUnit.rApp a) ×ₘ (G.mapId m).hom)) := by
    refine aux2_congr rfl ?_ (actNat_natural B.toActionData (aux2_id _)
      (isoNat_naturality_id F m t))
    have e := rNat_id (MC := MC) a
    simp [actNat, actHomIso, actComp] at e ⊢
    have w := B.act.map₂_whisker_right (f := 𝟙 (MC.tensorObj a U) ×ₘ t.app m)
      (g := MC.tensorHom (𝟙 a) (𝟙 U) ×ₘ t.app m)
      ((MC.tensorIdIso a U).inv ×ₘ 𝟙 (t.app m)) (MC.tensorUnit.rApp a ×ₘ 𝟙 (G.obj m))
    rw [← cancel_epi (B.act.mapComp _ _).hom, Iso.hom_inv_id_assoc]
    erw [← reassoc_of% w, ← PrelaxFunctor.map₂_comp_assoc]
    rw [← e]
    congr 2
    apply Prod.ext <;> simp [U]
  have hside : aux2_IsoNat _ _ (F.unitSide a m).hom (G.unitSide a m).hom :=
    aux2_comp (aux2_assoc _ _ _) (aux2_comp (aux2_whiskerLeft _
      (aux2_comp (aux2_inv (isoNat_mapComp_symm t _ _)) (isoNat_map₂_symm t (A.mu a m).inv)))
      (aux2_comp move₂ (aux2_whiskerRight _ eid)))
  have h := aux2_comp (aux2_inv pre) (aux2_comp hside (aux2_inv hpost))
  rw [← F.whisker_γ_inv a m, ← G.whisker_γ_inv a m] at h
  exact SquareComm.of_isEquivalence_whiskerRight (G.isEquivalence_χApp a m) _
    (SquareComm.of_isEquivalence_whiskerLeft (B.isEquivalence_assocApp a U (F.obj m)) _ h)

/-- **The unit equation follows from the associativity equation.** -/
theorem unit_axiom_of_assoc_axiom :
    (F.γ m).hom ▷ t.app m ⊗≫
      F.χApp MC.tensorUnit.unit m ◁ (t.naturality (A.unitApp m)).hom ⊗≫
      (κ MC.tensorUnit.unit m).hom ▷ G.map (A.unitApp m) =
    (B.unitNat (t.app m)).inv ⊗≫
      B.actHom (𝟙 MC.tensorUnit.unit) (t.app m) ◁ (G.γ m).hom ⊗≫ 𝟙 _ :=
  unitPrism_of_isoNat (F.γ m) (G.γ m) (t.naturality (A.unitApp m))
    (κ MC.tensorUnit.unit m) (B.unitNat (t.app m))
    (aux2_inv (e := (F.γ m).symm) (e' := (G.γ m).symm)
      (B.isoNat_of_actNat_unit (isoNat_actBy_γ_inv F MC.tensorUnit.unit m t κ hn ha)))

end Transformation

end ModuleTwoFunctor

end HigherFusion
