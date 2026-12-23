/-
A fusion 2-category is the commutant of the endofunctors of a module 2-category.
-/
import Canon.HigherFusion.FusionTwo.Equivalence
import Canon.Lemmas.TopologicalTheories.Fusion.CentralCell.Frames
import Canon.Lemmas.TopologicalTheories.Fusion.CentralCell.PassComposite
import Canon.Lemmas.TopologicalTheories.Fusion.TensorLift.JoinNatural
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.HomCategory
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.AbsorptionInverse
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.CommutantHomomorphism
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.TensorAbsorption
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.UnitSummand

/-!
# The double commutant of a fusion 2-category

Let `M` be a linear module 2-category over a fusion 2-category `C` with a free retraction. Then `M`
is a module 2-category over its endofunctors too, and the action is a monoidal equivalence from `C`
to the endofunctors of `M` over its endofunctors.

* `FurtherProofs.EmergentFermions.joinAbsorb_naturality`: the absorption of the actions of objects
  is natural in the object.
* `FurtherProofs.EmergentFermions.isBiequivalence_comm`: the action is a biequivalence.
* `FurtherProofs.EmergentFermions.areMonoidallyEquivalent_commutant`: the monoidal equivalence.
-/

universe w w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion TensorComparison Limits
open HigherFusion.LinearModuleEnd (cellApp cellIso)
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FurtherProofs.EmergentFermions

section Plain

variable {Q : Type u₂} [Bicategory.{w₂, v₂} Q]

/-- Undoing an inverse square whose first leg is changed. -/
theorem core_joinLegs {a b p q : Q} {x : a ⟶ b} {x' : p ⟶ q} {y : b ⟶ a} {y' : q ⟶ p}
    {u u' u₂ : a ⟶ p} {v : b ⟶ q} {η : 𝟙 a ≅ x ≫ y} {η' : 𝟙 p ≅ x' ≫ y'} {n : u ≫ x' ≅ x ≫ v}
    {Z : v ≫ y' ≅ y ≫ u} (h : IsInverseSquare η η' n Z) {n' : u' ≫ x' ≅ x ≫ v} (r : u₂ ≅ u)
    (s : u' ≅ u₂) (hn : LegsComm n' n (s.hom ≫ r.hom) (𝟙 v)) :
    SquareComm (pasteNat n' (Z ≪≫ whiskerLeftIso y r.symm)) (ρ_ u' ≪≫ s ≪≫ (λ_ u₂).symm) η.inv
      η'.inv := by
  have h₁ := SquareComm.inv _ _ h
  unfold LegsComm at hn
  rw [whiskerLeft_id, Category.comp_id] at hn
  unfold SquareComm at *
  simp only [pasteNat, idNat, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom,
    ← hn] at *
  calc
    _ = (s.hom ≫ r.hom) ▷ (x' ≫ y') ≫ (u ◁ η'.inv ≫ (ρ_ u).hom ≫ (λ_ u).inv) ≫ 𝟙 a ◁ r.inv := by
      simp only [Category.assoc]
      rw [← whisker_exchange_assoc]
      simp
    _ = 𝟙 _ ⊗≫ (s.hom ≫ r.hom) ▷ x' ▷ y' ⊗≫ n.hom ▷ y' ⊗≫ x ◁ Z.hom ⊗≫
          (η.inv ▷ u ≫ 𝟙 a ◁ r.inv) := by
      rw [h₁]
      bicategory
    _ = _ := by
      rw [← whisker_exchange]
      bicategory

/-- Dropping an identity after changing it. -/
theorem core_changedUnit {a b p q : Q} {i j : a ⟶ a} {h h' : a ⟶ b} {x : b ⟶ q} {y : a ⟶ p}
    {v : p ⟶ q} {μ : j ⟶ i} {μ' : i ⟶ j} (hμ : μ ≫ μ' = 𝟙 j) {ι : i ⟶ 𝟙 a} {σ : j ≫ h ≅ h'}
    {e : h ≅ h'}
    (hσ : μ' ▷ h ≫ σ.hom = ι ▷ h ≫ (λ_ h).hom ≫ e.hom) {ν : h ⟶ h} (hν : ν = 𝟙 h)
    (n : h' ≫ x ≅ y ≫ v) :
    LegsComm (whiskerRightIso σ x ≪≫ n) (whiskerRightIso e x ≪≫ n)
      ((μ ▷ h ≫ i ◁ ν) ≫ ι ▷ h ≫ (λ_ h).hom) (𝟙 v) := by
  have h₁ : ((μ ▷ h ≫ i ◁ ν) ≫ ι ▷ h ≫ (λ_ h).hom) ≫ e.hom = σ.hom := by
    rw [hν, whiskerLeft_id, Category.comp_id, Category.assoc, Category.assoc, ← hσ,
      ← comp_whiskerRight_assoc, hμ, id_whiskerRight, Category.id_comp]
  simp only [LegsComm, Iso.trans_hom, whiskerRightIso_hom, whiskerLeft_id, Category.comp_id]
  rw [← comp_whiskerRight_assoc, h₁]

end Plain

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M]

/-- Passing a 1-morphism through a module 2-functor is natural in it. -/
theorem legsComm_passNat_map₂ {N : Type u₃} [Bicategory.{w₃, v₃} N] {A : ModuleTwoCategory MC M}
    {B : ModuleTwoCategory MC N} (F : ModuleTwoFunctor A B) {c c' : C} {f g : c ⟶ c'} (θ : f ⟶ g)
    (m : M) : LegsComm (FarTopology.Fusion.passNat F f m) (FarTopology.Fusion.passNat F g m)
      (B.act.map₂ (f := f ×ₘ 𝟙 (F.obj m)) (g := g ×ₘ 𝟙 (F.obj m)) (θ ×ₘ 𝟙 (𝟙 (F.obj m))))
      (F.map₂ (A.act.map₂ (f := f ×ₘ 𝟙 m) (g := g ×ₘ 𝟙 m) (θ ×ₘ 𝟙 (𝟙 m)))) := by
  have h : B.act.map₂ (f := f ×ₘ F.map (𝟙 m)) (g := g ×ₘ F.map (𝟙 m))
        (θ ×ₘ F.map₂ (𝟙 (𝟙 m))) ▷ F.χApp c' m ≫ (F.χNat g (𝟙 m)).hom =
      (F.χNat f (𝟙 m)).hom ≫
        F.χApp c m ◁ F.map₂ (A.act.map₂ (f := f ×ₘ 𝟙 m) (g := g ×ₘ 𝟙 m) (θ ×ₘ 𝟙 (𝟙 m))) :=
    F.χ.naturality_naturality (a := (c, m)) (b := (c', m)) (f := f ×ₘ 𝟙 m) (g := g ×ₘ 𝟙 m)
      (θ ×ₘ 𝟙 (𝟙 m))
  unfold LegsComm
  simp only [FarTopology.Fusion.passNat, Iso.trans_hom, whiskerRightIso_hom, Iso.symm_hom,
    ActionData.actHomIso, PrelaxFunctor.map₂Iso_inv, Iso.prod_inv, Iso.refl_inv, Category.assoc]
  rw [← h, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, ← PrelaxFunctor.map₂_comp,
    ← PrelaxFunctor.map₂_comp]
  congr 3
  exact Prod.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
    ((Category.id_comp _).trans ((congrArg (_ ≫ ·) (F.map₂_id _)).trans (Category.comp_id _)).symm)

variable {k : Type w} [Field k] [∀ a b : M, Preadditive (a ⟶ b)] [∀ a b : M, Linear k (a ⟶ b)]
  {A : ModuleTwoCategory MC M} [∀ a b : C, Preadditive (a ⟶ b)] [∀ a b : C, Linear k (a ⟶ b)]
  [A.IsLinear k]

section Absorption

variable {G : ModuleTwoFunctor A (ModuleTwoCategory.regular MC)} (hG : G.toPseudofunctor.IsLinear k)
  (m : M) {c d : C} (f : c ⟶ d)

/-- The naturality of the joined 1-morphisms is the exchange of the endofunctors `G - ▷ z` with the
action of a 1-morphism. -/
theorem legsComm_joinValue (z : M) : LegsComm
    (pasteNat (joinNat A f (𝟙 (G.obj m)) z)
      ((A.freePseudofunctor z).mapSquare (FarTopology.Fusion.passNat G f m)))
    (FarTopology.Fusion.passNat (through hG z).1 f m)
    ((cellIso k (evalModule k A) ((OppEnd.monoidal k (evalModule k A)).tensorHomIso
        (Iso.refl ((comm k A).map f)) ((comm k A).mapId (G.obj m))) z).hom ≫
      (OppEnd.readRight k (evalModule k A) ((comm k A).map f) ((comm k A).obj (G.obj m)) z).hom)
    (𝟙 _) := by
  have e : FarTopology.Fusion.passNat (through hG z).1 f m =
      pasteNat (overActHom A f (G.obj m) z)
        ((A.freePseudofunctor z).mapSquare (FarTopology.Fusion.passNat G f m)) :=
    Iso.ext ((passNat_compFunctor G (A.freeFunctor z) f m).trans (congrArg (fun n => (pasteNat n
      ((A.freePseudofunctor z).mapSquare (FarTopology.Fusion.passNat G f m))).hom)
        (passNat_free A f (G.obj m) z)))
  rw [e]
  refine LegsComm.pasteNat ?_ (LegsComm.refl _)
  have h₁ : cellApp k (evalModule k A) ((comm k A).mapId (G.obj m)).hom z =
      (A.actIdIso (G.obj m) z).hom := by
    refine Eq.trans (congrArg (· ≫ (A.actIdIso (G.obj m) z).hom) (A.act.map₂_id _)) ?_
    exact Category.id_comp _
  have h₂ : (A.actBy c).map₂ (A.actIdIso (G.obj m) z).hom ≫
      (A.actBy c).map₂ (A.actIdIso (G.obj m) z).inv = 𝟙 _ := by
    rw [← PrelaxFunctor.map₂_comp, Iso.hom_inv_id, PrelaxFunctor.map₂_id]
  refine (core_changedUnit (Q := M) (x := actInvApp A d (G.obj m) z)
    (y := actInvApp A c (G.obj m) z) (v := A.actHom (MC.tensorHom f (𝟙 (G.obj m))) (𝟙 z)) h₂
    (splitNat_id_inner A f (G.obj m) z) (ν := 𝟙 _) rfl
    (A.assoc.inv.naturality ((f ×ₘ 𝟙 (G.obj m)) ×ₘ 𝟙 z))).of_eq ?_ rfl
  rw [← h₁]
  exact congrArg (_ ≫ · ▷ _ ≫ _) (actBy_mapId A c (A.actObj (G.obj m) z)).symm

/-- The inverses of the absorption of the actions of objects are natural in the object. -/
theorem joinAbsorb_naturality : SquareComm
    (pasteNat (pasteNat (χNat (commHomomorphism k A).χ.hom f (𝟙 (G.obj m)))
        ((commHomomorphism k A).mapSquare (FarTopology.Fusion.passNat G f m)))
      (absorbNat hG ((commHomomorphism k A).map f) m))
    (ρ_ _ ≪≫ (OppEnd.monoidal k (evalModule k A)).tensorHomIso
      (Iso.refl ((commHomomorphism k A).map f)) ((commHomomorphism k A).mapId (G.obj m)) ≪≫
        (λ_ _).symm)
    (joinAbsorb hG c m).hom (joinAbsorb hG d m).hom :=
  InducedBicategory.hom₂_ext (ModuleTwoFunctor.modification_ext fun z => by
    exact core_joinLegs (Q := M) (isInverseSquare_actPassComparison f (through hG z) m)
      (OppEnd.readRight k (evalModule k A) ((comm k A).map f) ((comm k A).obj (G.obj m)) z)
      (cellIso k (evalModule k A) ((OppEnd.monoidal k (evalModule k A)).tensorHomIso
        (Iso.refl ((comm k A).map f)) ((comm k A).mapId (G.obj m))) z)
      (legsComm_joinValue hG m f z))

end Absorption

variable [LocallyLinear k M]

/-- Idempotent 2-morphisms of endofunctors split. -/
theorem isIdempotentComplete_linearEnd (B : ModuleTwoCategory MC M) [B.IsLinear k]
    (h : ∀ x y : M, IsIdempotentComplete (x ⟶ y)) (S T : LinearModuleEnd k B) :
    IsIdempotentComplete (S ⟶ T) := by
  have := ModuleTwoFunctor.isIdempotentComplete_hom k S.1 T.1
  refine ⟨fun θ e he => ?_⟩
  obtain ⟨q, i, p, hip, hpi⟩ := IsIdempotentComplete.idempotents_split θ.hom e.hom
    (congrArg InducedBicategory.Hom₂.hom he)
  exact ⟨InducedBicategory.mkHom q, InducedBicategory.mkHom₂ i, InducedBicategory.mkHom₂ p,
    InducedBicategory.hom₂_ext hip, InducedBicategory.hom₂_ext hpi⟩

variable (hC : IsFusionTwoCategory k MC) (hM : ∀ x y : M, IsIdempotentComplete (x ⟶ y))
  (R : Reduction.FreeRetraction k A) {m : M} (hm : ¬ IsZero (𝟙 m))

include hC hM R hm in
/-- The action is an equivalence of bicategories. -/
theorem isEquivalence_comm : (comm k A).IsEquivalence := by
  have := isLinear_evalModule k A
  have := hC.isLinear.toLocallyLinear
  have hf := hC.isFiniteSemisimpleTwoCategory
  obtain ⟨G, hG, l, l', adj, s, hs⟩ := exists_unit_summand hC R hm
  refine isEquivalence_of_tensorAbsorption (commHomomorphism k A) (valueFunctor k G m) (l := l)
    ⟨l', adj, s, hs⟩ (absorb hG · m) (isEquivalence_absorb hG · m) (absorbNat hG · m)
    (absorbNat_legs hG m) (G.χApp · m) (G.isEquivalence_χApp · m)
    (FarTopology.Fusion.passNat G · m) (legsComm_passNat_map₂ G · m) (joinAbsorb hG · m)
    (joinAbsorb_naturality hG m) (fun a b => ?_)
    (isIdempotentComplete_linearEnd (evalModule k A) hM) hf.separableMonadsSplit
  have := (hf.isFiniteSemisimple a b).1
  infer_instance

include hC hM R hm in
/-- The action is a biequivalence. -/
theorem isBiequivalence_comm : (comm k A).IsBiequivalence :=
  (isEquivalence_comm hC hM R hm).isBiequivalence

include hC hM R hm in
/-- **The double commutant theorem**: a fusion 2-category is the endofunctors of a module
2-category over its endofunctors. -/
theorem areMonoidallyEquivalent_commutant :
    have := isLinear_evalModule k A
    AreMonoidallyEquivalent k MC (OppEnd.monoidal k (evalModule k A)) :=
  have := isLinear_evalModule k A
  ⟨commHomomorphism k A, isLinear_comm k A, isEquivalence_comm hC hM R hm⟩

end FurtherProofs.EmergentFermions

end
