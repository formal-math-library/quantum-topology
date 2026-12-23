/-
The evaluation of a composite of two module 2-functors.
-/
import Canon.Lemmas.Bicategory.TensorSquares
import Canon.Lemmas.TopologicalTheories.Fusion.TensorLift.ComparisonSquares
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.UnitExtension.Evaluation
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.ExchangeComposite

/-!
# Evaluation of a composite

Let `F` and `G` be composable module 2-functors and `x` an object. The evaluation of `G ∘ F` at `x`
takes `c ▷ G (F x)` to `G (F (c ▷ x))`. It is the evaluation of `G` at `F x` followed by the image
of the evaluation of `F` at `x`.

* `HigherFusion.ModuleTwoFunctor.evalHomComp`: the comparison.
-/

universe w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃ w₄ v₄ u₄

open CategoryTheory Bicategory FarTopology.Fusion FurtherProofs.EmergentFermions SymBicatComp
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace HigherFusion.ModuleTwoFunctor

section Plain

variable {R : Type u₁} [Bicategory.{w₁, v₁} R] {Q : Type u₂} [Bicategory.{w₂, v₂} Q] (G : R ⥤ᵖ Q)

/-- Two pasted squares with their middle 1-morphisms exchanged. -/
def exchangeLeg {q₀ q₁ p₂ : R} {o₁ o₂ o₃ : Q} {v₁ : q₀ ⟶ q₁} (v₂ : q₁ ⟶ p₂) {w₁ : o₁ ⟶ o₂}
    {w₂ : o₂ ⟶ G.obj q₀} {w₃ : o₂ ⟶ o₃} {w₄ : o₃ ⟶ G.obj q₁} (ν : w₃ ≫ w₄ ≅ w₂ ≫ G.map v₁)
    {W : o₁ ⟶ o₃} (μ : w₁ ≫ w₃ ≅ W) :
    (w₁ ≫ w₂) ≫ G.map (v₁ ≫ v₂) ≅ W ≫ w₄ ≫ G.map v₂ :=
  whiskerLeftIso _ (G.mapComp v₁ v₂) ≪≫ α_ _ _ _ ≪≫ whiskerLeftIso w₁ ((α_ _ _ _).symm ≪≫
    whiskerRightIso ν.symm _ ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso μ _

/-- Pasted associativity cells are the associativity cell of a composite, with the middle
1-morphisms exchanged. -/
theorem core_compωLegs {p₀ p₁ p₂ q₀ q₁ : R} {o o₁ o₂ o₃ : Q} {u : o ⟶ G.obj p₀} {u₂ : p₀ ⟶ p₁}
    {a : p₁ ⟶ p₂} {b : p₀ ⟶ q₀} {v₁ : q₀ ⟶ q₁} {v₂ : q₁ ⟶ p₂} (ωF : u₂ ≫ a ≅ b ≫ v₁ ≫ v₂)
    {d : o ⟶ o₁} {w₁ : o₁ ⟶ o₂} {w₂ : o₂ ⟶ G.obj q₀} (ωG : u ≫ G.map b ≅ d ≫ w₁ ≫ w₂)
    {w₃ : o₂ ⟶ o₃} {w₄ : o₃ ⟶ G.obj q₁} (ν : w₃ ≫ w₄ ≅ w₂ ≫ G.map v₁) {W : o₁ ⟶ o₃}
    (μ : w₁ ≫ w₃ ≅ W) :
    LegsComm (sqVPaste ωG (G.mapSquare ωF)) (α_ _ _ _ ≪≫
        whiskerLeftIso u ((G.mapComp _ _).symm ≪≫ G.map₂Iso ωF ≪≫ G.mapComp₃ _ _ _) ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso ωG (G.map v₁ ≫ G.map v₂) ≪≫ α_ _ _ _ ≪≫
        whiskerLeftIso d (α_ _ _ _ ≪≫ whiskerLeftIso w₁ ((α_ _ _ _).symm ≪≫
          whiskerRightIso ν.symm _ ≪≫ α_ _ _ _) ≪≫ (α_ _ _ _).symm ≪≫
            whiskerRightIso μ (w₄ ≫ G.map v₂))) (𝟙 _) (exchangeLeg G v₂ ν μ).hom := by
  simp only [LegsComm, exchangeLeg, sqVPaste, Pseudofunctor.mapSquare, Pseudofunctor.mapComp₃,
    Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, id_whiskerRight,
    Category.id_comp, Category.assoc, PrelaxFunctor.map₂Iso_hom, Bicategory.whiskerLeft_comp]
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc]
  simp

/-- A square followed by the change of an end. -/
theorem legsComm_sqVPaste_endSquare {a b a' b' : Q} {u : a ⟶ a'} {v : b ⟶ b'} {x : a ⟶ b}
    {x' x'' : a' ⟶ b'} (n : u ≫ x' ≅ x ≫ v) (ε : x'' ≅ x') :
    LegsComm (sqVPaste n (endSquare ε)) (whiskerLeftIso u ε ≪≫ n) (ρ_ u).hom (ρ_ v).hom := by
  simp only [LegsComm, sqVPaste, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom,
    whiskerRightIso_hom]
  bicategory

/-- A square of a composite as the pasting of the squares of its factors, turned. -/
theorem core_evalHomComp {q₀ q₁ p₁ p₂ p₃ : R} {o₀ o₁ o₂ o₃ : Q} {v₁ : q₀ ⟶ q₁} {v₂ : q₁ ⟶ p₂}
    {a : p₂ ⟶ p₃} {b : q₀ ⟶ p₁} {u₂ : p₁ ⟶ p₃} (Z₂ : (v₁ ≫ v₂) ≫ a ≅ b ≫ u₂)
    {w₁ : o₁ ⟶ o₂} {w₂ : o₂ ⟶ G.obj q₀} {d : o₁ ⟶ o₀} {u : o₀ ⟶ G.obj p₁}
    (Z₁ : (w₁ ≫ w₂) ≫ G.map b ≅ d ≫ u) {w₃ : o₂ ⟶ o₃} {w₄ : o₃ ⟶ G.obj q₁}
    (ν : w₃ ≫ w₄ ≅ w₂ ≫ G.map v₁) {W : o₁ ⟶ o₃} (μ : w₁ ≫ w₃ ≅ W)
    {E : (W ≫ w₄ ≫ G.map v₂) ≫ G.map a ≅ d ≫ u ≫ G.map u₂}
    (hE : LegsComm (sqVPaste Z₁ (G.mapSquare Z₂)) E (exchangeLeg G v₂ ν μ).hom (𝟙 _)) :
    LegsComm (whiskerLeftIso W (whiskerLeftIso w₄ (G.mapComp v₂ a) ≪≫ (α_ _ _ _).symm) ≪≫
        (E.symm ≪≫ α_ _ _ _).symm)
      (sqVPaste (Z₁.symm ≪≫ α_ _ _ _).symm
        (pasteNat ν (G.mapSquare (Z₂.symm ≪≫ α_ _ _ _).symm))) μ.inv (𝟙 _) := by
  have hE' : E.hom = (exchangeLeg G v₂ ν μ).inv ▷ G.map a ≫
      (sqVPaste Z₁ (G.mapSquare Z₂)).hom := by
    unfold LegsComm at hE
    rw [Bicategory.whiskerLeft_id, Category.comp_id] at hE
    rw [← hE, inv_hom_whiskerRight_assoc]
  have e : (Z₂.symm ≪≫ α_ _ _ _).symm = (α_ _ _ _).symm ≪≫ Z₂ := Iso.ext rfl
  rw [e, Bicategory.mapSquare_shift]
  generalize G.mapSquare Z₂ = S at hE' ⊢
  unfold LegsComm
  simp only [hE', exchangeLeg, sqVPaste, CategoryTheory.Bicategory.pasteNat, Iso.trans_hom,
    Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom, Iso.trans_inv, Iso.symm_inv,
    whiskerLeftIso_inv, whiskerRightIso_inv]
  symm
  calc
    _ = 𝟙 _ ⊗≫ (W ◁ (w₄ ◁ (G.mapComp v₂ a).hom) ≫ μ.inv ▷ (w₄ ≫ G.map v₂ ≫ G.map a)) ⊗≫
          w₁ ◁ ν.hom ▷ (G.map v₂ ≫ G.map a) ⊗≫
          w₁ ◁ w₂ ◁ ((G.mapComp v₁ v₂).inv ▷ G.map a ≫ S.hom) ⊗≫ Z₁.hom ▷ G.map u₂ ⊗≫ 𝟙 _ := by
      bicategory
    _ = 𝟙 _ ⊗≫ μ.inv ▷ (w₄ ≫ G.map (v₂ ≫ a)) ⊗≫
          w₁ ◁ ((w₃ ≫ w₄) ◁ (G.mapComp v₂ a).hom ≫ ν.hom ▷ (G.map v₂ ≫ G.map a)) ⊗≫
          w₁ ◁ w₂ ◁ ((G.mapComp v₁ v₂).inv ▷ G.map a ≫ S.hom) ⊗≫ Z₁.hom ▷ G.map u₂ ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]
      bicategory
    _ = _ := by
      rw [whisker_exchange]
      bicategory

/-- Merging with an identity and dropping it. -/
theorem core_mergeUnit {a b : Q} {X Y W : a ⟶ b} {I : b ⟶ b} (m : X ≫ I ≅ Y) (i : I ≅ 𝟙 b)
    {r : Y ⟶ X} (h : X ◁ i.inv ≫ m.hom ≫ r = (ρ_ X).hom) (μ : W ≅ X) :
    (m.inv ≫ (𝟙 X ▷ I ≫ X ◁ i.hom) ≫ (ρ_ X).hom) ≫ μ.inv ≫ μ.symm.inv = r := by
  rw [← h]
  simp

/-- Dropping identities. -/
theorem core_dropPadding {a b : Q} (X : a ⟶ b) :
    (𝟙 (X ≫ 𝟙 b) ≫ (𝟙 X ▷ 𝟙 b ≫ X ◁ 𝟙 (𝟙 b)) ≫ (ρ_ X).hom) ≫ 𝟙 X ≫ (Iso.refl X).inv =
      (ρ_ X).hom := by
  simp

end Plain

variable {C : Type u₁} [Bicategory.{w₁, v₁} C] {MC : MonoidalBicategory C}
  {M : Type u₂} [Bicategory.{w₂, v₂} M] {N : Type u₃} [Bicategory.{w₃, v₃} N]
  {P : Type u₄} [Bicategory.{w₄, v₄} P]
  {A : ModuleTwoCategory MC M} {B : ModuleTwoCategory MC N} {D : ModuleTwoCategory MC P}
  (F : ModuleTwoFunctor A B) (G : ModuleTwoFunctor B D) (x : M)

/-- The evaluation at a 1-morphism, next to an identity. -/
theorem legsComm_evalNat {c d : C} (f : c ⟶ d) :
    LegsComm (F.χNat f (𝟙 x)) (F.evalNat x f) (F.evalLeg x f).inv (𝟙 _) := by
  simp [LegsComm, evalNat]

/-- The evaluation of a composite at a 1-morphism is pasted from those of its factors. -/
theorem evalNat_comp {c d : C} (f : c ⟶ d) : (F.comp G).evalNat x f =
    pasteNat (G.evalNat (F.obj x) f) (G.toPseudofunctor.mapSquare (F.evalNat x f)) := by
  have h₁ : LegsComm (G.χNat f (F.map (𝟙 x))) (G.χNat f (𝟙 (F.obj x)))
      (D.act.map₂ (𝟙 f ×ₘ G.map₂ (F.mapId x).hom)) (G.map₂ (F.evalLeg x f).inv) :=
    χNat_natural G (𝟙 f) (F.mapId x).hom
  have h₂ := LegsComm.pasteNat ((h₁.comp (legsComm_evalNat G (F.obj x) f)).of_eq rfl
    (Category.comp_id _)) (G.toPseudofunctor.mapSquare_legsComm (legsComm_evalNat F x f))
  refine core_legsUnique (s := ((F.comp G).evalLeg x f).symm) (t := Iso.refl _)
    (legsComm_evalNat (F.comp G) x f) (h₂.of_eq ?_ ?_)
  · refine (D.act.map₂_comp _ _).symm.trans (congrArg D.act.map₂ (Prod.ext ?_ rfl))
    exact Category.comp_id _
  · exact G.map₂_id _

/-- The 1-morphisms that a composite passes, exchanged. -/
def compωLeg (c d : C) :
    (D.actHom (𝟙 c) (G.χApp d (F.obj x)) ≫ G.χApp c (B.actObj d (F.obj x))) ≫
        G.map (B.actHom (𝟙 c) (F.χApp d x) ≫ F.χApp c (A.actObj d x)) ≅
      D.actHom (𝟙 c) ((F.comp G).χApp d x) ≫ (F.comp G).χApp c (A.actObj d x) :=
  exchangeLeg G.toPseudofunctor (F.χApp c (A.actObj d x)) (G.χNat (𝟙 c) (F.χApp d x))
    (D.mergeRight c (G.χApp d (F.obj x)) (G.map (F.χApp d x)))

/-- The associativity cell of a composite is pasted from those of its factors. -/
theorem legsComm_compω (c d : C) :
    LegsComm (sqVPaste (G.ω c d (F.obj x)) (G.toPseudofunctor.mapSquare (F.ω c d x)))
      ((F.comp G).ω c d x) (𝟙 _) (F.compωLeg G x c d).hom :=
  core_compωLegs G.toPseudofunctor (F.ω c d x) (G.ω c d (F.obj x)) (G.χNat (𝟙 c) (F.χApp d x))
    (D.mergeRight c (G.χApp d (F.obj x)) (G.map (F.χApp d x)))

/-- The square of the evaluation of a composite is pasted from those of its factors. -/
theorem legsComm_evalSquare_comp (c d : C) :
    LegsComm (sqVPaste (G.evalSquare (F.obj x) c d)
        (G.toPseudofunctor.mapSquare (F.evalSquare x c d)))
      ((F.comp G).evalSquare x c d) (F.compωLeg G x c d).hom (𝟙 _) := by
  have h := (G.evalSquare_spec (F.obj x) c d).vPaste
    ((F.evalSquare_spec x c d).map G.toPseudofunctor)
  have h' := (F.comp G).evalSquare_spec x c d
  have e : (F.comp G).toPseudofunctor.mapUnitIso (A.assocUnit c d x) =
      G.toPseudofunctor.mapUnitIso (F.toPseudofunctor.mapUnitIso (A.assocUnit c d x)) :=
    Pseudofunctor.mapUnitIso_comp _ _ _
  rw [e] at h'
  exact IsInverseSquare.legs (D.isEquivalence_assocApp c d _) h h' (legsComm_compω F G x c d)

/-- **Evaluation of a composite is evaluation of its factors.** -/
def evalHomComp :
    (F.comp G).evalHom x ≫
        (assocTransformationInv (A.freeFunctor x) F G :
          (A.freeFunctor x).comp (F.comp G) ⟶ ((A.freeFunctor x).comp F).comp G) ≅
      G.evalHom (F.obj x) ≫ postTransformation (F.evalHom x) G :=
  isoMk (Pseudofunctor.StrongTrans.isoMk (fun c => ρ_ ((F.comp G).χApp c x)) fun {c d} f => by
      have e₁ := naturality_comp_eq_pasteNat ((F.comp G).evalTrans x)
        (assocTransformationInv (A.freeFunctor x) F G).trans f
      have e₂ := naturality_comp_eq_pasteNat (G.evalTrans (F.obj x))
        (postTransformation (F.evalHom x) G).trans f
      have h := SquareComm.rightUnitor_hom ((F.comp G).evalNat x f)
      exact aux2_congr (congrArg Iso.hom e₁.symm)
        (congrArg Iso.hom ((evalNat_comp F G x f).trans e₂.symm)) h)
    (isModuleModification_of_legsComm (θ := (F.comp G).evalHom x ≫
        (assocTransformationInv (A.freeFunctor x) F G :
          (A.freeFunctor x).comp (F.comp G) ⟶ ((A.freeFunctor x).comp F).comp G))
      (θ' := G.evalHom (F.obj x) ≫ postTransformation (F.evalHom x) G) _ fun c d => by
        have h₁ := legsComm_compSquare ((F.comp G).evalHom x)
          (assocTransformationInv (A.freeFunctor x) F G :
            (A.freeFunctor x).comp (F.comp G) ⟶ ((A.freeFunctor x).comp F).comp G) c d
        have h₂ := legsComm_compSquare (G.evalHom (F.obj x))
          (postTransformation (F.evalHom x) G) c d
        rw [postSquare_eq] at h₂
        have h₃ := legsComm_assocInvSquare (A.freeFunctor x) F G c d
        have h₄ := core_evalHomComp G.toPseudofunctor (F.evalSquare x c d)
          (G.evalSquare (F.obj x) c d) (G.χNat (𝟙 c) (F.χApp d x))
          (D.mergeRight c (G.χApp d (F.obj x)) (G.map (F.χApp d x)))
          (legsComm_evalSquare_comp F G x c d)
        let S := comparisonSquare ((F.comp G).evalHom x) c d
        have h₅ := (h₁.comp (((LegsComm.refl S).sqVPaste h₃).comp (legsComm_sqVPaste_endSquare S
          (assocχIso (A.freeFunctor x) F G c d)))).comp
            (h₄.comp (LegsComm.inv (D.mergeRight c _ _).symm (Iso.refl _) h₂))
        refine LegsComm.of_eq h₅ ?_ ?_
        · exact core_mergeUnit (Q := P) _ _
            (D.toActionData.mergeRight_id_right c ((F.comp G).χApp d x))
            (D.mergeRight c (G.χApp d (F.obj x)) (G.map (F.χApp d x)))
        · exact core_dropPadding (Q := P) _)

end HigherFusion.ModuleTwoFunctor

end
