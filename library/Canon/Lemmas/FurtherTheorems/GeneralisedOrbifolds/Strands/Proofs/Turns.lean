/-
Coupons of strands of `C_A` with bent legs.
-/
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Strands.Bends
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Strands.CrossedLegs
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Strands.Proofs.Trace
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Strands.StrandTurns

/-!
# Bent coupons of strands

A morphism of `C_A` between two products gives a coupon of strands. Bending legs of the morphism
with the evaluations and coevaluations of `C_A` gives the coupon whose legs are bent by the turns of
the strands.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.strandCoupon_bendTop`: first output and second input bent.
* `FurtherTheorems.GeneralisedOrbifolds.strandCoupon_bendBottom`: first input and second output bent.
* `FurtherTheorems.GeneralisedOrbifolds.strandCoupon_closeCrossed`: second input and second output
  bent, crossing each other.
-/

universe w v u

noncomputable section

namespace FurtherTheorems.GeneralisedOrbifolds

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory
open DefectTQFT DefectTQFT.SpecialOrbifoldDatum DefectTQFT.SpecialOrbifoldDatum.CrossingObject
open FieldTheoryResults.Orbifold

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsIdempotentComplete C] {θ : 𝟭 C ≅ 𝟭 C}
  {D : SpecialOrbifoldDatum k θ} {P Q P₁ Q₁ R S W W₁ : D.CrossingObject}

attribute [local instance] CrossingObject.monoidalCategory CrossingObject.braidedCategory
  rightRigidCategory

omit [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [Preadditive C]
  [MonoidalPreadditive C] [IsIdempotentComplete C] in
private theorem eq_comp_of_comp_eq {V₀ V₁ V₂ V₃ : C} {i : V₀ ≅ V₁} {u : V₁ ⟶ V₂} {p : V₂ ⟶ V₃}
    {r : V₃ ⟶ V₀} {r' : V₀ ⟶ V₃} (h : u ≫ p ≫ r = i.inv) (h' : r ≫ r' = 𝟙 V₃) :
    r' = i.hom ≫ u ≫ p := by
  calc
    _ = i.hom ≫ (u ≫ p ≫ r) ≫ r' := by rw [h, Iso.hom_inv_id_assoc]
    _ = _ := by simp [h']

variable (D) in
/-- The unit of `A` as an element of the unit of `C_A`. -/
def unitStrand : 𝟙_ C ⟶ (𝟙_ D.CrossingObject).X :=
  η[D.A]

/-- The right unitor of `C_A` backwards puts a unit beside a strand. -/
theorem rightUnitor_inv_fst (P : D.CrossingObject) : Subtype.val (ρ_ P).inv =
    (ρ_ P.X).inv ≫ P.X ◁ unitStrand D ≫ pairProj P (𝟙_ D.CrossingObject) := by
  have h : P.X ◁ unitStrand D ≫ pairProj P (𝟙_ D.CrossingObject) ≫ Subtype.val (ρ_ P).hom =
      (ρ_ P.X).hom :=
    (congrArg (P.X ◁ η[D.A] ≫ ·) (pairProj_rightUnitor P)).trans P.bimodule.actRight_one
  have h' : Subtype.val (ρ_ P).hom ≫ Subtype.val (ρ_ P).inv = 𝟙 (P ⊗ 𝟙_ D.CrossingObject).X :=
    congrArg Subtype.val (ρ_ P).hom_inv_id
  exact eq_comp_of_comp_eq (i := (ρ_ P.X).symm) h h'

/-- A morphism of `C_A` with its second input bent up. -/
theorem cup_fst {a : 𝟙_ D.CrossingObject ⟶ Q ⊗ W} {a' : 𝟙_ C ⟶ Q.X ⊗ W.X}
    (ha : unitStrand D ≫ a.1 = a' ≫ pairProj Q W) (f : P ⊗ Q ⟶ R) :
    Subtype.val ((ρ_ P).inv ≫ P ◁ a ≫ (α_ P Q W).inv ≫ f ▷ W) =
      (ρ_ P.X).inv ≫ P.X ◁ a' ≫ (α_ P.X Q.X W.X).inv ≫ (pairProj P Q ≫ f.1) ▷ W.X ≫
        pairProj R W := by
  have h1 := pairProj_whiskerLeft P a
  have h2 := pairProj_associator_inv P Q W
  have h3 := pairProj_whiskerRight f W
  rw [comp_fst, comp_fst, comp_fst, rightUnitor_inv_fst]
  simp only [Category.assoc, comp_whiskerRight]
  rw [reassoc_of% h1, ← MonoidalCategory.whiskerLeft_comp_assoc, ha,
    MonoidalCategory.whiskerLeft_comp_assoc, reassoc_of% h2, h3]

/-- A morphism of `C_A` with its first output bent down. -/
theorem cap_fst {e : W ⊗ Q ⟶ 𝟙_ D.CrossingObject} {e' : W.X ⊗ Q.X ⟶ D.A}
    (he : pairProj W Q ≫ e.1 = e') (f : P ⟶ Q ⊗ R) :
    pairProj W P ≫ Subtype.val (W ◁ f ≫ (α_ W Q R).inv ≫ e ▷ R ≫ (λ_ R).hom) =
      W.X ◁ (f.1 ≫ pairIncl Q R) ≫ (α_ W.X Q.X R.X).inv ≫ e' ▷ R.X ≫ R.bimodule.actLeft := by
  have h1 : pairProj W P ≫ Subtype.val (W ◁ f) =
      W.X ◁ (f.1 ≫ pairIncl Q R) ≫ W.X ◁ pairProj Q R ≫ pairProj W (Q ⊗ R) := by
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, Category.assoc, pairIncl_proj]
    exact (pairProj_whiskerLeft W f).trans (by erw [Category.comp_id])
  have h2 := pairProj_associator_inv W Q R
  have h3 := pairProj_whiskerRight e R
  have h4 := pairProj_leftUnitor R
  subst he
  rw [comp_fst, comp_fst, comp_fst, reassoc_of% h1, reassoc_of% h2, reassoc_of% h3]
  have h5 : pairProj W Q ▷ R.X ≫ e.1 ▷ R.X ≫ pairProj (𝟙_ D.CrossingObject) R ≫
      Subtype.val (λ_ R).hom = (pairProj W Q ≫ e.1) ▷ R.X ≫ R.bimodule.actLeft :=
    (Category.assoc _ _ _).symm.trans (congrArg₂ (· ≫ ·) (comp_whiskerRight _ _ _).symm h4)
  exact congrArg (fun z => W.X ◁ (f.1 ≫ pairIncl Q R) ≫ (α_ W.X Q.X R.X).inv ≫ z) h5

/-- The left unitor of `C_A` backwards puts a unit beside a strand. -/
theorem leftUnitor_inv_fst (P : D.CrossingObject) : Subtype.val (λ_ P).inv =
    (λ_ P.X).inv ≫ unitStrand D ▷ P.X ≫ pairProj (𝟙_ D.CrossingObject) P := by
  have h : unitStrand D ▷ P.X ≫ pairProj (𝟙_ D.CrossingObject) P ≫ Subtype.val (λ_ P).hom =
      (λ_ P.X).hom :=
    (congrArg (η[D.A] ▷ P.X ≫ ·) (pairProj_leftUnitor P)).trans P.bimodule.one_actLeft
  have h' : Subtype.val (λ_ P).hom ≫ Subtype.val (λ_ P).inv = 𝟙 (𝟙_ D.CrossingObject ⊗ P).X :=
    congrArg Subtype.val (λ_ P).hom_inv_id
  exact eq_comp_of_comp_eq (i := (λ_ P.X).symm) h h'

/-- A morphism of `C_A` with its first input bent up. -/
theorem cupRight_fst {a : 𝟙_ D.CrossingObject ⟶ W ⊗ P} {a' : 𝟙_ C ⟶ W.X ⊗ P.X}
    (ha : unitStrand D ≫ a.1 = a' ≫ pairProj W P) (f : P ⊗ Q ⟶ R) :
    Subtype.val ((λ_ Q).inv ≫ a ▷ Q ≫ (α_ W P Q).hom ≫ W ◁ f) =
      (λ_ Q.X).inv ≫ a' ▷ Q.X ≫ (α_ W.X P.X Q.X).hom ≫ W.X ◁ (pairProj P Q ≫ f.1) ≫
        pairProj W R := by
  have h1 := pairProj_whiskerRight a Q
  have h2 := pairProj_associator W P Q
  have h3 := pairProj_whiskerLeft W f
  rw [comp_fst, comp_fst, comp_fst, leftUnitor_inv_fst]
  simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp]
  rw [reassoc_of% h1, ← comp_whiskerRight_assoc, ha, comp_whiskerRight_assoc, reassoc_of% h2, h3]

/-- A morphism of `C_A` with its second output bent down. -/
theorem capRight_fst {e : Q ⊗ W ⟶ 𝟙_ D.CrossingObject} {e' : Q.X ⊗ W.X ⟶ D.A}
    (he : pairProj Q W ≫ e.1 = e') (f : P ⟶ R ⊗ Q) :
    pairProj P W ≫ Subtype.val (f ▷ W ≫ (α_ R Q W).hom ≫ R ◁ e ≫ (ρ_ R).hom) =
      (f.1 ≫ pairIncl R Q) ▷ W.X ≫ (α_ R.X Q.X W.X).hom ≫ R.X ◁ e' ≫ R.bimodule.actRight := by
  have h1 : pairProj P W ≫ Subtype.val (f ▷ W) =
      (f.1 ≫ pairIncl R Q) ▷ W.X ≫ pairProj R Q ▷ W.X ≫ pairProj (R ⊗ Q) W := by
    rw [← comp_whiskerRight_assoc, Category.assoc, pairIncl_proj]
    exact (pairProj_whiskerRight f W).trans (by erw [Category.comp_id])
  have h2 := pairProj_associator R Q W
  have h3 := pairProj_whiskerLeft R e
  have h4 := pairProj_rightUnitor R
  subst he
  rw [comp_fst, comp_fst, comp_fst, reassoc_of% h1, reassoc_of% h2, reassoc_of% h3]
  have h5 : R.X ◁ pairProj Q W ≫ R.X ◁ e.1 ≫ pairProj R (𝟙_ D.CrossingObject) ≫
      Subtype.val (ρ_ R).hom = R.X ◁ (pairProj Q W ≫ e.1) ≫ R.bimodule.actRight :=
    (Category.assoc _ _ _).symm.trans
      (congrArg₂ (· ≫ ·) (MonoidalCategory.whiskerLeft_comp _ _ _).symm h4)
  exact congrArg (fun z => (f.1 ≫ pairIncl R Q) ▷ W.X ≫ (α_ R.X Q.X W.X).hom ≫ z) h5

section Weights

omit [IsIdempotentComplete C]

variable (P Q)

/-- The second cap acting on another strand. -/
theorem capRight_actRight : P.X ◁ Q.capRight ≫ P.bimodule.actRight =
    (α_ _ _ _).inv ≫ (P.X ◁ Q.rightWeight.hom ≫
      contraction P.bimodule.actRight Q.bimodule.actLeft ≫ P.rightWeight.inv ▷ Q.X) ▷
        (Q.Xᘁ : C) ≫ (α_ _ _ _).hom ≫ P.X ◁ evaluationTwisted θ Q.X ≫ (ρ_ P.X).hom := by
  have h1 : P.X ◁ D.psi.inv ≫ P.bimodule.actRight = P.bimodule.actRight ≫ P.rightWeight.inv :=
    (actRight_comp_actRightBy P.bimodule.actRight_mul D.isCentralEnd_psi_inv).symm
  have h2 : Q.capRight = (Q.rightWeight.hom ≫ coLeft Q.bimodule.actLeft) ▷ (Q.Xᘁ : C) ≫
      (α_ _ _ _).hom ≫ D.A ◁ evaluationTwisted θ Q.X ≫ (ρ_ D.A).hom ≫ D.psi.inv := by
    unfold capRight coLeft
    generalize η[D.A] ≫ Δ[D.A] = c
    change _ = (actRightBy Q.bimodule.actRight D.psi.hom ≫ _) ▷ _ ≫ _
    generalize actRightBy Q.bimodule.actRight D.psi.hom = p
    symm
    calc
      _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ p ≫ c ▷ Q.X) ▷ (Q.Xᘁ : C) ⊗≫
          D.A ◁ Q.bimodule.actLeft ▷ (Q.Xᘁ : C) ⊗≫ D.A ◁ evaluationTwisted θ Q.X ⊗≫
            D.psi.inv := by monoidal
      _ = _ := by rw [whisker_exchange]; monoidal
  rw [h2, ← coLeft_contraction]
  generalize evaluationTwisted θ Q.X = e
  calc
    _ = 𝟙 _ ⊗≫ P.X ◁ (Q.rightWeight.hom ≫ coLeft Q.bimodule.actLeft) ▷ (Q.Xᘁ : C) ⊗≫
        (P.X ⊗ D.A) ◁ e ⊗≫ P.X ◁ D.psi.inv ≫ P.bimodule.actRight := by monoidal
    _ = 𝟙 _ ⊗≫ P.X ◁ (Q.rightWeight.hom ≫ coLeft Q.bimodule.actLeft) ▷ (Q.Xᘁ : C) ⊗≫
        ((P.X ⊗ D.A) ◁ e ≫ (P.bimodule.actRight ≫ P.rightWeight.inv) ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by
      rw [h1]; monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

variable {P Q}

/-- After the contraction `ψ⁻¹` acts alike from the right and from the left. -/
theorem comp_rightWeight_inv {V : C} {h : V ⟶ P.X ⊗ Q.X}
    (hh : h ≫ contraction P.bimodule.actRight Q.bimodule.actLeft = h) :
    h ≫ P.rightWeight.inv ▷ Q.X = h ≫ P.X ◁ Q.leftWeight.inv := by
  have e := contraction_actRightBy P.bimodule.actRight_mul Q.bimodule.mul_actLeft
    D.isCentralEnd_psi_inv
  rw [← hh, Category.assoc, Category.assoc]
  exact congrArg (h ≫ ·) e

/-- The cap of a strand beside another, after the contraction between them. -/
theorem whiskerLeft_capLeft {V : C} {h : V ⟶ P.X ⊗ Q.X}
    (hh : h ≫ contraction P.bimodule.actRight Q.bimodule.actLeft = h) :
    (P.Xᘁ : C) ◁ h ≫ (α_ _ _ _).inv ≫ P.capLeft ▷ Q.X ≫ Q.bimodule.actLeft =
      (P.Xᘁ : C) ◁ h ≫ (α_ _ _ _).inv ≫ strandCap P ▷ Q.X ≫ (λ_ Q.X).hom := by
  have h1 : P.leftWeight.hom ▷ Q.X ≫ contraction P.bimodule.actRight Q.bimodule.actLeft =
      contraction P.bimodule.actRight Q.bimodule.actLeft ≫ P.leftWeight.hom ▷ Q.X :=
    whiskerRight_comp_contraction D (actLeftBy_actRight P.bimodule.actLeft_actRight _)
  rw [capLeft_actLeft, Iso.inv_hom_id_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
    reassoc_of% h1, reassoc_of% hh, ← whisker_exchange, ← reassoc_of% comp_rightWeight_inv hh,
    strandCap]
  simp

/-- The second cap of a strand beside another, after the contraction between them. -/
theorem whiskerRight_capRight {V : C} {h : V ⟶ P.X ⊗ Q.X}
    (hh : h ≫ contraction P.bimodule.actRight Q.bimodule.actLeft = h) :
    h ▷ (Q.Xᘁ : C) ≫ (α_ _ _ _).hom ≫ P.X ◁ Q.capRight ≫ P.bimodule.actRight =
      h ▷ (Q.Xᘁ : C) ≫ (α_ _ _ _).hom ≫ P.X ◁ strandCapRight Q ≫ (ρ_ P.X).hom := by
  have h1 : P.X ◁ Q.rightWeight.hom ≫ contraction P.bimodule.actRight Q.bimodule.actLeft =
      contraction P.bimodule.actRight Q.bimodule.actLeft ≫ P.X ◁ Q.rightWeight.hom :=
    whiskerLeft_comp_contraction D (actRightBy_actLeft Q.bimodule.actLeft_actRight _)
  rw [capRight_actRight, Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc, reassoc_of% h1,
    reassoc_of% hh, whisker_exchange, reassoc_of% comp_rightWeight_inv hh, strandCapRight]
  simp

omit [BraidedCategory C] [Preadditive C] [MonoidalPreadditive C] in
/-- The coevaluation takes a map out of a strand to the bent one. -/
theorem coevaluation_bendOutput {X B : C} (g : X ⟶ X ⊗ B) :
    η_ X (Xᘁ : C) ≫ X ◁ bendOutput g = η_ X (Xᘁ : C) ≫ g ▷ (Xᘁ : C) ≫ (α_ X B (Xᘁ : C)).hom := by
  unfold bendOutput
  calc
    _ = 𝟙 _ ⊗≫ (η_ X (Xᘁ : C) ▷ 𝟙_ C ≫ (X ⊗ (Xᘁ : C)) ◁ η_ X (Xᘁ : C)) ⊗≫
        (X ⊗ (Xᘁ : C)) ◁ g ▷ (Xᘁ : C) ⊗≫ X ◁ ε_ X (Xᘁ : C) ▷ (B ⊗ (Xᘁ : C)) ⊗≫ 𝟙 _ := by
      monoidal
    _ = 𝟙 _ ⊗≫ η_ X (Xᘁ : C) ⊗≫ (η_ X (Xᘁ : C) ▷ X ≫ (X ⊗ (Xᘁ : C)) ◁ g) ▷ (Xᘁ : C) ⊗≫
        X ◁ ε_ X (Xᘁ : C) ▷ (B ⊗ (Xᘁ : C)) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ η_ X (Xᘁ : C) ⊗≫ g ▷ (Xᘁ : C) ⊗≫
        (η_ X (Xᘁ : C) ▷ X ⊗≫ X ◁ ε_ X (Xᘁ : C)) ▷ (B ⊗ (Xᘁ : C)) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by rw [ExactPairing.evaluation_coevaluation'']; monoidal

variable (P)

/-- The cup of a strand absorbs the contraction between its two legs. -/
theorem strandCup_contraction :
    strandCup P ≫ contraction P.bimodule.actRight P.dualObject.bimodule.actLeft = strandCup P := by
  have h2 : η_ P.X (P.Xᘁ : C) ≫
      contraction P.bimodule.actRight (dualActRight θ P.bimodule.actRight) =
        η_ P.X (P.Xᘁ : C) := by
    rw [← coLeft_contraction, ← bendOutput_coRight D.isRibbon D.symmetric,
      reassoc_of% coevaluation_bendOutput, Iso.hom_inv_id_assoc, ← comp_whiskerRight,
      coRight_act D.comul_mul P.bimodule.actRight_one P.bimodule.actRight_mul]
    simp
  have h3 : P.leftWeight.inv ▷ (P.Xᘁ : C) ≫
      contraction P.bimodule.actRight (dualActRight θ P.bimodule.actRight) =
        contraction P.bimodule.actRight (dualActRight θ P.bimodule.actRight) ≫
          P.leftWeight.inv ▷ (P.Xᘁ : C) :=
    whiskerRight_comp_contraction D (actLeftBy_actRight P.bimodule.actLeft_actRight _)
  have h4 : P.rightWeight.hom ▷ (P.Xᘁ : C) ≫
      contraction P.bimodule.actRight (dualActRight θ P.bimodule.actRight) =
        contraction P.bimodule.actRight (dualActRight θ P.bimodule.actRight) ≫
          P.rightWeight.hom ▷ (P.Xᘁ : C) :=
    whiskerRight_comp_contraction D
      (whiskerRight_actRightBy P.bimodule.actRight_mul D.psi_mul_left D.psi_mul_right)
  change strandCup P ≫ contraction P.bimodule.actRight (dualActRight θ P.bimodule.actRight) = _
  rw [strandCup, comp_whiskerRight, Category.assoc, Category.assoc, h4, reassoc_of% h3,
    reassoc_of% h2]

/-- The second cup of a strand absorbs the contraction between its two legs. -/
theorem strandCupRight_contraction :
    strandCupRight P ≫ contraction P.dualObject.bimodule.actRight P.bimodule.actLeft =
      strandCupRight P := by
  have h1 : strandCupRight P = strandCup P.dualObject ≫
      (P.Xᘁ : C) ◁ Subtype.val (doubleDualIso P).inv := by
    refine (one_cupRight P).symm.trans ?_
    rw [← cupLeft_doubleDual_inv P]
    refine (Category.assoc _ _ _).symm.trans ?_
    exact congrArg (· ≫ (P.Xᘁ : C) ◁ Subtype.val (doubleDualIso P).inv)
      (one_cupLeft (X := P.dualObject))
  have h2 := contraction_natural (f := 𝟙 P.dualObject.X) (r := P.dualObject.bimodule.actRight)
    (r' := P.dualObject.bimodule.actRight) (by simp) (doubleDualIso P).inv.2.1
  rw [id_tensorHom] at h2
  rw [h1]
  refine (Category.assoc _ _ _).trans ((congrArg (strandCup P.dualObject ≫ ·) h2).trans ?_)
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ (P.Xᘁ : C) ◁ Subtype.val (doubleDualIso P).inv)
      (strandCup_contraction P.dualObject))

end Weights

/-- The inclusion of a product absorbs the contraction. -/
theorem pairIncl_contraction (P Q : D.CrossingObject) :
    pairIncl P Q ≫ contraction P.bimodule.actRight Q.bimodule.actLeft = pairIncl P Q := by
  rw [← pairProj_incl, pairIncl_proj_assoc]

/-- **The first output of a morphism of `C_A` bent down.** -/
theorem bendFirstOutput_fst (f : S ⟶ P ⊗ Q) :
    pairProj (Pᘁ : D.CrossingObject) S ≫ Subtype.val ((Pᘁ : D.CrossingObject) ◁ f ≫
        (α_ (Pᘁ : D.CrossingObject) P Q).inv ≫ ε_ P (Pᘁ : D.CrossingObject) ▷ Q ≫ (λ_ Q).hom) =
      (P.Xᘁ : C) ◁ (f.1 ≫ pairIncl P Q) ≫ (α_ (P.Xᘁ : C) P.X Q.X).inv ≫ strandCap P ▷ Q.X ≫
        (λ_ Q.X).hom := by
  refine (cap_fst (map_evaluation P) f).trans (whiskerLeft_capLeft ?_)
  rw [Category.assoc, pairIncl_contraction]

/-- **The second output of a morphism of `C_A` bent down.** -/
theorem bendSecondOutput_fst (f : S ⟶ P ⊗ Q) :
    pairProj S (Qᘁ : D.CrossingObject) ≫ Subtype.val (f ▷ (Qᘁ : D.CrossingObject) ≫
        (α_ P Q (Qᘁ : D.CrossingObject)).hom ≫ P ◁ evaluationTwisted (orbifoldTwist D) Q ≫
          (ρ_ P).hom) =
      (f.1 ≫ pairIncl P Q) ▷ (Q.Xᘁ : C) ≫ (α_ P.X Q.X (Q.Xᘁ : C)).hom ≫ P.X ◁ strandCapRight Q ≫
        (ρ_ P.X).hom := by
  refine (capRight_fst (pairProj_evaluationTwisted Q) f).trans (whiskerRight_capRight ?_)
  rw [Category.assoc, pairIncl_contraction]

/-- A morphism of `C_A` with its second input bent up by a cup that absorbs the contraction. -/
theorem cup_fst_incl {a : 𝟙_ D.CrossingObject ⟶ Q ⊗ W} {a' : 𝟙_ C ⟶ Q.X ⊗ W.X}
    (ha : unitStrand D ≫ a.1 = a' ≫ pairProj Q W)
    (ha' : a' ≫ contraction Q.bimodule.actRight W.bimodule.actLeft = a') (f : P ⊗ Q ⟶ R) :
    Subtype.val ((ρ_ P).inv ≫ P ◁ a ≫ (α_ P Q W).inv ≫ f ▷ W) ≫ pairIncl R W =
      (ρ_ P.X).inv ≫ P.X ◁ a' ≫ (α_ P.X Q.X W.X).inv ≫ (pairProj P Q ≫ f.1) ▷ W.X := by
  have h1 : (pairProj P Q ≫ f.1) ▷ D.A ≫ R.bimodule.actRight =
      actSecondRight Q.bimodule.actRight P.X ≫ pairProj P Q ≫ f.1 := by
    rw [comp_whiskerRight, Category.assoc, f.2.2.1]
    exact pairProj_right_assoc _ _ _
  have h2 := contraction_natural (g := 𝟙 W.X) (l := W.bimodule.actLeft) (l' := W.bimodule.actLeft)
    h1 (by simp)
  rw [tensorHom_id, contraction_actSecondRight] at h2
  rw [cup_fst ha]
  simp only [Category.assoc]
  rw [pairProj_incl, h2]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, ha']

/-- A morphism of `C_A` with its first input bent up by a cup that absorbs the contraction. -/
theorem cupRight_fst_incl {a : 𝟙_ D.CrossingObject ⟶ W ⊗ P} {a' : 𝟙_ C ⟶ W.X ⊗ P.X}
    (ha : unitStrand D ≫ a.1 = a' ≫ pairProj W P)
    (ha' : a' ≫ contraction W.bimodule.actRight P.bimodule.actLeft = a') (f : P ⊗ Q ⟶ R) :
    Subtype.val ((λ_ Q).inv ≫ a ▷ Q ≫ (α_ W P Q).hom ≫ W ◁ f) ≫ pairIncl W R =
      (λ_ Q.X).inv ≫ a' ▷ Q.X ≫ (α_ W.X P.X Q.X).hom ≫ W.X ◁ (pairProj P Q ≫ f.1) := by
  have h1 : D.A ◁ (pairProj P Q ≫ f.1) ≫ R.bimodule.actLeft =
      actFirstLeft P.bimodule.actLeft Q.X ≫ pairProj P Q ≫ f.1 := by
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, f.2.1]
    exact pairProj_left_assoc _ _ _
  have h2 := contraction_natural (f := 𝟙 W.X) (r := W.bimodule.actRight)
    (r' := W.bimodule.actRight) (by simp) h1
  rw [id_tensorHom, contraction_actFirstLeft] at h2
  rw [cupRight_fst ha]
  simp only [Category.assoc]
  rw [pairProj_incl, h2]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← comp_whiskerRight_assoc, ha']

/-- **The second input of a morphism of `C_A` bent up.** -/
theorem bendSecondInput_fst (f : S ⊗ Q ⟶ R) :
    Subtype.val ((ρ_ S).inv ≫ S ◁ η_ Q (Qᘁ : D.CrossingObject) ≫
        (α_ S Q (Qᘁ : D.CrossingObject)).inv ≫ f ▷ (Qᘁ : D.CrossingObject)) ≫
          pairIncl R (Qᘁ : D.CrossingObject) =
      (ρ_ S.X).inv ≫ S.X ◁ strandCup Q ≫ (α_ S.X Q.X (Q.Xᘁ : C)).inv ≫
        (pairProj S Q ≫ f.1) ▷ (Q.Xᘁ : C) :=
  cup_fst_incl ((congrArg (η[D.A] ≫ ·) (map_coevaluation Q)).trans
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ pairProj Q Q.dualObject) one_cupLeft)))
      (strandCup_contraction Q) f

/-- **The first input of a morphism of `C_A` bent up.** -/
theorem bendFirstInput_fst [IsAlgClosed k] [TensorCat.IsFusion k C] (hD : D.IsSimple)
    (f : P ⊗ S ⟶ R) :
    Subtype.val ((λ_ S).inv ≫ TensorCat.coevaluationTwisted (orbifoldTwist D) P ▷ S ≫
        (α_ (Pᘁ : D.CrossingObject) P S).hom ≫ (Pᘁ : D.CrossingObject) ◁ f) ≫
          pairIncl (Pᘁ : D.CrossingObject) R =
      (λ_ S.X).inv ≫ strandCupRight P ▷ S.X ≫ (α_ (P.Xᘁ : C) P.X S.X).hom ≫
        (P.Xᘁ : C) ◁ (pairProj P S ≫ f.1) :=
  cupRight_fst_incl ((congrArg (η[D.A] ≫ ·) (coevaluationTwisted_fst hD P)).trans
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ pairProj P.dualObject P) (one_cupRight P))))
      (strandCupRight_contraction P) f

section Bend

omit [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [MonoidalPreadditive C]
  [IsIdempotentComplete C]

variable {V V' V₁ V₁' U U' U₁ U₁' : C}

/-- Both bends of `bendTop` apart. -/
theorem bendTop_eq (e : V₁' ⊗ V₁ ⟶ 𝟙_ C) (c : 𝟙_ C ⟶ U ⊗ U') (f : V ⊗ U ⟶ V₁ ⊗ U₁) :
    bendTop e c f = (ρ_ (V₁' ⊗ V)).inv ≫ (V₁' ⊗ V) ◁ c ≫ (α_ (V₁' ⊗ V) U U').inv ≫
      ((α_ V₁' V U).hom ≫ V₁' ◁ f ≫ (α_ V₁' V₁ U₁).inv ≫ e ▷ U₁ ≫ (λ_ U₁).hom) ▷ U' := by
  rw [bendTop]
  monoidal

/-- Both bends of `bendBottom` apart. -/
theorem bendBottom_eq (e : U₁ ⊗ U₁' ⟶ 𝟙_ C) (c : 𝟙_ C ⟶ V' ⊗ V) (f : V ⊗ U ⟶ V₁ ⊗ U₁) :
    bendBottom e c f = (λ_ (U ⊗ U₁')).inv ≫ c ▷ (U ⊗ U₁') ≫ (α_ V' V (U ⊗ U₁')).hom ≫
      V' ◁ ((α_ V U U₁').inv ≫ f ▷ U₁' ≫ (α_ V₁ U₁ U₁').hom ≫ V₁ ◁ e ≫ (ρ_ V₁).hom) := by
  rw [bendBottom]
  monoidal

/-- Both bends of `closeCrossed` apart. -/
theorem closeCrossed_eq (x : U' ⊗ U₁' ⟶ U₁' ⊗ U') (e : U₁ ⊗ U₁' ⟶ 𝟙_ C) (c : 𝟙_ C ⟶ U ⊗ U')
    (f : V ⊗ U ⟶ V₁ ⊗ U₁) : closeCrossed x e c f =
      V ◁ ((λ_ U₁').inv ≫ c ▷ U₁' ≫ (α_ U U' U₁').hom ≫ U ◁ x ≫ (α_ U U₁' U').inv) ≫
        (α_ V (U ⊗ U₁') U').inv ≫
          ((α_ V U U₁').inv ≫ f ▷ U₁' ≫ (α_ V₁ U₁ U₁').hom ≫ V₁ ◁ e ≫ (ρ_ V₁).hom) ▷ U' := by
  rw [closeCrossed]
  calc
    _ = 𝟙 _ ⊗≫ V ◁ c ▷ U₁' ⊗≫ (V ⊗ U) ◁ x ⊗≫ f ▷ (U₁' ⊗ U') ⊗≫ V₁ ◁ e ▷ U' ⊗≫ 𝟙 _ := rfl
    _ = _ := by monoidal

/-- A map before a second input that is bent up. -/
theorem comp_bendSecondInput (p : V ⟶ V₁) (c : 𝟙_ C ⟶ U ⊗ U') (f : V₁ ⊗ U ⟶ U₁) :
    p ≫ (ρ_ V₁).inv ≫ V₁ ◁ c ≫ (α_ V₁ U U').inv ≫ f ▷ U' =
      (ρ_ V).inv ≫ V ◁ c ≫ (α_ V U U').inv ≫ (p ▷ U ≫ f) ▷ U' := by
  rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc,
    associator_inv_naturality_left_assoc, comp_whiskerRight]

/-- A map before a first input that is bent up. -/
theorem comp_bendFirstInput (p : U ⟶ U₁) (c : 𝟙_ C ⟶ V' ⊗ V) (f : V ⊗ U₁ ⟶ V₁) :
    p ≫ (λ_ U₁).inv ≫ c ▷ U₁ ≫ (α_ V' V U₁).hom ≫ V' ◁ f =
      (λ_ U).inv ≫ c ▷ U ≫ (α_ V' V U).hom ≫ V' ◁ (V ◁ p ≫ f) := by
  rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc,
    associator_naturality_right_assoc, MonoidalCategory.whiskerLeft_comp]

end Bend

/-- The first output of a coupon of `C_A` bent down, beside another strand. -/
theorem pairProj_bendFirstOutput (f : P ⊗ Q ⟶ P₁ ⊗ Q₁) :
    pairProj (P₁ᘁ : D.CrossingObject) P ▷ Q.X ≫ pairProj ((P₁ᘁ : D.CrossingObject) ⊗ P) Q ≫
        Subtype.val ((α_ (P₁ᘁ : D.CrossingObject) P Q).hom ≫ (P₁ᘁ : D.CrossingObject) ◁ f ≫
          (α_ (P₁ᘁ : D.CrossingObject) P₁ Q₁).inv ≫ ε_ P₁ (P₁ᘁ : D.CrossingObject) ▷ Q₁ ≫
            (λ_ Q₁).hom) =
      (α_ (P₁.Xᘁ : C) P.X Q.X).hom ≫ (P₁.Xᘁ : C) ◁ strandCoupon f ≫
        (α_ (P₁.Xᘁ : C) P₁.X Q₁.X).inv ≫ strandCap P₁ ▷ Q₁.X ≫ (λ_ Q₁.X).hom := by
  have h1 := pairProj_associator (P₁ᘁ : D.CrossingObject) P Q
  rw [comp_fst, reassoc_of% h1, bendFirstOutput_fst f]
  simp only [strandCoupon, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rfl

/-- **A coupon of `C_A` with its first output bent down and its second input bent up.** -/
theorem strandCoupon_bendTop (f : P ⊗ Q ⟶ P₁ ⊗ Q₁) :
    strandCoupon (bendTop (ε_ P₁ (P₁ᘁ : D.CrossingObject)) (η_ Q (Qᘁ : D.CrossingObject)) f) =
      bendTop (strandCap P₁) (strandCup Q) (strandCoupon f) := by
  rw [bendTop_eq, bendTop_eq, ← pairProj_bendFirstOutput f]
  refine (congrArg (pairProj (P₁ᘁ : D.CrossingObject) P ≫ ·) (bendSecondInput_fst _)).trans ?_
  exact comp_bendSecondInput _ _ _

/-- The second output of a coupon of `C_A` bent down, beside another strand. -/
theorem pairProj_bendSecondOutput (f : P ⊗ Q ⟶ P₁ ⊗ Q₁) :
    P.X ◁ pairProj Q (Q₁ᘁ : D.CrossingObject) ≫ pairProj P (Q ⊗ (Q₁ᘁ : D.CrossingObject)) ≫
        Subtype.val ((α_ P Q (Q₁ᘁ : D.CrossingObject)).inv ≫ f ▷ (Q₁ᘁ : D.CrossingObject) ≫
          (α_ P₁ Q₁ (Q₁ᘁ : D.CrossingObject)).hom ≫
            P₁ ◁ evaluationTwisted (orbifoldTwist D) Q₁ ≫ (ρ_ P₁).hom) =
      (α_ P.X Q.X (Q₁.Xᘁ : C)).inv ≫ strandCoupon f ▷ (Q₁.Xᘁ : C) ≫
        (α_ P₁.X Q₁.X (Q₁.Xᘁ : C)).hom ≫ P₁.X ◁ strandCapRight Q₁ ≫ (ρ_ P₁.X).hom := by
  have h1 := pairProj_associator_inv P Q (Q₁ᘁ : D.CrossingObject)
  rw [comp_fst, reassoc_of% h1, bendSecondOutput_fst f]
  simp only [strandCoupon, comp_whiskerRight, Category.assoc]
  rfl

/-- **A coupon of `C_A` with its first input bent up and its second output bent down.** -/
theorem strandCoupon_bendBottom [IsAlgClosed k] [TensorCat.IsFusion k C] (hD : D.IsSimple)
    (f : P ⊗ Q ⟶ P₁ ⊗ Q₁) :
    strandCoupon (bendBottom (evaluationTwisted (orbifoldTwist D) Q₁)
        (TensorCat.coevaluationTwisted (orbifoldTwist D) P) f) =
      bendBottom (strandCapRight Q₁) (strandCupRight P) (strandCoupon f) := by
  rw [bendBottom_eq, bendBottom_eq, ← pairProj_bendSecondOutput f]
  refine (congrArg (pairProj Q (Q₁ᘁ : D.CrossingObject) ≫ ·) (bendFirstInput_fst hD _)).trans ?_
  exact comp_bendFirstInput _ _ _

/-- A turn of `C_A` beside a strand, the second leg crossing it. -/
theorem crossedCup_fst {c : 𝟙_ D.CrossingObject ⟶ Q ⊗ W} {c' : 𝟙_ C ⟶ Q.X ⊗ W.X}
    (hc : unitStrand D ≫ c.1 = c' ≫ pairProj Q W) (x : W ⊗ W₁ ⟶ W₁ ⊗ W) :
    Subtype.val ((λ_ W₁).inv ≫ c ▷ W₁ ≫ (α_ Q W W₁).hom ≫ Q ◁ x ≫ (α_ Q W₁ W).inv) =
      ((λ_ W₁.X).inv ≫ c' ▷ W₁.X ≫ (α_ Q.X W.X W₁.X).hom ≫ Q.X ◁ strandCoupon x ≫
        (α_ Q.X W₁.X W.X).inv) ≫ pairProj Q W₁ ▷ W.X ≫ pairProj (Q ⊗ W₁) W := by
  have h1 := cupRight_fst hc x
  have h2 := pairProj_associator_inv Q W₁ W
  have h3 : pairProj W W₁ ≫ x.1 = strandCoupon x ≫ pairProj W₁ W := by
    simp only [strandCoupon, Category.assoc, pairIncl_proj]
    exact congrArg (pairProj W W₁ ≫ ·) (Category.comp_id _).symm
  rw [h3, MonoidalCategory.whiskerLeft_comp_assoc] at h1
  have h4 : (λ_ W₁).inv ≫ c ▷ W₁ ≫ (α_ Q W W₁).hom ≫ Q ◁ x ≫ (α_ Q W₁ W).inv =
      ((λ_ W₁).inv ≫ c ▷ W₁ ≫ (α_ Q W W₁).hom ≫ Q ◁ x) ≫ (α_ Q W₁ W).inv := by simp
  rw [h4, comp_fst, h1]
  simp only [Category.assoc]
  rw [h2]

/-- A coupon of `C_A` whose second input is closed by a turn that crosses another strand. -/
theorem strandCoupon_crossedCup {c : 𝟙_ D.CrossingObject ⟶ Q ⊗ W} {c' : 𝟙_ C ⟶ Q.X ⊗ W.X}
    (hc : unitStrand D ≫ c.1 = c' ≫ pairProj Q W) (x : W ⊗ W₁ ⟶ W₁ ⊗ W)
    (f : P ⊗ (Q ⊗ W₁) ⟶ P₁) :
    strandCoupon (P ◁ ((λ_ W₁).inv ≫ c ▷ W₁ ≫ (α_ Q W W₁).hom ≫ Q ◁ x ≫ (α_ Q W₁ W).inv) ≫
        (α_ P (Q ⊗ W₁) W).inv ≫ f ▷ W) =
      P.X ◁ ((λ_ W₁.X).inv ≫ c' ▷ W₁.X ≫ (α_ Q.X W.X W₁.X).hom ≫ Q.X ◁ strandCoupon x ≫
        (α_ Q.X W₁.X W.X).inv) ≫ (α_ P.X (Q.X ⊗ W₁.X) W.X).inv ≫
          (P.X ◁ pairProj Q W₁ ≫ pairProj P (Q ⊗ W₁) ≫ f.1) ▷ W.X := by
  have h1 : (P.X ◁ pairProj Q W₁ ≫ pairProj P (Q ⊗ W₁) ≫ f.1) ▷ D.A ≫ P₁.bimodule.actRight =
      actSecondRight (actSecondRight W₁.bimodule.actRight Q.X) P.X ≫
        P.X ◁ pairProj Q W₁ ≫ pairProj P (Q ⊗ W₁) ≫ f.1 := by
    have k1 : pairProj P (Q ⊗ W₁) ▷ D.A ≫ (P ⊗ (Q ⊗ W₁)).bimodule.actRight =
        actSecondRight (Q ⊗ W₁).bimodule.actRight P.X ≫ pairProj P (Q ⊗ W₁) := pairProj_right _ _
    have k2 : (P.X ◁ pairProj Q W₁) ▷ D.A ≫ actSecondRight (Q ⊗ W₁).bimodule.actRight P.X =
        actSecondRight (actSecondRight W₁.bimodule.actRight Q.X) P.X ≫ P.X ◁ pairProj Q W₁ :=
      actSecondRight_natural_snd (pairProj_right Q W₁) P.X
    simp only [comp_whiskerRight, Category.assoc]
    rw [f.2.2.1, reassoc_of% k1, reassoc_of% k2]
  have h2 := contraction_natural (g := 𝟙 W.X) (l := W.bimodule.actLeft) (l' := W.bimodule.actLeft)
    h1 (by simp)
  rw [tensorHom_id, contraction_actSecondRight, contraction_actSecondRight] at h2
  have h3 := pairProj_whiskerLeft P ((λ_ W₁).inv ≫ c ▷ W₁ ≫ (α_ Q W W₁).hom ≫ Q ◁ x ≫
    (α_ Q W₁ W).inv)
  rw [crossedCup_fst hc x] at h3
  have h4 := pairProj_associator_inv P (Q ⊗ W₁) W
  have h5 := pairProj_whiskerRight f W
  rw [strandCoupon, comp_fst, comp_fst]
  simp only [Category.assoc]
  rw [reassoc_of% h3]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  have h6 : P.X ◁ pairProj Q W₁ ▷ W.X ≫ (α_ P.X (Q ⊗ W₁).X W.X).inv =
      (α_ P.X (Q.X ⊗ W₁.X) W.X).inv ≫ (P.X ◁ pairProj Q W₁) ▷ W.X :=
    associator_inv_naturality_middle _ _ _
  simp only [comp_whiskerRight, Category.assoc] at h2
  rw [reassoc_of% h4, reassoc_of% h5, pairProj_incl, reassoc_of% h6, h2]
  have h7 : P.X ◁ Q.X ◁ strandCoupon x ≫
      P.X ◁ Q.X ◁ contraction W₁.bimodule.actRight W.bimodule.actLeft =
        P.X ◁ Q.X ◁ strandCoupon x := by
    rw [← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp,
      strandCoupon_contraction]
  simp only [MonoidalCategory.whiskerLeft_comp, comp_whiskerRight, Category.assoc,
    Iso.inv_hom_id_assoc, whiskerLeft_inv_hom_assoc, reassoc_of% h7]

/-- **A coupon of `C_A` whose second legs are closed by turns that cross.** -/
theorem strandCoupon_closeCrossed (f : P ⊗ Q ⟶ P₁ ⊗ Q₁)
    (x : (Qᘁ : D.CrossingObject) ⊗ (Q₁ᘁ : D.CrossingObject) ⟶
      (Q₁ᘁ : D.CrossingObject) ⊗ (Qᘁ : D.CrossingObject)) :
    strandCoupon (closeCrossed x (evaluationTwisted (orbifoldTwist D) Q₁)
        (η_ Q (Qᘁ : D.CrossingObject)) f) =
      closeCrossed (Q' := (Q.Xᘁ : C)) (Q₁' := (Q₁.Xᘁ : C)) (strandCoupon x) (strandCapRight Q₁)
        (strandCup Q) (strandCoupon f) := by
  refine Eq.trans ?_ (closeCrossed_eq (U' := (Q.Xᘁ : C)) (U₁' := (Q₁.Xᘁ : C)) _ _ _ _).symm
  rw [closeCrossed_eq, ← pairProj_bendSecondOutput f]
  exact strandCoupon_crossedCup ((congrArg (η[D.A] ≫ ·) (map_coevaluation Q)).trans
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ pairProj Q Q.dualObject) one_cupLeft))) x _

end FurtherTheorems.GeneralisedOrbifolds

end
