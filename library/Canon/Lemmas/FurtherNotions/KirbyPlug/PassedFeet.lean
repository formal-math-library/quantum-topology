/-
Morphisms with feet of 1-handles pass over the handles.
-/
import Canon.Lemmas.FurtherNotions.KirbyPlug.Row
import Canon.Lemmas.FurtherNotions.KirbyPlug.SlideBox
import Canon.Lemmas.FurtherNotions.KirbyPlug.TwoCoupons

/-!
# Morphisms pass over a handle

The strands that run into one foot of a 1-handle come out of the other foot.  So a morphism at these
strands may be moved from one foot to the other one, where it appears upside down.  This holds for
all morphisms of the category of Kirby tangles with the feet of `N` handles, also for those with
feet of handles.  In a ribbon diagram the morphism is a part of the colour of the coupon of a foot.

## Main definitions

* `FurtherNotions.KirbyPlug.turned`: a morphism between bundles of strands, turned upside down.
* `FurtherNotions.KirbyPlug.atLeg`: a morphism at some of the strands of a bundle.

## Main results

* `FurtherNotions.KirbyPlug.firstFoot_comp_tensorHom_secondFoot`: morphisms pass over a handle.
* `FurtherNotions.KirbyPlug.turned_comp_plug_tensorHom`: the same for coupons with strands below and
  above.
* `FurtherNotions.KirbyPlug.presentedVal_eq_of_passed_above`,
  `FurtherNotions.KirbyPlug.presentedVal_eq_of_passed_below`: the value of a ribbon diagram does not
  change when a morphism at one strand passes over a handle.
-/

open CategoryTheory MonoidalCategory Kirby Kirby.KirbyTangleCat RibbonGraphB

universe v u

noncomputable section

namespace FurtherNotions.KirbyPlug

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {hθ : TensorCat.IsRibbon θ} {R : Rings θ} {N : ℕ}
  (j : Fin N)

open Enlargement

/-- The two feet of a handle side by side are a scalar and strands that run through a ring. -/
theorem firstFoot_tensorHom_secondFoot_eq_comp (P : (handles hθ R N).Obj) :
    (firstFoot P.base j ⊗ₘ secondFoot P.base j) = (λ_ (𝟙_ (handles hθ R N).Obj)).hom ≫
      (used {j} (𝟙 (𝟙_ C)) : 𝟙_ (handles hθ R N).Obj ⟶ 𝟙_ _) ≫ η_ P Pᘁ ≫
        (handles hθ R N).rings.ring P ▷ Pᘁ := by
  rw [← Iso.inv_comp_eq]
  refine (firstFoot_tensorHom_secondFoot j P.base).trans ?_
  have h : η_ P Pᘁ ≫ (handles hθ R N).rings.ring P ▷ Pᘁ =
      incl (X := 𝟙_ (handles hθ R N).Obj) (Y := P ⊗ Pᘁ)
        (η_ P.base P.baseᘁ ≫ R.ring P.base ▷ P.baseᘁ) := by
    rw [← incl_comp (Y := P ⊗ Pᘁ)]
    exact congrArg (η_ P Pᘁ ≫ ·) (incl_whiskerRight (X := Pᘁ) (R.ring P.base))
  rw [h]
  exact (congrArg _ (Category.id_comp _).symm).trans (used_comp_incl {j} (X := 𝟙_ _) (Y := 𝟙_ _)
    (Z := P ⊗ Pᘁ) (𝟙 (𝟙_ C)) _).symm

/-- **Morphisms pass over a handle**: a morphism on the strands that come out of the first foot,
which may have feet of handles, is moved through the handle to the second foot. -/
theorem firstFoot_comp_tensorHom_secondFoot {P Q : (handles hθ R N).Obj} (f : P ⟶ Q) :
    (firstFoot P.base j ≫ f) ⊗ₘ secondFoot P.base j =
      firstFoot Q.base j ⊗ₘ (secondFoot Q.base j ≫ rightAdjointMate f) := by
  have h₁ : (firstFoot P.base j ≫ f) ⊗ₘ secondFoot P.base j =
      (firstFoot P.base j ⊗ₘ secondFoot P.base j) ≫ f ▷ Pᘁ := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom]
    exact congrArg _ (Category.comp_id (Y := Pᘁ) _).symm
  have h₂ : firstFoot Q.base j ⊗ₘ (secondFoot Q.base j ≫ rightAdjointMate f) =
      (firstFoot Q.base j ⊗ₘ secondFoot Q.base j) ≫ Q ◁ rightAdjointMate f := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom]
    exact congrArg (· ⊗ₘ _) (Category.comp_id (Y := Q) _).symm
  rw [h₁, h₂, firstFoot_tensorHom_secondFoot_eq_comp, firstFoot_tensorHom_secondFoot_eq_comp]
  simp only [Category.assoc]
  rw [← comp_whiskerRight, ← (handles hθ R N).rings.naturality f, comp_whiskerRight,
    ← coevaluation_comp_rightAdjointMate_assoc, whisker_exchange]

section

variable {E : Enlargement R} (A B : E.Obj)

/-- The evaluation on the left of more strands comes from the category of Kirby tangles. -/
theorem incl_evaluation_left :
    (incl ((α_ A.baseᘁ A.base B.base).inv ≫ ε_ A.base A.baseᘁ ▷ B.base ≫ (λ_ B.base).hom) :
      Aᘁ ⊗ (A ⊗ B) ⟶ B) = (α_ Aᘁ A B).inv ≫ ε_ A Aᘁ ▷ B ≫ (λ_ B).hom := by
  rw [← incl_comp (Y := (Aᘁ ⊗ A) ⊗ B), ← incl_comp (Y := 𝟙_ _ ⊗ B),
    ← incl_whiskerRight (Y := Aᘁ ⊗ A) (Z := 𝟙_ _)]
  rfl

/-- The evaluation on the right of more strands comes from the category of Kirby tangles. -/
theorem incl_evaluation_right :
    (incl ((α_ B.baseᘁ A.baseᘁ A.base).hom ≫ B.baseᘁ ◁ ε_ A.base A.baseᘁ ≫ (ρ_ B.baseᘁ).hom) :
      (Bᘁ ⊗ Aᘁ) ⊗ A ⟶ Bᘁ) = (α_ Bᘁ Aᘁ A).hom ≫ Bᘁ ◁ ε_ A Aᘁ ≫ (ρ_ Bᘁ).hom := by
  rw [← incl_comp (Y := Bᘁ ⊗ (Aᘁ ⊗ A)), ← incl_comp (Y := Bᘁ ⊗ 𝟙_ _)]
  exact congrArg (fun a => _ ≫ a ≫ _)
    (whiskerLeft_incl (Y := Aᘁ ⊗ A) (Z := 𝟙_ _) Bᘁ (ε_ A.base A.baseᘁ)).symm

/-- The nested minima come from the category of Kirby tangles. -/
theorem incl_nestedCup : (incl (nestedCup A.base B.base) : 𝟙_ _ ⟶ (A ⊗ B) ⊗ (Bᘁ ⊗ Aᘁ)) =
    nestedCup A B := by
  rw [nestedCup, ← incl_comp (Y := A ⊗ Aᘁ), ← incl_comp (Y := A ⊗ (B ⊗ (Bᘁ ⊗ Aᘁ)))]
  refine congrArg (fun a => η_ A Aᘁ ≫ a ≫ (α_ A B (Bᘁ ⊗ Aᘁ)).inv) ?_
  refine (whiskerLeft_incl (Y := Aᘁ) (Z := B ⊗ (Bᘁ ⊗ Aᘁ)) A _).symm.trans (congrArg (A ◁ ·) ?_)
  rw [← incl_comp (Y := 𝟙_ _ ⊗ Aᘁ), ← incl_comp (Y := (B ⊗ Bᘁ) ⊗ Aᘁ)]
  exact congrArg (fun a => (λ_ Aᘁ).inv ≫ a ≫ (α_ B Bᘁ Aᘁ).hom)
    (incl_whiskerRight (Y := 𝟙_ _) (Z := B ⊗ Bᘁ) (η_ B.base B.baseᘁ) Aᘁ).symm

/-- The comparison of the duals of tensor products in an enlargement. -/
theorem incl_dualTensor : (incl (dualTensor A.base B.base) : (A ⊗ B)ᘁ ⟶ Bᘁ ⊗ Aᘁ) =
    dualTensor A B := by
  apply KirbyHandles.Feet.eq_of_coevaluation (L := A ⊗ B)
  rw [coevaluation_comp_dualTensor, ← incl_nestedCup, ← coevaluation_comp_dualTensor,
    ← incl_comp (Y := (A ⊗ B) ⊗ (A ⊗ B)ᘁ)]
  exact congrArg (η_ (A ⊗ B) (A ⊗ B)ᘁ ≫ ·)
    (whiskerLeft_incl (Y := (A ⊗ B)ᘁ) (Z := Bᘁ ⊗ Aᘁ) (A ⊗ B) _)

end

/-- The coupon of the first foot is the foot with some of its strands turned down on the left. -/
theorem firstPlug_eq (A B : (handles hθ R N).Obj) : firstPlug j A.base B.base =
    (ρ_ Aᘁ).inv ≫ Aᘁ ◁ (firstFoot (A.base ⊗ B.base) j : _ ⟶ A ⊗ B) ≫
      (α_ Aᘁ A B).inv ≫ ε_ A Aᘁ ▷ B ≫ (λ_ B).hom := by
  rw [← incl_evaluation_left]
  rfl

/-- The coupon of the second foot is the foot with some of its strands turned down on the right. -/
theorem secondPlug_eq (A B : (handles hθ R N).Obj) : secondPlug j A.base B.base =
    (λ_ A).inv ≫ ((secondFoot (A.base ⊗ B.base) j : _ ⟶ (A ⊗ B)ᘁ) ≫ dualTensor A B) ▷ A ≫
      (α_ Bᘁ Aᘁ A).hom ≫ Bᘁ ◁ ε_ A Aᘁ ≫ (ρ_ Bᘁ).hom := by
  rw [← incl_evaluation_right, ← incl_dualTensor]
  rfl

/-- **Morphisms are moved through a handle**: from the strands of the first foot to those of the
second one. -/
theorem comp_firstPlug_tensorHom_secondPlug {A A' B B' : (handles hθ R N).Obj} (f : A ⟶ A')
    (g : B ⟶ B') :
    (rightAdjointMate f ≫ firstPlug j A.base B.base ≫ g) ⊗ₘ secondPlug j A.base B.base =
      firstPlug j A'.base B'.base ⊗ₘ
        (f ≫ secondPlug j A'.base B'.base ≫ rightAdjointMate g) := by
  have h₁ := comp_whiskerLeft_comp (P := A ⊗ B) (P' := A' ⊗ B') (firstFoot (A.base ⊗ B.base) j)
    (a := rightAdjointMate f)
    (b := g) (r := (α_ Aᘁ A B).inv ≫ ε_ A Aᘁ ▷ B ≫ (λ_ B).hom) (p := f ⊗ₘ g)
    (r' := (α_ A'ᘁ A' B').inv ≫ ε_ A' A'ᘁ ▷ B' ≫ (λ_ B').hom) (by
      simpa only [Category.assoc] using whiskerRight_evaluation f g)
  have h₂ := comp_whiskerRight_comp (Q := B'ᘁ ⊗ A'ᘁ) (Q' := Bᘁ ⊗ Aᘁ)
    ((secondFoot (A'.base ⊗ B'.base) j : _ ⟶ (A' ⊗ B')ᘁ) ≫ dualTensor A' B')
    (a := f) (b := rightAdjointMate g)
    (s := (α_ B'ᘁ A'ᘁ A').hom ≫ B'ᘁ ◁ ε_ A' A'ᘁ ≫ (ρ_ B'ᘁ).hom)
    (q := rightAdjointMate g ⊗ₘ rightAdjointMate f)
    (s' := (α_ Bᘁ Aᘁ A).hom ≫ Bᘁ ◁ ε_ A Aᘁ ≫ (ρ_ Bᘁ).hom) (by
      simpa only [Category.assoc] using whiskerLeft_evaluation f g)
  have key : ((firstFoot (A.base ⊗ B.base) j : _ ⟶ A ⊗ B) ≫ (f ⊗ₘ g)) ⊗ₘ
      ((secondFoot (A.base ⊗ B.base) j : _ ⟶ (A ⊗ B)ᘁ) ≫ dualTensor A B) =
      (firstFoot (A'.base ⊗ B'.base) j : _ ⟶ A' ⊗ B') ⊗ₘ
        (((secondFoot (A'.base ⊗ B'.base) j : _ ⟶ (A' ⊗ B')ᘁ) ≫ dualTensor A' B') ≫
          (rightAdjointMate g ⊗ₘ rightAdjointMate f)) := by
    have h := congrArg (· ≫ ((A' ⊗ B') ◁ dualTensor A B))
      (firstFoot_comp_tensorHom_secondFoot j (f ⊗ₘ g))
    simp only [← id_tensorHom, tensorHom_comp_tensorHom, Category.assoc, Category.comp_id,
      rightAdjointMate_comp_dualTensor] at h
    rw [Category.assoc (Z := Bᘁ ⊗ Aᘁ)]
    exact h
  rw [firstPlug_eq, firstPlug_eq, secondPlug_eq, secondPlug_eq, h₁, h₂]
  refine (whiskerLeft_tensorHom_whiskerRight (P := A' ⊗ B') (Q := Bᘁ ⊗ Aᘁ) _ _ _ _).trans
    (Eq.trans ?_ (whiskerLeft_tensorHom_whiskerRight (P := A' ⊗ B') (Q := Bᘁ ⊗ Aᘁ) _ _ _ _).symm)
  rw [key]

section Kirby

attribute [local instance] KirbyValue.rightRigidCategory

/-- A morphism between two bundles, turned upside down: its dual. -/
def turned {m n : ℕ} (f : (strands m : KirbyFeet N) ⟶ strands n) :
    (strands n : KirbyFeet N) ⟶ strands m :=
  rightAdjointMate f

/-- An identity turned upside down is the identity. -/
theorem turned_id (n : ℕ) : turned (𝟙 (strands n : KirbyFeet N)) = 𝟙 _ :=
  rightAdjointMate_id

/-- **All morphisms pass over a handle**, also those with feet of handles: from the strands of the
first foot to those of the second one. -/
theorem turned_comp_plug_tensorHom {m n m' n' : ℕ} (f : (strands m : KirbyFeet N) ⟶ strands m')
    (g : (strands n : KirbyFeet N) ⟶ strands n') :
    (turned f ≫ plug j false m n ≫ g) ⊗ₘ plug j true m n =
      plug j false m' n' ⊗ₘ (f ≫ plug j true m' n' ≫ turned g) :=
  comp_firstPlug_tensorHom_secondPlug j f g

/-- The coevaluations of bundles are symmetric, up to a curl. -/
theorem coevaluation_comp_braiding (A : KirbyFeet N) : η_ A Aᘁ ≫ (β_ A A).hom ≫
    (incl (bundleTwist true A.base) : A ⟶ A) ▷ A = η_ A Aᘁ := by
  rw [braiding_hom, incl_whiskerRight]
  have h := congrArg (incl (X := 𝟙_ (KirbyFeet N)) (Y := A ⊗ A)) (cupAt_comp_braiding A.base)
  rw [← incl_comp (Y := A ⊗ A), ← incl_comp (Y := A ⊗ A)] at h
  have e : η_ A Aᘁ = incl (X := 𝟙_ (KirbyFeet N)) (Y := A ⊗ A) (cupAt A.base) :=
    congrArg (incl (X := 𝟙_ (KirbyFeet N)) (Y := A ⊗ A)) (bundlePairing_coevaluation A.base)
  rw [e]
  exact h

/-- The dual of the dual of a morphism is the morphism. -/
theorem rightAdjointMate_rightAdjointMate {A B : KirbyFeet N} (f : A ⟶ B) :
    (rightAdjointMate (rightAdjointMate f) : A ⟶ B) = f := by
  have hθ : ∀ {X Y : KirbyFeet N} (g : X ⟶ Y), g ≫ (incl (bundleTwist true Y.base) : Y ⟶ Y) =
      (incl (bundleTwist true X.base) : X ⟶ X) ≫ g := fun g =>
    (handles KirbyValue.isRibbon_twist kirbyRings N).twistIso.hom.naturality g
  have key : ∀ g : B ⟶ A, η_ B Bᘁ ≫ B ◁ g = η_ A Aᘁ ≫ f ▷ A →
      η_ B Bᘁ ≫ g ▷ B = η_ A Aᘁ ≫ A ◁ f := fun g h => by
      conv_lhs => rw [← coevaluation_comp_braiding B]
      simp only [Category.assoc]
      rw [← comp_whiskerRight, ← hθ, comp_whiskerRight,
        ← BraidedCategory.braiding_naturality_right_assoc, reassoc_of% h,
        BraidedCategory.braiding_naturality_left_assoc, whisker_exchange]
      conv_rhs => rw [← coevaluation_comp_braiding A]
      simp only [Category.assoc]
  apply KirbyHandles.Feet.eq_of_coevaluation (L := A) (X := Aᘁ)
  exact (coevaluation_comp_rightAdjointMate (rightAdjointMate f)).trans
    (key _ (coevaluation_comp_rightAdjointMate f))

/-- A morphism turned upside down twice is the morphism itself. -/
theorem turned_turned {m n : ℕ} (f : (strands m : KirbyFeet N) ⟶ strands n) :
    turned (turned f) = f :=
  rightAdjointMate_rightAdjointMate f

/-- The dual of a tensor product of bundles is the tensor product of the duals. -/
theorem dualTensor_eq (A B : KirbyTangleCat) (h : A ⊗ B = B ⊗ A) : dualTensor A B = eqToHom h := by
  apply KirbyHandles.Feet.eq_of_coevaluation (L := A ⊗ B)
  rw [coevaluation_comp_dualTensor]
  have h₁ : η_ (A ⊗ B) (A ⊗ B)ᘁ = cupAt (A ⊗ B) := bundlePairing_coevaluation _
  have h₂ : η_ A Aᘁ = cupAt A := bundlePairing_coevaluation A
  have h₃ : η_ B Bᘁ = cupAt B := bundlePairing_coevaluation B
  rw [h₁, nestedCup, h₂, h₃]
  exact (KirbyHandles.cupAt_tensor A B h).symm

attribute [local instance] arrowMonoid

/-- The dual of a tensor product of morphisms. -/
theorem arrow_mk_rightAdjointMate_tensorHom {A B A' B' : KirbyFeet N} (f : A ⟶ A') (g : B ⟶ B') :
    Arrow.mk (rightAdjointMate (f ⊗ₘ g)) =
      Arrow.mk (rightAdjointMate g) * Arrow.mk (rightAdjointMate f) := by
  have e : ∀ X Y : KirbyFeet N, ∃ h, dualTensor X Y = eqToHom h := fun X Y => by
    have h : X.base ⊗ Y.base = Y.base ⊗ X.base :=
      congrArg KirbyTangleCat.mk (Nat.add_comm X.base.ends Y.base.ends)
    refine ⟨congrArg Obj.mk h, ?_⟩
    rw [← incl_dualTensor, dualTensor_eq _ _ h]
    exact congrArg Iso.hom (inclIso_eqToIso (E := handles KirbyValue.isRibbon_twist kirbyRings N) h)
  obtain ⟨h, hAB⟩ := e A B
  obtain ⟨h', hAB'⟩ := e A' B'
  have key := rightAdjointMate_comp_dualTensor f g
  rw [hAB, hAB'] at key
  exact (Arrow.arrow_mk_comp_eqToHom _ h).symm.trans ((congrArg Arrow.mk key).trans
    (Arrow.arrow_mk_eqToHom_comp _ h'))

/-- A morphism at a bundle of strands with `a` strands to its left and `b` strands to its right. -/
def atLeg (a b : ℕ) {k k' : ℕ} (c : (strands k : KirbyFeet N) ⟶ strands k') :
    (strands (a + (k + b)) : KirbyFeet N) ⟶ strands (a + (k' + b)) :=
  (strands a : KirbyFeet N) ◁ c ▷ strands b

/-- A morphism at some strands, turned upside down, is the turned one with its sides exchanged. -/
theorem arrow_mk_turned_atLeg (a b : ℕ) {k k' : ℕ} (c : (strands k : KirbyFeet N) ⟶ strands k') :
    Arrow.mk (turned (atLeg a b c)) = Arrow.mk (atLeg b a (turned c)) := by
  have h := (arrow_mk_rightAdjointMate_tensorHom (𝟙 (strands a : KirbyFeet N))
    (c ⊗ₘ 𝟙 (strands b : KirbyFeet N))).trans (congrArg (· * _)
      (arrow_mk_rightAdjointMate_tensorHom c (𝟙 (strands b : KirbyFeet N))))
  rw [mul_assoc, rightAdjointMate_id, rightAdjointMate_id, id_tensorHom, tensorHom_id] at h
  refine h.trans ?_
  change Arrow.mk (𝟙 (strands b : KirbyFeet N) ⊗ₘ (turned c ⊗ₘ 𝟙 (strands a : KirbyFeet N))) = _
  rw [id_tensorHom, tensorHom_id]
  rfl

section

variable {A B : Boundary (KirbyFeet N)} (hA : A.IsCentred) (hB : B.IsCentred) {D D' : Diagram A B}
  (h₁ : D.figure.1 = D'.figure.1) {w w' : unitSquare → ℝ × ℝ × ℝ} (hw : w ≠ w')
  {K : Set ((unitSquare → ℝ × ℝ × ℝ) × Arrow (KirbyFeet N))} (e : Bool)
include h₁ hw

/-- **Morphisms pass over a handle** in a ribbon diagram, from the coupon of one foot to that of the
other one. -/
theorem presentedVal_eq_of_passed {m n m' n' : ℕ} (f : (strands m : KirbyFeet N) ⟶ strands m')
    (g : (strands n : KirbyFeet N) ⟶ strands n')
    (hD : D.figure.2 = insert (w, Arrow.mk (turned f ≫ plug j e m n ≫ g))
      (insert (w', Arrow.mk (plug j (!e) m n)) K))
    (hD' : D'.figure.2 = insert (w, Arrow.mk (plug j e m' n'))
      (insert (w', Arrow.mk (f ≫ plug j (!e) m' n' ≫ turned g)) K)) :
    D.presentedVal (isRibbon_twistIso _ KirbyValue.isRibbon_twist) hA hB =
      D'.presentedVal (isRibbon_twistIso _ KirbyValue.isRibbon_twist) hA hB := by
  cases e with
  | false =>
    exact presentedVal_eq_of_tensorHom_eq _ hA hB h₁ hw hD hD' (turned_comp_plug_tensorHom j f g)
  | true =>
    have h := turned_comp_plug_tensorHom j (turned f) (turned g)
    rw [turned_turned, turned_turned] at h
    rw [Set.insert_comm] at hD hD'
    exact presentedVal_eq_of_tensorHom_eq _ hA hB h₁ hw.symm hD hD' h.symm

/-- A morphism at a strand above a foot passes over the handle. -/
theorem presentedVal_eq_of_passed_above {m a b k k' : ℕ}
    (c : (strands k : KirbyFeet N) ⟶ strands k')
    (hD : D.figure.2 = insert (w, Arrow.mk (plug j e m (a + (k + b)) ≫ atLeg a b c))
      (insert (w', Arrow.mk (plug j (!e) m (b + (k + a)))) K))
    (hD' : D'.figure.2 = insert (w, Arrow.mk (plug j e m (a + (k' + b))))
      (insert (w', Arrow.mk (plug j (!e) m (b + (k' + a)) ≫ atLeg b a (turned c))) K)) :
    D.presentedVal (isRibbon_twistIso _ KirbyValue.isRibbon_twist) hA hB =
      D'.presentedVal (isRibbon_twistIso _ KirbyValue.isRibbon_twist) hA hB := by
  have h : ∀ k : ℕ, b + (k + a) = a + (k + b) := fun k => by omega
  refine presentedVal_eq_of_passed j hA hB h₁ hw e (K := K) (𝟙 (strands m)) (atLeg a b c)
    (hD.trans ?_) (hD'.trans ?_)
  · rw [turned_id, Category.id_comp, h]
  · rw [Category.id_comp, arrow_mk_comp_congr (by rw [h]) (arrow_mk_turned_atLeg a b c).symm]

/-- A morphism at a strand below a foot passes over the handle. -/
theorem presentedVal_eq_of_passed_below {n a b k k' : ℕ}
    (c : (strands k : KirbyFeet N) ⟶ strands k')
    (hD : D.figure.2 = insert (w, Arrow.mk (atLeg a b c ≫ plug j e (a + (k' + b)) n))
      (insert (w', Arrow.mk (plug j (!e) (b + (k' + a)) n)) K))
    (hD' : D'.figure.2 = insert (w, Arrow.mk (plug j e (a + (k + b)) n))
      (insert (w', Arrow.mk (atLeg b a (turned c) ≫ plug j (!e) (b + (k + a)) n)) K)) :
    D.presentedVal (isRibbon_twistIso _ KirbyValue.isRibbon_twist) hA hB =
      D'.presentedVal (isRibbon_twistIso _ KirbyValue.isRibbon_twist) hA hB := by
  have h : ∀ k : ℕ, b + (k + a) = a + (k + b) := fun k => by omega
  refine presentedVal_eq_of_passed j hA hB h₁ hw e (K := K) (turned (atLeg a b c)) (𝟙 (strands n))
    (hD.trans ?_) (hD'.trans ?_)
  · rw [turned_turned, Category.comp_id, h]
  · rw [turned_id, Category.comp_id, arrow_mk_comp_congr (arrow_mk_turned_atLeg a b c).symm
      (by rw [h])]

end

end Kirby

end FurtherNotions.KirbyPlug
