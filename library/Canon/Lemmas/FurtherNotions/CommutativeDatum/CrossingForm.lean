/-
The crossings of the datum of a commutative algebra are those of local modules.
-/
import Canon.Lemmas.FurtherNotions.CommutativeDatum.LocalObject

/-!
# The crossings of the datum of a commutative algebra

Let `X` be a bimodule over a commutative algebra `A` with a crossing `X ⊗ A ⟶ A ⊗ X` that is linear
and balanced.  The crossing is an endomorphism of `X` between the action and the coaction.  The
laws of `C_A` say that it is the identity and that the right action is the left one through either
braiding.

## Main definitions

* `FurtherNotions.CommutativeDatum.crossingEnd P t`: the endomorphism of a crossing `t`.
-/

universe w v u

noncomputable section

namespace FurtherNotions.CommutativeDatum

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory DefectTQFT TensorCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A : C} [FrobeniusObj A]

section Form

variable {X : C} (P : BimoduleStructure A A X)

/-- The endomorphism of a bimodule in a crossing past the algebra. -/
def crossingEnd (t : X ⊗ A ⟶ A ⊗ X) : X ⟶ X :=
  (ρ_ X).inv ≫ X ◁ η[A] ≫ t ≫ P.actLeft

variable {P} {t : X ⊗ A ⟶ A ⊗ X}

/-- A balanced crossing of the unit of the algebra. -/
theorem one_crossing (ht : t ≫ contraction μ[A] P.actLeft = t) :
    (ρ_ X).inv ≫ X ◁ η[A] ≫ t = crossingEnd P t ≫ coLeft P.actLeft := by
  rw [← act_coLeft P.mul_actLeft] at ht
  simp only [crossingEnd, Category.assoc]
  rw [ht]

variable (hA : Δ[A] ≫ μ[A] = 𝟙 A)
include hA

/-- A balanced crossing acts, applies its endomorphism and coacts. -/
theorem crossing_eq (ht : contraction P.actRight μ[A] ≫ t = t)
    (ht' : t ≫ contraction μ[A] P.actLeft = t) :
    t = P.actRight ≫ crossingEnd P t ≫ coLeft P.actLeft := by
  have hb : IsBalancedPairing P.actRight μ[A] t := by
    rw [← ht]
    exact (contraction_isBalanced P.actRight_mul (MonObj.mul_assoc A)).comp _
  have h : coRight P.actRight ≫ t = (ρ_ X).inv ≫ X ◁ η[A] ≫ t := by
    simp only [coRight, Category.assoc]
    rw [hb, Iso.inv_hom_id_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, copairing_mul hA]
  rw [← one_crossing ht', ← h, ← Category.assoc, act_coRight P.actRight_mul, ht]

/-- A balanced crossing before the left action. -/
@[reassoc]
theorem crossing_actLeft (ht : contraction P.actRight μ[A] ≫ t = t)
    (ht' : t ≫ contraction μ[A] P.actLeft = t) :
    t ≫ P.actLeft = P.actRight ≫ crossingEnd P t := by
  conv_lhs => rw [crossing_eq hA ht ht']
  simp only [Category.assoc]
  rw [coLeft_act hA P.one_actLeft P.mul_actLeft, Category.comp_id]

/-- The endomorphism of a crossing is linear for the right action. -/
theorem crossingEnd_actRight (ht : contraction P.actRight μ[A] ≫ t = t)
    (ht' : t ≫ contraction μ[A] P.actLeft = t)
    (hr : actSecondRight μ[A] X ≫ t = t ▷ A ≫ actSecondRight P.actRight A) :
    crossingEnd P t ▷ A ≫ P.actRight = P.actRight ≫ crossingEnd P t := by
  have h : ((ρ_ X).inv ≫ X ◁ η[A]) ▷ A ≫ actSecondRight μ[A] X = 𝟙 _ := by
    calc
      _ = (ρ_ X).inv ▷ A ≫ (α_ X (𝟙_ C) A).hom ≫ X ◁ (η[A] ▷ A ≫ μ[A]) := by
        unfold actSecondRight; monoidal
      _ = _ := by rw [MonObj.one_mul]; monoidal
  rw [← crossing_actLeft hA ht ht', ← Category.id_comp (t ≫ P.actLeft), ← h, Category.assoc,
    reassoc_of% hr, actSecondRight, Category.assoc, ← P.actLeft_actRight]
  simp only [crossingEnd, comp_whiskerRight, Category.assoc]

omit hA in
/-- The endomorphism of a crossing is linear for the left action. -/
theorem crossingEnd_actLeft (hl : actFirstLeft P.actLeft A ≫ t = A ◁ t ≫ actFirstLeft μ[A] X) :
    A ◁ crossingEnd P t ≫ P.actLeft = P.actLeft ≫ crossingEnd P t := by
  have h : A ◁ P.actLeft ≫ P.actLeft = actFirstLeft μ[A] X ≫ P.actLeft := by
    rw [actFirstLeft, Category.assoc, P.mul_actLeft, Iso.inv_hom_id_assoc]
  have h' : A ◁ ((ρ_ X).inv ≫ X ◁ η[A]) ≫ actFirstLeft P.actLeft A =
      P.actLeft ≫ (ρ_ X).inv ≫ X ◁ η[A] := by
    rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange, actFirstLeft]; monoidal
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc] at h'
  simp only [crossingEnd, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [h, ← reassoc_of% hl, reassoc_of% h']

/-- The endomorphism of an invertible crossing is an isomorphism. -/
theorem isIso_crossingEnd {t' : A ⊗ X ⟶ X ⊗ A} (ht : contraction P.actRight μ[A] ≫ t = t)
    (ht' : t ≫ contraction μ[A] P.actLeft = t) (h : t ≫ t' = contraction P.actRight μ[A])
    (h' : t' ≫ t = contraction μ[A] P.actLeft) : IsIso (crossingEnd P t) := by
  refine ⟨coLeft P.actLeft ≫ t' ≫ P.actRight, ?_, ?_⟩
  · rw [← Category.assoc, ← one_crossing ht']
    simp only [Category.assoc]
    rw [reassoc_of% h, ← act_coRight P.actRight_mul, Category.assoc,
      coRight_act hA P.actRight_one P.actRight_mul, Category.comp_id, P.actRight_one,
      Iso.inv_hom_id]
  · simp only [Category.assoc]
    rw [← crossing_actLeft hA ht ht', reassoc_of% h', ← act_coLeft P.mul_actLeft, Category.assoc,
      coLeft_act_assoc hA P.one_actLeft P.mul_actLeft, coLeft_act hA P.one_actLeft P.mul_actLeft]

variable [BraidedCategory C] [IsCommMonObj A]

/-- After the endomorphism of a crossing the right action is the left one past the module, if the
crossing carries the right action of the line beside the module. -/
theorem crossingEnd_crossLeftwards (ov : Bool) (ht : contraction P.actRight μ[A] ≫ t = t)
    (ht' : t ≫ contraction μ[A] P.actLeft = t)
    (hr : actSecondRight μ[A] X ≫ t = t ▷ A ≫ actFirstRight ov μ[A] X) :
    crossingEnd P t ▷ A ≫ (crossLeftwards ov A X).hom ≫ P.actLeft =
      P.actRight ≫ crossingEnd P t := by
  have h : ((ρ_ X).inv ≫ X ◁ η[A]) ▷ A ≫ actSecondRight μ[A] X = 𝟙 _ := by
    calc
      _ = (ρ_ X).inv ▷ A ≫ (α_ X (𝟙_ C) A).hom ≫ X ◁ (η[A] ▷ A ≫ μ[A]) := by
        unfold actSecondRight; monoidal
      _ = _ := by rw [MonObj.one_mul]; monoidal
  have hc : coLeft P.actLeft ▷ A ≫ actFirstRight ov μ[A] X ≫ P.actLeft =
      (crossLeftwards ov A X).hom ≫ P.actLeft := by
    have hn : P.actLeft ▷ A ≫ (crossLeftwards ov A X).hom = (α_ A X A).hom ≫
        A ◁ (crossLeftwards ov A X).hom ≫ (α_ A A X).inv ≫ (crossLeftwards ov A A).hom ▷ X ≫
          (α_ A A X).hom ≫ A ◁ P.actLeft := by
      cases ov <;> simp [crossLeftwards]
    have hm : (crossLeftwards ov A A).hom ≫ μ[A] = μ[A] := by
      cases ov
      exacts [IsCommMonObj.mul_comm A, IsCommMonObj.mul_comm' A]
    have hi : coLeft P.actLeft ▷ A ≫ P.actLeft ▷ A = 𝟙 _ := by
      rw [← comp_whiskerRight, coLeft_act hA P.one_actLeft P.mul_actLeft, id_whiskerRight]
    rw [← Category.id_comp ((crossLeftwards ov A X).hom ≫ P.actLeft), ← hi, Category.assoc,
      reassoc_of% hn, ← P.mul_actLeft, ← comp_whiskerRight_assoc, hm]
    simp only [actFirstRight, Category.assoc]
  rw [← crossing_actLeft hA ht ht', ← Category.id_comp (t ≫ P.actLeft), ← h, Category.assoc,
    reassoc_of% hr, ← hc, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, Category.assoc,
    one_crossing ht']

omit [BraidedCategory C] [IsCommMonObj A] in
/-- Two crossings above a point, with the outer lines closed by the unit and the actions. -/
theorem unit_point_crossing (ht : contraction P.actRight μ[A] ≫ t = t)
    (ht' : t ≫ contraction μ[A] P.actLeft = t)
    (hl : actFirstLeft P.actLeft A ≫ t = A ◁ t ≫ actFirstLeft μ[A] X)
    (hr : actSecondRight μ[A] X ≫ t = t ▷ A ≫ actSecondRight P.actRight A) :
    (ρ_ X).inv ≫ X ◁ (η[A] ≫ Δ[A]) ≫ (α_ X A A).inv ≫ t ▷ A ≫ (α_ A X A).hom ≫ A ◁ t ≫
        A ◁ P.actLeft ≫ P.actLeft = crossingEnd P t ≫ crossingEnd P t := by
  have h := crossing_actLeft hA ht ht'
  have hL := crossingEnd_actLeft (P := P) hl
  have hR := crossingEnd_actRight hA ht ht' hr
  have hc := copairing_mul hA
  generalize η[A] ≫ Δ[A] = c at hc ⊢
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, h, MonoidalCategory.whiskerLeft_comp_assoc, hL,
    ← reassoc_of% P.actLeft_actRight, ← comp_whiskerRight_assoc, h, comp_whiskerRight_assoc,
    reassoc_of% hR, ← reassoc_of% P.actRight_mul, ← MonoidalCategory.whiskerLeft_comp_assoc,
    hc, reassoc_of% P.actRight_one, Iso.inv_hom_id_assoc]

omit [BraidedCategory C] [IsCommMonObj A] hA in
/-- A point closed by the units of its lower lines. -/
theorem units_point (X : C) : (ρ_ X).inv ≫ X ◁ (η[A] ≫ (ρ_ A).inv ≫ A ◁ η[A]) ≫
    X ◁ (μ[A] ≫ Δ[A]) = (ρ_ X).inv ≫ X ◁ (η[A] ≫ Δ[A]) := by
  rw [← MonoidalCategory.whiskerLeft_comp]
  simp only [Category.assoc]
  rw [MonObj.mul_one_assoc, Iso.inv_hom_id_assoc]

omit [BraidedCategory C] [IsCommMonObj A] in
/-- A point closed by the actions of its upper lines. -/
theorem point_actions : (μ[A] ≫ Δ[A]) ▷ X ≫ (α_ A A X).hom ≫ A ◁ P.actLeft ≫ P.actLeft =
    μ[A] ▷ X ≫ P.actLeft := by
  rw [← P.mul_actLeft, ← comp_whiskerRight_assoc, Category.assoc, hA, Category.comp_id]

omit [BraidedCategory C] [IsCommMonObj A] hA in
/-- A crossing beside a line that ends in the unit. -/
theorem units_crossing (ht' : t ≫ contraction μ[A] P.actLeft = t) :
    (ρ_ X).inv ≫ X ◁ (η[A] ≫ (ρ_ A).inv ≫ A ◁ η[A]) ≫ (α_ X A A).inv ≫ t ▷ A ≫
        (α_ A X A).hom =
      crossingEnd P t ≫ coLeft P.actLeft ≫ A ◁ ((ρ_ X).inv ≫ X ◁ η[A]) := by
  rw [← reassoc_of% one_crossing ht']
  calc
    _ = (ρ_ X).inv ≫ X ◁ η[A] ≫ (ρ_ (X ⊗ A)).inv ≫ ((X ⊗ A) ◁ η[A] ≫ t ▷ A) ≫
        (α_ A X A).hom := by monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

omit [IsCommMonObj A] in
/-- The endomorphism of a crossing that slides past a point over the line beside it is
idempotent. -/
theorem crossingEnd_idem_fst (ht : contraction P.actRight μ[A] ≫ t = t)
    (ht' : t ≫ contraction μ[A] P.actLeft = t)
    (hl : actFirstLeft P.actLeft A ≫ t = A ◁ t ≫ actFirstLeft μ[A] X)
    (hr : actSecondRight μ[A] X ≫ t = t ▷ A ≫ actSecondRight P.actRight A)
    (hs : (α_ X A A).inv ≫ t ▷ A ≫ (α_ A X A).hom ≫ A ◁ (β_ A X).inv ≫ (α_ A A X).inv ≫
        (μ[A] ≫ Δ[A]) ▷ X ≫ (α_ A A X).hom =
      X ◁ (μ[A] ≫ Δ[A]) ≫ (α_ X A A).inv ≫ (t ⊗ₘ 𝟙 A) ≫ (α_ A X A).hom ≫ A ◁ t) :
    crossingEnd P t = crossingEnd P t ≫ crossingEnd P t := by
  have h := congrArg (fun f => (ρ_ X).inv ≫ X ◁ (η[A] ≫ (ρ_ A).inv ≫ A ◁ η[A]) ≫ f ≫
    A ◁ P.actLeft ≫ P.actLeft) hs
  simp only [Category.assoc, tensorHom_id] at h
  rw [reassoc_of% units_point X, unit_point_crossing hA ht ht' hl hr,
    reassoc_of% units_crossing ht', point_actions hA] at h
  have hu : A ◁ ((ρ_ X).inv ≫ X ◁ η[A]) ≫ A ◁ (β_ A X).inv ≫ (α_ A A X).inv ≫ μ[A] ▷ X =
      𝟙 _ := by
    calc
      _ = A ◁ ((ρ_ X).inv ≫ X ◁ η[A] ≫ (β_ A X).inv) ≫ (α_ A A X).inv ≫ μ[A] ▷ X := by monoidal
      _ = 𝟙 _ ⊗≫ (A ◁ η[A] ≫ μ[A]) ▷ X := by
        rw [braiding_inv_naturality_right, braiding_inv_tensorUnit_left, Category.assoc,
          Iso.inv_hom_id_assoc]
        monoidal
      _ = _ := by rw [MonObj.mul_one]; monoidal
  rw [← h, reassoc_of% hu, coLeft_act hA P.one_actLeft P.mul_actLeft, Category.comp_id]

omit [IsCommMonObj A] in
/-- The endomorphism of a crossing that slides past a point under the line beside it is
idempotent. -/
theorem crossingEnd_idem_third (ht : contraction P.actRight μ[A] ≫ t = t)
    (ht' : t ≫ contraction μ[A] P.actLeft = t)
    (hl : actFirstLeft P.actLeft A ≫ t = A ◁ t ≫ actFirstLeft μ[A] X)
    (hr : actSecondRight μ[A] X ≫ t = t ▷ A ≫ actSecondRight P.actRight A)
    (hβ : (β_ X A).hom ≫ P.actLeft = P.actRight)
    (hs : (α_ X A A).inv ≫ (t ≫ 𝟙 A ▷ X) ▷ A ≫ (α_ A X A).hom ≫ A ◁ t ≫ (α_ A A X).inv ≫
        (μ[A] ≫ Δ[A]) ▷ X ≫ (α_ A A X).hom =
      X ◁ (μ[A] ≫ Δ[A]) ≫ (α_ X A A).inv ≫ t ▷ A ≫ (α_ A X A).hom ≫ A ◁ (β_ X A).hom) :
    crossingEnd P t ≫ crossingEnd P t = crossingEnd P t := by
  have h := congrArg (fun f => (ρ_ X).inv ≫ X ◁ (η[A] ≫ (ρ_ A).inv ≫ A ◁ η[A]) ≫ f ≫
    A ◁ P.actLeft ≫ P.actLeft) hs
  simp only [Category.assoc, id_whiskerRight, Category.comp_id] at h
  rw [reassoc_of% units_point X, reassoc_of% units_crossing ht', point_actions hA,
    P.mul_actLeft, Iso.inv_hom_id_assoc] at h
  have hL := crossingEnd_actLeft (P := P) hl
  have hR := crossingEnd_actRight hA ht ht' hr
  have hc := copairing_mul hA
  have hT := crossing_actLeft hA ht ht'
  have hE : A ◁ ((ρ_ X).inv ≫ X ◁ η[A]) ≫ A ◁ t ≫ A ◁ P.actLeft = A ◁ crossingEnd P t := by
    simp only [crossingEnd, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [reassoc_of% hE, hL, coLeft_act_assoc hA P.one_actLeft P.mul_actLeft] at h
  rw [h]
  generalize η[A] ≫ Δ[A] = c at hc ⊢
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, hβ, ← P.actLeft_actRight,
    ← comp_whiskerRight_assoc, hT, comp_whiskerRight_assoc, hR, ← reassoc_of% P.actRight_mul,
    ← MonoidalCategory.whiskerLeft_comp_assoc, hc, reassoc_of% P.actRight_one,
    Iso.inv_hom_id_assoc]

end Form

section Datum

variable [BraidedCategory C] [IsCommMonObj A] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {k : Type w}
  [Field k] [Preadditive C] [Linear k C]
  {hk : ∃ e : k ≃* End (𝟙_ C), ∀ c, e c = c • 1} {hθ : IsRibbon θ}
  {hs : IsSymmetricAlgebra A θ ε[A]} {hA : Δ[A] ≫ μ[A] = 𝟙 A}
  (X : (datum A hk hθ hs hA).CrossingObject)

/-- The bimodule of an object with crossings, over `A`. -/
def bimoduleOf : BimoduleStructure A A X.X := X.bimodule

/-- The crossing of an object with crossings, past `A`. -/
def tauOf (i : Fin 2) : X.X ⊗ A ⟶ A ⊗ X.X := X.tau i

/-- The crossing back of an object with crossings, past `A`. -/
def tauBarOf (i : Fin 2) : A ⊗ X.X ⟶ X.X ⊗ A := X.tauBar i

/-- A crossing starts with the projection to the product over `A`. -/
theorem contraction_tauOf (i : Fin 2) :
    contraction (bimoduleOf X).actRight μ[A] ≫ tauOf X i = tauOf X i :=
  X.contraction_tau i

/-- A crossing ends with the projection to the product over `A`. -/
theorem tauOf_contraction (i : Fin 2) :
    tauOf X i ≫ contraction μ[A] (bimoduleOf X).actLeft = tauOf X i := by
  have h := X.tau_contraction i
  rw [datum_actAt hk hθ hs hA i] at h
  exact h

/-- A crossing is linear from the left. -/
theorem tauOf_left (i : Fin 2) : actFirstLeft (bimoduleOf X).actLeft A ≫ tauOf X i =
    A ◁ tauOf X i ≫ actFirstLeft μ[A] X.X :=
  X.tau_left i

/-- A crossing is linear from the right. -/
theorem tauOf_right (i : Fin 2) : actSecondRight μ[A] X.X ≫ tauOf X i =
    tauOf X i ▷ A ≫ actSecondRight (bimoduleOf X).actRight A := by
  have h := X.tau_right i
  rw [datum_actAt hk hθ hs hA i] at h
  exact h

/-- A crossing is linear for the action through the other sheet. -/
theorem tauOf_right_other (i : Fin 2) : actSecondRight μ[A] X.X ≫ tauOf X i =
    tauOf X i ▷ A ≫ actFirstRight (decide (i = 0)) μ[A] X.X := by
  have h := X.tau_right_other i
  rw [datum_actAt hk hθ hs hA i.rev] at h
  exact h

/-- A crossing and the crossing back are inverse over `A`. -/
theorem tauOf_tauBarOf (i : Fin 2) :
    tauOf X i ≫ tauBarOf X i = contraction (bimoduleOf X).actRight μ[A] := by
  have h := X.tau_tauBar i
  rw [datum_weightAt hk hθ hs hA, datum_weightLeftInv hk hθ hs hA] at h
  have h' : tauOf X i ≫ 𝟙 A ▷ X.X ≫ tauBarOf X i =
    contraction (bimoduleOf X).actRight μ[A] ≫ X.X ◁ 𝟙 A := h
  simpa using h'

/-- A crossing back and the crossing are inverse over `A`. -/
theorem tauBarOf_tauOf (i : Fin 2) :
    tauBarOf X i ≫ tauOf X i = contraction μ[A] (bimoduleOf X).actLeft := by
  have h := X.tauBar_tau i
  rw [datum_actAt hk hθ hs hA i, datum_weightAtInv hk hθ hs hA,
    datum_weightLeft hk hθ hs hA] at h
  have h' : tauBarOf X i ≫ X.X ◁ 𝟙 A ≫ tauOf X i =
    contraction μ[A] (bimoduleOf X).actLeft ≫ 𝟙 A ▷ X.X := h
  simpa using h'

/-- The endomorphism of a crossing of `C_A` is an isomorphism. -/
theorem isIso_crossingEnd_tauOf (i : Fin 2) : IsIso (crossingEnd (bimoduleOf X) (tauOf X i)) :=
  isIso_crossingEnd hA (contraction_tauOf X i) (tauOf_contraction X i) (tauOf_tauBarOf X i)
    (tauBarOf_tauOf X i)

/-- The left action past the module is the right action, through either braiding. -/
theorem crossLeftwards_actLeft (ov : Bool) :
    (crossLeftwards ov A X.X).hom ≫ (bimoduleOf X).actLeft = (bimoduleOf X).actRight := by
  have key : ∀ i : Fin 2, (crossLeftwards (decide (i = 0)) A X.X).hom ≫ (bimoduleOf X).actLeft =
      (bimoduleOf X).actRight := fun i => by
    have := isIso_crossingEnd_tauOf X i
    rw [← cancel_epi (crossingEnd (bimoduleOf X) (tauOf X i) ▷ A),
      crossingEnd_crossLeftwards hA _ (contraction_tauOf X i) (tauOf_contraction X i)
        (tauOf_right_other X i),
      crossingEnd_actRight hA (contraction_tauOf X i) (tauOf_contraction X i) (tauOf_right X i)]
  cases ov
  exacts [key 1, key 0]

/-- The endomorphism of a crossing of `C_A` is the identity. -/
theorem crossingEnd_tauOf (i : Fin 2) : crossingEnd (bimoduleOf X) (tauOf X i) = 𝟙 X.X := by
  have key : ∀ i : Fin 2, crossingEnd (bimoduleOf X) (tauOf X i) ≫
      crossingEnd (bimoduleOf X) (tauOf X i) = crossingEnd (bimoduleOf X) (tauOf X i) →
        crossingEnd (bimoduleOf X) (tauOf X i) = 𝟙 X.X := fun i h => by
    have := isIso_crossingEnd_tauOf X i
    rwa [← cancel_epi (crossingEnd (bimoduleOf X) (tauOf X i)), Category.comp_id]
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · have h := X.slide_fst
    rw [datum_weightLeft hk hθ hs hA] at h
    exact key 0 (crossingEnd_idem_fst hA (contraction_tauOf X 0) (tauOf_contraction X 0)
      (tauOf_left X 0) (tauOf_right X 0) h).symm
  · have h := X.slide_third
    rw [datum_weightAt hk hθ hs hA] at h
    exact key 1 (crossingEnd_idem_third hA (contraction_tauOf X 1) (tauOf_contraction X 1)
      (tauOf_left X 1) (tauOf_right X 1) (crossLeftwards_actLeft X false) h)

/-- The left action is the right action past the module. -/
theorem braiding_actRight : (β_ A X.X).hom ≫ (bimoduleOf X).actRight = (bimoduleOf X).actLeft := by
  have h : (β_ A X.X).inv ≫ (bimoduleOf X).actLeft = (bimoduleOf X).actRight :=
    crossLeftwards_actLeft X true
  rw [← h, Iso.hom_inv_id_assoc]

/-- **The local module of a bimodule with crossings**. -/
abbrev toLocal : LocalMod A where
  X := X.X
  act := (bimoduleOf X).actRight
  act_one := (bimoduleOf X).actRight_one
  act_mul := (bimoduleOf X).actRight_mul
  act_local := by
    rw [braiding_actRight]
    exact crossLeftwards_actLeft X false

/-- The left action of the local module is that of the bimodule. -/
theorem leftAct_toLocal : leftAct (toLocal X) = (bimoduleOf X).actLeft :=
  braiding_actRight X

/-- The crossings of `C_A` are those of the local module. -/
theorem tauOf_eq (i : Fin 2) : tauOf X i = crossing (toLocal X) := by
  rw [crossing_eq hA (contraction_tauOf X i) (tauOf_contraction X i), crossingEnd_tauOf,
    Category.id_comp, ← leftAct_toLocal]
  rfl

/-- The crossings back of `C_A` are those of the local module. -/
theorem tauBarOf_eq (i : Fin 2) : tauBarOf X i = crossingBar (toLocal X) := by
  have h : contraction μ[A] (bimoduleOf X).actLeft ≫ tauBarOf X i = tauBarOf X i := by
    have h := X.contraction_tauBar i
    rw [datum_actAt hk hθ hs hA i] at h
    exact h
  rw [← h, ← leftAct_toLocal, ← crossingBar_crossing (toLocal X) hA, ← tauOf_eq X i,
    Category.assoc, tauOf_tauBarOf]
  exact crossingBar_contraction (toLocal X) hA

end Datum

end FurtherNotions.CommutativeDatum
