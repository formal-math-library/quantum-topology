/-
The integrals of a Habiro Hopf algebra.
-/
import Canon.Lemmas.FurtherTheory.HabiroHopf.Cocommutative

/-!
# The integrals of a Habiro Hopf algebra

The integral form of a Habiro Hopf algebra multiplies by the ribbon element and pairs the product
with the ribbon element.  The integral element is its value on the left leg of the copairing.

## Main definitions

* `StatementNotions.HabiroHopfObj.integral`, `StatementNotions.HabiroHopfObj.cointegral`.

## Main results

* `StatementNotions.HabiroHopfObj.ribbonInv_comul`: `(r8)`.
* `StatementNotions.HabiroHopfObj.comul_integral`, `mulL_cointegral`, `cointegral_integral`,
  `cointegral_antipode`, `antipode_integral`: `(i1)`–`(i5)`.
-/

universe v u

open CategoryTheory MonoidalCategory CategoryTheory.BPHopfObj HandleCalculus.BP
open RibbonCopairing (mulL mulR pmul comp_mulL comp_mulR monodromy_comp)
open scoped MonObj ComonObj HopfObj

namespace StatementNotions

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] {X Y : C}

omit [BraidedCategory C] in
/-- Morphisms that agree on the left leg of a copairing with an inverse pairing are equal. -/
theorem cancel_copairing_left {w : 𝟙_ C ⟶ X ⊗ X} {p : X ⊗ X ⟶ 𝟙_ C}
    (hp : (λ_ X).inv ≫ w ▷ X ≫ (α_ X X X).hom ≫ X ◁ p ≫ (ρ_ X).hom = 𝟙 X) {f g : X ⟶ Y}
    (h : w ≫ f ▷ X = w ≫ g ▷ X) : f = g := by
  have e (k : X ⟶ Y) : k = (λ_ X).inv ≫ (w ≫ k ▷ X) ▷ X ≫ (α_ Y X X).hom ≫ Y ◁ p ≫ (ρ_ Y).hom := by
    calc k = ((λ_ X).inv ≫ w ▷ X ≫ (α_ X X X).hom ≫ X ◁ p ≫ (ρ_ X).hom) ≫ k := by
          rw [hp, Category.id_comp]
      _ = 𝟙 _ ⊗≫ w ▷ X ⊗≫ (X ◁ p ≫ k ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by
          rw [whisker_exchange]
          monoidal
  rw [e f, e g, h]

namespace HabiroHopfObj

variable (A : HabiroHopfObj X)

/-- The coproduct of the ribbon element. -/
theorem ribbon_comul : letI := A.hopf
    A.ribbon ≫ Δ[X] = A.copairing ≫ (A.ribbonIso.inv ⊗ₘ A.ribbonIso.inv) := by
  let := A.hopf
  rw [copairing_eq_ribbonIso]
  simp only [Category.assoc, tensorHom_comp_tensorHom, Iso.hom_inv_id, id_tensorHom_id,
    Category.comp_id]
  rw [ribbonIso_inv, one_comp_mulL_assoc]

/-- `(r8)`: the ribbon morphism and the coproduct. -/
theorem ribbonInv_comul : letI := A.hopf
    A.ribbonIso.inv ≫ Δ[X] =
      Δ[X] ≫ (β_ X X).inv ≫ monodromy A.copairing ≫ (A.ribbonIso.inv ⊗ₘ A.ribbonIso.inv) := by
  let := A.hopf
  rw [reassoc_of% A.comul_monodromy]
  calc _ = (λ_ X).inv ≫ ((A.ribbon ≫ Δ[X]) ⊗ₘ Δ[X]) ≫ tensorμ X X X X ≫ (μ[X] ⊗ₘ μ[X]) := by
        rw [ribbonIso_inv, mulL, Category.assoc, Category.assoc, BimonObj.mul_comul,
          ← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.id_comp]
    _ = _ := by
        rw [ribbon_comul, ← Category.comp_id Δ[X], ← tensorHom_comp_tensorHom, ← id_tensorHom_id]
        simp only [Category.assoc]
        rw [tensorμ_natural_assoc, tensorHom_comp_tensorHom, tensorHom_id, ribbonIso_inv,
          mulL_whiskerRight_mul, ← tensorHom_comp_tensorHom]
        simp

/-- The pairing with the ribbon element. -/
def ribbonForm : X ⟶ 𝟙_ C :=
  (ρ_ X).inv ≫ X ◁ A.ribbon ≫ A.pairing

/-- The pairing with the ribbon element on the right leg of the copairing. -/
theorem copairing_ribbonForm : A.copairing ≫ X ◁ A.ribbonForm ≫ (ρ_ X).hom = A.ribbon := by
  calc _ = 𝟙 _ ⊗≫ (A.copairing ▷ 𝟙_ C ≫ (X ⊗ X) ◁ A.ribbon) ⊗≫ X ◁ A.pairing ⊗≫ 𝟙 _ := by
        rw [ribbonForm]
        monoidal
    _ = A.ribbon ≫ (λ_ X).inv ≫ A.copairing ▷ X ≫ (α_ X X X).hom ≫ X ◁ A.pairing ≫ (ρ_ X).hom := by
        rw [← whisker_exchange]
        monoidal
    _ = _ := by rw [A.copairing_pairing, Category.comp_id]

/-- The pairing with the ribbon element is invariant under the antipode. -/
theorem antipode_ribbonForm : letI := A.hopf
    𝒮[X] ≫ A.ribbonForm = A.ribbonForm := by
  let := A.hopf
  refine cancel_copairing A.pairing_copairing ((cancel_mono (ρ_ X).hom).1 ?_)
  calc _ = (A.copairing ≫ X ◁ 𝒮[X]) ≫ X ◁ A.ribbonForm ≫ (ρ_ X).hom := by simp
    _ = (A.copairing ≫ X ◁ A.ribbonForm ≫ (ρ_ X).hom) ≫ 𝒮[X] := by
        rw [← copairing_antipode, Category.assoc, ← whisker_exchange_assoc]
        simp
    _ = _ := by rw [copairing_ribbonForm, A.ribbon_antipode, Category.assoc, copairing_ribbonForm]

/-- The pairing with the ribbon element on the left leg of the copairing. -/
theorem copairing_ribbonForm_left : A.copairing ≫ A.ribbonForm ▷ X ≫ (λ_ X).hom = A.ribbon := by
  let := A.hopf
  calc _ = (A.copairing ≫ (𝒮[X] ⊗ₘ 𝒮[X]) ≫ (β_ X X).hom) ≫ A.ribbonForm ▷ X ≫ (λ_ X).hom := by
        rw [copairing_reversal]
    _ = (A.copairing ≫ X ◁ (𝒮[X] ≫ A.ribbonForm) ≫ (ρ_ X).hom) ≫ 𝒮[X] := by
        rw [tensorHom_def]
        simp only [Category.assoc, ← BraidedCategory.braiding_naturality_right_assoc]
        simp only [braiding_leftUnitor, MonoidalCategory.whiskerLeft_comp, Category.assoc]
        rw [← rightUnitor_naturality, whisker_exchange_assoc, whisker_exchange_assoc]
    _ = _ := by rw [antipode_ribbonForm, copairing_ribbonForm, A.ribbon_antipode]

/-- The pairing of the unit with the ribbon element. -/
theorem one_ribbonForm : letI := A.hopf
    η[X] ≫ A.ribbonForm = 𝟙 (𝟙_ C) := by
  let := A.hopf
  calc _ = (A.copairing ≫ ε[X] ▷ X ≫ (λ_ X).hom) ≫ A.ribbonForm := by rw [copairing_counit_left]
    _ = (A.copairing ≫ X ◁ A.ribbonForm ≫ (ρ_ X).hom) ≫ ε[X] := by
        simp only [Category.assoc, ← leftUnitor_naturality, ← rightUnitor_naturality]
        rw [whisker_exchange_assoc, unitors_equal]
    _ = _ := by rw [copairing_ribbonForm, A.ribbon_counit]

/-- The pairing with the ribbon element on the first part of a coproduct. -/
theorem comul_ribbonForm : letI := A.hopf
    Δ[X] ≫ A.ribbonForm ▷ X ≫ (λ_ X).hom ≫ A.ribbonIso.inv =
      rightCoaction A.copairing ≫ A.ribbonForm ▷ X ≫ (λ_ X).hom := by
  let := A.hopf
  refine cancel_copairing_left A.copairing_pairing ?_
  trans A.ribbon ≫ Δ[X]
  · calc _ = 𝟙 _ ⊗≫ (A.copairing ≫ Δ[X] ▷ X ≫ (α_ X X X).hom) ≫ A.ribbonForm ▷ (X ⊗ X) ⊗≫
          A.ribbonIso.inv ▷ X := by monoidal
      _ = 𝟙 _ ⊗≫ A.copairing ⊗≫ X ◁ A.copairing ▷ X ⊗≫ ((X ⊗ X) ◁ μ[X] ≫
          A.ribbonForm ▷ X ▷ X) ⊗≫ A.ribbonIso.inv ▷ X := by
          rw [comul_copairing]
          monoidal
      _ = 𝟙 _ ⊗≫ A.copairing ⊗≫ (X ◁ (A.copairing ▷ X) ≫ A.ribbonForm ▷ ((X ⊗ X) ⊗ X)) ⊗≫
          (X ◁ μ[X] ≫ A.ribbonIso.inv ▷ X) := by
          rw [whisker_exchange]
          monoidal
      _ = 𝟙 _ ⊗≫ (A.copairing ≫ A.ribbonForm ▷ X ≫ (λ_ X).hom) ⊗≫ A.copairing ▷ X ⊗≫
          (X ◁ μ[X] ≫ A.ribbonIso.inv ▷ X) := by
          rw [whisker_exchange]
          monoidal
      _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ A.ribbon ≫ A.copairing ▷ X) ⊗≫ (X ◁ μ[X] ≫ A.ribbonIso.inv ▷ X) := by
          rw [copairing_ribbonForm_left]
          monoidal
      _ = A.copairing ≫ X ◁ mulR A.ribbon ≫ A.ribbonIso.inv ▷ X := by
          rw [whisker_exchange, mulR]
          monoidal
      _ = _ := by
          have h : mulL A.ribbon = mulR A.ribbon := A.ribbon_central
          rw [ribbon_comul, tensorHom_def', ribbonIso_inv, ← h]
  · symm
    calc _ = 𝟙 _ ⊗≫ (A.copairing ≫ insertCopairing A.copairing ≫ μ[X] ▷ (X ⊗ X)) ⊗≫
          A.ribbonForm ▷ (X ⊗ X) ⊗≫ 𝟙 (X ⊗ X) := by
          rw [rightCoaction, insertCopairing]
          monoidal
      _ = 𝟙 _ ⊗≫ A.copairing ⊗≫ (X ◁ Δ[X] ≫ A.ribbonForm ▷ (X ⊗ X)) ⊗≫ 𝟙 (X ⊗ X) := by
          rw [← A.copairing_comul]
          monoidal
      _ = (A.copairing ≫ A.ribbonForm ▷ X ≫ (λ_ X).hom) ≫ Δ[X] := by
          rw [whisker_exchange]
          monoidal
      _ = _ := by rw [copairing_ribbonForm_left]

/-- The inverse ribbon morphism commutes with the antipode. -/
theorem ribbonIso_inv_antipode : letI := A.hopf
    A.ribbonIso.inv ≫ 𝒮[X] = 𝒮[X] ≫ A.ribbonIso.inv := by
  let := A.hopf
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, ribbonIso_antipode]

/-- The coproduct of a product with the ribbon element. -/
theorem comul_ribbonInv : letI := A.hopf
    Δ[X] ≫ (A.ribbonIso.inv ⊗ₘ A.ribbonIso.inv) =
      A.ribbonIso.inv ≫ Δ[X] ≫ monodromy (A.copairing ≫ X ◁ 𝒮[X]) ≫ (β_ X X).hom := by
  let := A.hopf
  have hm : monodromy A.copairing ≫ (A.ribbonIso.inv ⊗ₘ A.ribbonIso.inv) =
      (A.ribbonIso.inv ⊗ₘ A.ribbonIso.inv) ≫ monodromy A.copairing := by
    have h : mulL A.ribbon = mulR A.ribbon := A.ribbon_central
    refine (tensorHom_monodromy ?_ (mulL_whiskerRight_mul _) _).symm
    rw [h, whiskerLeft_mulR_mul]
  have hi : monodromy A.copairing ≫ monodromy (A.copairing ≫ X ◁ 𝒮[X]) = 𝟙 (X ⊗ X) := by
    rw [monodromy_comp, monodromy_antipode A.copairing_comul A.copairing_counit_right,
      monodromy_one]
  rw [reassoc_of% A.ribbonInv_comul, reassoc_of% hm, reassoc_of% hi,
    ← BraidedCategory.braiding_inv_naturality_assoc, Iso.inv_hom_id, Category.comp_id]

/-- The pairing with the ribbon element after the inverse monodromy of a coproduct. -/
theorem comul_monodromy_ribbonForm : letI := A.hopf
    Δ[X] ≫ monodromy (A.copairing ≫ X ◁ 𝒮[X]) ≫ A.ribbonForm ▷ X ≫ (λ_ X).hom =
      A.ribbonForm ≫ A.ribbon := by
  let := A.hopf
  have h : A.ribbonIso.inv ▷ X ≫ μ[X] = μ[X] ≫ A.ribbonIso.inv := mulL_whiskerRight_mul _
  calc _ = 𝟙 _ ⊗≫ Δ[X] ⊗≫ X ◁ A.copairing ▷ X ⊗≫ ((X ⊗ X) ◁ 𝒮[X] ≫ μ[X] ▷ X) ▷ X ⊗≫
        (X ◁ μ[X] ≫ A.ribbonForm ▷ X) ⊗≫ 𝟙 X := by
        rw [monodromy, insertCopairing, tensorHom_def]
        monoidal
    _ = 𝟙 _ ⊗≫ Δ[X] ⊗≫ rightCoaction A.copairing ▷ X ⊗≫ (X ◁ 𝒮[X] ≫ A.ribbonForm ▷ X) ▷ X ⊗≫
        μ[X] := by
        rw [whisker_exchange, whisker_exchange, rightCoaction]
        monoidal
    _ = 𝟙 _ ⊗≫ Δ[X] ⊗≫ (rightCoaction A.copairing ≫ A.ribbonForm ▷ X ≫ (λ_ X).hom) ▷ X ⊗≫
        𝒮[X] ▷ X ≫ μ[X] := by
        rw [whisker_exchange]
        monoidal
    _ = 𝟙 _ ⊗≫ (Δ[X] ≫ Δ[X] ▷ X ≫ (α_ X X X).hom) ⊗≫ A.ribbonForm ▷ (X ⊗ X) ⊗≫
        (A.ribbonIso.inv ≫ 𝒮[X]) ▷ X ≫ μ[X] := by
        rw [← comul_ribbonForm]
        monoidal
    _ = 𝟙 _ ⊗≫ Δ[X] ⊗≫ (X ◁ Δ[X] ≫ A.ribbonForm ▷ (X ⊗ X)) ⊗≫ 𝒮[X] ▷ X ≫
        A.ribbonIso.inv ▷ X ≫ μ[X] := by
        rw [← ComonObj.comul_assoc, ribbonIso_inv_antipode]
        monoidal
    _ = 𝟙 _ ⊗≫ Δ[X] ⊗≫ A.ribbonForm ▷ X ⊗≫ (Δ[X] ≫ 𝒮[X] ▷ X ≫ μ[X]) ≫ A.ribbonIso.inv := by
        rw [whisker_exchange, h]
        monoidal
    _ = 𝟙 _ ⊗≫ Δ[X] ⊗≫ (A.ribbonForm ▷ X ≫ 𝟙_ C ◁ ε[X]) ⊗≫ η[X] ≫ A.ribbonIso.inv := by
        rw [HopfObj.antipode_left]
        monoidal
    _ = 𝟙 _ ⊗≫ (Δ[X] ≫ X ◁ ε[X]) ⊗≫ A.ribbonForm ⊗≫ η[X] ≫ A.ribbonIso.inv := by
        rw [← whisker_exchange]
        monoidal
    _ = _ := by
        rw [ComonObj.comul_counit, ribbonIso_inv, one_comp_mulL]
        monoidal

/-- The integral form. -/
def integral : X ⟶ 𝟙_ C :=
  A.ribbonIso.inv ≫ A.ribbonForm

/-- `(i1)`. -/
theorem comul_integral : letI := A.hopf
    Δ[X] ≫ X ◁ A.integral ≫ (ρ_ X).hom = A.integral ≫ η[X] := by
  let := A.hopf
  rw [← cancel_mono A.ribbonIso.inv]
  calc _ = (Δ[X] ≫ (A.ribbonIso.inv ⊗ₘ A.ribbonIso.inv)) ≫ X ◁ A.ribbonForm ≫ (ρ_ X).hom := by
        rw [tensorHom_def', integral]
        simp only [Category.assoc, ← rightUnitor_naturality, MonoidalCategory.whiskerLeft_comp]
        rw [whisker_exchange_assoc]
    _ = A.ribbonIso.inv ≫ A.ribbonForm ≫ A.ribbon := by
        rw [comul_ribbonInv, ← comul_monodromy_ribbonForm]
        simp only [Category.assoc, ← BraidedCategory.braiding_naturality_left_assoc,
          braiding_rightUnitor]
    _ = _ := by
        rw [integral, Category.assoc, Category.assoc, ribbonIso_inv, one_comp_mulL]

/-- `(i5)`: the integral form is invariant under the antipode. -/
theorem antipode_integral : letI := A.hopf
    𝒮[X] ≫ A.integral = A.integral := by
  let := A.hopf
  rw [integral, ← reassoc_of% A.ribbonIso_inv_antipode, antipode_ribbonForm]

/-- The integral element. -/
def cointegral : 𝟙_ C ⟶ X :=
  A.copairing ≫ A.integral ▷ X ≫ (λ_ X).hom

/-- `(i4)`: the integral element is invariant under the antipode. -/
theorem cointegral_antipode : letI := A.hopf
    A.cointegral ≫ 𝒮[X] = A.cointegral := by
  let := A.hopf
  calc _ = (A.copairing ≫ X ◁ 𝒮[X]) ≫ A.integral ▷ X ≫ (λ_ X).hom := by
        simp only [cointegral, Category.assoc, ← leftUnitor_naturality]
        rw [whisker_exchange_assoc]
    _ = _ := by
        rw [← copairing_antipode, Category.assoc, ← comp_whiskerRight_assoc, antipode_integral,
          cointegral]

/-- `(i2)`: the integral element absorbs from the left. -/
theorem mulL_cointegral : letI := A.hopf
    mulL A.cointegral = ε[X] ≫ A.cointegral := by
  let := A.hopf
  refine cancel_copairing A.pairing_copairing ?_
  calc _ = 𝟙 _ ⊗≫ A.copairing ⊗≫ X ◁ A.copairing ▷ X ⊗≫ X ◁ (A.integral ▷ (X ⊗ X)) ⊗≫
        X ◁ μ[X] := by
        rw [mulL, cointegral]
        monoidal
    _ = 𝟙 _ ⊗≫ A.copairing ⊗≫ X ◁ A.copairing ▷ X ⊗≫ X ◁ (X ◁ μ[X] ≫ A.integral ▷ X) ⊗≫
        𝟙 (X ⊗ X) := by
        rw [whisker_exchange]
        monoidal
    _ = 𝟙 _ ⊗≫ (A.copairing ≫ Δ[X] ▷ X ≫ (α_ X X X).hom) ⊗≫ X ◁ (A.integral ▷ X) ⊗≫
        𝟙 (X ⊗ X) := by
        rw [comul_copairing]
        monoidal
    _ = A.copairing ≫ (Δ[X] ≫ X ◁ A.integral ≫ (ρ_ X).hom) ▷ X := by monoidal
    _ = (A.copairing ≫ A.integral ▷ X ≫ (λ_ X).hom) ≫ (λ_ X).inv ≫ η[X] ▷ X := by
        rw [comul_integral]
        monoidal
    _ = (A.copairing ≫ X ◁ ε[X] ≫ (ρ_ X).hom) ≫ (ρ_ X).inv ≫ X ◁ A.cointegral := by
        rw [copairing_counit_right, ← cointegral, leftUnitor_inv_naturality_assoc,
          rightUnitor_inv_naturality_assoc, whisker_exchange, unitors_inv_equal]
    _ = _ := by monoidal

/-- `(i3)`: the integral form takes the value one on the integral element. -/
theorem cointegral_integral : A.cointegral ≫ A.integral = 𝟙 (𝟙_ C) := by
  let := A.hopf
  have h : A.cointegral ≫ A.ribbonIso.inv = A.cointegral := by
    have hc : mulL A.ribbon = mulR A.ribbon := A.ribbon_central
    rw [ribbonIso_inv, hc, comp_mulR, ← comp_mulL, mulL_cointegral, reassoc_of% A.ribbon_counit]
  have h' : A.ribbon ≫ A.integral = 𝟙 (𝟙_ C) := by
    rw [← A.ribbon_pairing, ← pmul, ← comp_mulL, tensorHom_def, integral, ribbonIso_inv, ribbonForm,
      ← Category.assoc, rightUnitor_inv_naturality_assoc, unitors_inv_equal, Category.assoc]
  calc _ = A.cointegral ≫ A.ribbonForm := by
        nth_rw 2 [← h]
        rw [integral, Category.assoc]
    _ = (A.copairing ≫ X ◁ A.ribbonForm ≫ (ρ_ X).hom) ≫ A.integral := by
        simp only [cointegral, Category.assoc, ← leftUnitor_naturality, ← rightUnitor_naturality]
        rw [whisker_exchange_assoc, unitors_equal]
    _ = _ := by rw [copairing_ribbonForm, h']

end HabiroHopfObj

end StatementNotions
