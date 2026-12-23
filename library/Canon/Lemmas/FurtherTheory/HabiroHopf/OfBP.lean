/-
A factorizable anomaly-free BP Hopf algebra is a Habiro Hopf algebra.
-/
import Canon.CategoryTheory.Monoidal.BPHopf.Factorizable
import Canon.Lemmas.FurtherTheory.BPHopf.CopairingInverse
import Canon.Lemmas.FurtherTheory.BPHopf.Symmetry
import Canon.Lemmas.FurtherTheory.HabiroHopf.Carried
import Canon.Lemmas.FurtherTheory.HabiroHopf.CocommutativeLinear

/-!
# A factorizable anomaly-free BP Hopf algebra is a Habiro Hopf algebra

The integral form of the product contracts one copairing inside another to the coevaluation
`Δ ∘ Λ`, so the copairing has an inverse pairing.  The ribbon element is the image of the unit under
the inverse ribbon morphism.

## Main definitions

* `StatementNotions.pairingOfBP H`: the pairing inverse to the copairing.
* `StatementNotions.HabiroHopfObj.ofBP H hf hn`: the Habiro Hopf algebra.
-/

universe v u

open CategoryTheory MonoidalCategory MonoidalOpposite HandleCalculus HandleCalculus.BP BPHopfObj
open RibbonCopairing (mulL pmul comp_mulL)
open scoped MonObj ComonObj HopfObj

namespace StatementNotions

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] {X : C}
  (H : BPHopfObj X)

/-- The pairing `(ev) ∘ (id ⊗ (λ ∘ μ) ⊗ id) ∘ (id ⊗ id ⊗ w)`. -/
def pairingOfBP : X ⊗ X ⟶ 𝟙_ C :=
  letI := H.hopf
  𝟙 _ ⊗≫ X ◁ (X ◁ H.copairing ⊗≫ (μ[X] ≫ H.integral) ▷ X) ⊗≫ (integrals H).ev

variable {H}

/-- A copairing inside another, contracted by the integral form of the product, is the
coevaluation. -/
theorem copairing_contract (hf : H.IsFactorizable) : letI := H.hopf
    H.copairing ≫ insertCopairing H.copairing ≫ (μ[X] ≫ H.integral) ▷ (X ⊗ X) ≫ (λ_ (X ⊗ X)).hom =
      (integrals H).coev := by
  let := H.hopf
  calc _ = (H.copairing ≫ insertCopairing H.copairing ≫ μ[X] ▷ (X ⊗ X)) ≫
        H.integral ▷ (X ⊗ X) ≫ (λ_ (X ⊗ X)).hom := by simp
    _ = H.copairing ≫ (X ◁ Δ[X] ≫ H.integral ▷ (X ⊗ X)) ≫ (λ_ (X ⊗ X)).hom := by
        rw [← H.copairing_comul]
        simp
    _ = (H.copairing ≫ H.integral ▷ X ≫ (λ_ X).hom) ≫ Δ[X] := by
        rw [whisker_exchange]
        simp
    _ = _ := by
        rw [show H.copairing ≫ H.integral ▷ X ≫ (λ_ X).hom = H.cointegral from hf]
        rfl

/-- `(h7')`: the pairing is inverse to the copairing on one side. -/
theorem pairing_copairing_ofBP (hf : H.IsFactorizable) :
    (ρ_ X).inv ≫ X ◁ H.copairing ≫ (α_ X X X).inv ≫ pairingOfBP H ▷ X ≫ (λ_ X).hom = 𝟙 X := by
  let := H.hopf
  calc _ = (ρ_ X).inv ≫ X ◁ (H.copairing ≫ insertCopairing H.copairing ≫
        (μ[X] ≫ H.integral) ▷ (X ⊗ X) ≫ (λ_ (X ⊗ X)).hom) ≫ (α_ X X X).inv ≫
          (integrals H).ev ▷ X ≫ (λ_ X).hom := by
        rw [pairingOfBP, insertCopairing]
        monoidal
    _ = _ := by
        rw [copairing_contract hf]
        exact (integrals H).zigzag_left

/-- `(f')`: the integral form on the other factor of the copairing. -/
theorem copairing_integral_right (hf : H.IsFactorizable) :
    H.copairing ≫ X ◁ H.integral ≫ (ρ_ X).hom = H.cointegral := by
  let := H.hopf
  have hf' : H.copairing ≫ H.integral ▷ X ≫ (λ_ X).hom = H.cointegral := hf
  calc _ = (H.copairing ≫ (𝒮[X] ⊗ₘ 𝒮[X]) ≫ (β_ X X).hom) ≫ X ◁ H.integral ≫ (ρ_ X).hom := by
        rw [copairing_reversal]
    _ = H.copairing ≫ (𝒮[X] ⊗ₘ 𝒮[X]) ≫ H.integral ▷ X ≫ (λ_ X).hom := by
        rw [Category.assoc, Category.assoc, ← BraidedCategory.braiding_naturality_left_assoc,
          braiding_rightUnitor]
    _ = (H.copairing ≫ (𝒮[X] ≫ H.integral) ▷ X ≫ (λ_ X).hom) ≫ 𝒮[X] := by
        rw [tensorHom_def]
        simp only [Category.assoc, comp_whiskerRight, ← leftUnitor_naturality]
        rw [whisker_exchange_assoc]
    _ = _ := by rw [H.antipode_integral, hf', H.cointegral_antipode]

/-- `(h7)`: the pairing is inverse to the copairing on the other side. -/
theorem copairing_pairing_ofBP (hf : H.IsFactorizable) :
    (λ_ X).inv ≫ H.copairing ▷ X ≫ (α_ X X X).hom ≫ X ◁ pairingOfBP H ≫ (ρ_ X).hom = 𝟙 X := by
  have hf' : (mirror H).IsFactorizable := Quiver.Hom.unmop_inj (copairing_integral_right hf)
  have h := congrArg Quiver.Hom.unmop (pairing_copairing_ofBP hf')
  have h' : (λ_ X).inv ≫ H.copairing ▷ X ≫ (α_ X X X).hom ≫ X ◁ (pairingOfBP (mirror H)).unmop ≫
    (ρ_ X).hom = 𝟙 X := h
  rwa [pairing_unique (pairing_copairing_ofBP hf) h']

section Functional

variable {w : 𝟙_ C ⟶ X ⊗ X} {p : X ⊗ X ⟶ 𝟙_ C}

omit [BraidedCategory C] in
/-- A functional is the pairing with its value on the right leg of the copairing. -/
theorem pairing_right
    (h : (ρ_ X).inv ≫ X ◁ w ≫ (α_ X X X).inv ≫ p ▷ X ≫ (λ_ X).hom = 𝟙 X) (φ : X ⟶ 𝟙_ C) :
    (ρ_ X).inv ≫ X ◁ (w ≫ X ◁ φ ≫ (ρ_ X).hom) ≫ p = φ := by
  calc _ = 𝟙 _ ⊗≫ X ◁ w ⊗≫ ((X ⊗ X) ◁ φ ≫ p ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by monoidal
    _ = ((ρ_ X).inv ≫ X ◁ w ≫ (α_ X X X).inv ≫ p ▷ X ≫ (λ_ X).hom) ≫ φ := by
        rw [whisker_exchange]
        monoidal
    _ = φ := by rw [h, Category.id_comp]

omit [BraidedCategory C] in
/-- A functional is the pairing with its value on the left leg of the copairing. -/
theorem pairing_left
    (h : (λ_ X).inv ≫ w ▷ X ≫ (α_ X X X).hom ≫ X ◁ p ≫ (ρ_ X).hom = 𝟙 X) (φ : X ⟶ 𝟙_ C) :
    (λ_ X).inv ≫ (w ≫ φ ▷ X ≫ (λ_ X).hom) ▷ X ≫ p = φ := by
  calc _ = 𝟙 _ ⊗≫ w ▷ X ⊗≫ (φ ▷ (X ⊗ X) ≫ 𝟙_ C ◁ p) ⊗≫ 𝟙 _ := by monoidal
    _ = ((λ_ X).inv ≫ w ▷ X ≫ (α_ X X X).hom ≫ X ◁ p ≫ (ρ_ X).hom) ≫ φ := by
        rw [← whisker_exchange]
        monoidal
    _ = φ := by rw [h, Category.id_comp]

end Functional

/-- The coproduct of the image of the unit under the ribbon morphism. -/
theorem one_ribbon_comul : letI := H.hopf
    η[X] ≫ H.ribbon.hom ≫ Δ[X] =
      (H.copairing ≫ X ◁ 𝒮[X]) ≫ (H.ribbon.hom ⊗ₘ H.ribbon.hom) ≫ (β_ X X).hom := by
  let := H.hopf
  have h : H.ribbon.hom ≫ Δ[X] ≫ (β_ X X).inv ≫ monodromy H.copairing =
      Δ[X] ≫ (H.ribbon.hom ⊗ₘ H.ribbon.hom) := by
    rw [← cancel_mono (H.ribbon.inv ⊗ₘ H.ribbon.inv), ← cancel_epi H.ribbon.inv]
    simp [H.ribbonInv_comul]
  have h' : H.ribbon.hom ≫ Δ[X] = Δ[X] ≫ (H.ribbon.hom ⊗ₘ H.ribbon.hom) ≫
      monodromy (H.copairing ≫ X ◁ 𝒮[X]) ≫ (β_ X X).hom := by
    rw [← reassoc_of% h, ← monodromyIso_hom, ← monodromyIso_inv, Iso.hom_inv_id_assoc,
      Iso.inv_hom_id, Category.comp_id]
  rw [h', reassoc_of% tensorHom_monodromy (mul_ribbon' H) H.ribbon_mul (H.copairing ≫ X ◁ 𝒮[X]),
    reassoc_of% Bimon.one_comul X, one_monodromy_assoc]

/-- The ribbon morphism before the integral form, on the right leg of the copairing. -/
theorem copairing_ribbon_integral (hn : H.IsAnomalyFree) : letI := H.hopf
    H.copairing ≫ X ◁ (H.ribbon.hom ≫ H.integral) ≫ (ρ_ X).hom = η[X] ≫ H.ribbon.inv := by
  let := H.hopf
  have hn' : η[X] ≫ H.ribbon.hom ≫ H.integral = 𝟙 _ := hn
  rw [← cancel_mono H.ribbon.hom]
  have hl : Δ[X] ≫ H.integral ▷ X ≫ (λ_ X).hom = H.integral ≫ η[X] := (integrals H).comul_lam'
  have hs : 𝒮[X] ≫ H.ribbon.hom ≫ H.integral = H.ribbon.hom ≫ H.integral := by
    rw [← reassoc_of% H.ribbon_antipode, H.antipode_integral]
  calc _ = H.copairing ≫ H.ribbon.hom ▷ X ≫ X ◁ (𝒮[X] ≫ H.ribbon.hom ≫ H.integral) ≫
        (ρ_ X).hom := by
        rw [hs, ← whisker_exchange_assoc]
        simp
    _ = ((H.copairing ≫ X ◁ 𝒮[X]) ≫ (H.ribbon.hom ⊗ₘ H.ribbon.hom) ≫ (β_ X X).hom) ≫
        H.integral ▷ X ≫ (λ_ X).hom := by
        simp only [Category.assoc]
        rw [← BraidedCategory.braiding_naturality_right_assoc, braiding_leftUnitor, tensorHom_def]
        simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp]
        rw [whisker_exchange_assoc]
    _ = η[X] ≫ H.ribbon.hom ≫ H.integral ≫ η[X] := by
        rw [← one_ribbon_comul, Category.assoc, Category.assoc, hl]
    _ = _ := by
        rw [reassoc_of% hn']
        simp

/-- The image of the unit under the inverse ribbon morphism pairs as the ribbon morphism followed by
the integral form. -/
theorem pairingOfBP_ribbon (hf : H.IsFactorizable) (hn : H.IsAnomalyFree) : letI := H.hopf
    (ρ_ X).inv ≫ X ◁ (η[X] ≫ H.ribbon.inv) ≫ pairingOfBP H = H.ribbon.hom ≫ H.integral := by
  let := H.hopf
  rw [← copairing_ribbon_integral hn]
  exact pairing_right (pairing_copairing_ofBP hf) _

/-- `(n̄)`: the integral form takes the value one on the image of the unit under the inverse ribbon
morphism. -/
theorem one_ribbonInv_integral (hf : H.IsFactorizable) (hn : H.IsAnomalyFree) : letI := H.hopf
    η[X] ≫ H.ribbon.inv ≫ H.integral = 𝟙 (𝟙_ C) := by
  let := H.hopf
  have h := pairing_left (copairing_pairing_ofBP hf) H.integral
  rw [show H.copairing ≫ H.integral ▷ X ≫ (λ_ X).hom = H.cointegral from hf] at h
  calc _ = (η[X] ≫ H.ribbon.inv) ≫ (λ_ X).inv ≫ H.cointegral ▷ X ≫ pairingOfBP H := by
        rw [h, Category.assoc]
    _ = H.cointegral ≫ (ρ_ X).inv ≫ X ◁ (η[X] ≫ H.ribbon.inv) ≫ pairingOfBP H := by
        rw [leftUnitor_inv_naturality_assoc, rightUnitor_inv_naturality_assoc,
          whisker_exchange_assoc, unitors_inv_equal]
    _ = _ := by
        rw [pairingOfBP_ribbon hf hn, ← Category.assoc, cointegral_ribbon, H.cointegral_integral]

omit [BraidedCategory C] in
/-- Multiplication by the image of the unit under a morphism that is linear for multiplication from
the right. -/
theorem mulL_one_comp [MonObj X] {f : X ⟶ X} (h : f ▷ X ≫ μ[X] = μ[X] ≫ f) :
    mulL (η[X] ≫ f) = f := by
  rw [mulL, comp_whiskerRight_assoc, h, MonObj.one_mul_assoc, Iso.inv_hom_id_assoc]

/-- The inverse ribbon morphism is linear for multiplication from the left. -/
theorem mul_ribbonInv : letI := H.hopf
    X ◁ H.ribbon.inv ≫ μ[X] = μ[X] ≫ H.ribbon.inv := by
  let := H.hopf
  rw [← cancel_epi (X ◁ H.ribbon.hom), ← whiskerLeft_comp_assoc, Iso.hom_inv_id, whiskerLeft_id,
    Category.id_comp, reassoc_of% mul_ribbon' H, Iso.hom_inv_id, Category.comp_id]

/-- The copairing with the inverse crossing. -/
theorem copairing_braiding_inv : letI := H.hopf
    H.copairing ≫ (β_ X X).inv = H.copairing ≫ X ◁ (𝒮[X] ≫ 𝒮[X]) := by
  let := H.hopf
  rw [Iso.comp_inv_eq]
  nth_rw 1 [← copairing_reversal H]
  rw [tensorHom_def, Category.assoc, reassoc_of% copairing_antipode H,
    MonoidalCategory.whiskerLeft_comp, Category.assoc, Category.assoc]

/-- A crossing before a pairing on the right. -/
theorem braiding_whiskerRight_pairing (p : X ⊗ X ⟶ 𝟙_ C) :
    (α_ X X X).inv ≫ (β_ X X).hom ▷ X ≫ (α_ X X X).hom ≫ X ◁ p ≫ (ρ_ X).hom =
      X ◁ (β_ X X).inv ≫ (α_ X X X).inv ≫ p ▷ X ≫ (λ_ X).hom := by
  have h := BraidedCategory.braiding_naturality_left p X
  rw [BraidedCategory.braiding_tensor_left_hom] at h
  rw [← cancel_epi (X ◁ (β_ X X).hom), ← whiskerLeft_comp_assoc, Iso.hom_inv_id, whiskerLeft_id,
    Category.id_comp, ← cancel_epi (α_ X X X).hom, Iso.hom_inv_id_assoc, ← braiding_rightUnitor,
    reassoc_of% h]

/-- A factorizable anomaly-free BP Hopf algebra is a Habiro Hopf algebra. -/
def HabiroHopfObj.ofBP (H : BPHopfObj X) (hf : H.IsFactorizable) (hn : H.IsAnomalyFree) :
    HabiroHopfObj X :=
  letI := H.hopf
  { hopf := H.hopf
    antipodeInv := H.antipodeInv
    antipode_antipodeInv := H.antipode_antipodeInv
    antipodeInv_antipode := H.antipodeInv_antipode
    copairing := H.copairing
    pairing := pairingOfBP H
    ribbon := η[X] ≫ H.ribbon.inv
    ribbonInv := η[X] ≫ H.ribbon.hom
    isBraidedCocommutative := by
      have h := adOp_cocomm H
      rwa [(adOp_eq H).trans adjointAct_eq_convRight] at h
    ribbon_central := by
      rw [whiskerLeft_comp_assoc, mul_ribbonInv, MonObj.mul_one_assoc, Iso.inv_hom_id_assoc]
      exact mulL_one_comp (ribbonInv_mul H)
    ribbon_ribbonInv := by
      rw [← pmul, ← comp_mulL, mulL_one_comp (ribbonInv_mul H), Category.assoc, Iso.hom_inv_id,
        Category.comp_id]
    ribbon_counit := by
      rw [← H.ribbon_counit, Category.assoc, Iso.inv_hom_id_assoc, BimonObj.one_counit]
    ribbon_antipode := by
      rw [Category.assoc, ribbonInv_antipode, HopfObj.one_antipode_assoc]
    copairing_eq := by
      have h : (ρ_ X).inv ≫ X ◁ (η[X] ≫ H.ribbon.hom) ≫ μ[X] = H.ribbon.hom := by
        rw [whiskerLeft_comp_assoc, mul_ribbon' H, MonObj.mul_one_assoc, Iso.inv_hom_id_assoc]
      have h' : (λ_ X).inv ≫ (η[X] ≫ H.ribbon.hom) ▷ X ≫ μ[X] = H.ribbon.hom :=
        mulL_one_comp H.ribbon_mul
      rw [h, h', Category.assoc]
      exact H.copairing_eq
    copairing_comul := H.copairing_comul
    copairing_pairing := copairing_pairing_ofBP hf
    pairing_copairing := pairing_copairing_ofBP hf
    ribbon_pairing := by
      rw [← pmul, ← comp_mulL, mulL_one_comp (ribbonInv_mul H), tensorHom_def, unitors_inv_equal,
        Category.assoc, ← rightUnitor_inv_naturality_assoc, pairingOfBP_ribbon hf hn,
        Category.assoc, Category.assoc, Iso.inv_hom_id_assoc]
      exact one_ribbonInv_integral hf hn
    antipode_antipode := by
      rw [braiding_whiskerRight_pairing, ← whiskerLeft_comp_assoc, copairing_braiding_inv,
        whiskerLeft_comp_assoc, associator_inv_naturality_right_assoc, whisker_exchange_assoc,
        leftUnitor_naturality, reassoc_of% pairing_copairing_ofBP hf] }

end StatementNotions
