/-
Identities between the ribbon morphism, the copairing and the antipode of a BP Hopf algebra.
-/
import Canon.Lemmas.FurtherTheory.BPHopf.CopairingInverse
import Canon.Lemmas.FurtherTheory.BPHopf.Duality
import Canon.Lemmas.FurtherTheory.BPHopf.RibbonElement

/-!
# The ribbon morphism and the copairing of a BP Hopf algebra

The product of the two legs of the copairing is the square of the inverse ribbon morphism, and with
an antipode on one leg that of the ribbon morphism.

## Main results

* `FurtherTheory.BP.copairing_eq_antipode`: the copairing by the inverse ribbon morphism.
-/

universe v u

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj HopfObj

namespace FurtherTheory.BP

open BPHopfObj HandleCalculus HandleCalculus.BP

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] {X : C}
  (H : BPHopfObj X)

/-- The inverse ribbon morphism is linear for multiplication from the left. -/
theorem mul_ribbonInv' : letI := H.hopf
    X ◁ H.ribbon.inv ≫ μ[X] = μ[X] ≫ H.ribbon.inv := by
  let := H.hopf
  rw [Iso.eq_comp_inv, Category.assoc, ← mul_ribbon' H, whiskerLeft_inv_hom_assoc]

/-- `(p4)`: the copairing by the inverse ribbon morphism and the antipode. -/
theorem copairing_eq_antipode : letI := H.hopf
    H.copairing = η[X] ≫ H.ribbon.hom ≫ Δ[X] ≫ (H.ribbon.inv ⊗ₘ (H.ribbon.inv ≫ 𝒮[X])) := by
  let := H.hopf
  have hv := one_comp_mul H.ribbon_mul (mul_ribbon' H)
  have hi := one_comp_mul (ribbonInv_mul H) (mul_ribbonInv' H)
  obtain ⟨hc, h₁, h₂, he, hs, h5, -⟩ := isRibbonElement H
  have h := RibbonCopairing.eq_antipode_form hc h₁ h₂ he hs h5 H.copairing_comul
  rw [RibbonCopairing.mulL, RibbonCopairing.mulR, hi.1, hi.2] at h
  rw [← h, ← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp, ribbonInv_antipode,
    Category.assoc]

/-- The ribbon morphism on both factors of a product. -/
theorem ribbon_ribbon_mul : letI := H.hopf
    (H.ribbon.hom ⊗ₘ H.ribbon.hom) ≫ μ[X] = μ[X] ≫ H.ribbon.hom ≫ H.ribbon.hom := by
  let := H.hopf
  rw [tensorHom_def, Category.assoc, mul_ribbon', reassoc_of% H.ribbon_mul]

/-- The inverse ribbon morphism on both factors of a product. -/
theorem ribbonInv_ribbonInv_mul : letI := H.hopf
    (H.ribbon.inv ⊗ₘ H.ribbon.inv) ≫ μ[X] = μ[X] ≫ H.ribbon.inv ≫ H.ribbon.inv := by
  let := H.hopf
  rw [tensorHom_def, Category.assoc, mul_ribbonInv', reassoc_of% (ribbonInv_mul H)]

/-- The product of the two legs of the copairing is the inverse square of the ribbon element. -/
theorem copairing_mul : letI := H.hopf
    H.copairing ≫ μ[X] = η[X] ≫ H.ribbon.inv ≫ H.ribbon.inv := by
  let := H.hopf
  have e : (H.ribbon.inv ⊗ₘ (H.ribbon.inv ≫ 𝒮[X])) =
      X ◁ 𝒮[X] ≫ (H.ribbon.inv ⊗ₘ H.ribbon.inv) := by
    rw [ribbonInv_antipode, ← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]
  rw [copairing_eq_antipode H, e]
  simp only [Category.assoc, ribbonInv_ribbonInv_mul]
  rw [reassoc_of% (HopfObj.antipode_right X), reassoc_of% H.ribbon_counit,
    reassoc_of% (BimonObj.one_counit X)]

/-- The product of the two legs of the copairing, an antipode on one of them, is the square of the
ribbon element. -/
theorem copairing_antipode_mul : letI := H.hopf
    H.copairing ≫ X ◁ 𝒮[X] ≫ μ[X] = η[X] ≫ H.ribbon.hom ≫ H.ribbon.hom := by
  let := H.hopf
  have e : (H.ribbon.hom ⊗ₘ H.ribbon.hom) ≫ X ◁ 𝒮[X] =
      X ◁ 𝒮[X] ≫ (H.ribbon.hom ⊗ₘ H.ribbon.hom) := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, Category.id_comp,
      Category.comp_id, H.ribbon_antipode]
  have hε : H.ribbon.inv ≫ ε[X] = ε[X] := (Iso.inv_comp_eq _).2 H.ribbon_counit.symm
  rw [H.copairing_eq]
  simp only [Category.assoc]
  rw [reassoc_of% e, ribbon_ribbon_mul, reassoc_of% (HopfObj.antipode_right X), reassoc_of% hε,
    reassoc_of% (BimonObj.one_counit X)]

/-- The right coaction followed by the product is the inverse square of the ribbon morphism. -/
theorem rightCoaction_mul : letI := H.hopf
    rightCoaction H.copairing ≫ μ[X] = H.ribbon.inv ≫ H.ribbon.inv := by
  let := H.hopf
  calc _ = (ρ_ X).inv ≫ X ◁ (H.copairing ≫ μ[X]) ≫ μ[X] := by simp [rightCoaction]
    _ = _ := by
      rw [copairing_mul, whiskerLeft_comp, whiskerLeft_comp, Category.assoc, Category.assoc,
        mul_ribbonInv', reassoc_of% (mul_ribbonInv' H), MonObj.mul_one_assoc, Iso.inv_hom_id_assoc]

/-- The left coaction followed by the product is the inverse square of the ribbon morphism. -/
theorem leftCoaction_mul : letI := H.hopf
    leftCoaction H.copairing ≫ μ[X] = H.ribbon.inv ≫ H.ribbon.inv := by
  let := H.hopf
  calc _ = (λ_ X).inv ≫ (H.copairing ≫ μ[X]) ▷ X ≫ μ[X] := by simp [leftCoaction]
    _ = _ := by
      rw [copairing_mul, comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc,
        ribbonInv_mul, reassoc_of% (ribbonInv_mul H), MonObj.one_mul_assoc, Iso.inv_hom_id_assoc]

omit [BraidedCategory C] in
/-- The formula for the coproduct of the inverse ribbon morphism and that for the coproduct of the
ribbon morphism. -/
theorem inv_comul_iff [BraidedCategory C] {d : X ⟶ X ⊗ X} (v : X ≅ X) (m : X ⊗ X ≅ X ⊗ X) :
    v.inv ≫ d = d ≫ (β_ X X).inv ≫ m.hom ≫ (v.inv ⊗ₘ v.inv) ↔
      v.hom ≫ d = d ≫ (v.hom ⊗ₘ v.hom) ≫ m.inv ≫ (β_ X X).hom := by
  constructor
  · intro h
    rw [← cancel_epi v.inv, Iso.inv_hom_id_assoc, reassoc_of% h, tensorHom_comp_tensorHom_assoc]
    simp
  · intro h
    rw [← cancel_epi v.hom, Iso.hom_inv_id_assoc, reassoc_of% h]
    simp [tensorHom_comp_tensorHom]

/-- `(p12)`: the coproduct of the ribbon morphism. -/
theorem ribbon_comul : letI := H.hopf
    H.ribbon.hom ≫ Δ[X] = Δ[X] ≫ (H.ribbon.hom ⊗ₘ H.ribbon.hom) ≫
      monodromy (H.copairing ≫ X ◁ 𝒮[X]) ≫ (β_ X X).hom :=
  letI := H.hopf
  (inv_comul_iff H.ribbon (monodromyIso H)).1 H.ribbonInv_comul

/-- A morphism is recovered from its convolution product with the antipode. -/
theorem eq_of_conv_antipode [HopfObj X] {f g : X ⟶ X} (hg : g ▷ X ≫ μ[X] = μ[X] ≫ g)
    (h : Δ[X] ≫ (f ⊗ₘ 𝒮[X]) ≫ μ[X] = ε[X] ≫ η[X] ≫ g) : f = g := by
  have m : X ◁ μ[X] ≫ μ[X] = (α_ X X X).inv ≫ μ[X] ▷ X ≫ μ[X] := by simp
  calc f = 𝟙 _ ⊗≫ (Δ[X] ≫ X ◁ ε[X]) ⊗≫ f ▷ 𝟙_ C ≫ (X ◁ η[X] ≫ μ[X]) := by
        rw [ComonObj.comul_counit, MonObj.mul_one]
        monoidal
    _ = 𝟙 _ ⊗≫ Δ[X] ⊗≫ X ◁ (ε[X] ≫ η[X]) ⊗≫ f ▷ X ≫ μ[X] := by
        rw [← whisker_exchange_assoc]
        monoidal
    _ = 𝟙 _ ⊗≫ (Δ[X] ≫ X ◁ Δ[X]) ⊗≫ X ◁ 𝒮[X] ▷ X ⊗≫ (X ◁ μ[X] ≫ f ▷ X) ≫ μ[X] := by
        rw [← HopfObj.antipode_left]
        monoidal
    _ = 𝟙 _ ⊗≫ (Δ[X] ≫ X ◁ Δ[X] ≫ (α_ X X X).inv) ⊗≫ (X ◁ 𝒮[X] ≫ f ▷ X) ▷ X ⊗≫
        X ◁ μ[X] ≫ μ[X] := by
        rw [whisker_exchange]
        monoidal
    _ = 𝟙 _ ⊗≫ Δ[X] ⊗≫ (Δ[X] ≫ (f ⊗ₘ 𝒮[X]) ≫ μ[X]) ▷ X ≫ μ[X] := by
        rw [ComonObj.comul_assoc_assoc, m, tensorHom_def']
        monoidal
    _ = 𝟙 _ ⊗≫ (Δ[X] ≫ ε[X] ▷ X) ⊗≫ η[X] ▷ X ≫ g ▷ X ≫ μ[X] := by
        rw [h]
        monoidal
    _ = g := by
        rw [hg, ComonObj.counit_comul, MonObj.one_mul_assoc]
        monoidal

/-- A pair encircles a factor: the first element multiplies from the left, the second passes the
factor and multiplies from the right. -/
def encircle [MonObj X] (u : 𝟙_ C ⟶ X ⊗ X) : X ⟶ X :=
  (λ_ X).inv ≫ u ▷ X ≫ (α_ X X X).hom ≫ X ◁ ((β_ X X).inv ≫ μ[X]) ≫ μ[X]

/-- A pair encircles a factor also if the first element passes the factor. -/
theorem encircle_eq [MonObj X] (u : 𝟙_ C ⟶ X ⊗ X) :
    encircle u = (ρ_ X).inv ≫ X ◁ u ≫ (α_ X X X).inv ≫ ((β_ X X).hom ≫ μ[X]) ▷ X ≫ μ[X] := by
  have m : X ◁ μ[X] ≫ μ[X] = (α_ X X X).inv ≫ μ[X] ▷ X ≫ μ[X] := by simp
  calc _ = 𝟙 _ ⊗≫ ((β_ X (𝟙_ C)).hom ≫ u ▷ X) ⊗≫ X ◁ (β_ X X).inv ⊗≫ μ[X] ▷ X ≫ μ[X] := by
        rw [encircle, braiding_tensorUnit_right, whiskerLeft_comp, Category.assoc, m]
        monoidal
    _ = 𝟙 _ ⊗≫ X ◁ u ⊗≫ (β_ X X).hom ▷ X ⊗≫ X ◁ ((β_ X X).hom ≫ (β_ X X).inv) ⊗≫
        μ[X] ▷ X ≫ μ[X] := by
        rw [← BraidedCategory.braiding_naturality_right, BraidedCategory.braiding_tensor_right_hom]
        monoidal
    _ = _ := by
        rw [Iso.hom_inv_id]
        monoidal

/-- The double antipode of a factor, encircled by the copairing with an antipode, is its image under
the square of the ribbon morphism. -/
theorem antipode_sq_encircle : letI := H.hopf
    𝒮[X] ≫ 𝒮[X] ≫ encircle (H.copairing ≫ 𝒮[X] ▷ X) = H.ribbon.hom ≫ H.ribbon.hom := by
  let := H.hopf
  have hv : (H.ribbon.hom ≫ H.ribbon.hom) ▷ X ≫ μ[X] = μ[X] ≫ H.ribbon.hom ≫ H.ribbon.hom := by
    rw [comp_whiskerRight, Category.assoc, H.ribbon_mul, reassoc_of% H.ribbon_mul]
  refine eq_of_conv_antipode hv ?_
  have hA : Δ[X] ≫ (β_ X X).inv ≫ monodromy H.copairing ≫ 𝒮[X] ▷ X ≫ μ[X] =
      ε[X] ≫ η[X] ≫ H.ribbon.hom ≫ H.ribbon.hom := by
    have hε : H.ribbon.inv ≫ ε[X] = ε[X] := (Iso.inv_comp_eq _).2 H.ribbon_counit.symm
    have e : (H.ribbon.hom ⊗ₘ H.ribbon.hom) ≫ 𝒮[X] ▷ X =
        𝒮[X] ▷ X ≫ (H.ribbon.hom ⊗ₘ H.ribbon.hom) := by
      rw [← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, Category.id_comp,
        Category.comp_id, H.ribbon_antipode]
    calc _ = (Δ[X] ≫ (β_ X X).inv ≫ monodromy H.copairing ≫ (H.ribbon.inv ⊗ₘ H.ribbon.inv)) ≫
          (H.ribbon.hom ⊗ₘ H.ribbon.hom) ≫ 𝒮[X] ▷ X ≫ μ[X] := by
          simp [tensorHom_comp_tensorHom_assoc]
      _ = _ := by
          rw [← H.ribbonInv_comul, reassoc_of% e, ribbon_ribbon_mul, Category.assoc,
            reassoc_of% (HopfObj.antipode_left X), reassoc_of% hε]
  have hB : monodromy H.copairing ≫ 𝒮[X] ▷ X ≫ μ[X] =
      (𝒮[X] ≫ encircle (H.copairing ≫ 𝒮[X] ▷ X)) ▷ X ≫ μ[X] := by
    have m : X ◁ μ[X] ≫ μ[X] = (α_ X X X).inv ≫ μ[X] ▷ X ≫ μ[X] := by simp
    calc _ = 𝟙 _ ⊗≫ X ◁ H.copairing ▷ X ⊗≫ μ[X] ▷ (X ⊗ X) ⊗≫ (X ◁ μ[X] ≫ 𝒮[X] ▷ X) ≫ μ[X] := by
          rw [monodromy, insertCopairing, tensorHom_def]
          monoidal
      _ = 𝟙 _ ⊗≫ X ◁ H.copairing ▷ X ⊗≫ ((μ[X] ≫ 𝒮[X]) ▷ X ≫ μ[X]) ▷ X ≫ μ[X] := by
          rw [whisker_exchange, Category.assoc, m]
          monoidal
      _ = 𝟙 _ ⊗≫ ((X ◁ H.copairing ≫ 𝒮[X] ▷ (X ⊗ X)) ⊗≫ X ◁ 𝒮[X] ▷ X ⊗≫
          ((β_ X X).hom ≫ μ[X]) ▷ X ≫ μ[X]) ▷ X ≫ μ[X] := by
          rw [HopfObj.mul_antipode, tensorHom_def]
          monoidal
      _ = _ := by
          rw [encircle_eq, whisker_exchange]
          monoidal
  set L := encircle (H.copairing ≫ 𝒮[X] ▷ X)
  calc _ = Δ[X] ≫ (𝒮[X] ⊗ₘ 𝒮[X]) ≫ (𝒮[X] ≫ L) ▷ X ≫ μ[X] := by
        rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.comp_id]
    _ = (Δ[X] ≫ (β_ X X).hom ≫ (𝒮[X] ⊗ₘ 𝒮[X])) ≫ (β_ X X).inv ≫ (𝒮[X] ≫ L) ▷ X ≫ μ[X] := by
        rw [← BraidedCategory.braiding_naturality]
        simp
    _ = 𝒮[X] ≫ Δ[X] ≫ (β_ X X).inv ≫ monodromy H.copairing ≫ 𝒮[X] ▷ X ≫ μ[X] := by
        rw [hB, ← HopfObj.antipode_comul, Category.assoc]
    _ = _ := by rw [hA, reassoc_of% (HopfObj.antipode_counit X)]

/-- Encircling by one pair and then by another is encircling by the first nested in the second. -/
theorem encircle_comp [MonObj X] (p q : 𝟙_ C ⟶ X ⊗ X) :
    encircle p ≫ encircle q = encircle (q ≫ monodromy p) := by
  have m : X ◁ μ[X] ≫ μ[X] = (α_ X X X).inv ≫ μ[X] ▷ X ≫ μ[X] := by simp
  calc _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ encircle p ≫ q ▷ X) ⊗≫ X ◁ ((β_ X X).inv ≫ μ[X]) ≫ μ[X] := by
        rw [encircle.eq_def q]
        monoidal
    _ = 𝟙 _ ⊗≫ q ▷ X ⊗≫ X ◁ ((X ◁ encircle p ≫ (β_ X X).inv) ≫ μ[X]) ≫ μ[X] := by
        rw [whisker_exchange]
        monoidal
    _ = 𝟙 _ ⊗≫ q ▷ X ⊗≫ X ◁ ((β_ X X).inv ≫ encircle p ▷ X ≫ μ[X]) ≫ μ[X] := by
        rw [BraidedCategory.braiding_inv_naturality_right, Category.assoc]
    _ = 𝟙 _ ⊗≫ q ▷ X ⊗≫ X ◁ (𝟙_ C ◁ (β_ X X).inv ≫ p ▷ (X ⊗ X)) ⊗≫
        X ◁ (X ◁ ((β_ X X).inv ≫ μ[X]) ≫ μ[X]) ▷ X ⊗≫ X ◁ μ[X] ≫ μ[X] := by
        rw [encircle]
        monoidal
    _ = 𝟙 _ ⊗≫ q ▷ X ⊗≫ X ◁ (p ▷ (X ⊗ X) ≫ (X ⊗ X) ◁ (β_ X X).inv) ⊗≫
        X ◁ (X ◁ ((β_ X X).inv ≫ μ[X]) ≫ μ[X]) ▷ X ⊗≫ X ◁ μ[X] ≫ μ[X] := by
        rw [whisker_exchange]
    _ = 𝟙 _ ⊗≫ q ▷ X ⊗≫ X ◁ p ▷ (X ⊗ X) ⊗≫ X ◁ X ◁ (X ◁ (β_ X X).inv ⊗≫ (β_ X X).inv ▷ X) ⊗≫
        X ◁ X ◁ μ[X] ▷ X ⊗≫ X ◁ (μ[X] ▷ X ≫ μ[X]) ≫ μ[X] := by
        monoidal
    _ = 𝟙 _ ⊗≫ q ▷ X ⊗≫ X ◁ p ▷ (X ⊗ X) ⊗≫ X ◁ X ◁ (X ◁ (β_ X X).inv ⊗≫ (β_ X X).inv ▷ X) ⊗≫
        X ◁ X ◁ μ[X] ▷ X ⊗≫ X ◁ X ◁ μ[X] ⊗≫ (X ◁ μ[X] ≫ μ[X]) := by
        rw [MonObj.mul_assoc]
        monoidal
    _ = 𝟙 _ ⊗≫ q ▷ X ⊗≫ X ◁ p ▷ (X ⊗ X) ⊗≫ X ◁ X ◁ (X ◁ (β_ X X).inv ⊗≫ (β_ X X).inv ▷ X) ⊗≫
        X ◁ X ◁ (X ◁ μ[X] ≫ μ[X]) ⊗≫ μ[X] ▷ X ≫ μ[X] := by
        rw [m]
        monoidal
    _ = 𝟙 _ ⊗≫ q ▷ X ⊗≫ X ◁ p ▷ (X ⊗ X) ⊗≫
        ((X ⊗ X) ◁ ((β_ X (X ⊗ X)).inv ≫ X ◁ μ[X] ≫ μ[X]) ≫ μ[X] ▷ X) ≫ μ[X] := by
        rw [BraidedCategory.braiding_tensor_right_inv]
        monoidal
    _ = _ := by
        rw [whisker_exchange, ← BraidedCategory.braiding_inv_naturality_left_assoc, encircle,
          monodromy, insertCopairing, tensorHom_def]
        monoidal

/-- The pair of units encircles trivially. -/
theorem encircle_one [MonObj X] :
    encircle ((λ_ (𝟙_ C)).inv ≫ (η[X] ⊗ₘ η[X])) = 𝟙 X := by
  calc _ = 𝟙 _ ⊗≫ η[X] ▷ X ⊗≫ X ◁ ((η[X] ▷ X ≫ (β_ X X).inv) ≫ μ[X]) ≫ μ[X] := by
        rw [encircle, tensorHom_def]
        monoidal
    _ = 𝟙 _ ⊗≫ (η[X] ▷ X ≫ μ[X]) := by
        rw [BraidedCategory.braiding_inv_naturality_left, braiding_inv_tensorUnit_right,
          Category.assoc, MonObj.mul_one]
        monoidal
    _ = _ := by
        rw [MonObj.one_mul]
        monoidal

/-- The image of a factor under the square of the ribbon morphism, encircled by the copairing, is
its double antipode. -/
theorem ribbon_sq_encircle : letI := H.hopf
    H.ribbon.hom ≫ H.ribbon.hom ≫ encircle H.copairing = 𝒮[X] ≫ 𝒮[X] := by
  let := H.hopf
  have h := congrArg (· ≫ encircle H.copairing) (antipode_sq_encircle H)
  simp only [Category.assoc, encircle_comp] at h
  rw [← h, copairing_antipode, monodromy_antipode H.copairing_comul (copairing_counit_right H),
    encircle_one, Category.comp_id]

end FurtherTheory.BP
