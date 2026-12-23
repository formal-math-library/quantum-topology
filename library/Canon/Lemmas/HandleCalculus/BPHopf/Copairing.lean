/-
The ribbon morphism and the copairing of a BP Hopf algebra.
-/
import Canon.Lemmas.HandleCalculus.BPHopf.Integrals
import Canon.Lemmas.CategoryTheory.Monoidal.HopfPairing

/-!
# The copairing of a BP Hopf algebra

The ribbon morphism is linear on both sides, so the copairing is normalised by the counit and
invariant under reversal by the antipode; the law `(r7)` of the right leg then gives that of the
left one.

## Main results

* `HandleCalculus.BP.mul_ribbon'`: `(r5')`.
* `HandleCalculus.BP.comul_left_of_reversal`: the law of one leg gives that of the other.
* `HandleCalculus.BP.copairing_comul'`: `(r7')`.
-/

universe v u

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj HopfObj

namespace HandleCalculus.BP

open CategoryTheory.BPHopfObj

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] {X : C}
  (H : BPHopfObj X)

/-- The integrals of a BP Hopf algebra. -/
def integrals : @Integrals C _ _ _ X H.hopf :=
  letI := H.hopf
  ⟨H.antipodeInv, H.antipode_antipodeInv, H.antipodeInv_antipode, H.integral, H.cointegral,
    H.comul_integral, H.cointegral_mul, H.cointegral_integral, H.cointegral_antipode,
    H.antipode_integral⟩

section

variable [HopfObj X]

/-- Pairs of antipodes cancel against pairs of their inverses. -/
theorem antipode_tensor_cancel {Y : C} (I : Integrals X) {f g : X ⊗ X ⟶ Y}
    (h : (𝒮[X] ⊗ₘ 𝒮[X]) ≫ f = (𝒮[X] ⊗ₘ 𝒮[X]) ≫ g) : f = g := by
  have h' := congrArg ((I.antiInv ⊗ₘ I.antiInv) ≫ ·) h
  simpa only [← Category.assoc, tensorHom_comp_tensorHom, I.antiInv_antipode,
    MonoidalCategory.id_tensorHom_id, Category.id_comp] using h'

omit [HopfObj X] in
/-- An element nested inside a pair, reversed as a whole, is the reversed element inside the
reversed pair. -/
theorem reversal_nested (u : 𝟙_ C ⟶ X ⊗ X) :
    ((ρ_ X).inv ≫ X ◁ u) ▷ X ≫ ((β_ X (X ⊗ X)).hom ≫ (β_ X X).hom ▷ X) ▷ X ≫
        (β_ ((X ⊗ X) ⊗ X) X).hom =
      (β_ X X).hom ≫ X ◁ ((λ_ X).inv ≫ (u ≫ (β_ X X).hom) ▷ X) := by
  rw [← BraidedCategory.braiding_naturality_left, ← comp_whiskerRight_assoc, Category.assoc,
    BraidedCategory.braiding_naturality_right_assoc, braiding_tensorUnit_right]
  simp

end

/-- `(r5')`: the ribbon morphism is linear for multiplication from the left. -/
theorem mul_ribbon' : letI := H.hopf
    X ◁ H.ribbon.hom ≫ μ[X] = μ[X] ≫ H.ribbon.hom := by
  let := H.hopf
  have h := congrArg (· ≫ 𝒮[X]) H.ribbon_mul
  simp only [Category.assoc, HopfObj.mul_antipode, H.ribbon_antipode] at h
  rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, H.ribbon_antipode, Category.id_comp,
    reassoc_of% (HopfObj.mul_antipode X)] at h
  have e : (𝒮[X] ≫ H.ribbon.hom ⊗ₘ 𝒮[X]) ≫ (β_ X X).hom ≫ μ[X] =
      (𝒮[X] ⊗ₘ 𝒮[X]) ≫ (β_ X X).hom ≫ X ◁ H.ribbon.hom ≫ μ[X] := by
    rw [← BraidedCategory.braiding_naturality_left_assoc, ← tensorHom_id,
      tensorHom_comp_tensorHom_assoc, Category.comp_id]
  rw [e] at h
  exact (cancel_epi (β_ X X).hom).1 (antipode_tensor_cancel (integrals H) h)

/-- The inverse ribbon morphism commutes with the antipode. -/
theorem ribbonInv_antipode : letI := H.hopf
    H.ribbon.inv ≫ 𝒮[X] = 𝒮[X] ≫ H.ribbon.inv := by
  let := H.hopf
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, H.ribbon_antipode]

/-- The counit on the right leg of the copairing gives the unit. -/
theorem copairing_counit_right : letI := H.hopf
    H.copairing ≫ X ◁ ε[X] ≫ (ρ_ X).hom = η[X] := by
  let := H.hopf
  rw [H.copairing_eq]
  simp only [Category.assoc]
  rw [← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.comp_id, H.ribbon_counit,
    tensorHom_def', Category.assoc, ComonObj.comul_counit_assoc, rightUnitor_naturality,
    Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]

/-- The counit on the left leg of the copairing gives the unit. -/
theorem copairing_counit_left : letI := H.hopf
    H.copairing ≫ ε[X] ▷ X ≫ (λ_ X).hom = η[X] := by
  let := H.hopf
  rw [H.copairing_eq]
  simp only [Category.assoc]
  rw [← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.comp_id, H.ribbon_counit,
    tensorHom_def, Category.assoc, ComonObj.counit_comul_assoc, leftUnitor_naturality,
    Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]

/-- The copairing is fixed by reversal with the antipode on both legs. -/
theorem copairing_reversal : letI := H.hopf
    H.copairing ≫ (𝒮[X] ⊗ₘ 𝒮[X]) ≫ (β_ X X).hom = H.copairing := by
  let := H.hopf
  rw [H.copairing_eq]
  simp only [Category.assoc, tensorHom_comp_tensorHom_assoc, H.ribbon_antipode]
  rw [← tensorHom_comp_tensorHom_assoc, BraidedCategory.braiding_naturality,
    BraidedCategory.braiding_naturality_assoc, ← reassoc_of% (HopfObj.antipode_comul X),
    reassoc_of% (ribbonInv_antipode H), HopfObj.one_antipode_assoc]

/-- A pair with the law of the right leg that is fixed by reversal with the antipode on both legs
has the law of the left leg. -/
theorem comul_left_of_reversal [HopfObj X] (w : 𝟙_ C ⟶ X ⊗ X)
    (h7 : w ≫ X ◁ Δ[X] = w ≫ insertCopairing w ≫ μ[X] ▷ (X ⊗ X))
    (hrev : w ≫ (𝒮[X] ⊗ₘ 𝒮[X]) ≫ (β_ X X).hom = w) :
    w ≫ Δ[X] ▷ X ≫ (α_ X X X).hom =
      w ≫ ((ρ_ X).inv ≫ X ◁ w ≫ (α_ X X X).inv) ▷ X ≫
        (α_ (X ⊗ X) X X).hom ≫ (α_ X X (X ⊗ X)).hom ≫ X ◁ X ◁ μ[X] := by
  let R : (X ⊗ X) ⊗ X ⟶ X ⊗ (X ⊗ X) := (β_ X X).hom ▷ X ≫ (β_ (X ⊗ X) X).hom
  have h := congrArg (· ≫ (α_ X X X).inv ≫ ((𝒮[X] ⊗ₘ 𝒮[X]) ⊗ₘ 𝒮[X]) ≫ R) h7
  simp only [Category.assoc] at h
  have eR : R = (α_ X X X).hom ≫ X ◁ (β_ X X).hom ≫ (β_ X (X ⊗ X)).hom ≫ (α_ X X X).hom := by
    simp only [R, BraidedCategory.braiding_naturality_left,
      BraidedCategory.braiding_tensor_left_hom, BraidedCategory.braiding_tensor_right_hom]
    simp
  have hl : w ≫ X ◁ Δ[X] ≫ (α_ X X X).inv ≫ ((𝒮[X] ⊗ₘ 𝒮[X]) ⊗ₘ 𝒮[X]) ≫ R =
      w ≫ Δ[X] ▷ X ≫ (α_ X X X).hom := by
    rw [eR, associator_naturality_assoc, Iso.inv_hom_id_assoc,
      ← id_tensorHom X (β_ X X).hom, tensorHom_comp_tensorHom_assoc, Category.comp_id,
      BraidedCategory.braiding_naturality, ← id_tensorHom X Δ[X],
      tensorHom_comp_tensorHom_assoc, Category.id_comp, ← HopfObj.antipode_comul,
      ← Category.comp_id (𝒮[X] : X ⟶ X), ← tensorHom_comp_tensorHom_assoc, Category.comp_id,
      id_tensorHom, BraidedCategory.braiding_naturality_right_assoc,
      reassoc_of% hrev]
  have hr : insertCopairing w ≫ μ[X] ▷ (X ⊗ X) ≫ (α_ X X X).inv ≫
        ((𝒮[X] ⊗ₘ 𝒮[X]) ⊗ₘ 𝒮[X]) ≫ R =
      (𝒮[X] ⊗ₘ 𝒮[X]) ≫ (β_ X X).hom ≫ X ◁ ((λ_ X).inv ≫
        (w ≫ (𝒮[X] ⊗ₘ 𝒮[X]) ≫ (β_ X X).hom) ▷ X) ⊗≫ X ◁ X ◁ μ[X] := by
    have e := reversal_nested (X := X) (w ≫ (𝒮[X] ⊗ₘ 𝒮[X]))
    calc _ = 𝟙 _ ⊗≫ (X ◁ w) ▷ X ⊗≫ (((μ[X] ≫ 𝒮[X]) ⊗ₘ 𝒮[X]) ⊗ₘ 𝒮[X]) ≫ R := by
          simp only [insertCopairing]
          rw [← tensorHom_id μ[X], ← id_tensorHom_id X X, associator_inv_naturality_assoc,
            tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom, Category.id_comp]
          monoidal
      _ = 𝟙 _ ⊗≫ (X ◁ w) ▷ X ⊗≫ (((𝒮[X] ⊗ₘ 𝒮[X]) ⊗ₘ 𝒮[X]) ⊗ₘ 𝒮[X]) ≫
          ((β_ X X).hom ▷ X) ▷ X ≫
            (((μ[X] ▷ X ≫ (β_ X X).hom)) ▷ X ≫ (β_ (X ⊗ X) X).hom) := by
          rw [HopfObj.mul_antipode]
          simp only [R]
          monoidal
      _ = 𝟙 _ ⊗≫ (X ◁ w) ▷ X ⊗≫ (((𝒮[X] ⊗ₘ 𝒮[X]) ⊗ₘ 𝒮[X]) ⊗ₘ 𝒮[X]) ⊗≫
          (((β_ X (X ⊗ X)).hom ≫ (β_ X X).hom ▷ X) ▷ X ≫ (β_ ((X ⊗ X) ⊗ X) X).hom) ⊗≫
            X ◁ X ◁ μ[X] := by
          rw [BraidedCategory.braiding_naturality_left μ[X] X, comp_whiskerRight, Category.assoc,
            BraidedCategory.braiding_naturality_left (X ◁ μ[X]) X]
          simp only [BraidedCategory.braiding_tensor_left_hom,
            BraidedCategory.braiding_tensor_right_hom]
          monoidal
      _ = 𝟙 _ ⊗≫ (𝒮[X] ⊗ₘ 𝒮[X]) ≫ (((ρ_ X).inv ≫ X ◁ (w ≫ (𝒮[X] ⊗ₘ 𝒮[X]))) ▷ X ≫
          ((β_ X (X ⊗ X)).hom ≫ (β_ X X).hom ▷ X) ▷ X ≫ (β_ ((X ⊗ X) ⊗ X) X).hom) ⊗≫
            X ◁ X ◁ μ[X] := by
          have c : ((ρ_ X).inv ≫ X ◁ w) ▷ X ≫ ((𝒮[X] ⊗ₘ 𝒮[X] ⊗ₘ 𝒮[X]) ⊗ₘ 𝒮[X]) =
              (𝒮[X] ⊗ₘ 𝒮[X]) ≫ ((ρ_ X).inv ≫ X ◁ (w ≫ (𝒮[X] ⊗ₘ 𝒮[X]))) ▷ X := by
            simp only [← id_tensorHom, ← tensorHom_id, tensorHom_comp_tensorHom, Category.assoc,
              Category.comp_id, Category.id_comp]
            rw [← Category.assoc (𝒮[X] : X ⟶ X), rightUnitor_inv_naturality, Category.assoc,
              ← tensorHom_id, tensorHom_comp_tensorHom, Category.id_comp, Category.comp_id]
          symm
          calc _ = 𝟙 _ ⊗≫ ((𝒮[X] ⊗ₘ 𝒮[X]) ≫
                ((ρ_ X).inv ≫ X ◁ (w ≫ (𝒮[X] ⊗ₘ 𝒮[X]))) ▷ X) ⊗≫
                  (((β_ X (X ⊗ X)).hom ≫ (β_ X X).hom ▷ X) ▷ X ≫
                    (β_ ((X ⊗ X) ⊗ X) X).hom) ⊗≫ X ◁ X ◁ μ[X] := by monoidal
            _ = _ := by
              rw [← c]
              monoidal
      _ = _ := by
          rw [e, Category.assoc]
          monoidal
  rw [hl, hr, reassoc_of% hrev, hrev] at h
  rw [h]
  monoidal

/-- `(r7')`: the coproduct of the left leg of the copairing. -/
theorem copairing_comul' : letI := H.hopf
    H.copairing ≫ Δ[X] ▷ X ≫ (α_ X X X).hom =
      H.copairing ≫ ((ρ_ X).inv ≫ X ◁ H.copairing ≫ (α_ X X X).inv) ▷ X ≫
        (α_ (X ⊗ X) X X).hom ≫ (α_ X X (X ⊗ X)).hom ≫ X ◁ X ◁ μ[X] :=
  letI := H.hopf
  comul_left_of_reversal H.copairing H.copairing_comul (copairing_reversal H)

end HandleCalculus.BP
