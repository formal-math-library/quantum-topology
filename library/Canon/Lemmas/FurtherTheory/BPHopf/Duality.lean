/-
The self-duality of a Hopf algebra with integrals, on both sides, and the square of its antipode.
-/
import Canon.Lemmas.FurtherTheory.BPHopf.Mirror
import Canon.Lemmas.FurtherTheory.BPHopf.SelfDual

/-!
# A Hopf algebra with integrals is its own two-sided dual

Let `X` be a Hopf object with invertible antipode `S`, an integral form `λ` and an integral element
`Λ` subject to `(i1)`–`(i5)`.  The form `λ(x S(y))` is also `λ(S(x) y)`, and with the coproduct of
`Λ` it satisfies both zigzag identities, so `X` is dual to itself on either side.  The unit is dual
to `λ`, the counit to `Λ`, the antipode to itself, and the curl of a strand `X` is the square of the
antipode.

## Main definitions

* `HandleCalculus.Integrals.exactPairing`: the exact pairing of `X` with itself.

## Main results

* `HandleCalculus.Integrals.zigzag_right`: the zigzag identity missing in `zigzag_left`.
* `HandleCalculus.Integrals.ev_eq_antipode_left`: the other formula for the evaluation.
* `HandleCalculus.Integrals.curl_eq`: the curl is the square of the antipode.
-/

universe v u

open CategoryTheory MonoidalCategory MonoidalOpposite
open scoped MonObj ComonObj HopfObj

namespace HandleCalculus.Integrals

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] {X : C} [HopfObj X]
  (I : Integrals X)

/-- The mirror image of `zigzag_left`, in which the antipode is on the other factor. -/
theorem zigzag_antipode_left :
    (λ_ X).inv ≫ I.coev ▷ X ≫ (α_ X X X).hom ≫ X ◁ (𝒮[X] ▷ X ≫ μ[X] ≫ I.lam) ≫ (ρ_ X).hom =
      𝟙 X := by
  let _ := mopHopfObj X
  exact Quiver.Hom.mop_inj I.mirror.zigzag_left

/-- The antipode can be on either factor of the evaluation. -/
theorem ev_eq_antipode_left : I.ev = 𝒮[X] ▷ X ≫ μ[X] ≫ I.lam := by
  calc I.ev = X ◁ ((λ_ X).inv ≫ I.coev ▷ X ≫ (α_ X X X).hom ≫
        X ◁ (𝒮[X] ▷ X ≫ μ[X] ≫ I.lam) ≫ (ρ_ X).hom) ≫ I.ev := by
        rw [I.zigzag_antipode_left, whiskerLeft_id, Category.id_comp]
    _ = 𝟙 _ ⊗≫ X ◁ I.coev ▷ X ⊗≫
        ((X ⊗ X) ◁ (𝒮[X] ▷ X ≫ μ[X] ≫ I.lam) ≫ I.ev ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by
        monoidal
    _ = ((ρ_ X).inv ≫ X ◁ I.coev ≫ (α_ X X X).inv ≫ I.ev ▷ X ≫ (λ_ X).hom) ▷ X ≫
        𝒮[X] ▷ X ≫ μ[X] ≫ I.lam := by
        rw [whisker_exchange]
        monoidal
    _ = _ := by rw [I.zigzag_left, id_whiskerRight, Category.id_comp]

/-- The first zigzag, `(e3)`. -/
theorem zigzag_right :
    (λ_ X).inv ≫ I.coev ▷ X ≫ (α_ X X X).hom ≫ X ◁ I.ev ≫ (ρ_ X).hom = 𝟙 X := by
  rw [I.ev_eq_antipode_left]
  exact I.zigzag_antipode_left

/-- A Hopf object with integrals is its own dual. -/
@[instance_reducible]
def exactPairing : ExactPairing X X where
  coevaluation' := I.coev
  evaluation' := I.ev
  coevaluation_evaluation' := by
    rw [Iso.eq_comp_inv, ← Iso.inv_comp_eq_id]
    simpa using I.zigzag_left
  evaluation_coevaluation' := by
    rw [Iso.eq_comp_inv, ← Iso.inv_comp_eq_id]
    simpa using I.zigzag_right

/-- The antipode slides over the evaluation. -/
@[reassoc]
theorem antipode_whiskerRight_ev : 𝒮[X] ▷ X ≫ I.ev = X ◁ 𝒮[X] ≫ I.ev := by
  conv_rhs => rw [I.ev_eq_antipode_left]
  rw [ev, whisker_exchange_assoc]

/-- The square of the antipode slides over the evaluation. -/
theorem antipode_sq_whiskerRight_ev : (𝒮[X] ≫ 𝒮[X]) ▷ X ≫ I.ev = X ◁ (𝒮[X] ≫ 𝒮[X]) ≫ I.ev := by
  rw [comp_whiskerRight_assoc, I.antipode_whiskerRight_ev, ← whisker_exchange_assoc,
    I.antipode_whiskerRight_ev, ← whiskerLeft_comp_assoc]

/-- The antipode slides over the coevaluation. -/
@[reassoc]
theorem coev_antipode_whiskerRight : I.coev ≫ 𝒮[X] ▷ X = I.coev ≫ X ◁ 𝒮[X] := by
  let _ := I.exactPairing
  have h : Pivotal.rightMate X X X X 𝒮[X] = 𝒮[X] :=
    Pivotal.eq_of_whiskerRight_comp_evaluation_eq (X := X) (X' := X)
      ((Pivotal.rightMate_evaluation X X X X 𝒮[X]).trans I.antipode_whiskerRight_ev.symm)
  have h' := Pivotal.coevaluation_rightMate X X X X 𝒮[X]
  rw [h] at h'
  exact h'.symm

/-- The form `λ` is the pairing with the unit on the left. -/
theorem one_whiskerRight_ev : η[X] ▷ X ≫ I.ev = (λ_ X).hom ≫ I.lam := by
  rw [ev, ← whisker_exchange_assoc, MonObj.one_mul_assoc]
  simp [I.antipode_lam]

/-- The form `λ` is the pairing with the unit on the right. -/
theorem one_whiskerLeft_ev : X ◁ η[X] ≫ I.ev = (ρ_ X).hom ≫ I.lam := by
  rw [I.ev_eq_antipode_left, whisker_exchange_assoc, MonObj.mul_one_assoc]
  simp [I.antipode_lam]

/-- The counit is the pairing with the integral element on the left. -/
theorem Lam_whiskerRight_ev : I.Lam ▷ X ≫ I.ev = (λ_ X).hom ≫ ε[X] := by
  have h := I.Lam_mul
  rw [Iso.inv_comp_eq] at h
  rw [ev, ← whisker_exchange_assoc, reassoc_of% h]
  simp

/-- The counit is the pairing with the integral element on the right. -/
theorem Lam_whiskerLeft_ev : X ◁ I.Lam ≫ I.ev = (ρ_ X).hom ≫ ε[X] := by
  have h := I.mul_Lam
  rw [Iso.inv_comp_eq] at h
  rw [I.ev_eq_antipode_left, whisker_exchange_assoc, reassoc_of% h]
  simp

/-- The inverse crossing before the evaluation is the square of the antipode. -/
theorem braiding_inv_ev : (β_ X X).inv ≫ I.ev = (𝒮[X] ≫ 𝒮[X]) ▷ X ≫ I.ev := by
  conv_rhs => rw [I.ev_eq]
  rw [BraidedCategory.braiding_inv_naturality_left_assoc, ← whiskerLeft_comp_assoc, Category.assoc,
    I.antipode_antiInv, Category.comp_id, ev]

/-- The square of the antipode before the crossing and the evaluation gives the evaluation. -/
theorem antipode_sq_braiding_ev : (𝒮[X] ≫ 𝒮[X]) ▷ X ≫ (β_ X X).hom ≫ I.ev = I.ev := by
  rw [BraidedCategory.braiding_naturality_left_assoc, ← I.antipode_sq_whiskerRight_ev,
    ← I.braiding_inv_ev, Iso.hom_inv_id_assoc]

/-- The curl of a strand, `(ev ⊗ id) ∘ (id ⊗ c) ∘ (coev ⊗ id)`, is the square of the antipode. -/
theorem curl_eq :
    (λ_ X).inv ≫ I.coev ▷ X ≫ (α_ X X X).hom ≫ X ◁ (β_ X X).hom ≫ (α_ X X X).inv ≫
      I.ev ▷ X ≫ (λ_ X).hom = 𝒮[X] ≫ 𝒮[X] :=
  letI := I.exactPairing
  SelfDual.curl_eq I.braiding_inv_ev

end HandleCalculus.Integrals
