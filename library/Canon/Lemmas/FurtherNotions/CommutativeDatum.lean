/-
The orbifold datum of a commutative algebra.
-/
import Canon.Lemmas.DefectTQFT.BimodulesOverPair.Cobalanced
import Canon.Lemmas.DefectTQFT.BimodulesOverPair.PivotalActions
import Canon.Lemmas.DefectTQFT.Orbifold.Trace.SymmetricAlgebra

/-!
# The orbifold datum of a commutative algebra

A commutative Δ-separable symmetric Frobenius algebra `A` of a ribbon category is a special orbifold
datum: `A` labels the surfaces and the lines, `μ ≫ Δ` the points, and all weights are
trivial.  Bending the legs of `μ ≫ Δ` and moving them back along `A ⟶ Aᘁ` leaves it as it is, also
where legs cross, as `A` is commutative and cocommutative.

* `FurtherNotions.CommutativeDatum.comul_braiding_inv`: `A` is cocommutative.
* `FurtherNotions.CommutativeDatum.pentagon`: the 2-3 move.
* `FurtherNotions.CommutativeDatum.datum`: the datum.
-/

universe w v u

noncomputable section

namespace FurtherNotions.CommutativeDatum

open CategoryTheory MonoidalCategory MonObj ComonObj BraidedCategory DefectTQFT TensorCat

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A : C} [FrobeniusObj A]

section Moves

/-- The contraction of the regular actions. -/
theorem contraction_mul : contraction μ[A] μ[A] = μ[A] ≫ Δ[A] := by
  rw [contraction, MonoidalCategory.tensorHom_def']
  calc
    _ = A ◁ ((λ_ A).inv ≫ (η[A] ≫ Δ[A]) ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A]) ≫ (α_ A A A).inv ≫
        μ[A] ▷ A := by simp
    _ = _ := by rw [copairing_mul_right, FrobeniusObj.mul_comul']

/-- The form straightens the first leg of the comultiplication. -/
theorem comul_form_left :
    A ◁ Δ[A] ≫ (α_ A A A).inv ≫ (μ[A] ≫ ε[A]) ▷ A ≫ (λ_ A).hom = μ[A] := by
  rw [comp_whiskerRight_assoc, ← reassoc_of% (FrobeniusObj.mul_comul' A), counit_comul_assoc,
    Iso.inv_hom_id, Category.comp_id]

/-- The form straightens the second leg of the comultiplication. -/
theorem comul_form_right :
    Δ[A] ▷ A ≫ (α_ A A A).hom ≫ A ◁ (μ[A] ≫ ε[A]) ≫ (ρ_ A).hom = μ[A] := by
  rw [MonoidalCategory.whiskerLeft_comp_assoc, ← reassoc_of% (FrobeniusObj.mul_comul A),
    comul_counit_assoc, Iso.inv_hom_id, Category.comp_id]

variable [BraidedCategory C] [IsCommMonObj A]

/-- A commutative Frobenius algebra is cocommutative. -/
theorem comul_braiding_inv : Δ[A] ≫ (β_ A A).inv = Δ[A] := by
  have h : (η[A] ≫ Δ[A]) ≫ (β_ A A).inv = η[A] ≫ Δ[A] := by
    conv_lhs => rw [← copairing_braiding]
    simp
  calc
    Δ[A] ≫ (β_ A A).inv = (ρ_ A).inv ≫ A ◁ ((η[A] ≫ Δ[A]) ≫ (β_ A A).inv) ≫ (α_ A A A).inv ≫
        (β_ A A).inv ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A] := by
      conv_lhs => rw [← copairing_mul_left (A := A)]
      simp only [Category.assoc, braiding_inv_naturality_left, braiding_tensor_right_inv,
        Iso.inv_hom_id_assoc, MonoidalCategory.whiskerLeft_comp]
    _ = (ρ_ A).inv ≫ (A ◁ (η[A] ≫ Δ[A]) ≫ (β_ (A ⊗ A) A).inv) ≫ (α_ A A A).hom ≫ A ◁ μ[A] := by
      rw [h, braiding_tensor_left_inv]
      simp only [Category.assoc, Iso.inv_hom_id_assoc, ← MonoidalCategory.whiskerLeft_comp,
        IsCommMonObj.mul_comm']
    _ = Δ[A] := by
      rw [braiding_inv_naturality_right, braiding_inv_tensorUnit_left]
      simpa only [Category.assoc, Iso.inv_hom_id_assoc] using copairing_mul_right (A := A)

/-- A factor may pass over the second leg of the comultiplication. -/
theorem comul_braiding_mul : Δ[A] ▷ A ≫ (α_ A A A).hom ≫ A ◁ (β_ A A).hom ≫ (α_ A A A).inv ≫
    μ[A] ▷ A = μ[A] ≫ Δ[A] := by
  conv_lhs => rw [← IsCommMonObj.mul_comm A]
  calc
    _ = (Δ[A] ▷ A ≫ (β_ (A ⊗ A) A).hom) ≫ (α_ A A A).inv ≫ μ[A] ▷ A := by
      simp only [braiding_tensor_left_hom, comp_whiskerRight, Category.assoc, Iso.hom_inv_id_assoc]
    _ = (β_ A A).hom ≫ μ[A] ≫ Δ[A] := by
      rw [braiding_naturality_left, FrobeniusObj.mul_comul', Category.assoc]
    _ = _ := IsCommMonObj.mul_comm_assoc A _

/-- A factor may pass under the second leg of the comultiplication. -/
theorem comul_braiding_inv_mul : Δ[A] ▷ A ≫ (α_ A A A).hom ≫ A ◁ (β_ A A).inv ≫ (α_ A A A).inv ≫
    μ[A] ▷ A = μ[A] ≫ Δ[A] := by
  conv_lhs => rw [← IsCommMonObj.mul_comm' A]
  calc
    _ = (Δ[A] ▷ A ≫ (β_ A (A ⊗ A)).inv) ≫ (α_ A A A).inv ≫ μ[A] ▷ A := by
      simp only [braiding_tensor_right_inv, comp_whiskerRight, Category.assoc, Iso.hom_inv_id_assoc]
    _ = (β_ A A).inv ≫ μ[A] ≫ Δ[A] := by
      rw [braiding_inv_naturality_left, FrobeniusObj.mul_comul', Category.assoc]
    _ = _ := IsCommMonObj.mul_comm'_assoc A _

/-- **The 2-3 move** for `μ ≫ Δ`. -/
theorem pentagon (hA : Δ[A] ≫ μ[A] = 𝟙 A) :
    (μ[A] ≫ Δ[A]) ▷ A ≫ (α_ A A A).hom ≫ A ◁ (β_ A A).inv ≫ (α_ A A A).inv ≫
        (μ[A] ≫ Δ[A]) ▷ A =
      (α_ A A A).hom ≫ A ◁ (μ[A] ≫ Δ[A]) ≫ (α_ A A A).inv ≫ (μ[A] ≫ Δ[A]) ▷ A ≫
        (α_ A A A).hom ≫ A ◁ (μ[A] ≫ Δ[A]) ≫ (α_ A A A).inv := by
  have h1 := comul_braiding_inv_mul (A := A)
  have h2 := FrobeniusObj.mul_comul A
  have h3 := FrobeniusObj.mul_comul' A
  simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [reassoc_of% h1, ← reassoc_of% h3, ← reassoc_of% h2, reassoc_of% hA, MonObj.mul_assoc_assoc,
    ComonObj.comul_assoc_assoc, Iso.hom_inv_id, Category.comp_id]

end Moves

section Duals

variable [RightRigidCategory C]

/-- Maps from `X ⊗ Aᘁ` agree if they do so on `X ⊗ A`. -/
theorem eq_of_whiskerLeft_comp_eq {X Y : C} {f g : X ⊗ (Aᘁ : C) ⟶ Y}
    (h : X ◁ pairingMapRight A ε[A] ≫ f = X ◁ pairingMapRight A ε[A] ≫ g) : f = g := by
  have := isSplitEpi_pairingMapRight (A := A)
  have : Epi (X ◁ pairingMapRight A ε[A]) :=
    inferInstanceAs (Epi ((tensorLeft X).map (pairingMapRight A ε[A])))
  exact (cancel_epi _).1 h

/-- Maps from `Aᘁ ⊗ X` agree if they do so on `A ⊗ X`. -/
theorem eq_of_whiskerRight_comp_eq {X Y : C} {f g : (Aᘁ : C) ⊗ X ⟶ Y}
    (h : pairingMapRight A ε[A] ▷ X ≫ f = pairingMapRight A ε[A] ▷ X ≫ g) : f = g := by
  have := isSplitEpi_pairingMapRight (A := A)
  have : Epi (pairingMapRight A ε[A] ▷ X) :=
    inferInstanceAs (Epi ((tensorRight X).map (pairingMapRight A ε[A])))
  exact (cancel_epi _).1 h

/-- A leg of the coevaluation multiplied from the left. -/
theorem coevaluation_mul_left :
    (ρ_ A).inv ≫ A ◁ η_ A (Aᘁ : C) ≫ (α_ A A (Aᘁ : C)).inv ≫ μ[A] ▷ (Aᘁ : C) =
      Δ[A] ≫ A ◁ pairingMapRight A ε[A] := by
  conv_rhs => rw [← copairing_mul_left (A := A)]
  rw [coevaluation_eq_copairing, MonoidalCategory.whiskerLeft_comp_assoc,
    associator_inv_naturality_right_assoc, whisker_exchange]
  simp only [Category.assoc]

/-- The right action on the dual that comes of the product is the product. -/
theorem pairingMapRight_dualActLeft :
    pairingMapRight A ε[A] ▷ A ≫ dualActLeft μ[A] = μ[A] ≫ pairingMapRight A ε[A] := by
  have he := pairingMapRight_evaluation (A := A)
  have hG := coevaluation_mul_left (A := A)
  generalize pairingMapRight A ε[A] = u at he hG ⊢
  calc
    _ = 𝟙 _ ⊗≫ u ▷ A ≫ (Aᘁ : C) ◁ ((ρ_ A).inv ≫ A ◁ η_ A (Aᘁ : C) ≫ (α_ A A (Aᘁ : C)).inv ≫
        μ[A] ▷ (Aᘁ : C)) ⊗≫ ε_ A (Aᘁ : C) ▷ (Aᘁ : C) ⊗≫ 𝟙 _ := by
      unfold dualActLeft; monoidal
    _ = 𝟙 _ ⊗≫ (u ▷ A ≫ (Aᘁ : C) ◁ Δ[A]) ⊗≫
        (((Aᘁ : C) ⊗ A) ◁ u ≫ ε_ A (Aᘁ : C) ▷ (Aᘁ : C)) ⊗≫ 𝟙 _ := by
      rw [hG]; monoidal
    _ = 𝟙 _ ⊗≫ A ◁ Δ[A] ⊗≫ (u ▷ A ≫ ε_ A (Aᘁ : C)) ▷ A ⊗≫ u := by
      rw [← whisker_exchange u, whisker_exchange (ε_ A (Aᘁ : C))]; monoidal
    _ = (A ◁ Δ[A] ≫ (α_ A A A).inv ≫ (μ[A] ≫ ε[A]) ▷ A ≫ (λ_ A).hom) ≫ u := by
      rw [he]; monoidal
    _ = _ := by rw [comul_form_left]

/-- `μ ≫ Δ` with its first output and its second input bent. -/
theorem pairingMapRight_bentLeftTop :
    pairingMapRight A ε[A] ▷ A ≫ bentLeftTop (μ[A] ≫ Δ[A]) =
      (μ[A] ≫ Δ[A]) ≫ A ◁ pairingMapRight A ε[A] := by
  have he := pairingMapRight_evaluation (A := A)
  have hG := coevaluation_mul_left (A := A)
  generalize pairingMapRight A ε[A] = u at he hG ⊢
  calc
    _ = 𝟙 _ ⊗≫ u ▷ A ≫ (Aᘁ : C) ◁ (((ρ_ A).inv ≫ A ◁ η_ A (Aᘁ : C) ≫ (α_ A A (Aᘁ : C)).inv ≫
        μ[A] ▷ (Aᘁ : C)) ≫ Δ[A] ▷ (Aᘁ : C)) ⊗≫ ε_ A (Aᘁ : C) ▷ (A ⊗ (Aᘁ : C)) ⊗≫ 𝟙 _ := by
      unfold bentLeftTop; monoidal
    _ = 𝟙 _ ⊗≫ (u ▷ A ≫ (Aᘁ : C) ◁ (Δ[A] ≫ Δ[A] ▷ A ≫ (α_ A A A).hom)) ⊗≫
        (((Aᘁ : C) ⊗ A) ◁ (A ◁ u) ≫ ε_ A (Aᘁ : C) ▷ (A ⊗ (Aᘁ : C))) ⊗≫ 𝟙 _ := by
      rw [hG, Category.assoc, whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ A ◁ (Δ[A] ≫ A ◁ Δ[A]) ⊗≫ (u ▷ A ≫ ε_ A (Aᘁ : C)) ▷ (A ⊗ A) ⊗≫ A ◁ u := by
      rw [← whisker_exchange u, whisker_exchange (ε_ A (Aᘁ : C)), ComonObj.comul_assoc]; monoidal
    _ = 𝟙 _ ⊗≫ A ◁ Δ[A] ⊗≫ ((A ⊗ A) ◁ Δ[A] ≫ (μ[A] ≫ ε[A]) ▷ (A ⊗ A)) ⊗≫ A ◁ u := by
      rw [he]; monoidal
    _ = (A ◁ Δ[A] ≫ (α_ A A A).inv ≫ (μ[A] ≫ ε[A]) ▷ A ≫ (λ_ A).hom) ≫ Δ[A] ≫ A ◁ u := by
      rw [whisker_exchange]; monoidal
    _ = _ := by rw [comul_form_left, Category.assoc]

/-- The contraction of the dual action and the product. -/
theorem pairingMapRight_contraction_dualActLeft :
    pairingMapRight A ε[A] ▷ A ≫ contraction (dualActLeft μ[A]) μ[A] =
      (μ[A] ≫ Δ[A]) ≫ pairingMapRight A ε[A] ▷ A := by
  have h := contraction_natural (pairingMapRight_dualActLeft (A := A)) (l := μ[A]) (l' := μ[A])
    (g := 𝟙 A) (by simp)
  rwa [tensorHom_id, contraction_mul] at h

end Duals

section Twisted

variable [RightRigidCategory C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- A leg of the twisted coevaluation multiplied from the right. -/
theorem coevaluationTwisted_mul_right (hs : IsSymmetricAlgebra A θ ε[A]) :
    (λ_ A).inv ≫ coevaluationTwisted θ A ▷ A ≫ (α_ (Aᘁ : C) A A).hom ≫ (Aᘁ : C) ◁ μ[A] =
      Δ[A] ≫ pairingMapRight A ε[A] ▷ A := by
  conv_rhs => rw [← copairing_mul_right (A := A)]
  rw [coevaluationTwisted_eq_copairing hs, comp_whiskerRight_assoc,
    associator_naturality_left_assoc, ← whisker_exchange]
  simp only [Category.assoc]

variable (hθ : IsRibbon θ) (hs : IsSymmetricAlgebra A θ ε[A])
include hθ hs

/-- The left action on the dual that comes of the product is the product. -/
theorem pairingMapRight_dualActRight :
    A ◁ pairingMapRight A ε[A] ≫ dualActRight θ μ[A] = μ[A] ≫ pairingMapRight A ε[A] := by
  have he := pairingMapRight_evaluationTwisted hθ hs
  have hG := coevaluationTwisted_mul_right hs
  generalize pairingMapRight A ε[A] = u at he hG ⊢
  calc
    _ = 𝟙 _ ⊗≫ (A ◁ u ≫ ((λ_ A).inv ≫ coevaluationTwisted θ A ▷ A ≫ (α_ (Aᘁ : C) A A).hom ≫
        (Aᘁ : C) ◁ μ[A]) ▷ (Aᘁ : C)) ⊗≫ (Aᘁ : C) ◁ evaluationTwisted θ A ⊗≫ 𝟙 _ := by
      unfold dualActRight; monoidal
    _ = 𝟙 _ ⊗≫ Δ[A] ▷ A ⊗≫ (u ▷ (A ⊗ A) ≫ (Aᘁ : C) ◁ (A ◁ u ≫ evaluationTwisted θ A)) ⊗≫ 𝟙 _ := by
      rw [hG, whisker_exchange]; monoidal
    _ = (Δ[A] ▷ A ≫ (α_ A A A).hom ≫ A ◁ (μ[A] ≫ ε[A]) ≫ (ρ_ A).hom) ≫ u := by
      rw [he, ← whisker_exchange]; monoidal
    _ = _ := by rw [comul_form_right]

/-- The contraction of the product and the dual action. -/
theorem pairingMapRight_contraction_dualActRight :
    A ◁ pairingMapRight A ε[A] ≫ contraction μ[A] (dualActRight θ μ[A]) =
      (μ[A] ≫ Δ[A]) ≫ A ◁ pairingMapRight A ε[A] := by
  have h := contraction_natural (r := μ[A]) (r' := μ[A]) (f := 𝟙 A) (by simp)
    (pairingMapRight_dualActRight hθ hs)
  rwa [id_tensorHom, contraction_mul] at h

/-- `μ ≫ Δ` with its first input and its second output bent. -/
theorem pairingMapRight_bentLeftBottom :
    A ◁ pairingMapRight A ε[A] ≫ bentLeftBottom θ (μ[A] ≫ Δ[A]) =
      (μ[A] ≫ Δ[A]) ≫ pairingMapRight A ε[A] ▷ A := by
  have he := pairingMapRight_evaluationTwisted hθ hs
  have hG := coevaluationTwisted_mul_right hs
  generalize pairingMapRight A ε[A] = u at he hG ⊢
  calc
    _ = 𝟙 _ ⊗≫ (A ◁ u ≫ (((λ_ A).inv ≫ coevaluationTwisted θ A ▷ A ≫ (α_ (Aᘁ : C) A A).hom ≫
        (Aᘁ : C) ◁ μ[A]) ≫ (Aᘁ : C) ◁ Δ[A]) ▷ (Aᘁ : C)) ⊗≫
          ((Aᘁ : C) ⊗ A) ◁ evaluationTwisted θ A ⊗≫ 𝟙 _ := by
      unfold bentLeftBottom; monoidal
    _ = 𝟙 _ ⊗≫ (Δ[A] ≫ (u ▷ A ≫ (Aᘁ : C) ◁ Δ[A])) ▷ A ⊗≫
        ((Aᘁ : C) ⊗ A) ◁ (A ◁ u ≫ evaluationTwisted θ A) ⊗≫ 𝟙 _ := by
      rw [hG, whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (Δ[A] ≫ A ◁ Δ[A] ≫ (α_ A A A).inv) ▷ A ⊗≫
        (u ▷ A ▷ (A ⊗ A) ≫ ((Aᘁ : C) ⊗ A) ◁ (μ[A] ≫ ε[A])) ⊗≫ 𝟙 _ := by
      rw [he, ← whisker_exchange u]; monoidal
    _ = 𝟙 _ ⊗≫ (Δ[A] ≫ Δ[A] ▷ A) ▷ A ⊗≫ (A ⊗ A) ◁ (μ[A] ≫ ε[A]) ⊗≫ u ▷ A := by
      rw [← whisker_exchange (u ▷ A), ComonObj.comul_assoc_flip]; monoidal
    _ = 𝟙 _ ⊗≫ Δ[A] ▷ A ⊗≫ (Δ[A] ▷ (A ⊗ A) ≫ (A ⊗ A) ◁ (μ[A] ≫ ε[A])) ⊗≫ u ▷ A := by monoidal
    _ = (Δ[A] ▷ A ≫ (α_ A A A).hom ≫ A ◁ (μ[A] ≫ ε[A]) ≫ (ρ_ A).hom) ≫ Δ[A] ≫ u ▷ A := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by rw [comul_form_right, Category.assoc]

variable [IsCommMonObj A]

/-- `μ ≫ Δ` with its second input bent up over its second output, which is bent down. -/
theorem pairingMapRight_crossedCap :
    A ◁ pairingMapRight A ε[A] ≫ crossedCap θ (μ[A] ≫ Δ[A]) =
      (μ[A] ≫ Δ[A]) ≫ A ◁ pairingMapRight A ε[A] := by
  have he := pairingMapRight_evaluationTwisted hθ hs
  have hG := coevaluation_mul_left (A := A)
  generalize pairingMapRight A ε[A] = u at he hG ⊢
  calc
    _ = 𝟙 _ ⊗≫ (A ◁ u ≫ (((ρ_ A).inv ≫ A ◁ η_ A (Aᘁ : C) ≫ (α_ A A (Aᘁ : C)).inv ≫
        μ[A] ▷ (Aᘁ : C)) ≫ Δ[A] ▷ (Aᘁ : C) ≫ (α_ A A (Aᘁ : C)).hom ≫
          A ◁ (β_ (Aᘁ : C) A).inv) ▷ (Aᘁ : C)) ⊗≫
            (A ⊗ (Aᘁ : C)) ◁ evaluationTwisted θ A ⊗≫ 𝟙 _ := by
      unfold crossedCap; monoidal
    _ = 𝟙 _ ⊗≫ (Δ[A] ≫ (A ◁ u ≫ Δ[A] ▷ (Aᘁ : C)) ≫ (α_ A A (Aᘁ : C)).hom ≫
          A ◁ (β_ (Aᘁ : C) A).inv) ▷ A ⊗≫
            (A ⊗ (Aᘁ : C)) ◁ (A ◁ u ≫ evaluationTwisted θ A) ⊗≫ 𝟙 _ := by
      rw [hG, whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (Δ[A] ≫ Δ[A] ▷ A ≫ (α_ A A A).hom ≫ A ◁ (A ◁ u ≫ (β_ (Aᘁ : C) A).inv)) ▷ A ⊗≫
            (A ⊗ (Aᘁ : C)) ◁ (μ[A] ≫ ε[A]) ⊗≫ 𝟙 _ := by
      rw [he, whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ (Δ[A] ≫ A ◁ (Δ[A] ≫ (β_ A A).inv)) ▷ A ⊗≫
            A ◁ (u ▷ (A ⊗ A) ≫ (Aᘁ : C) ◁ (μ[A] ≫ ε[A])) ⊗≫ 𝟙 _ := by
      rw [braiding_inv_naturality_right, ← ComonObj.comul_assoc_assoc]; monoidal
    _ = 𝟙 _ ⊗≫ Δ[A] ▷ A ⊗≫
            A ◁ (Δ[A] ▷ A ≫ (α_ A A A).hom ≫ A ◁ (μ[A] ≫ ε[A]) ≫ (ρ_ A).hom) ⊗≫ A ◁ u := by
      rw [comul_braiding_inv, ← whisker_exchange u]; monoidal
    _ = (Δ[A] ▷ A ≫ (α_ A A A).hom ≫ A ◁ μ[A]) ≫ A ◁ u := by
      rw [comul_form_right]; monoidal
    _ = _ := by rw [← FrobeniusObj.mul_comul]

/-- `μ ≫ Δ` with its second output bent down over its second input, which is bent up. -/
theorem pairingMapRight_crossedCup :
    A ◁ pairingMapRight A ε[A] ≫ crossedCup θ (μ[A] ≫ Δ[A]) =
      (μ[A] ≫ Δ[A]) ≫ A ◁ pairingMapRight A ε[A] := by
  have he := pairingMapRight_evaluationTwisted hθ hs
  have hη := coevaluation_eq_copairing (A := A)
  have hK : (λ_ A).inv ≫ (η[A] ≫ Δ[A]) ▷ A ≫ (α_ A A A).hom ≫ A ◁ (β_ A A).inv ≫
      (α_ A A A).inv ≫ μ[A] ▷ A = Δ[A] := by
    rw [comp_whiskerRight_assoc, comul_braiding_inv_mul, MonObj.one_mul_assoc,
      Iso.inv_hom_id_assoc]
  generalize pairingMapRight A ε[A] = u at he hη ⊢
  have hu : u ≫ (λ_ _).inv ≫ η_ A (Aᘁ : C) ▷ (Aᘁ : C) ≫ (α_ A (Aᘁ : C) (Aᘁ : C)).hom ≫
      A ◁ (β_ (Aᘁ : C) (Aᘁ : C)).inv = ((λ_ A).inv ≫ (η[A] ≫ Δ[A]) ▷ A ≫ (α_ A A A).hom ≫
        A ◁ (β_ A A).inv) ≫ A ◁ (u ▷ A ≫ (Aᘁ : C) ◁ u) := by
    rw [hη, leftUnitor_inv_naturality_assoc, comp_whiskerRight_assoc, whisker_exchange_assoc]
    calc
      _ = 𝟙 _ ⊗≫ (η[A] ≫ Δ[A]) ▷ A ⊗≫
          A ◁ (A ◁ u ≫ u ▷ (Aᘁ : C) ≫ (β_ (Aᘁ : C) (Aᘁ : C)).inv) := by monoidal
      _ = _ := by
        rw [braiding_inv_naturality_left, braiding_inv_naturality_right_assoc]; monoidal
  calc
    _ = 𝟙 _ ⊗≫ A ◁ (u ≫ (λ_ _).inv ≫ η_ A (Aᘁ : C) ▷ (Aᘁ : C) ≫ (α_ A (Aᘁ : C) (Aᘁ : C)).hom ≫
      A ◁ (β_ (Aᘁ : C) (Aᘁ : C)).inv) ⊗≫ (μ[A] ≫ Δ[A]) ▷ ((Aᘁ : C) ⊗ (Aᘁ : C)) ⊗≫
        A ◁ evaluationTwisted θ A ▷ (Aᘁ : C) ⊗≫ 𝟙 _ := by
      unfold crossedCup; monoidal
    _ = 𝟙 _ ⊗≫ A ◁ ((λ_ A).inv ≫ (η[A] ≫ Δ[A]) ▷ A ≫ (α_ A A A).hom ≫ A ◁ (β_ A A).inv) ⊗≫
        ((A ⊗ A) ◁ (u ▷ A ≫ (Aᘁ : C) ◁ u) ≫ (μ[A] ≫ Δ[A]) ▷ ((Aᘁ : C) ⊗ (Aᘁ : C))) ⊗≫
          A ◁ evaluationTwisted θ A ▷ (Aᘁ : C) ⊗≫ 𝟙 _ := by
      rw [hu]; monoidal
    _ = 𝟙 _ ⊗≫ A ◁ ((λ_ A).inv ≫ (η[A] ≫ Δ[A]) ▷ A ≫ (α_ A A A).hom ≫ A ◁ (β_ A A).inv) ⊗≫
        μ[A] ▷ (A ⊗ A) ⊗≫ Δ[A] ▷ (A ⊗ A) ⊗≫ A ◁ A ◁ u ▷ A ⊗≫
          A ◁ ((A ⊗ (Aᘁ : C)) ◁ u ≫ evaluationTwisted θ A ▷ (Aᘁ : C)) ⊗≫ 𝟙 _ := by
      rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ A ◁ ((λ_ A).inv ≫ (η[A] ≫ Δ[A]) ▷ A ≫ (α_ A A A).hom ≫ A ◁ (β_ A A).inv) ⊗≫
        μ[A] ▷ (A ⊗ A) ⊗≫ (Δ[A] ▷ A ≫ (α_ A A A).hom ≫ A ◁ (A ◁ u ≫ evaluationTwisted θ A) ≫
          (ρ_ A).hom) ▷ A ⊗≫ A ◁ u := by
      rw [whisker_exchange (evaluationTwisted θ A)]; monoidal
    _ = 𝟙 _ ⊗≫ A ◁ ((λ_ A).inv ≫ (η[A] ≫ Δ[A]) ▷ A ≫ (α_ A A A).hom ≫ A ◁ (β_ A A).inv) ⊗≫
        (μ[A] ▷ A ≫ μ[A]) ▷ A ⊗≫ A ◁ u := by
      rw [he, comul_form_right]; monoidal
    _ = (A ◁ ((λ_ A).inv ≫ (η[A] ≫ Δ[A]) ▷ A ≫ (α_ A A A).hom ≫ A ◁ (β_ A A).inv ≫
        (α_ A A A).inv ≫ μ[A] ▷ A) ≫ (α_ A A A).inv ≫ μ[A] ▷ A) ≫ A ◁ u := by
      rw [MonObj.mul_assoc]; monoidal
    _ = _ := by rw [hK, ← FrobeniusObj.mul_comul']

end Twisted

section Actions

/-- The first of the two right actions of `A` on itself is the product. -/
theorem actFactorFst_mul : actFactorFst (A ◁ μ[A] ≫ μ[A]) = μ[A] := by
  simp [actFactorFst, ← MonoidalCategory.whiskerLeft_comp_assoc]

/-- The second of the two right actions of `A` on itself is the product. -/
theorem actFactorSnd_mul : actFactorSnd (A ◁ μ[A] ≫ μ[A]) = μ[A] := by
  simp [actFactorSnd, ← MonoidalCategory.whiskerLeft_comp_assoc]

/-- `μ ≫ Δ` is a map of left modules. -/
theorem actFirstLeft_mul_comul :
    actFirstLeft μ[A] A ≫ μ[A] ≫ Δ[A] = A ◁ (μ[A] ≫ Δ[A]) ≫ actFirstLeft μ[A] A := by
  rw [actFirstLeft, Category.assoc, MonObj.mul_assoc_assoc, Iso.inv_hom_id_assoc,
    MonoidalCategory.whiskerLeft_comp_assoc, ← FrobeniusObj.mul_comul']

/-- The right action on the second output of `μ ≫ Δ`. -/
theorem mul_comul_actSecondRight :
    (μ[A] ≫ Δ[A]) ▷ A ≫ actSecondRight μ[A] A = μ[A] ▷ A ≫ μ[A] ≫ Δ[A] := by
  rw [actSecondRight, comp_whiskerRight_assoc, ← FrobeniusObj.mul_comul]

/-- The right action on the second input of `μ ≫ Δ`. -/
theorem actSecondRight_mul_comul :
    actSecondRight μ[A] A ≫ μ[A] ≫ Δ[A] = μ[A] ▷ A ≫ μ[A] ≫ Δ[A] := by
  rw [actSecondRight, Category.assoc, MonObj.mul_assoc_assoc]

variable [BraidedCategory C] [IsCommMonObj A]

/-- The right action on the first output of `μ ≫ Δ`, past the second. -/
theorem mul_comul_actFirstRight (ov : Bool) :
    (μ[A] ≫ Δ[A]) ▷ A ≫ actFirstRight ov μ[A] A = μ[A] ▷ A ≫ μ[A] ≫ Δ[A] := by
  have h : Δ[A] ▷ A ≫ actFirstRight ov μ[A] A = μ[A] ≫ Δ[A] := by
    cases ov
    exacts [comul_braiding_mul, comul_braiding_inv_mul]
  rw [comp_whiskerRight_assoc, h]

/-- The right action on the first input of `μ ≫ Δ`, past the second. -/
theorem actFirstRight_mul_comul (ov : Bool) :
    actFirstRight ov μ[A] A ≫ μ[A] ≫ Δ[A] = μ[A] ▷ A ≫ μ[A] ≫ Δ[A] := by
  have h : (crossLeftwards ov A A).hom ≫ μ[A] = μ[A] := by
    cases ov
    exacts [IsCommMonObj.mul_comm A, IsCommMonObj.mul_comm' A]
  simp only [actFirstRight, Category.assoc]
  rw [MonObj.mul_assoc_assoc, Iso.inv_hom_id_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, h]

variable (A) in
/-- A commutative algebra as a bimodule over itself and its square. -/
def bimodule : BimoduleStructure A (A ⊗ A) A where
  actLeft := μ[A]
  actRight := A ◁ μ[A] ≫ μ[A]
  one_actLeft := MonObj.one_mul A
  mul_actLeft := MonObj.mul_assoc A
  actRight_one := by
    have h : η[A ⊗ A] ≫ μ[A] = η[A] := by
      rw [MonObj.tensorObj.one_def, MonoidalCategory.tensorHom_def, Category.assoc, Category.assoc,
        MonObj.mul_one, rightUnitor_naturality, ← unitors_equal, Iso.inv_hom_id_assoc]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, h, MonObj.mul_one]
  actRight_mul := by
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, MonObj.tensorObj.mul_def, Category.assoc,
      MonObj.mul_mul_mul_comm, MonoidalCategory.tensorHom_def]
    simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [← whisker_exchange_assoc, MonObj.mul_assoc_flip]
    simp
  actLeft_actRight := by
    rw [← whisker_exchange_assoc, MonObj.mul_assoc]
    simp

end Actions

variable [BraidedCategory C] [IsCommMonObj A] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}
  {k : Type w} [Monoid k] [SMul k (End (𝟙_ C))]

omit [BraidedCategory C] [RightRigidCategory C] in
/-- The scalar `1` is the identity of the unit object. -/
theorem one_smul_one (hk : ∃ e : k ≃* End (𝟙_ C), ∀ c, e c = c • 1) :
    (1 : k) • (1 : End (𝟙_ C)) = 𝟙 (𝟙_ C) := by
  obtain ⟨e, he⟩ := hk
  rw [← he, map_one, End.one_def]

variable (A) in
/-- **A commutative algebra is an orbifold datum.** -/
def datum (hk : ∃ e : k ≃* End (𝟙_ C), ∀ c, e c = c • 1) (hθ : IsRibbon θ)
    (hs : IsSymmetricAlgebra A θ ε[A]) (hA : Δ[A] ≫ μ[A] = 𝟙 A) : SpecialOrbifoldDatum k θ where
  exists_mulEquiv_end := hk
  isRibbon := hθ
  A := A
  comul_mul := hA
  symmetric := hs
  T := A
  bimodule := bimodule A
  alpha := μ[A] ≫ Δ[A]
  alphaBar := μ[A] ≫ Δ[A]
  psi := Iso.refl A
  phi := 1
  psi_mul_left := by simp
  psi_mul_right := by simp
  contraction_alpha := by
    simp only [bimodule, actFactorSnd_mul, contraction_mul, Category.assoc, reassoc_of% hA]
  alpha_contraction := by
    simp only [bimodule, actFactorFst_mul, contraction_mul, Category.assoc, reassoc_of% hA]
  contraction_alphaBar := by
    simp only [bimodule, actFactorFst_mul, contraction_mul, Category.assoc, reassoc_of% hA]
  alphaBar_contraction := by
    simp only [bimodule, actFactorSnd_mul, contraction_mul, Category.assoc, reassoc_of% hA]
  alpha_left := actFirstLeft_mul_comul
  alpha_right_first := by
    simp only [bimodule, actFactorFst_mul, mul_comul_actSecondRight, actFirstRight_mul_comul]
  alpha_right_second := by
    simp only [bimodule, actFactorFst_mul, actFactorSnd_mul, mul_comul_actSecondRight,
      actSecondRight_mul_comul]
  alpha_right_third := by
    simp only [bimodule, actFactorSnd_mul, mul_comul_actFirstRight, actSecondRight_mul_comul]
  alphaBar_left := actFirstLeft_mul_comul
  alphaBar_right_first := by
    simp only [bimodule, actFactorFst_mul, mul_comul_actFirstRight, actSecondRight_mul_comul]
  alphaBar_right_second := by
    simp only [bimodule, actFactorFst_mul, actFactorSnd_mul, mul_comul_actSecondRight,
      actSecondRight_mul_comul]
  alphaBar_right_third := by
    simp only [bimodule, actFactorSnd_mul, mul_comul_actSecondRight, actFirstRight_mul_comul]
  pentagon := by
    simp only [bimodule, Iso.refl_hom, actLeftBy_id (MonObj.one_mul A), Category.comp_id,
      tensorHom_id]
    exact pentagon hA
  alphaBar_alpha := by
    simp only [bimodule, Iso.refl_hom, Iso.refl_inv, actLeftBy_id (MonObj.one_mul A),
      Category.comp_id, MonoidalCategory.whiskerLeft_id, Category.id_comp, actFactorFst_mul,
      contraction_mul, Category.assoc, reassoc_of% hA]
  alpha_alphaBar := by
    simp only [bimodule, Iso.refl_hom, Iso.refl_inv, actLeftBy_id (MonObj.one_mul A),
      Category.comp_id, MonoidalCategory.whiskerLeft_id, Category.id_comp, actFactorSnd_mul,
      contraction_mul, Category.assoc, reassoc_of% hA]
  crossed_alpha_alphaBar := by
    simp only [bimodule, Iso.refl_hom, Iso.refl_inv, actRightBy_id (MonObj.mul_one A),
      Category.comp_id, id_whiskerRight, Category.id_comp, actFactorFst_mul, actFactorSnd_mul]
    apply eq_of_whiskerLeft_comp_eq
    rw [pairingMapRight_contraction_dualActRight hθ hs, ← Category.assoc,
      pairingMapRight_crossedCap hθ hs, Category.assoc, pairingMapRight_crossedCup hθ hs]
    simp only [Category.assoc, reassoc_of% hA]
  crossed_alphaBar_alpha := by
    simp only [bimodule, Iso.refl_hom, Iso.refl_inv, actRightBy_id (MonObj.mul_one A),
      Category.comp_id, id_whiskerRight, Category.id_comp, actFactorFst_mul, actFactorSnd_mul]
    apply eq_of_whiskerLeft_comp_eq
    rw [pairingMapRight_contraction_dualActRight hθ hs, ← Category.assoc,
      pairingMapRight_crossedCup hθ hs, Category.assoc, pairingMapRight_crossedCap hθ hs]
    simp only [Category.assoc, reassoc_of% hA]
  bent_alpha_alphaBar := by
    simp only [bimodule, Iso.refl_hom, Iso.refl_inv, actRightBy_id (MonObj.mul_one A),
      actLeftBy_id (MonObj.one_mul A), Category.comp_id, id_whiskerRight,
      MonoidalCategory.whiskerLeft_id, Category.id_comp, actFactorSnd_mul]
    apply eq_of_whiskerRight_comp_eq
    rw [pairingMapRight_contraction_dualActLeft, ← Category.assoc, pairingMapRight_bentLeftTop,
      Category.assoc, pairingMapRight_bentLeftBottom hθ hs]
    simp only [Category.assoc, reassoc_of% hA]
  bent_alphaBar_alpha := by
    simp only [bimodule, Iso.refl_hom, Iso.refl_inv, actRightBy_id (MonObj.mul_one A),
      actLeftBy_id (MonObj.one_mul A), Category.comp_id, id_whiskerRight,
      MonoidalCategory.whiskerLeft_id, Category.id_comp, actFactorFst_mul, actFactorSnd_mul]
    apply eq_of_whiskerLeft_comp_eq
    rw [pairingMapRight_contraction_dualActRight hθ hs, ← Category.assoc,
      pairingMapRight_bentLeftBottom hθ hs, Category.assoc, pairingMapRight_bentLeftTop]
    simp only [Category.assoc, reassoc_of% hA]
  loop_fst_snd := by
    simp only [bimodule, Iso.refl_hom, actRightBy_id (MonObj.mul_one A), Category.comp_id,
      id_whiskerRight, Category.id_comp, actFactorFst_mul, actFactorSnd_mul, one_zpow,
      Units.val_one, one_smul_one hk, Category.comp_id]
    rw [reassoc_of% (coevaluation_mul_left (A := A)), pairingMapRight_evaluationTwisted hθ hs,
      reassoc_of% hA]
  loop_zero_fst := by
    simp only [bimodule, Iso.refl_hom, actRightBy_id (MonObj.mul_one A),
      actLeftBy_id (MonObj.one_mul A), Category.comp_id, id_whiskerRight, Category.id_comp,
      actFactorFst_mul, actFactorSnd_mul, one_zpow, Units.val_one, one_smul_one hk,
      Category.comp_id]
    rw [reassoc_of% (coevaluationTwisted_mul_right hs), pairingMapRight_evaluation,
      reassoc_of% hA]
  loop_zero_snd := by
    simp only [bimodule, Iso.refl_hom, actRightBy_id (MonObj.mul_one A),
      actLeftBy_id (MonObj.one_mul A), Category.comp_id, id_whiskerRight, Category.id_comp,
      actFactorFst_mul, actFactorSnd_mul, one_zpow, Units.val_one, one_smul_one hk,
      Category.comp_id]
    rw [reassoc_of% (coevaluationTwisted_mul_right hs), pairingMapRight_evaluation,
      reassoc_of% hA]

end FurtherNotions.CommutativeDatum
