import Canon.Lemmas.ModifiedTrace.Ribbon
import Canon.Lemmas.TensorCat.FreeMod.Spherical
import Canon.Lemmas.TensorCat.PivotalTwistBalanced
import Canon.Lemmas.TensorCat.TwistPivotalTrace
import Canon.Published.TensorCategory.TraceForm

/-!
# The trace forms of an algebra in a braided category

An algebra `A` in a pivotal category has two trace forms `A ⟶ 𝟙`, the traces of its multiplication
over one of the two factors: `Published.TensorCategory.leftTraceForm` and
`Published.TensorCategory.rightTraceForm`. In a braided category,
`TensorCat.FreeMod.traceForm θ A` is the trace of the multiplication over the second factor, closed
up by an automorphism `θ` of the identity functor and the braiding. The pivotal structures of a
braided category are the isomorphisms `A ≅ Aᘁᘁ` given by a twist `θ` and the Drinfeld morphism.

## Main results

* `Published.Links.TraceForm.traceForm_eq`: for a twist `θ`, the form is the right trace form of the
  pivotal structure of `θ`.
* `Published.Links.TraceForm.rightTraceForm_eq`: the right trace form of every pivotal structure of
  a braided category is of this kind.
* `Published.Links.TraceForm.traceForm_eq_left`: for a commutative algebra in a ribbon category, the
  form is the left trace form as well.
-/

open CategoryTheory MonoidalCategory MonObj TensorCat PivotalCategoryB Published.TensorCategory

universe v u

namespace Published.Links.TraceForm

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C]

/-- The evaluation of the pairing twisted by `θ` is `θ`, followed by the Drinfeld morphism and the
evaluation of the dual. -/
theorem evaluation_twistedPairing (θ : 𝟭 C ≅ 𝟭 C) (A : C) :
    @ExactPairing.evaluation C _ _ Aᘁ A (twistedPairing θ A) =
      (θ.hom.app A ≫ drinfeldMorphism A) ▷ Aᘁ ≫ ε_ Aᘁ (Aᘁ)ᘁ := by
  rw [comp_whiskerRight, Category.assoc]
  exact congrArg (θ.hom.app A ▷ Aᘁ ≫ ·) (drinfeldMorphism_whiskerRight_comp_evaluation A).symm

/-- For every automorphism `θ` of the identity functor, `TensorCat.FreeMod.traceForm θ A` is the
trace of the multiplication of `A` over the second factor, formed with the isomorphism `A ≅ Aᘁᘁ` of
`θ` and the Drinfeld morphism. -/
theorem traceForm_eq_comp (θ : 𝟭 C ≅ 𝟭 C) (A : C) [MonObj A] :
    FreeMod.traceForm θ A = (ρ_ A).inv ≫ A ◁ η_ A Aᘁ ≫ (α_ A A Aᘁ).inv ≫
      (μ[A] ≫ θ.hom.app A ≫ drinfeldMorphism A) ▷ Aᘁ ≫ ε_ Aᘁ (Aᘁ)ᘁ := by
  rw [FreeMod.traceForm, Pivotal.rightPartialTrace, evaluation_twistedPairing]
  monoidal

/-- **The trace form of a twist is the right trace form of its pivotal structure.** For a twist `θ`
of a braided category with duals and an algebra `A`, `TensorCat.FreeMod.traceForm θ A` is
`Published.TensorCategory.rightTraceForm A` for the pivotal structure of `θ`. -/
theorem traceForm_eq (θ : 𝟭 C ≅ 𝟭 C) (h : IsTwist θ) (A : C) [MonObj A] :
    letI := twistPivotal θ h
    FreeMod.traceForm θ A = rightTraceForm A :=
  traceForm_eq_comp θ A

/-- Conversely, for every pivotal structure on a braided category
`Published.TensorCategory.rightTraceForm A` is `TensorCat.FreeMod.traceForm θ A`, where `θ` is the
twist that the pivotal structure determines. -/
theorem rightTraceForm_eq [PivotalCategoryB C] (A : C) [MonObj A] :
    rightTraceForm A =
      FreeMod.traceForm (pivotalTwist C pivotalIso pivotalIso_naturality) A := by
  rw [traceForm_eq_comp, pivotalTwist_hom_app_comp_drinfeldMorphism, rightTraceForm]

/-- The trace of `g : A ⊗ A ⟶ A` over the second factor, with the strand of the first factor drawn
through the loop. -/
private def loop (A : C) (g : A ⊗ A ⟶ A) : A ⟶ 𝟙_ C :=
  (ρ_ A).inv ≫ A ◁ (η_ A Aᘁ ≫ (β_ A Aᘁ).hom) ≫ (α_ A Aᘁ A).inv ≫ (β_ A Aᘁ).hom ▷ A ≫
    (α_ Aᘁ A A).hom ≫ Aᘁ ◁ g ≫ ε_ A Aᘁ

/-- The trace over the second factor is natural in the first. -/
private theorem loop_whiskerRight_comp (A : C) (f : A ⟶ A) (g : A ⊗ A ⟶ A) :
    loop A (f ▷ A ≫ g) = f ≫ loop A g := by
  rw [loop, loop]
  calc
    _ = (ρ_ A).inv ≫ A ◁ (η_ A Aᘁ ≫ (β_ A Aᘁ).hom) ≫ (α_ A Aᘁ A).inv ≫
          ((β_ A Aᘁ).hom ≫ Aᘁ ◁ f) ▷ A ≫ (α_ Aᘁ A A).hom ≫ Aᘁ ◁ g ≫ ε_ A Aᘁ := by
      monoidal
    _ = (ρ_ A).inv ≫ (A ◁ (η_ A Aᘁ ≫ (β_ A Aᘁ).hom) ≫ f ▷ (Aᘁ ⊗ A)) ≫ (α_ A Aᘁ A).inv ≫
          (β_ A Aᘁ).hom ▷ A ≫ (α_ Aᘁ A A).hom ≫ Aᘁ ◁ g ≫ ε_ A Aᘁ := by
      rw [← BraidedCategory.braiding_naturality_left]
      monoidal
    _ = _ := by
      rw [whisker_exchange]
      monoidal

/-- The trace of `g : A ⊗ A ⟶ A` over the second factor, in two ways. -/
private theorem close_eq_loop (A : C) (g : A ⊗ A ⟶ A) :
    (ρ_ A).inv ≫ A ◁ η_ A Aᘁ ≫ (α_ A A Aᘁ).inv ≫ g ▷ Aᘁ ≫ (β_ A Aᘁ).hom ≫ ε_ A Aᘁ =
      loop A g := by
  rw [loop, BraidedCategory.braiding_naturality_left_assoc,
    BraidedCategory.braiding_tensor_left_hom]
  monoidal

/-- The trace form of `θ` as the trace of the multiplication followed by `θ`. -/
private theorem traceForm_eq_loop (θ : 𝟭 C ≅ 𝟭 C) (A : C) [MonObj A] :
    FreeMod.traceForm θ A = loop A (μ[A] ≫ θ.hom.app A) := by
  have h : @ExactPairing.evaluation C _ _ Aᘁ A (twistedPairing θ A) =
      θ.hom.app A ▷ Aᘁ ≫ (β_ A Aᘁ).hom ≫ ε_ A Aᘁ := rfl
  rw [← close_eq_loop, FreeMod.traceForm, Pivotal.rightPartialTrace, h]
  monoidal

/-- For a commutative algebra `A` in a ribbon category, `TensorCat.FreeMod.traceForm θ A` is also
the trace over the first factor, `Published.TensorCategory.leftTraceForm A`: the two trace forms of
`A` agree. -/
theorem traceForm_eq_left {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsRibbon θ) (A : C) [MonObj A] [IsCommMonObj A] :
    letI := twistPivotal θ hθ.1
    FreeMod.traceForm θ A = leftTraceForm A := by
  let _ := twistPivotal θ hθ.1
  obtain ⟨t, ht⟩ : ∃ t : A ⟶ A, t = θ.hom.app A := ⟨_, rfl⟩
  have hμ : (β_ A A).hom ≫ μ[A] = μ[A] := IsCommMonObj.mul_comm A
  -- the multiplication is compatible with the twist
  have h₁ : μ[A] ≫ t = t ▷ A ≫ A ◁ t ≫ μ[A] := by
    have h : μ[A] ≫ t = θ.hom.app (A ⊗ A) ≫ μ[A] := by
      rw [ht]
      exact θ.hom.naturality μ[A]
    have hb : θ.hom.app (A ⊗ A) = (β_ A A).hom ≫ (β_ A A).hom ≫ (t ⊗ₘ t) := by
      rw [ht]
      exact hθ.1 A A
    rw [h, hb, Category.assoc, Category.assoc, ← BraidedCategory.braiding_naturality_assoc, hμ,
      ← BraidedCategory.braiding_naturality_assoc, hμ, tensorHom_def_assoc]
  -- the strand of the second factor crosses the loop around the first
  have h₂ : leftTraceForm A = loop A (A ◁ t ≫ μ[A]) := by
    have hc : η_ Aᘁ (Aᘁ)ᘁ ≫ Aᘁ ◁ (pivotalIso A).inv = η_ A Aᘁ ≫ (β_ A Aᘁ).hom ≫ Aᘁ ◁ t := by
      rw [ht]
      exact (coevaluation_comp_whiskerLeft_inv_of_hom_eq θ (pivotalIso A) rfl).trans
        (ModifiedTrace.twistedCoevaluation_eq_coevaluation hθ A).symm
    have hs : A ◁ t ≫ μ[A] = (β_ A A).hom ≫ t ▷ A ≫ μ[A] := by
      rw [← BraidedCategory.braiding_naturality_right_assoc, hμ]
    rw [leftTraceForm, hc, loop, hs]
    calc
      _ = ((ρ_ A).inv ≫ (β_ A (𝟙_ C)).hom) ≫ (η_ A Aᘁ ≫ (β_ A Aᘁ).hom) ▷ A ≫ (α_ Aᘁ A A).hom ≫
            Aᘁ ◁ (t ▷ A ≫ μ[A]) ≫ ε_ A Aᘁ := by
        rw [braiding_tensorUnit_right]
        monoidal
      _ = _ := by
        rw [Category.assoc, ← BraidedCategory.braiding_naturality_right_assoc,
          BraidedCategory.braiding_tensor_right_hom]
        monoidal
  -- the twist is trivial on the unit object
  have h₃ : t ≫ leftTraceForm A = leftTraceForm A := by
    rw [ht]
    exact (θ.hom.naturality _).symm.trans (by rw [hθ.1.app_unit]; exact Category.comp_id _)
  rw [traceForm_eq_loop, ← ht, h₁, loop_whiskerRight_comp, ← h₂, h₃]

end Published.Links.TraceForm
