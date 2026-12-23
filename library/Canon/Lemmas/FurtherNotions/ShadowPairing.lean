/-
The pairing of multiplicity spaces and the modified pairing.
-/
import Canon.Lemmas.FurtherTheory.DualityPairing
import Canon.Lemmas.RelativeModular.StateSum.Basic.Theta
import Canon.TensorCat.Modular

/-!
# The ordinary and the modified pairing of multiplicity spaces

The modified pairing of two vectors cuts their theta graph open at an edge and multiplies the
scalar of the cut graph by a modified dimension of its colour. The ordinary pairing is the value of
the whole graph. For a simple colour the two agree when the modified dimension is the dimension, and
the ordinary pairing is zero when the colour has dimension zero.

## Main results

* `FurtherNotions.ShadowPairing.pairVectors_tripleCap_eq`: the theta graph is the trace of the cut one.
* `FurtherNotions.ShadowPairing.thetaPairing_ribbonScalarDim`: the two pairings.
* `FurtherNotions.ShadowPairing.multiplicityPairing_eq_zero`: a colour of dimension zero.
-/

open CategoryTheory MonoidalCategory StringDiagram TensorCat TensorCat.Shadow

universe w v u

namespace FurtherNotions.ShadowPairing

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The closed theta graph is the trace of the graph cut open at its outer edge. -/
theorem pairVectors_tripleCap_eq {A B D : C} (A' B' D' : C) [ExactPairing A A']
    [ExactPairing A' A] [ExactPairing B' B] [ExactPairing D' D] (x : 𝟙_ C ⟶ A ⊗ (B ⊗ D))
    (y : 𝟙_ C ⟶ D' ⊗ (B' ⊗ A')) :
    pairVectors (tripleCap (ε_ A' A) (ε_ B' B) (ε_ D' D)) x y =
      η_ A A' ≫ Pivotal.thetaEnd A' B' D' x y ▷ A' ≫ ε_ A' A := by
  rw [← Pivotal.thetaRows_eq]
  set R : 𝟙_ C ⟶ A ⊗ A' := Pivotal.rowLayer [] [] (a := []) (b := [A, B, D]) x ≫
    Pivotal.rowLayer [A, B, D] [] (a := []) (b := [D', B', A']) y ≫
    Pivotal.rowLayer [A, B] [B', A'] (a := [D, D']) (b := []) (ε_ D' D) ≫
    Pivotal.rowLayer [A] [A'] (a := [B, B']) (b := []) (ε_ B' B) with hR
  have h : η_ A A' ≫
      ((λ_ A).inv ≫ R ▷ A ≫ (α_ A A' A).hom ≫ A ◁ ε_ A A' ≫ (ρ_ A).hom) ▷ A' = R := by
    calc
      _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ η_ A A' ≫ R ▷ (A ⊗ A')) ⊗≫ A ◁ (ε_ A A' ▷ A') ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ R ⊗≫ A ◁ (A' ◁ η_ A A' ⊗≫ ε_ A A' ▷ A') ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; monoidal
      _ = R := by
        rw [ExactPairing.coevaluation_evaluation'']; monoidal
  rw [← Category.assoc, h, hR]
  simp only [pairVectors, tripleCap, nestCap, Pivotal.rowLayer, rowAppend, rowObj,
    MonoidalCategory.tensorHom_def]
  dsimp only [rowAppend, rowObj, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
    Iso.refl_hom, Iso.refl_inv, MonoidalCategory.whiskerLeftIso, List.cons_append,
    List.nil_append]
  monoidal

open PivotalCategoryB

variable [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {ι : Type*} (V : ι → C)
  {k : Type w} [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]

attribute [local instance] leftDualPairing flipPairing flipPairing'

/-- **The ordinary pairing is the modified one for the dimension**: for a simple colour the
dimension times the scalar of the theta graph cut open at its edge is the value of the graph. -/
theorem thetaPairing_ribbonScalarDim (hθ : IsTwist θ)
    (hu : Function.Bijective (algebraMap k (End (𝟙_ C)))) {I₀ : ObjectProperty C} {i j l : ι}
    (hi : I₀ (V i)) (hV : Function.Bijective (algebraMap k (End (V i))))
    (f : 𝟙_ C ⟶ V i ⊗ (V j ⊗ V l))
    (g : 𝟙_ C ⟶ ((V l)ᘁ : C) ⊗ (((V j)ᘁ : C) ⊗ ((V i)ᘁ : C))) :
    (letI := twistPivotal θ hθ
     thetaPairing k I₀ (ribbonScalarDim k θ) (e₁ := (V i, true)) (e₂ := (V j, true))
       (e₃ := (V l, true)) f g) =
      multiplicityPairing k θ V (x := (i, true)) (y := (j, true)) (z := (l, true)) f g := by
  let := twistPivotal θ hθ
  have hc : ∀ a : ι, legPairing θ V (a, true) = ε_ ((V a)ᘁ : C) (V a) := fun a =>
    (FurtherTheory.DualityPairing.legCap_twistPivotal V hθ (a, true)).symm
  refine Eq.trans ?_ (multiplicityPairing_eq_pairVectors V k θ (x := (i, true)) (y := (j, true))
    (z := (l, true)) f g).symm
  rw [hc, hc, hc]
  refine Eq.trans ?_ (congrArg (endScalar k)
    (pairVectors_tripleCap_eq ((V i)ᘁ : C) ((V j)ᘁ : C) ((V l)ᘁ : C) f g)).symm
  refine (if_pos hi).trans ?_
  refine (congrArg (fun T => ribbonScalarDim k θ (V i) * endScalar k T)
    (cutEnd_thetaGraph (V i, true) (V j, true) (V l, true) f g)).trans ?_
  generalize hT : Pivotal.thetaEnd ((V i)ᘁ : C) ((V j)ᘁ : C) ((V l)ᘁ : C) f g = T
  have hT' : endScalar k T • 𝟙 (V i) = T := endScalar_smul_id_eq hV T
  conv_rhs => rw [← hT', MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul,
    endScalar_smul hu]
  refine (mul_comm _ _).trans (congrArg₂ (· * ·) (congrArg (endScalar k) hT) ?_)
  refine congrArg (endScalar k) ?_
  rw [id_whiskerRight, Category.id_comp, ← hc, ribbonDim, ribbonTrace_eq_braiding_comp_evaluation,
    Category.id_comp]
  rfl

/-- The ordinary pairing is zero when the first colour is simple of dimension zero. -/
theorem multiplicityPairing_eq_zero (hθ : IsTwist θ)
    (hu : Function.Bijective (algebraMap k (End (𝟙_ C)))) {i j l : ι}
    (hV : Function.Bijective (algebraMap k (End (V i)))) (h₀ : ribbonScalarDim k θ (V i) = 0)
    (f : 𝟙_ C ⟶ V i ⊗ (V j ⊗ V l))
    (g : 𝟙_ C ⟶ ((V l)ᘁ : C) ⊗ (((V j)ᘁ : C) ⊗ ((V i)ᘁ : C))) :
    multiplicityPairing k θ V (x := (i, true)) (y := (j, true)) (z := (l, true)) f g = 0 := by
  refine (thetaPairing_ribbonScalarDim V hθ hu (I₀ := ⊤) trivial hV f g).symm.trans ?_
  exact (if_pos trivial).trans ((congrArg (· * _) h₀).trans (zero_mul _))

end FurtherNotions.ShadowPairing
