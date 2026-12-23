/-
The closed loop of the S-move is the entry of the S-matrix.
-/
import Canon.Lemmas.BordismPresentation.ModularFunctor.TorusRelations

/-!
# The loop map on the coevaluations

In a fusion category with a twist the loop map sends the coevaluation of a simple colour `i` to
`s_{ij} / d(j)` times that of `j`: closed by the evaluation on the other side it is the Hopf link.

* `BordismPresentation.coevaluation_loopMap_rightEval`: the closed loop is `s_{ij}`.
* `BordismPresentation.exists_smul_coevaluation`: the invariants of a simple object tensor its
  dual are the multiples of the coevaluation.
* `BordismPresentation.dim_smul_coevaluation_loopMap`: `d(j)` times the loop on the coevaluation.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory BraidedCategory
open TensorCat

universe w v u

namespace BordismPresentation

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- Two linked arcs closed by a cap are the first cap around the loop of the second colour. -/
theorem linkedArcs_monodromy_comp_cap {X X' Y Y' : C} (eX : X ⊗ X' ⟶ 𝟙_ C)
    (n : 𝟙_ C ⟶ Y ⊗ Y') (eY : Y ⊗ Y' ⟶ 𝟙_ C) :
    linkedArcs eX n (Pivotal.monodromy X Y) ≫ eY = arcLoop n eY X ▷ X' ≫ eX := by
  have hm : Pivotal.monodromy (𝟙_ C) Y = 𝟙 _ := by simp [Pivotal.monodromy]
  have hn : arcLoop n eY (𝟙_ C ⊗ X) = (λ_ X).hom ≫ arcLoop n eY X ≫ (λ_ X).inv := by
    rw [← Category.assoc, arcLoop_naturality, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have h := whiskerLeft_linkedArcs_monodromy_comp eX n eY (𝟙_ C)
  rw [hm, hn] at h
  rw [← cancel_epi (λ_ (X ⊗ X')).hom]
  simpa [id_whiskerLeft, ← unitors_equal] using h

variable [RightRigidCategory C] {k : Type w} [Field k] [IsAlgClosed k] [Preadditive C] [Linear k C]
  [IsFusion k C] {θ : 𝟭 C ≅ 𝟭 C}

variable (k) in
/-- **The closed loop.**  The loop of `i` around `j`, closed by the evaluation on the other side,
is the entry `s_{ij}` of the S-matrix. -/
theorem coevaluation_loopMap_rightEval (hθ : IsTwist θ) (i j : SimpleClass C) :
    η_ i.out (i.out)ᘁ ≫ loopMap θ i.out j.out ≫ rightEval θ j.out =
      sMatrix k θ i j • 𝟙 (𝟙_ C) := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have hunit : Function.Bijective (algebraMap k (End (𝟙_ C))) := IsFusion.unit_end
  have hl : arcLoop (η_ j.out (j.out)ᘁ) (rightEval θ j.out) i.out =
      (sMatrix k θ i j / ribbonScalarDim k θ i.out) • 𝟙 i.out :=
    (arcLoop_rightEval_eq_loopAround θ _ _).trans (loopAround_out_eq_smul k hθ j i)
  have hd : η_ i.out (i.out)ᘁ ≫ rightEval θ i.out = ribbonScalarDim k θ i.out • 𝟙 (𝟙_ C) :=
    (coevaluation_comp_rightEval θ _).trans (endScalar_smul_id_eq hunit _).symm
  rw [loopMap_eq_linkedArcs, linkedArcs_monodromy_comp_cap, hl, MonoidalLinear.smul_whiskerRight,
    id_whiskerRight, Linear.smul_comp, Category.id_comp, Linear.comp_smul, hd, smul_smul,
    div_mul_cancel₀ _ (ribbonScalarDim_ne_zero k θ i.out)]

variable (k) in
omit [BraidedCategory C] in
/-- The invariants of a simple object tensor its dual are the multiples of the coevaluation. -/
theorem exists_smul_coevaluation (X : C) [Simple X]
    (g : 𝟙_ C ⟶ X ⊗ (Xᘁ : C)) : ∃ c : k, c • η_ X Xᘁ = g := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have hX : Simple (Xᘁ : C) := IsMultitensor.simple_of_exactPairing k X Xᘁ
  let E := tensorLeftHomEquiv (𝟙_ C) X (Xᘁ : C) Xᘁ
  obtain ⟨c, hc⟩ := exists_smul_id_eq (IsLocallyFinite.bijective_algebraMap_end k (Xᘁ : C))
    ((ρ_ (Xᘁ : C)).inv ≫ E.symm g)
  refine ⟨c, ?_⟩
  have hf : E.symm g = c • (ρ_ (Xᘁ : C)).hom := by
    rw [← cancel_epi (ρ_ (Xᘁ : C)).inv, ← hc]
    simp
  rw [← E.apply_symm_apply g, hf]
  dsimp only [E, tensorLeftHomEquiv, Equiv.coe_fn_mk]
  simp [MonoidalLinear.whiskerLeft_smul, Linear.comp_smul, ← unitors_equal]

variable (k) in
/-- The dimension of `j` times the loop on the coevaluation of `i` is the entry of the S-matrix
times the coevaluation of `j`. -/
theorem dim_smul_coevaluation_loopMap (hθ : IsTwist θ) (i j : SimpleClass C) :
    ribbonScalarDim k θ j.out • (η_ i.out (i.out)ᘁ ≫ loopMap θ i.out j.out) =
      sMatrix k θ i j • η_ j.out (j.out)ᘁ := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have hunit : Function.Bijective (algebraMap k (End (𝟙_ C))) := IsFusion.unit_end
  obtain ⟨c, hc'⟩ := exists_smul_coevaluation k j.out (η_ i.out (i.out)ᘁ ≫ loopMap θ i.out j.out)
  have hc := hc'.symm
  have hd : η_ j.out (j.out)ᘁ ≫ rightEval θ j.out = ribbonScalarDim k θ j.out • 𝟙 (𝟙_ C) :=
    (coevaluation_comp_rightEval θ _).trans (endScalar_smul_id_eq hunit _).symm
  have h := coevaluation_loopMap_rightEval k hθ i j
  rw [← Category.assoc, hc, Linear.smul_comp, hd, smul_smul] at h
  have h' := congrArg (endScalar k) h
  rw [endScalar_smul hunit, endScalar_smul hunit] at h'
  have hunit' : Simple (𝟙_ C) := IsFusion.simple_unit k C
  rw [endScalar_id k (id_nonzero (𝟙_ C)), mul_one, mul_one] at h'
  rw [hc, smul_smul, mul_comm, h']

end BordismPresentation
