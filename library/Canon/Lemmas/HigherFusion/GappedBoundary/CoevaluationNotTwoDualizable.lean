/-
A semisimple tensor category whose evaluation bimodule category is not 2-dualizable in
`Alg₁(Cat_k)`.
-/
import Canon.Lemmas.HigherFusion.GappedBoundary.AdjointRetract
import Canon.Lemmas.HigherFusion.GappedBoundary.EvaluationDerivation
import Canon.Lemmas.HigherFusion.GappedBoundary.FinToAlgCatC.Product
import Canon.Lemmas.HigherFusion.GappedBoundary.TwoDualizableAdjoints
import Canon.Lemmas.TensorCat.VecG.CenterSemisimple

/-!
# The evaluation of graded vector spaces with a nonzero additive character

Let `χ` be a nonzero additive character of a finite group `G` with values in `k`. It gives a
derivation of the identity of `Vec_G` that is not inner. So the evaluation is no retract of
`Vec_G ⊠ Vec_Gᵐᵒᵖ`, and as a 1-morphism of `Alg₁(Cat_k)`, where it is the coevaluation of the
duality of `Vec_G` with its monoidal opposite, it is not 2-dualizable.

* `HigherFusion.isEmpty_retract_evaluation_vecG`
* `HigherFusion.not_isTwoDualizable_evaluation`,
  `HigherFusion.not_isTwoDualizable_evaluation_vecG`
-/

namespace HigherFusion

open CategoryTheory MonoidalCategory TensorCat groupCohomology MonoidalOpposite

open scoped MonoidalLeftAction

/-- If a finite group has a nonzero additive character with values in `k`, the evaluation of its
graded vector spaces is no module retract of the category acting on it. -/
theorem isEmpty_retract_evaluation_vecG {k : Type} [Field k] {G : Type} [Group G]
    [Finite G] (χ : G → k) (hχ : ∀ g h, χ (g * h) = χ g + χ h) {g : G} (hg : χ g ≠ 0)
    {E : FinTensorCat.{0, 0, 1} k}
    (P : FinTensorCat.Product (FinTensorCat.vecG k (1 : mulCocycles₃ G kˣ))
      (FinTensorCat.vecG k (1 : mulCocycles₃ G kˣ)).mop E) :
    IsEmpty (LeftModuleRetract E.carrier P.evaluation.carrier) := by
  refine ⟨fun R => hg ?_⟩
  obtain ⟨r, hr⟩ := exists_unitEnd_eq_derivation_of_evaluation_retract P R (VecG.degreeHom χ)
    (fun f => VecG.degreeHom_natural χ f) (VecG.degreeHom_tensor χ hχ)
  have h : ∀ (r : 𝟙_ (VecG k (1 : mulCocycles₃ G kˣ)) ⟶ 𝟙_ (VecG k (1 : mulCocycles₃ G kˣ)))
      (X : VecG k (1 : mulCocycles₃ G kˣ)), unitLeftMul r X - unitRightMul r X = 0 := by
    intro r X
    obtain ⟨a, ha⟩ :=
      (VecG.unit_end (k := k) (ω := (1 : mulCocycles₃ G kˣ))).2 (show End (𝟙_ _) from r)
    rw [Algebra.algebraMap_eq_smul_one] at ha
    subst ha
    exact sub_eq_zero.2 (isCentralUnitEnd_smul_id (R := k) a X)
  have h0 : VecG.degreeHom χ (VecG.single k 1 g) = 0 := (hr _).trans (h r _)
  have h1 := congrFun (congrFun (congrArg VecG.mat h0) PUnit.unit) PUnit.unit
  rwa [VecG.mat_degreeHom, if_pos rfl] at h1

/-- If the evaluation of `C` is no module retract of the category acting on it, it is not
2-dualizable as a 1-morphism from the unit object of `Alg₁(Cat_k)`. -/
theorem not_isTwoDualizable_evaluation {k : Type} [Field k] [PerfectField k]
    {C E : FinTensorCat.{0, 0, 1} k} (P : FinTensorCat.Product C C.mop E)
    [IsSemisimple E.carrier] [IsSemisimple P.evaluation.carrier]
    (h : IsEmpty (LeftModuleRetract E.carrier P.evaluation.carrier)) :
    ¬ (finBimodToCatC P.evaluation).IsTwoDualizable := by
  intro h'
  obtain ⟨⟨R, adj, hu, -⟩, -⟩ := h'
  let e (m : C.carrier) : (m ⊗ 𝟙_ C.carrier) ⊗ 𝟙_ C.carrier ≅ m :=
    ρ_ (m ⊗ 𝟙_ C.carrier) ≪≫ ρ_ m
  obtain ⟨S, -⟩ := BimodCatC.exists_leftModuleRetract adj hu (𝟙_ C.carrier) fun m =>
    ⟨_, ⟨(e m).symm ≪≫ (P.evaluationIso (m, mop (𝟙_ C.carrier)) (𝟙_ C.carrier)).symm⟩⟩
  exact h.false S

/-- If a finite group has a nonzero additive character with values in `k`, the evaluation of its
graded vector spaces, as a 1-morphism from the unit object of `Alg₁(Cat_k)`, is not
2-dualizable. -/
theorem not_isTwoDualizable_evaluation_vecG {k : Type} [Field k] [PerfectField k] {G : Type}
    [Group G] [Finite G] (χ : G → k) (hχ : ∀ g h, χ (g * h) = χ g + χ h) {g : G} (hg : χ g ≠ 0)
    {E : FinTensorCat.{0, 0, 1} k}
    (P : FinTensorCat.Product (FinTensorCat.vecG k (1 : mulCocycles₃ G kˣ))
      (FinTensorCat.vecG k (1 : mulCocycles₃ G kˣ)).mop E)
    [IsSemisimple E.carrier] [IsSemisimple P.evaluation.carrier] :
    ¬ (finBimodToCatC P.evaluation).IsTwoDualizable :=
  not_isTwoDualizable_evaluation P (isEmpty_retract_evaluation_vecG χ hχ hg P)

end HigherFusion
