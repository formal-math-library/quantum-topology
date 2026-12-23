import Canon.Lemmas.AGS.FlatnessProjection
import Canon.Lemmas.FurtherTheory.AGS.CharacterRelations

/-!
# The projection on trivial holonomy imposes trivial holonomy

In a modular category the projection `χ⁰` of the loop around the cilium fixes exactly the invariant
elements on which the matrices of the loop are the trivial ones, `M^V = κ_V⁻¹ e^V`.

## Main results

* `FurtherTheory.AGS.invariantMul_flatnessProjection_eq_iff`
-/

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonObj TensorCat DefectTQFT
open _root_.AGS

namespace FurtherTheory.AGS

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [IsFusion k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [HasFiniteBiproducts C] {κ : 𝟭 C ≅ 𝟭 C}
  {F : BraidedCategory.CoendAlgebra C} [∀ X : C, (tensorLeft X).IsLeftAdjoint] {g m : ℕ}

/-- **The projection `χ⁰` imposes trivial holonomy**: it fixes an invariant element `x` exactly when
the loop around the cilium is trivial on `x`, that is `x κ_V M^V = x e^V` for every object `V`. -/
theorem invariantMul_flatnessProjection_eq_iff (h : IsModular k (κ ≪≫ κ).symm)
    {M : Monodromy (graphAlgebra F g m).X} (hM : IsBoundaryMonodromy κ F g m M)
    (x : 𝟙_ C ⟶ (graphAlgebra F g m).X) :
    invariantMul x (flatnessProjection k κ M) = x ↔
      scalarFamily x * Monodromy.scale κ 1 M = scalarFamily x := by
  have := SimpleClass.finite_of_isFiniteAbelian k C
  have := Fintype.ofFinite (TensorCat.SimpleClass C)
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · obtain ⟨act, ha⟩ := exists_markedAction h F g m
    have e : scalarFamily (flatnessProjection k κ M) * Monodromy.scale κ 1 M =
        scalarFamily (flatnessProjection k κ M) :=
      scalarFamily_mul h (fun _ => ha.mul_comp _) ha.faithful _
        fun K : Fin m → TensorCat.SimpleClass C => ha.boundary rfl hM fun j => (K j).out
    rw [← hx, scalarFamily_invariantMul, _root_.mul_assoc, e]
  · rw [flatnessProjection_eq_characterProjection k h.1.2 M,
      invariantMul_characterProjection_eq_iff h F rfl hM (.inl rfl)]
    intro b
    rw [quantumCharacter, ← quantumTrace_scalarFamily_mul, hx, sMatrix_unit_left,
      ribbonScalarDim_unit_out k _ h.1.2.1, div_one]
    trans ribbonDim (κ ≪≫ κ).symm b.out ≫ x
    · rw [ribbonDim, ribbonTrace_eq_braiding_comp_evaluation]
      simp [quantumTrace, scalarFamily]
    · rw [← endScalar_smul_id_eq (IsTensor.unit_end (k := k) (C := C)) (ribbonDim _ b.out),
        Linear.smul_comp, Category.id_comp, ribbonScalarDim]

end FurtherTheory.AGS
