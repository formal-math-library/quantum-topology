/-
The rotation group has the Lie algebra of type `A₁`.
-/
import Canon.Lemmas.Gauge.RotationGroup
import Canon.Lemmas.Gauge.Serre

/-!
# The complexified Lie algebra of the rotation group

With `L x y z = Gauge.so3Mat x y z` the matrices `2 i L 0 0 1`, `i L 1 0 0 - L 0 1 0` and
`i L 1 0 0 + L 0 1 0` are Chevalley generators of the complexified Lie algebra of `SO(3)`:
`Gauge.exists_serre_iso_so3`.
-/

open scoped Matrix.Norms.L2Operator
open Matrix CartanMatrix

noncomputable section

namespace Gauge

/-- The generator `h` of the complexified Lie algebra of the rotation group. -/
def so3H : Matrix (Fin 3) (Fin 3) ℂ :=
  (2 * Complex.I) • so3Mat 0 0 1

/-- The generator `e` of the complexified Lie algebra of the rotation group. -/
def so3E : Matrix (Fin 3) (Fin 3) ℂ :=
  Complex.I • so3Mat 1 0 0 - so3Mat 0 1 0

/-- The generator `f` of the complexified Lie algebra of the rotation group. -/
def so3F : Matrix (Fin 3) (Fin 3) ℂ :=
  Complex.I • so3Mat 1 0 0 + so3Mat 0 1 0

/-- The generators satisfy the relations of `sl₂`. -/
theorem so3_relations :
    so3E * so3F - so3F * so3E = so3H ∧ so3H * so3E - so3E * so3H = (2 : ℤ) • so3E ∧
      so3H * so3F - so3F * so3H = -((2 : ℤ) • so3F) := by
  refine ⟨?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [so3H, so3E, so3F, so3Mat] <;> ring_nf <;>
    simp [Complex.I_sq]

/-- The Lie algebra of type `A₁` is isomorphic to the complexified Lie algebra of `SO(3)`. -/
theorem exists_serre_iso_so3 :
    ∃ φ : Matrix.ToLieAlgebra ℂ (CartanMatrix.A 1) →ₗ[ℂ] Matrix (Fin 3) (Fin 3) ℂ,
      (∀ x y, φ ⁅x, y⁆ = φ x * φ y - φ y * φ x) ∧ Function.Injective φ ∧
        (LinearMap.range φ : Set (Matrix (Fin 3) (Fin 3) ℂ)) =
          Submodule.span ℂ (lieAlgebra ((specialOrthogonalGroup (Fin 3) ℝ).map
            (Complex.ofRealHom.mapMatrix :
              Matrix (Fin 3) (Fin 3) ℝ →+* Matrix (Fin 3) (Fin 3) ℂ))) := by
  obtain ⟨hEF, hHE, hHF⟩ := so3_relations
  obtain ⟨φ, hφ, hH, hE, hF⟩ := exists_serre_lift (CartanMatrix.A 1)
    (fun _ => so3H) (fun _ => so3E) (fun _ => so3F) (fun i j => sub_self _)
    (fun i j => by rw [if_pos (Subsingleton.elim i j)]; exact hEF)
    (fun i j => by rw [cartanA_one_apply]; exact hHE)
    (fun i j => by rw [cartanA_one_apply]; exact hHF)
    (fun i j => by simp [cartanA_one_apply])
    (fun i j => by simp [cartanA_one_apply])
  refine ⟨φ, hφ, ?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro x hx
    have hmem : x ∈ Submodule.span ℂ ({serreH (CartanMatrix.A 1) 0, serreE (CartanMatrix.A 1) 0,
        serreF (CartanMatrix.A 1) 0} : Set (Matrix.ToLieAlgebra ℂ (CartanMatrix.A 1))) := by
      rw [serreA1_span_eq_top]
      exact Submodule.mem_top
    obtain ⟨a, b, c, rfl⟩ := Submodule.mem_span_triple.mp hmem
    rw [map_add, map_add, map_smul, map_smul, map_smul, hH, hE, hF] at hx
    have h10 := congrFun (congrFun hx 1) 0
    have h02 := congrFun (congrFun hx 0) 2
    have h21 := congrFun (congrFun hx 2) 1
    simp [so3H, so3E, so3F, so3Mat, Complex.I_ne_zero] at h10 h02 h21
    have hI := Complex.I_ne_zero
    have hbc : b + c = 0 := by
      apply mul_right_cancel₀ hI
      linear_combination h21
    have hb : b = 0 := by linear_combination (1 / 2 : ℂ) * hbc - (1 / 2 : ℂ) * h02
    have hc : c = 0 := by linear_combination hbc - hb
    simp [h10, hb, hc]
  · set W := Submodule.span ℂ (lieAlgebra ((specialOrthogonalGroup (Fin 3) ℝ).map
      (Complex.ofRealHom.mapMatrix :
        Matrix (Fin 3) (Fin 3) ℝ →+* Matrix (Fin 3) (Fin 3) ℂ))) with hW
    have hL : ∀ x y z, so3Mat x y z ∈ W := fun x y z => Submodule.subset_span
      ((mem_lieAlgebra_map_specialOrthogonalGroup_three_iff_exists _).mpr ⟨x, y, z, rfl⟩)
    suffices h : LinearMap.range φ = W by rw [h]
    rw [← Submodule.map_top, ← serreA1_span_eq_top, Submodule.map_span]
    simp only [Set.image_insert_eq, Set.image_singleton, hH, hE, hF]
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · simp only [Set.insert_subset_iff, Set.singleton_subset_iff, SetLike.mem_coe]
      exact ⟨W.smul_mem _ (hL _ _ _), W.sub_mem (W.smul_mem _ (hL _ _ _)) (hL _ _ _),
        W.add_mem (W.smul_mem _ (hL _ _ _)) (hL _ _ _)⟩
    · intro X hX
      obtain ⟨x, y, z, rfl⟩ :=
        (mem_lieAlgebra_map_specialOrthogonalGroup_three_iff_exists X).mp hX
      rw [SetLike.mem_coe, Submodule.mem_span_triple]
      refine ⟨-Complex.I * z / 2, -Complex.I * x / 2 - (y : ℂ) / 2,
        -Complex.I * x / 2 + (y : ℂ) / 2, ?_⟩
      ext i j
      fin_cases i <;> fin_cases j <;> simp [so3H, so3E, so3F, so3Mat] <;> ring_nf <;>
        simp [Complex.I_sq]

end Gauge
