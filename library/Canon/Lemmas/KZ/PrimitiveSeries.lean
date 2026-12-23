/-
Primitive elements of the completed group algebra of pure braids.
-/
import Canon.Lemmas.ChordDiagram.DrinfeldKohnoPrimitive
import Canon.Lemmas.KZ.LoopCompletion
import Canon.Lemmas.KZ.PureHolonomyGroupLike

/-!
# Primitive elements and the Drinfeld–Kohno Lie algebra

A homogeneous chord diagram is primitive exactly when it comes from the part of the
Drinfeld–Kohno Lie algebra of the same degree, in characteristic zero. Hence a coherent sequence
in the group algebra of pure braids is primitive modulo the filtration of the tensor square
exactly when every term of the limit of its holonomy comes from the Drinfeld–Kohno Lie algebra:
the Malcev Lie algebra corresponds to the completed Drinfeld–Kohno Lie algebra.

## Main results

* `ChordDiagram.DrinfeldKohnoLieAlgebra.chordsComul_eq_primitive_iff`.
* `KZ.primitive_sequence_iff`.
-/

attribute [local instance 100] LieRing.ofAssociativeRing

open scoped TensorProduct

noncomputable section

namespace ChordDiagram.DrinfeldKohnoLieAlgebra

variable {F : Type*} [Field F] [CharZero F] {n d : ℕ}

/-- A homogeneous chord diagram is primitive exactly when it comes from the Lie algebra part of
the same degree. -/
theorem chordsComul_eq_primitive_iff {D : HorizontalAlgebra F n}
    (hD : D ∈ HorizontalAlgebra.gradedPart F n d) :
    chordsComul F n D = D ⊗ₜ[F] 1 + 1 ⊗ₜ[F] D ↔
      ∃ y ∈ gradedPart F n d, toChords F n y = D := by
  constructor
  · intro h
    obtain ⟨u, rfl⟩ := (bijective_lift_toChords F (n := n)).2 D
    let e := AlgEquiv.ofBijective _ (bijective_lift_toChords F (n := n))
    have he : ∀ v, e.symm (UniversalEnvelopingAlgebra.lift F (toChords F n) v) = v :=
      e.symm_apply_apply
    have hinv : ∀ T, Algebra.TensorProduct.map e.symm.toAlgHom e.symm.toAlgHom
        (Algebra.TensorProduct.map (UniversalEnvelopingAlgebra.lift F (toChords F n))
          (UniversalEnvelopingAlgebra.lift F (toChords F n)) T) = T := fun T => by
      induction T using TensorProduct.induction_on with
      | zero => simp
      | tmul a b => simp [he]
      | add a b ha hb => rw [map_add, map_add, ha, hb]
    have h2 := congrArg (Algebra.TensorProduct.map e.symm.toAlgHom e.symm.toAlgHom) h
    rw [chordsComul_lift, hinv, map_add] at h2
    simp only [Algebra.TensorProduct.map_tmul, AlgEquiv.coe_toAlgHom, he, map_one] at h2
    obtain ⟨y, hy, hyu⟩ := exists_mem_gradedPart_of_hopfAlgebra_comul_eq F h2 hD
    exact ⟨y, hy, by rw [← hyu, UniversalEnvelopingAlgebra.lift_ι_apply]⟩
  · rintro ⟨y, -, rfl⟩
    rw [← UniversalEnvelopingAlgebra.lift_ι_apply F (toChords F n), chordsComul_lift,
      UniversalEnvelopingAlgebra.hopfAlgebra.comul_ι, map_add, Algebra.TensorProduct.map_tmul,
      Algebra.TensorProduct.map_tmul, map_one]

end ChordDiagram.DrinfeldKohnoLieAlgebra

namespace KZ

open ChordDiagram ChordDiagram.DrinfeldKohnoLieAlgebra GradedCompletion MonoidAlgebra GroupAlgebra

variable {n : ℕ} {x : TopCat.configurationSpace (Fin n) ℂ}

/-- The term of total degree `d` of `a ⊗ 1 + 1 ⊗ a`. -/
theorem tensorTerm_tmul_one_add
    (f : ↥(Braid.PureBraidGroup n) →* GradedCompletion (HorizontalAlgebra.gradedPart ℂ n))
    (d : ℕ) (a : MonoidAlgebra ℂ ↥(Braid.PureBraidGroup n)) :
    Braid.tensorTerm f d (a ⊗ₜ[ℂ] 1 + 1 ⊗ₜ[ℂ] a) =
      component (HorizontalAlgebra.gradedPart ℂ n) d (lin ℂ f a) ⊗ₜ[ℂ] 1 +
        1 ⊗ₜ[ℂ] component (HorizontalAlgebra.gradedPart ℂ n) d (lin ℂ f a) := by
  have h1 : lin ℂ f (1 : MonoidAlgebra ℂ ↥(Braid.PureBraidGroup n)) = 1 := by
    rw [one_def, lin_single, one_smul, map_one]
  rw [map_add, Braid.tensorTerm_tmul, Braid.tensorTerm_tmul, h1,
    Finset.sum_eq_single (d, 0), Finset.sum_eq_single (0, d)]
  · simp only [component_one, if_true]
  all_goals first
    | (intro p hp hne
       have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
       simp only [component_one]
       split_ifs with h0
       · exact absurd (Prod.ext (by simp only; omega) (by simp only; omega)) hne
       · simp)
    | (intro h; exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr (by simp)) h)

/-- A coherent sequence in the group algebra of pure braids is primitive exactly when every term
of the limit of its holonomy comes from the Drinfeld–Kohno Lie algebra. -/
theorem primitive_sequence_iff
    (ψ : ↥(Braid.PureBraidGroup n) →*
      (FundamentalGroup (TopCat.configurationSpace (Fin n) ℂ) x)ᵐᵒᵖ)
    (hψ : Braid.IsUniversalVassiliev ((loopHolonomy x).comp ψ))
    (a : ℕ → MonoidAlgebra ℂ ↥(Braid.PureBraidGroup n))
    {y : GradedCompletion (HorizontalAlgebra.gradedPart ℂ n)}
    (hy : ∀ k, lin ℂ ((loopHolonomy x).comp ψ) (a k) - y ∈
      degreeGE (HorizontalAlgebra.gradedPart ℂ n) k) :
    (∀ k, Coalgebra.comul (a k) - (a k ⊗ₜ[ℂ] 1 + 1 ⊗ₜ[ℂ] a k) ∈
        Braid.augTensor ℂ ↥(Braid.PureBraidGroup n) k) ↔
      ∀ d, ∃ t ∈ DrinfeldKohnoLieAlgebra.gradedPart ℂ n d,
        toChords ℂ n t = component (HorizontalAlgebra.gradedPart ℂ n) d y := by
  have hlim : ∀ k d, d < k →
      component (HorizontalAlgebra.gradedPart ℂ n) d
        (lin ℂ ((loopHolonomy x).comp ψ) (a k)) =
        component (HorizontalAlgebra.gradedPart ℂ n) d y := fun k d hd => by
    rw [← sub_eq_zero, ← map_sub]
    exact mem_degreeGE.1 (hy k) d hd
  have hterm : ∀ k d, d < k →
      Braid.tensorTerm ((loopHolonomy x).comp ψ) d
          (Coalgebra.comul (a k) - (a k ⊗ₜ[ℂ] 1 + 1 ⊗ₜ[ℂ] a k)) =
        chordsComul ℂ n (component (HorizontalAlgebra.gradedPart ℂ n) d y) -
          (component (HorizontalAlgebra.gradedPart ℂ n) d y ⊗ₜ[ℂ] 1 +
            1 ⊗ₜ[ℂ] component (HorizontalAlgebra.gradedPart ℂ n) d y) := fun k d hd => by
    rw [map_sub, tensorTerm_comul_loopHolonomy, tensorTerm_tmul_one_add, hlim k d hd]
  constructor
  · intro h d
    rw [← chordsComul_eq_primitive_iff (component_mem d y), ← sub_eq_zero,
      ← hterm (d + 1) d (Nat.lt_succ_self d)]
    exact hψ.tensorTerm_eq_zero (Nat.lt_succ_self d) (h (d + 1))
  · intro h k
    refine hψ.mem_augTensor_of_tensorTerm_eq_zero fun d hd => ?_
    rw [hterm k d hd, sub_eq_zero, chordsComul_eq_primitive_iff (component_mem d y)]
    exact h d

end KZ

end
