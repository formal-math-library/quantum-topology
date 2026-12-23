/-
The homology class of a closed curve run backwards.
-/
import Canon.Lemmas.SingularHomology.CycleClass
import Canon.Lemmas.SingularHomology.TorusCycle

/-!
# A closed curve run backwards

The class in first homology of a closed curve run once backwards is the opposite of its class:
with a constant simplex the two curves bound a triangle folded onto the curve.

## Main results

* `FurtherTheory.ChargeChern.isCycle_turn`: one turn of a periodic curve is a cycle.
* `FurtherTheory.ChargeChern.cycleClass_turn_neg`: the class of the curve run backwards.
-/

universe u

open AlgebraicTopology

noncomputable section

namespace FurtherTheory.ChargeChern

variable {X : Type u} [TopologicalSpace X] {f : ℝ → X} {γ γ' : C(stdSimplex ℝ (Fin 2), X)}

/-- One turn of a periodic curve is a cycle. -/
theorem isCycle_turn (hper : Function.Periodic f (2 * Real.pi))
    (hγ : ∀ x, γ x = f (2 * Real.pi * (x : Fin 2 → ℝ) 1)) :
    IsCycle ℤ (singularChainComplexB ℤ X) 1 (singularChainComplexB.ofSimplex ℤ 1 γ) := by
  rw [isCycle_succ_iff, singularChainComplexB.d_ofSimplex, Fin.sum_univ_two]
  have h0 : γ.comp (stdFace 0) = γ.comp (stdFace 1) := by
    ext x
    rw [ContinuousMap.comp_apply, ContinuousMap.comp_apply, stdFace_zero_apply,
      stdFace_zero_apply, hγ, hγ]
    have h1 := hper 0
    simpa using h1
  rw [h0]
  simp

/-- The class of a closed curve run backwards is the opposite class. -/
theorem cycleClass_turn_neg (hf : Continuous f) (hper : Function.Periodic f (2 * Real.pi))
    (hγ : ∀ x, γ x = f (2 * Real.pi * (x : Fin 2 → ℝ) 1))
    (hγ' : ∀ x, γ' x = f (-(2 * Real.pi * (x : Fin 2 → ℝ) 1))) :
    cycleClass ℤ (singularChainComplexB ℤ X) 1 (singularChainComplexB.ofSimplex ℤ 1 γ') =
      -cycleClass ℤ (singularChainComplexB ℤ X) 1 (singularChainComplexB.ofSimplex ℤ 1 γ) := by
  let τ : C(stdSimplex ℝ (Fin 3), X) := ⟨fun x => f (2 * Real.pi * (x : Fin 3 → ℝ) 1),
    hf.comp (continuous_const.mul ((continuous_apply 1).comp continuous_subtype_val))⟩
  let κ : C(stdSimplex ℝ (Fin 3), X) := ContinuousMap.const _ (f 0)
  let c : C(stdSimplex ℝ (Fin 2), X) := ContinuousMap.const _ (f 0)
  have h0 : τ.comp (stdFace 0) = γ' := by
    ext x
    have hx : (x : Fin 2 → ℝ) 0 + (x : Fin 2 → ℝ) 1 = 1 := stdSimplex.add_eq_one x
    show f (2 * Real.pi * (stdFace 0 x) 1) = γ' x
    rw [(stdFace_zero_coords x).2.1, hγ', ← hper (-(2 * Real.pi * (x : Fin 2 → ℝ) 1))]
    congr 1
    show 2 * Real.pi * (x : Fin 2 → ℝ) 0 = _
    rw [eq_sub_of_add_eq hx]
    ring
  have h1 : τ.comp (stdFace 1) = c := by
    ext x
    show f (2 * Real.pi * (stdFace 1 x) 1) = f 0
    rw [(stdFace_one_coords x).2.1, mul_zero]
  have h2 : τ.comp (stdFace 2) = γ := by
    ext x
    show f (2 * Real.pi * (stdFace 2 x) 1) = γ x
    rw [(stdFace_two_coords x).2.1, hγ]
  have hκ : ∀ i, κ.comp (stdFace i) = c := fun _ => rfl
  have hd : ((singularChainComplexB ℤ X).d 2 1).hom (singularChainComplexB.ofSimplex ℤ 2 τ +
      singularChainComplexB.ofSimplex ℤ 2 κ) =
      singularChainComplexB.ofSimplex ℤ 1 γ' + singularChainComplexB.ofSimplex ℤ 1 γ := by
    rw [map_add, singularChainComplexB.d_ofSimplex, singularChainComplexB.d_ofSimplex,
      Fin.sum_univ_three, Fin.sum_univ_three, h0, h1, h2, hκ, hκ, hκ]
    simp
    abel
  have h := cycleClass_d ℤ 1 (singularChainComplexB.ofSimplex ℤ 2 τ +
      singularChainComplexB.ofSimplex ℤ 2 κ)
  rw [hd, cycleClass_add ℤ 1 _ _ (isCycle_turn (f := fun t => f (-t)) (fun t => ?_) hγ')
    (isCycle_turn hper hγ)] at h
  · exact eq_neg_of_add_eq_zero_left h
  · show f (-(t + 2 * Real.pi)) = f (-t)
    rw [← hper (-(t + 2 * Real.pi))]
    congr 1
    ring

end FurtherTheory.ChargeChern
