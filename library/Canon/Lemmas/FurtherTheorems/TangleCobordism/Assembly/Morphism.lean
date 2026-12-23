import Canon.Lemmas.KhovanovRozansky.DiscComposition
import Canon.Lemmas.FurtherTheorems.TangleCobordism.Morphism

/-!
# Composites of morphisms of the complexes of marked tangle diagrams

Morphisms of the complexes of marked tangle diagrams, of any parity and internal degree, compose.

## Main results

* `FurtherTheorems.TangleCobordism.isMorphism_id`: the identity is a morphism.
* `FurtherTheorems.TangleCobordism.IsMorphism.comp`: composites of morphisms.
-/

open MatrixFactorization FurtherTheorems.TangleMovie
open KhovanovRozansky.DiscMatching (paritySign_add paritySign_eq_one_or)

namespace FurtherTheorems.TangleCobordism

variable {a b n : ℕ} {ε : Fin a ⊕ Fin b → Bool} {D D' D'' : MarkedCode ε} {p p' : ZMod 2}
  {h h' q q' : ℤ} {f : D.Chain n →ₗ[ℚ] D'.Chain n} {g : D'.Chain n →ₗ[ℚ] D''.Chain n}

/-- Composites of maps that are linear over the end points are such maps. -/
theorem IsEndLinear.comp (hf : IsEndLinear f) (hg : IsEndLinear g) : IsEndLinear (g ∘ₗ f) :=
  fun i v => by rw [LinearMap.comp_apply, hf, hg, LinearMap.comp_apply]

/-- Composites of homogeneous maps are homogeneous. -/
theorem isHomogeneous_comp (hf : IsHomogeneous n p h q f) (hg : IsHomogeneous n p' h' q' g) :
    IsHomogeneous n (p + p') (h + h') (q + q') (g ∘ₗ f) := fun e i j v hv => by
  rw [← add_assoc, ← add_assoc, ← add_assoc]
  exact hg _ _ _ _ (hf _ _ _ _ hv)

/-- Sums of homogeneous maps of one degree are homogeneous, with any signs. -/
theorem isHomogeneous_zsmul_add {f' : D.Chain n →ₗ[ℚ] D'.Chain n} (hf : IsHomogeneous n p h q f)
    (hf' : IsHomogeneous n p h q f') (r : ℤ) : IsHomogeneous n p h q (r • f + f') := by
  classical
  intro e i j v hv γ u hu
  rcases Finset.mem_union.1 (MvPolynomial.support_add hu) with hu | hu
  · exact hf e i j v hv γ u (MvPolynomial.support_smul hu)
  · exact hf' e i j v hv γ u hu

/-- The identity is a morphism. -/
theorem isMorphism_id : IsMorphism 0 0 (LinearMap.id : D.Chain n →ₗ[ℚ] D.Chain n) where
  linear _ _ := rfl
  homogeneous e i j v hv := by rwa [add_zero, add_zero, add_zero]
  factor v := (one_smul ℤ _).symm
  edge := ⟨0, fun _ _ => (smul_zero _).symm, fun _ _ _ _ _ _ _ hu => absurd hu (by simp),
    fun v => by simp⟩

/-- Composites of morphisms are morphisms. -/
theorem IsMorphism.comp (hf : IsMorphism p q f) (hg : IsMorphism p' q' g) :
    IsMorphism (p + p') (q + q') (g ∘ₗ f) := by
  obtain ⟨K, hK, hK', eK⟩ := hf.edge
  obtain ⟨J, hJ, hJ', eJ⟩ := hg.edge
  refine ⟨hf.linear.comp hg.linear, ?_, fun v => ?_, paritySign p' • (g ∘ₗ K) + J ∘ₗ f,
    fun i v => ?_, ?_, fun v => ?_⟩
  · have := isHomogeneous_comp hf.homogeneous hg.homogeneous
    rwa [add_zero] at this
  · rw [LinearMap.comp_apply, hg.factor, hf.factor, map_zsmul, smul_smul, paritySign_add, mul_comm,
      LinearMap.comp_apply]
  · simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_add, (hK.comp hg.linear) i v,
      (hf.linear.comp hJ) i v, smul_comm _ (paritySign p')]
  · refine isHomogeneous_zsmul_add ?_ ?_ _
    · have := isHomogeneous_comp hK' hg.homogeneous
      rwa [show p + 1 + p' = p + p' + 1 by ring, add_zero,
        show q - (n + 1) + q' = q + q' - (n + 1) by ring] at this
    · have := isHomogeneous_comp hf.homogeneous hJ'
      rwa [← add_assoc, zero_add, ← add_sub_assoc] at this
  · have hd := hg.factor (K v)
    have e1 := congrArg g (eK v)
    have e2 := eJ (f v)
    rw [map_sub, map_add, map_zsmul] at e1
    rw [hf.factor, map_zsmul] at e2
    have e := congrArg₂ (· + ·) e2 e1
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_zsmul,
      paritySign_add, hd]
    rw [sub_add_sub_cancel] at e
    rw [e]
    rcases paritySign_eq_one_or p with hs | hs <;> rcases paritySign_eq_one_or p' with hs' | hs' <;>
      simp only [hs, hs', one_smul, neg_smul, smul_add, smul_neg, mul_one, mul_neg, neg_neg] <;>
      abel

end FurtherTheorems.TangleCobordism
