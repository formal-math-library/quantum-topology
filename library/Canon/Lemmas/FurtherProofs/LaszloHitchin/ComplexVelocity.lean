/-
Words of loops with a complex time and a given velocity.
-/
import Canon.Lemmas.FurtherProofs.LaszloHitchin.Residue.LaurentWords

/-!
# Words with a complex time

The words with affine coefficients whose velocity on the vacuum modules is a monomial loop depend
holomorphically on a complex time.

## Main result

* `LaszloHitchin.exists_complexVelocity`
-/

open CFT CFT.Propagation LaszloRoute LaszloVacuum LieAlgebra LieAlgebra.AffineLaurent
  LieAlgebra.SpecialLinear Module QuantumRep.SUn
open scoped TensorProduct Matrix.Norms.L2Operator

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

namespace LaszloHitchin

variable {N : ℕ}

/-- **Words with a complex time and a given velocity.**  They pass at time zero through the unit,
with the loop `s ^ n ⊗ x` as velocity. -/
theorem exists_complexVelocity (hN : 2 ≤ N) (n : ℤ) (x : SpecialLinear.sl (Fin N) ℂ) :
    ∃ u : List ({p : Fin N × Fin N // p.1 ≠ p.2} × ℤ × (ℂ → ℂ)),
      (∀ f ∈ u, Differentiable ℂ f.2.2) ∧ (∀ s, s ≠ 0 → loopMatrix (wordAt u 0) s = 1) ∧
      (∀ s, s ≠ 0 → ∀ i j, HasDerivAt (fun ε => loopMatrix (wordAt u ε) s i j)
        (s ^ n * x.1 i j) 0) ∧
      ∀ K, wordFlow (exists_vacuumRep_rootLoop_pow_eq_zero hN K) (wordAt u 0) = 1 ∧
        ∀ (S : Dual ℂ (vacuumModule hN K)) v, HasDerivAt (fun ε =>
          S (wordFlow (exists_vacuumRep_rootLoop_pow_eq_zero hN K) (wordAt u ε) v))
          (S ((vacuumRep hN K).toLieHom (AffineLaurent.loop _ _
            (HahnSeries.single n (1 : ℂ) ⊗ₜ x)) v)) 0 := by
  obtain ⟨u, hu⟩ := exists_hasVelocity_monomial (hN := hN) n x
  let L : List ({p : Fin N × Fin N // p.1 ≠ p.2} × ℤ × (ℂ → ℂ)) :=
    u.map fun f => (f.1, f.2.1, fun c => f.2.2 0 + (f.2.2 1 - f.2.2 0) * c)
  have hL : ∀ f ∈ L, Differentiable ℂ f.2.2 := fun f hf => by
    obtain ⟨f, -, rfl⟩ := List.mem_map.1 hf
    fun_prop
  have hLu : ∀ t : ℝ, wordAt L t = wordAt u t := fun t => by
    rw [wordAt, wordAt, List.map_map]
    refine List.map_congr_left fun f hf => ?_
    obtain ⟨α, β, h⟩ := hu.exists_affine f hf
    simp only [Function.comp_apply, h]
    simp [mul_comm]
  have hL0 : wordAt L 0 = wordAt u 0 := by rw [← hLu, Complex.ofReal_zero]
  have key : ∀ {F : ℂ → ℂ} {a : ℂ}, DifferentiableAt ℂ F 0 → HasDerivAt (fun t : ℝ => F t) a 0 →
      HasDerivAt F a 0 := fun {F a} hF h => by
    have h1 : HasDerivAt F (deriv F 0) ((0 : ℝ) : ℂ) := by simpa using hF.hasDerivAt
    rw [← h1.comp_ofReal.unique h]
    exact hF.hasDerivAt
  let R : Subalgebra ℂ (ℂ → ℂ) :=
    { carrier := {f | Differentiable ℂ f}
      mul_mem' := fun hf hg => hf.mul hg
      add_mem' := fun hf hg => hf.add hg
      algebraMap_mem' := fun r => differentiable_const r }
  refine ⟨L, hL, fun s hs => by rw [hL0, hu.loopMatrix_zero s hs], fun s hs i j => key ?_ ?_,
    fun K => ⟨by rw [hL0, hu.wordFlow_zero], fun S v => key ?_ ?_⟩⟩
  · exact differentiableAt_pi.1 (differentiableAt_pi.1 (differentiable_loopMatrix hL s 0) i) j
  · simp only [hLu]
    exact hu.hasDerivAt_loopMatrix s hs i j
  · exact (apply_wordFlow_mem (exists_vacuumRep_rootLoop_pow_eq_zero hN K) R L hL S v :
      Differentiable ℂ _) 0
  · simp only [hLu]
    exact hu.hasDerivAt_wordFlow K S v

end LaszloHitchin

end
