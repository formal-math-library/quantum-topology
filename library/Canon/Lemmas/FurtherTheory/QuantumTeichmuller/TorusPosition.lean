import Canon.Lemmas.Analysis.UnitaryGroup.Schrodinger
import Canon.Lemmas.FareySet.PuncturedTorus
import Canon.Lemmas.QuantumTeichmuller.Projective.Intertwiners

/-!
# A generator of the torus as the position operator

For the triangulation of the torus with one puncture there is an irreducible system of character
zero on `L²(ℝ)` in which the generator of the edge `1` is multiplication by the variable.

## Main results

* `FareySet.Modular.exists_isCharacterSystem_position`: the system.
-/

noncomputable section

open MeasureTheory QuantumTeichmuller WeylSystem

namespace FareySet.Modular

open IdealTriangulation

/-- The phase-space vector `(u₁ - u₀, c (u₂ - u₀))` of a weight `u` on the edges of the torus. -/
private def phaseVector (c : ℝ) : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 1 → ℝ) × (Fin 1 → ℝ) where
  toFun u := (fun _ => u 1 - u 0, fun _ => c * (u 2 - u 0))
  map_add' u v := Prod.ext (funext fun _ => by simp; ring) (funext fun _ => by simp; ring)
  map_smul' a u := Prod.ext (funext fun _ => by simp; ring) (funext fun _ => by simp; ring)

/-- On the torus there is an irreducible system of character zero in which the generator of the
edge `1` is multiplication by the variable. -/
theorem exists_isCharacterSystem_position {ħ : ℝ} (hħ : ħ ≠ 0) {ε : Matrix (Fin 3) (Fin 3) ℤ}
    (hε : ∀ i j, ε i j = puncturedTorus.adjacency i j) :
    ∃ W : (Fin 3 → ℝ) → Schrodinger.L2 (Fin 1) →L[ℂ] Schrodinger.L2 (Fin 1),
      IsCharacterSystem ħ ε 0 W ∧
        ∀ t : ℝ, W (t • Pi.single 1 1) = Schrodinger.positionGroup 0 t := by
  set c := -(4 * Real.pi * ħ) with hc
  have hc0 : c ≠ 0 := by simp [hc, hħ, Real.pi_ne_zero]
  have hform : ∀ u v, stdForm (Fin 1) (phaseVector c u) (phaseVector c v) =
      xForm ħ ε (fun _ => 1) u v := fun u v => by
    rw [xForm_one_apply]
    simp [stdForm, phaseVector, dotProduct, Fin.sum_univ_three, hε, adjacency_puncturedTorus, hc]
    ring
  have hW := weylSystem_schrodinger (ι := Fin 1)
  refine ⟨fun u => schrodinger (phaseVector c u), ⟨⟨fun u => by rw [← hform, hW.alt],
    by rw [_root_.map_zero, hW.map_zero], fun u v => by rw [hW.map_mul, hform, map_add],
    fun u x => hW.norm_map _ x, fun u x => by simpa only [map_smul] using hW.continuous _ x⟩,
    fun K hK hinv => ?_, fun r hr => ?_, nontrivial_L2 1⟩, fun t => ?_⟩
  · refine irreducible_schrodinger K hK fun w x hx => ?_
    have h := hinv ![0, w.1 0, w.2 0 / c] x hx
    rwa [show phaseVector c ![0, w.1 0, w.2 0 / c] = w from Prod.ext
      (funext fun q => by simp [phaseVector, Subsingleton.elim q 0])
      (funext fun q => by simp [phaseVector, Subsingleton.elim q 0, mul_div_cancel₀ _ hc0])] at h
  · have h0 := mem_formRadical.1 hr 0
    have h1 := mem_formRadical.1 hr 1
    simp [Fin.sum_univ_three, hε, adjacency_puncturedTorus] at h0 h1
    simp only [LinearMap.zero_apply, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_smul]
    rw [show phaseVector c r = 0 from Prod.ext
      (funext fun q => by simp [phaseVector]; linarith)
      (funext fun q => by simp [phaseVector]; right; linarith), hW.map_zero]
  · beta_reduce
    rw [show phaseVector c (t • Pi.single 1 1) = ((fun _ => t), 0) from
      Prod.ext (funext fun _ => by simp [phaseVector]) (funext fun _ => by simp [phaseVector])]
    refine ContinuousLinearMap.ext fun g => Lp.ext ((coeFn_schrodinger _ g).trans
      (Filter.EventuallyEq.trans (.of_forall fun y => ?_) (Schrodinger.coeFn_phase _ g).symm))
    simp [dotProduct]

end FareySet.Modular

end
