/-
A step system read in the other direction.
-/
import Canon.Lemmas.FloerAnalysis.Diagram.ReparamFamilies
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.StepFamilies

/-!
# Steps in both directions

The conditions on two steps are symmetric: with the two curves interchanged the shift of the
strands changes its sign and the residue moves with it.  The quadruple of the interchanged system
has the same circles in another order, so it is admissible when the first is.

## Main results

* `KnotFloer.SurgeryFormula.IsStepPair.symm`, `IsStepWaves.symm`, `IsStepSystem.symm`.
* `KnotFloer.SurgeryFormula.IsStepSystem.isAdmissible_symm`: admissibility.
-/

open scoped Manifold ContDiff Real
open Set Function Manifold3 Manifold3.TunnelFilling FloerAnalysis FloerAnalysis.Surgery
  FurtherProofs.RationalSurgery.FloerAnalysis.Surgery FloerAnalysis.Diag

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open FurtherProofs.RationalSurgery

/-- A step pair with its two families interchanged. -/
theorem IsStepPair.symm {q : ℕ} {d r : ℤ} {L' L : ℤ → ℝ → ℝ} {l₁ h₁ l₂ h₂ : ℝ}
    (h : IsStepPair q d r L' L l₁ h₁ l₂ h₂) :
    IsStepPair q (-d) (r + d) L L' l₁ h₁ l₂ h₂ where
  meet i j θ e := by
    obtain ⟨hi, hr, hθ⟩ := h.meet j i θ e.symm
    exact ⟨by omega, by rwa [show i - (r + d) = j - r by omega], hθ⟩
  existsUnique_first i hi := by
    have := h.existsUnique_first (i - d) (by rwa [show i - d - r = i - (r + d) by ring])
    simpa only [sub_add_cancel, ← sub_eq_add_neg, eq_comm] using this
  existsUnique_second i hi := by
    have := h.existsUnique_second (i - d) (by rwa [show i - d - r = i - (r + d) by ring])
    simpa only [sub_add_cancel, ← sub_eq_add_neg, eq_comm] using this
  deriv_ne i j θ e := (h.deriv_ne j i θ e.symm).symm
  order i hi := by
    have := h.order (i - d) (by rwa [show i - d - r = i - (r + d) by ring])
    rw [sub_add_cancel] at this
    rw [← sub_eq_add_neg]
    linarith

/-- Waves in general position with the two interchanged. -/
theorem IsStepWaves.symm {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {t : ℕ}
    {F : WindingFrame S (t + 1)} {v' v : ℝ × ℝ} (h : IsStepWaves F v' v) : IsStepWaves F v v' :=
  ⟨h.small, h.small', fun e => h.det_ne (by linarith), h.zero_off, h.zero_off',
    fun j i s hj e => h.meet_off j i s hj e.symm⟩

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y] {K : Knot.Link (𝓡 3) Y 1} {t : ℕ}
  {T : Knot.Tube K} {φT : Fin t → E3 → Y} {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  [RiemannSurface S] {ι : S → Y} {F : WindingFrame S (t + 1)} {a₀ δ₀ : ℝ} {σ : ℝ × ℝ → ℝ}
  {q : ℕ} {N : ℤ} {ε b' b η : ℝ} {L' L : ℤ → ℝ → ℝ} {v' v : ℝ × ℝ} {γ' γ : Circle → S}
  {d r : ℤ} {l₁ h₁ l₂ h₂ : ℝ}

namespace IsStepSystem

variable (D : IsStepSystem T φT ι F a₀ δ₀ σ q N ε b' b η L' L v' v γ' γ d r l₁ h₁ l₂ h₂)

include D

omit [RiemannSurface S] in
/-- **A step system read in the other direction.** -/
theorem symm :
    IsStepSystem T φT ι F a₀ δ₀ σ q N ε b b' η L L' v v' γ γ' (-d) (r + d) l₁ h₁ l₂ h₂ :=
  ⟨D.lower, D.upper, D.pair.symm, D.zone, D.zone_le,
    fun i j θ k e => e ▸ D.meet_off j i θ k e.symm, D.waves.symm, D.preconnected, D.preconnected'⟩

variable [Nonempty S] {x : S} (hx : ∀ i, x ∉ circleSet (stepFamilies F v' v γ' γ i))

omit [RiemannSurface S] [Nonempty S] D in
/-- The interchanged families. -/
theorem stepFamilies_symm (i : Fin 4) :
    stepFamilies F v v' γ γ' i = stepFamilies F v' v γ' γ (Equiv.swap 1 2 i) := by
  fin_cases i <;> rfl

omit [RiemannSurface S] [Nonempty S] D in
include hx in
/-- The basepoint is off the interchanged families. -/
theorem notMem_symm (i : Fin 4) : x ∉ circleSet (stepFamilies F v v' γ γ' i) := by
  rw [stepFamilies_symm]
  exact hx _

/-- **The interchanged quadruple is admissible.** -/
theorem isAdmissible_symm (hadm : (D.quadruple x hx).IsAdmissible) :
    (D.symm.quadruple x (notMem_symm hx)).IsAdmissible := by
  have h := hadm.reparam (by norm_num : 2 ≤ 4) (f := Equiv.swap (1 : Fin 4) 2)
    (Equiv.injective _) (fun _ _ => 0) fun _ _ => false
  have e : ∀ i, (⋃ c, range (stepFamilies F v v' γ γ' i c)) =
      ⋃ c, range (turnCircle 0 false (stepFamilies F v' v γ' γ (Equiv.swap 1 2 i) c)) := fun i =>
    iUnion_congr fun c => by rw [range_turnCircle, stepFamilies_symm]
  simp only [MultiDiagram.IsAdmissible, MultiDiagram.IsMultiPeriodicDomain, quadruple,
    MultiDiagram.reparam] at h ⊢
  simp only [e]
  exact h

end IsStepSystem

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
