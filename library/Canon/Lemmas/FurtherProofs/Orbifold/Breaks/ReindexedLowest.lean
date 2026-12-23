/-
Solutions of low energy over orbifolds, for the ends in another order.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.HighData
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.Reindexed

/-!
# Solutions of low energy for other ends

The energy of a solution over an orbifold does not depend on the order of the ends.  So families
whose solutions of low energy are known stay so if the ends get another order, or if they begin
later.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsReindexed.limitEnergy_eq`: the energies.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.HasLowest.of_isReindexed`,
  `FurtherProofs.Orbifold.QuaternionBundle.Ends.HasLowest.of_withLimits_eq`: the solutions of low
  energy.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.IsReindexed.highData_subset`: equations without
  solutions of low energy.
-/

open Set
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle.Ends

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {κ κ' : Type*} [Fintype κ] [Fintype κ']
  {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε} {N' : κ' → SliceDatum J} {ε' : κ' → ℝ}
  {W' : F.Ends N' ε'} {b : κ' ≃ κ}

omit [MeasurableSpace E] [BorelSpace E] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M] in
/-- **Energies** for the ends in another order. -/
theorem IsReindexed.limitEnergy_eq (h : W'.IsReindexed W b) (x : ∀ k, (N' k).CriticalClass)
    (q : ℝ) : W'.limitEnergy x q = W.limitEnergy (h.limits x) q := by
  have h2 {N N' : SliceDatum J} (hN : N = N') {s : N.CriticalClass} {s' : N'.CriticalClass}
      (hs : HEq s s') : N.value s = N'.value s' := by
    subst hN
    rw [eq_of_heq hs]
  refine congrArg (_ - ·) (Fintype.sum_equiv b _ _ fun k => ?_)
  rw [h.sign_eq, h2 (h.slice_eq k) (h.heq_limits x k)]

variable {e : ℝ} {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  {P : Problem F.theory Λ Unit} {X : Set (∀ k, (N k).CriticalClass)}

/-- **The solutions of low energy** for the ends in another order. -/
theorem HasLowest.of_isReindexed (hP : W.HasLowest P e X) (h : W'.IsReindexed W b) :
    W'.HasLowest P e {x | h.limits x ∈ X} := by
  have h1 (x) : W'.withLimits x = W.withLimits (h.limits x) := h.withLimits_eq (h.heq_limits x)
  have h2 := h.limitEnergy_eq
  refine ⟨fun {x z} hz he => ?_, fun {x} hx => ?_, fun {x z z'} hz hz' he he' => ?_⟩
  · rw [h1] at hz
    rw [h2] at he ⊢
    exact hP.of_le hz he
  · rw [h1]
    simp only [h2]
    exact hP.exists_le hx
  · rw [h1] at hz hz'
    rw [h2] at he he'
    exact hP.eq hz hz' he he'

/-- **Equations without solutions of low energy** for the ends in another order. -/
theorem IsReindexed.highData_subset (h : W'.IsReindexed W b) : W.highData e ⊆ W'.highData e :=
  fun _ hz A hA hs x hx => by
    rw [h.limitEnergy_eq]
    exact hz A hA hs _ (h.withLimits_eq (h.heq_limits x) ▸ hx)

variable {V : F.Ends N ε}

/-- **The solutions of low energy** only depend on the connections with given limits. -/
theorem HasLowest.of_withLimits_eq (hP : W.HasLowest P e X)
    (h : ∀ x, V.withLimits x = W.withLimits x) : V.HasLowest P e X := by
  refine ⟨fun {x z} hz => ?_, fun {x} hx => ?_, fun {x z z'} hz hz' => ?_⟩
  · rw [h] at hz
    exact hP.of_le hz
  · rw [h]
    exact hP.exists_le hx
  · rw [h] at hz hz'
    exact hP.eq hz hz'

/-- **Equations without solutions of low energy** only depend on the connections with given
limits. -/
theorem highData_subset_of_withLimits_eq (h : ∀ x, V.withLimits x = W.withLimits x) :
    W.highData e ⊆ V.highData e := fun _ hz A hA hs x hx => hz A hA hs x (h x ▸ hx)

end FurtherProofs.Orbifold.QuaternionBundle.Ends
