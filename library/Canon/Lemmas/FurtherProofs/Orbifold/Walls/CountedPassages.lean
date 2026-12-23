/-
The solutions over a passage between two walls can be counted.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.RegularCylinder
import Canon.Lemmas.FurtherProofs.Orbifold.Count.FiniteZero
import Canon.Lemmas.FurtherProofs.Orbifold.OpenPart
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.Passage

/-!
# Countable solutions over passages

The isolated solutions of a complete family of equations over the passage between two walls fall
into finitely many gauge classes.

## Main result

* `FurtherProofs.Orbifold.Passage.isCounted`: **the solutions can be counted.**
-/

open scoped Manifold
open Set Filter

noncomputable section

namespace FurtherProofs.Orbifold

open Bordism OrbifoldSpace

variable {M : Type} [TopologicalSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M] {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4}
  {F : QuaternionBundle T} {r : ℝ} {N N' : FloerSlice} {w : Wall F N.datum r}
  {w' : Wall F N'.datum r} {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  [FiniteDimensional ℝ Λ]

/-- The numbers of solutions. -/
theorem Passage.number_eq (p : Passage w w') {P : Family p.bundle Λ} {c : ℝ}
    (h : p.IsComplete P c) (x : N.Generator) (y : N'.Generator) : p.number h x y =
      (P.problem fun _ _ => ()).number
        {z | z.2 ∈ p.ends.withLimits (limits (fun _ => x) fun _ => y)}
          (p.signs.signs h.isIn.toIsOver (limits (fun _ => x) fun _ => y)).sgn := by
  simp only [Passage.number, QuaternionBundle.Ends.SignSystem.number, mem_univ, and_true]

/-- **The isolated solutions of a complete family** over a passage can be counted. -/
theorem Passage.isCounted (p : Passage w w') (hM : IsLocallyDouble (𝓘(ℝ, ℝ).prod (𝓡 3)) M)
    {P : Family p.bundle Λ} {c : ℝ} (h : p.IsComplete P c) (x) :
    (P.problem fun _ _ => ()).IsCounted {z | z.2 ∈ p.ends.withLimits x} fun z =>
      (p.signs.signs h.isIn.toIsOver x).sgn z ((P.problem fun _ _ => ()).linearization z) := by
  have hM' : IsLocallyDouble (𝓘(ℝ, ℝ).prod (𝓡 3)) p.part :=
    hasOrder_two_iff.1 fun y => (hasOrder_two_iff.2 hM y.1).openPart
  have := sigmaCompactSpace_quotient (𝓘(ℝ, ℝ).prod (𝓡 3)) p.part
  have hN (k) : (slice (fun _ : Unit => N) (fun _ : Unit => N') k).IsMorse := FloerSlice.isMorse _
  have hP := h.isIn.toIsOver.toIsCylindrical
  obtain ⟨U, -, hU, hU'⟩ := h.isComplete.exists_isRegularOver hM'.hasIndexStep hN hP
    p.exists_time_pos isCompact_empty
  have h1 := eventually_principal.1 (hU'.eventually hN hP)
  have h2 {z} (hz : z ∈ (P.problem fun _ _ => ()).solutions {z | z.2 ∈ p.ends.withLimits x})
      (hr : (P.problem fun _ _ => ()).IsRegular z) : z.1 ∈ U := by
    by_contra hzU
    exact absurd (h1 _ hzU z ⟨hz.1, hz.2, hr.hasDimension⟩ rfl) (by norm_num)
  obtain ⟨h3, R, h4, h5⟩ := hU.isCounted le_rfl hN hM'.hasIndexStep p.exists_time_pos
    (Module.finrank_zero_of_subsingleton.trans_lt (by norm_num))
    ((p.signs.isCoherent h.isIn.toIsOver).isInvariant x)
  refine ⟨fun z hz w hw h6 h7 hr => ?_, R, fun z hz => ?_, fun z hz hr => ?_⟩
  · have h8 := h2 hz hr
    exact h3 z ⟨hz.1, hz.2, h8⟩ w ⟨hw.1, hw.2, h6 ▸ h8⟩ h6 h7 hr
  · exact ⟨⟨(h4 z hz).1.1, (h4 z hz).1.2.1⟩, (h4 z hz).2⟩
  · exact h5 z ⟨hz.1, hz.2, h2 hz hr⟩ hr

end FurtherProofs.Orbifold
