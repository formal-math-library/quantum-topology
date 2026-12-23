/-
Equations over orbifolds without solutions of low energy.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.Lowest
import Canon.Lemmas.FurtherProofs.Orbifold.Count.GluedFamily

/-!
# Equations without solutions of low energy over orbifolds

The solutions up to an energy are known for a family of equations.  Then they are known for every
family which agrees with this one near these solutions, if there are no others.

## Main definition

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.highData W e`: the metrics and terms without
  solutions up to the energy `e`.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.HasLowest.of_agreesAt`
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
  {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} {κ : Type*} [Fintype κ] {N : κ → SliceDatum J} {ε : κ → ℝ}

/-- The metrics and terms whose solutions have more energy than `e`. -/
def highData (W : F.Ends N ε) (e : ℝ) : Set (T.Stretch × ((M → FormSpace) → M → FormSpace)) :=
  {z | ∀ A, F.IsConnection A → (∀ x (i : Fin 3),
    (F.stretch z.1).selfDualCurvature (z.1.components A) i x + z.2 A x i.succ = 0) →
      ∀ x, A ∈ W.withLimits x → e < W.limitEnergy x (F.charge A)}

variable {W : F.Ends N ε} {e : ℝ} {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  {P P' : Family F Λ} {X : Set (∀ k, (N k).CriticalClass)}

/-- The energy of a solution for such a parameter. -/
theorem lt_limitEnergy {z : Λ × (M → FormSpace)} (h : (P.metric z.1, P.term z.1) ∈ W.highData e)
    {x : ∀ k, (N k).CriticalClass}
    (hz : z ∈ (P.problem fun _ _ => ()).solutions {z | z.2 ∈ W.withLimits x}) :
    e < W.limitEnergy x (F.charge z.2) :=
  h z.2 hz.1.isField.1 (fun x i =>
    congrFun (congrArg WithLp.ofLp (congrFun hz.1.equation_eq_zero x)) i.succ) x hz.2

/-- **Families which agree near the solutions of low energy.** -/
theorem HasLowest.of_agreesAt (h : W.HasLowest (P.problem fun _ _ => ()) e X) {U : Set Λ}
    (hU : IsOpen U) (hPP : ∀ l ∈ U, P'.AgreesAt l P l)
    (hP : ∀ l ∉ U, (P.metric l, P.term l) ∈ W.highData e)
    (hP' : ∀ l ∉ U, (P'.metric l, P'.term l) ∈ W.highData e) :
    W.HasLowest (P'.problem fun _ _ => ()) e X := by
  have h1 {l : Λ} (hl : l ∈ U) :
      (P'.problem fun _ _ => ()).AgreesNear (P.problem fun _ _ => ()) l := by
    filter_upwards [hU.mem_nhds hl] with m hm
    exact ⟨(hPP m hm).1, (hPP m hm).2, rfl⟩
  have h2 {x z} (hz : z ∈ (P'.problem fun _ _ => ()).solutions {z | z.2 ∈ W.withLimits x})
      (he : W.limitEnergy x (F.charge z.2) ≤ e) :
      z.1 ∈ U ∧ z ∈ (P.problem fun _ _ => ()).solutions {z | z.2 ∈ W.withLimits x} := by
    have h3 : z.1 ∈ U := by
      by_contra hc
      exact (lt_limitEnergy (hP' _ hc) hz).not_ge he
    exact ⟨h3, (h1 h3).isSolution hz.1, hz.2⟩
  refine ⟨fun {x z} hz he => ?_, fun {x} hx => ?_, fun hz hz' he he' =>
    h.eq (h2 hz he).2 (h2 hz' he').2 he he'⟩
  · obtain ⟨h3, h4⟩ := h2 hz he
    obtain ⟨h5, h6, L, hL, hi⟩ := h.of_le h4 he
    exact ⟨h5, h6, L, (h1 h3).symm.isLinearization hL, hi⟩
  · obtain ⟨z, hz, he⟩ := h.exists_le hx
    have h3 : z.1 ∈ U := by
      by_contra hc
      exact (lt_limitEnergy (hP _ hc) hz).not_ge he
    exact ⟨z, ⟨(h1 h3).symm.isSolution hz.1, hz.2⟩, he⟩

end FurtherProofs.Orbifold.QuaternionBundle.Ends
