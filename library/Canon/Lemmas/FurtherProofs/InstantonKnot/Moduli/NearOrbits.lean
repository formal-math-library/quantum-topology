/-
Solutions that are near each other up to gauge transformations.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.QuietEnds
import Canon.Lemmas.FurtherProofs.InstantonKnot.Invariance.GaugeAction
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.OrbitChart

/-!
# Near orbits

The distance of two solutions up to gauge equivalence is small if a gauge transformation carries one
of them near the other.

## Main results

* `FurtherProofs.InstantonKnot.Problem.SolutionSpace.exists_mk_eq`: bounded transforms of solutions
  are solutions.
* `FurtherProofs.InstantonKnot.Problem.SolutionSpace.edist_mk_lt`: the distance of near orbits.
* `FurtherProofs.InstantonKnot.Problem.SolutionSpace.measure_ball_le`: the measure of balls.
* `FurtherProofs.InstantonKnot.Problem.SolutionSpace.card_le`: the number of orbits that are far
  from each other.
-/

open scoped Manifold ContDiff ENNReal NNReal Quaternion
open Set Manifold MeasureTheory
open FurtherProofs.PropertyP (FormSpace)
open FurtherProofs.PropertyP.Invariance (OrbitSpace)

namespace FurtherProofs.InstantonKnot.Problem.SolutionSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M] [T2Space M]
  {T : MetricFrame I M 4} {F : QuaternionBundle T} {Λ Φ : Type*} [Zero Φ]
  {P : Problem F.theory Λ Φ} {K : Set (Λ × (M → FormSpace))} [P.IsInvariant K]

/-- **Bounded transforms of solutions** are solutions on the same orbit. -/
theorem exists_mk_eq (z : P.SolutionSpace K) {g : M → ℍ[ℝ]} (hg : g ∈ F.gaugeGroup)
    (hb : ∃ C, ∀ x, ‖F.gaugeTransform g z.field x‖ ≤ C) : ∃ w : P.SolutionSpace K,
      (OrbitSpace.mk w : OrbitSpace F.boundedGaugeGroup (P.SolutionSpace K)) = OrbitSpace.mk z ∧
        w.parameter = z.parameter ∧ w.field = F.gaugeTransform g z.field := by
  have h1 : F.IsGaugeEquivalent z.field (F.gaugeTransform g z.field) := ⟨g, hg, rfl⟩
  let w : P.SolutionSpace K :=
    ⟨_, IsInvariant.mem_solutions z.2 ⟨z.isSolution.isField.1.gaugeTransform hg, hb⟩ h1⟩
  exact ⟨w, OrbitSpace.mk_eq_iff.2 (exists_smul_eq_iff.2 ⟨rfl, F.theory.equivalence.symm h1⟩), rfl,
    rfl⟩

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [NormedAddCommGroup Λ]

/-- **The distance of near orbits.** -/
theorem edist_mk_lt {z w : P.SolutionSpace K} (hzw : z.parameter = w.parameter) {ρ : ℝ≥0}
    (hρ : 0 < ρ) (h : F.IsQuiet {w.field} z.field univ (ρ / 2)) :
    edist (OrbitSpace.mk z : OrbitSpace F.boundedGaugeGroup (P.SolutionSpace K)) (OrbitSpace.mk w) <
      ρ := by
  obtain ⟨B, hB, g, hg, h1⟩ := h
  obtain rfl : B = w.field := hB
  obtain ⟨C, hC⟩ := w.isSolution.isField.2
  obtain ⟨z', hz, hz₁, hz₂⟩ := z.exists_mk_eq (g := g)
    ⟨MetricBundle.isSmooth_iff.2 fun x => (hg x (mem_univ x)).1, fun x => (hg x (mem_univ x)).2.1⟩
    ⟨(ρ / 2 : ℝ≥0) + C, fun x => (norm_le_norm_sub_add _ _).trans
      (add_le_add (hg x (mem_univ x)).2.2 (hC x))⟩
  rw [Measure.restrict_univ] at h1
  rw [← hz]
  refine (OrbitSpace.edist_mk_le z' w).trans_lt ?_
  rw [edist_eq, hz₁, hz₂, hzw, edist_self]
  exact (max_le zero_le (max_le (h1 2 (.inl rfl)) (h1 4 (.inr rfl)))).trans_lt
    (ENNReal.coe_lt_coe.2 (NNReal.half_lt_self hρ.ne'))

/-- **The measure of balls**, if it is known near solutions with the property `p`. -/
theorem measure_ball_le {μ : Measure (OrbitSpace F.boundedGaugeGroup (P.SolutionSpace K))}
    {ρ V : ℝ≥0∞} {p : (M → FormSpace) → Prop} (hp : ∀ A, p A → ∃ C, ∀ x, ‖A x‖ ≤ C)
    (hV : ∀ z : P.SolutionSpace K, p z.field →
      μ {q | ∃ y, OrbitSpace.mk y = q ∧ edist y z < ρ} ≤ V)
    (z : P.SolutionSpace K) (hz : ∃ g ∈ F.gaugeGroup, p (F.gaugeTransform g z.field)) :
    μ {q | edist q (OrbitSpace.mk z) < ρ} ≤ V := by
  obtain ⟨g, hg, h⟩ := hz
  obtain ⟨w, hw, -, hw'⟩ := z.exists_mk_eq hg (hp _ h)
  refine (measure_mono fun q hq => ?_).trans (hV w (hw'.symm ▸ h))
  obtain ⟨y, rfl⟩ := q.exists_mk_eq
  rw [← hw] at hq
  obtain ⟨g', hg'⟩ := OrbitSpace.edist_mk_lt_iff.1 hq
  exact ⟨g' • y, (OrbitSpace.mk_eq_iff.2 ⟨g', rfl⟩).symm, hg'⟩

omit [NormedAddCommGroup Λ] in
/-- **Few orbits are far from each other** if this holds for the connections. -/
theorem card_le {P : Problem F.theory Unit Φ} {K : Set (Unit × (M → FormSpace))} [P.IsInvariant K]
    {ρ : ℝ≥0} (hρ : 0 < ρ) {n : ℕ} {s : Set (M → FormSpace)}
    (hn : ∀ C : Finset (M → FormSpace), ↑C ⊆ s →
      (C : Set (M → FormSpace)).Pairwise (fun A B => ¬F.IsQuiet {B} A univ (ρ / 2)) → C.card ≤ n)
    {C : Finset (OrbitSpace F.boundedGaugeGroup (P.SolutionSpace K))}
    (hs : ∀ q ∈ C, q.exists_mk_eq.choose.field ∈ s)
    (hC : (C : Set (OrbitSpace F.boundedGaugeGroup (P.SolutionSpace K))).Pairwise
      fun q q' => ¬edist q' q < ρ) : C.card ≤ n := by
  classical
  have h1 (q : OrbitSpace F.boundedGaugeGroup (P.SolutionSpace K)) := q.exists_mk_eq.choose_spec
  have h2 : (fun q : OrbitSpace F.boundedGaugeGroup (P.SolutionSpace K) =>
      q.exists_mk_eq.choose.field).Injective := fun q q' h => by
    have h3 : q.exists_mk_eq.choose = q'.exists_mk_eq.choose := SolutionSpace.ext rfl h
    exact (h1 q).symm.trans ((congrArg OrbitSpace.mk h3).trans (h1 q'))
  rw [← Finset.card_image_of_injective C h2]
  refine hn _ ?_ ?_
  · rw [Finset.coe_image]
    exact image_subset_iff.2 hs
  · rw [Finset.coe_image]
    rintro _ ⟨q, hq, rfl⟩ _ ⟨q', hq', rfl⟩ hne h
    refine hC hq' hq (fun h' => hne (h' ▸ rfl)) ?_
    have h3 := edist_mk_lt (Subsingleton.elim _ _) hρ h
    rwa [h1, h1] at h3

end FurtherProofs.InstantonKnot.Problem.SolutionSpace
