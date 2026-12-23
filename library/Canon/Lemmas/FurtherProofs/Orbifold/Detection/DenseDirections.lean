/-
A dense sequence of cylinder functions which vanish near the critical connections.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Detection.Instantons

/-!
# A dense sequence of directions

The cylinder functions over a part of a closed three-orbifold which vanish near the critical
connections of a regular slice term give directions in which this term can be changed.  Countably
many of them are dense, for the pointwise convergence of sequences with a common bound and a common
distance from the critical connections.  So one sequence of perturbations is enough for all bordisms
which have this orbifold among their ends.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsPart.exists_seq_tendsto`: the sequence.
-/

open scoped Manifold Topology
open Set Filter Manifold TopologicalSpace
open InstantonFloer.Closed (CylinderData OrientedFrame Form)

namespace FurtherProofs.Orbifold

open OrbifoldSpace RegularPart

variable {X : Type} [TopologicalSpace X] [OrbifoldSpace (𝓡 3) X] [IsNearlyDouble (𝓡 3) X]
  [T2Space X] [CompactSpace X] [SecondCountableTopology X] [ConnectedSpace X] [MeasurableSpace X]
  [BorelSpace X] {T : MetricFrame (𝓡 3) X 3} {U : Opens (RegularPart (𝓡 3) X)}
  {o : Manifold.Orientation (𝓡 3) U} {e : OrientedFrame o} {F : QuaternionBundle T} {A₀ : Form U}
  {S : SliceTerm F}

/-- **A sequence of cylinder functions is dense** among those which vanish near the critical
connections, for the pointwise convergence with a common bound and a common distance from the
critical connections. -/
theorem QuaternionBundle.IsPart.exists_seq_tendsto (h : F.IsPart e A₀) (hS : S.IsRegular) :
    ∃ (D : ℕ → CylinderData U) (R : ℕ → SliceTerm F),
      (∀ i, S.IsDirection (R i) ∧
        ∀ a, F.IsConnection a → (R i).function a = (D i).eval e (A₀ + onPart U a)) ∧
      ∀ (D' : CylinderData U) (R' : SliceTerm F), S.IsDirection R' →
        (∀ a, F.IsConnection a → R'.function a = D'.eval e (A₀ + onPart U a)) →
        ∃ (u : ℕ → ℕ) (m : ℕ), ∃ r > 0, (∀ n, (R (u n)).bound ≤ m ∧ ∀ Y a, S.IsCritical Y →
          F.IsConnection a → (∀ x, ‖a x - Y x‖ ≤ r) → (R (u n)).toFun a = 0) ∧
          ∀ a x, F.IsConnection a →
            Tendsto (fun n => (R (u n)).toFun a x) atTop (𝓝 (R'.toFun a x)) := by
  obtain ⟨D₀, R₀, hR₀, -⟩ := h.exists_isRegularWith_range hS
  let 𝓢 (m : ℕ) : Set (SliceTerm F) := {R | S.IsDirection R ∧
    (∃ D : CylinderData U, ∀ a, F.IsConnection a → R.function a = D.eval e (A₀ + onPart U a)) ∧
      ∀ Y a, S.IsCritical Y → F.IsConnection a → (∀ x, ‖a x - Y x‖ ≤ 1 / ((m : ℝ) + 1)) →
        R.toFun a = 0}
  choose 𝓣 h𝓣 hc hd using fun m => SliceTerm.exists_countable_tendsto (𝓢 m)
  obtain ⟨R, hR⟩ := ((countable_iUnion hc).insert (R₀ 0)).exists_eq_range (insert_nonempty _ _)
  have hR' (i : ℕ) : S.IsDirection (R i) ∧
      ∃ D : CylinderData U, ∀ a, F.IsConnection a → (R i).function a =
        D.eval e (A₀ + onPart U a) := by
    obtain h0 | h0 : R i ∈ insert (R₀ 0) (⋃ m, 𝓣 m) := hR ▸ mem_range_self i
    · exact h0 ▸ ⟨(hR₀ 0).1, D₀ 0, (hR₀ 0).2⟩
    · obtain ⟨m, hm⟩ := mem_iUnion.1 h0
      exact ⟨(h𝓣 m hm).1, (h𝓣 m hm).2.1⟩
  choose hR1 D hD using hR'
  refine ⟨D, R, fun i => ⟨hR1 i, hD i⟩, fun D' R' hR' hD' => ?_⟩
  obtain ⟨r, hr, h0⟩ := hR'.exists_toFun_eq_zero
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hr
  obtain ⟨b, v, hv, hlim⟩ := hd m R' ⟨hR', ⟨D', hD'⟩, fun Y a hY ha hx =>
    h0 Y a hY ha fun x => (hx x).trans hm.le⟩
  choose u hu using fun n =>
    (hR ▸ mem_insert_of_mem _ (mem_iUnion.2 ⟨m, (hv n).1⟩) : v n ∈ range R)
  refine ⟨u, b, 1 / ((m : ℝ) + 1), by positivity, fun n => ?_, fun a x ha => ?_⟩
  · rw [hu]
    exact ⟨(hv n).2, (h𝓣 m (hv n).1).2.2⟩
  · simpa only [hu] using hlim a x ha

end FurtherProofs.Orbifold
