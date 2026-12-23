/-
Regular paths of metrics and perturbations of the Seiberg-Witten equations.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Regular
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.Paths
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Ends.WithLimits

/-!
# Regular paths

Two regular data over the same ends, each a metric and a perturbation, are joined by a path on which
the monopoles up to dimension one are regular.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.Family.isRegularTo_singleton`: families which do not
  depend on the last parameter.
* `FurtherProofs.MonopoleKnot.SpincBundle.Family.exists_regular_path`: paths which become regular.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter Metric

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle.Family

open InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {S : SpincBundle T}

/-- Where a family does not depend on the last parameter it is regular if the family without this
parameter is. -/
theorem isRegularTo_singleton {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
    {R : S.Family (Λ × ℝ)} {P : S.Family Λ} {z : Λ × ℝ} (h : ∀ᶠ m in 𝓝 z, R.AgreesAt m P m.1)
    {K : Set (M → PairSpace)} {k : ℤ} (hr : (P.problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ K} k)
    {v : M → PairSpace} (hv : v ∈ K) : (R.problem fun _ _ => ()).IsRegularTo {(z, v)} (k + 1) := by
  have h1 : (R.problem fun _ _ => ()).AgreesNear ((P.problem fun _ _ => ()).comp Prod.fst) z :=
    h.mono fun m hm => ⟨hm.1, hm.2, rfl⟩
  exact h1.isRegularTo_iff.2 (hr.mono (singleton_subset_iff.2 hv))

variable {κ : Type*} {N : κ → SliceDatum} {ε : κ → ℝ} {W : S.Ends N ε} {P P' : S.Family Unit}

/-- **Regular paths.**  A path `R₀` between regular data becomes regular up to dimension one by a
change between its ends, provided that such changes make it regular relative to its ends. -/
theorem exists_regular_path {A : S.Family (Unit × ℝ) → Prop} {R₀ : S.Family (Unit × ℝ)}
    (hreg : ∀ {U V : Set (Unit × ℝ)}, IsOpen U → IsCompact (closure U) → IsOpen V →
      frontier U ⊆ V →
      (∀ x, (R₀.problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ withLimits W.toEnd x ∧ z.1 ∈ V} 1) →
      ∃ R : S.Family (Unit × ℝ), A R ∧ (∃ K ⊆ U, IsCompact K ∧ ∀ l ∉ K, R.AgreesAt l R₀ l) ∧
        ∀ x, (R.problem fun _ _ => ()).IsRegularTo
          {z | z.2 ∈ withLimits W.toEnd x ∧ z.1 ∈ closure U} 1)
    (h0 : ∀ z : Unit × ℝ, z.2 ≤ -1 / 2 → R₀.AgreesAt z P ())
    (h1 : ∀ z : Unit × ℝ, 1 / 2 ≤ z.2 → R₀.AgreesAt z P' ())
    (hr : ∀ x, (P.problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ withLimits W.toEnd x} 0)
    (hr' : ∀ x, (P'.problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ withLimits W.toEnd x} 0) :
    ∃ R : S.Family (Unit × ℝ), A R ∧ (∀ᶠ m in 𝓝 ((), -1), R.AgreesAt m P ()) ∧
      (∀ᶠ m in 𝓝 ((), 1), R.AgreesAt m P' ()) ∧
        ∀ x, (R.problem fun _ _ => ()).IsRegularTo {z | z.2 ∈ withLimits W.toEnd x} 1 := by
  have h2 {z : Unit × ℝ} (hz : z.2 < -1 / 2) : ∀ᶠ m in 𝓝 z, R₀.AgreesAt m P m.1 :=
    (continuous_snd.continuousAt.eventually_lt_const hz).mono fun m hm => h0 m hm.le
  have h3 {z : Unit × ℝ} (hz : 1 / 2 < z.2) : ∀ᶠ m in 𝓝 z, R₀.AgreesAt m P' m.1 :=
    (continuous_snd.continuousAt.eventually_const_lt hz).mono fun m hm => h1 m hm.le
  have h4 {R : S.Family (Unit × ℝ)} {z : Unit × ℝ} (hz : 1 / 2 < |z.2|)
      (hR : ∀ᶠ m in 𝓝 z, R.AgreesAt m R₀ m) {x} {v : M → PairSpace}
      (hv : v ∈ withLimits W.toEnd x) : (R.problem fun _ _ => ()).IsRegularTo {(z, v)} 1 := by
    rcases lt_abs.1 hz with hz | hz
    · exact isRegularTo_singleton (k := 0) (hR.mp ((h3 hz).mono fun m h1 h2 => h2.trans h1)) (hr' x)
        hv
    · exact isRegularTo_singleton (k := 0)
        (hR.mp ((h2 (by linarith)).mono fun m h1 h2 => h2.trans h1)) (hr x) hv
  have h5 : Continuous fun l : Unit × ℝ => |l.2| := by fun_prop
  let U : Set (Unit × ℝ) := {l | |l.2| < 3 / 4}
  have hU : closure U ⊆ {l | |l.2| ≤ 3 / 4} := closure_lt_subset_le h5 continuous_const
  obtain ⟨R, hR, ⟨K, hKU, hK, hRK⟩, hRr⟩ := hreg (U := U) (V := {l | 1 / 2 < |l.2|})
    (isOpen_lt h5 continuous_const) ((isCompact_univ.prod (isCompact_Icc (a := (-1 : ℝ))
      (b := 1))).of_isClosed_subset isClosed_closure fun l hl => ⟨mem_univ _, abs_le.1
        ((hU hl).trans (by norm_num))⟩) (isOpen_lt continuous_const h5) (fun l hl => by
      have h6 : |l.2| = 3 / 4 := frontier_lt_subset_eq h5 continuous_const hl
      rw [mem_ofPred_eq, h6]
      norm_num) fun x z hz => h4 hz.2.2 (.of_forall fun m => ⟨rfl, rfl⟩) hz.2.1 z ⟨hz.1, rfl⟩
  have h6 {z : Unit × ℝ} (hz : 3 / 4 ≤ |z.2|) : ∀ᶠ m in 𝓝 z, R.AgreesAt m R₀ m := by
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds fun hc => (hKU hc).not_ge hz] using hRK
  refine ⟨R, hR, ?_, ?_, fun x z hz => ?_⟩
  · exact (h6 (by norm_num)).mp ((h2 (by norm_num)).mono fun m h1 h2 => h2.trans h1)
  · exact (h6 (by norm_num)).mp ((h3 (by norm_num)).mono fun m h1 h2 => h2.trans h1)
  · by_cases hzU : |z.1.2| < 3 / 4
    · exact hRr x z ⟨hz.1, hz.2, subset_closure hzU⟩
    · exact h4 (by linarith) (h6 (not_lt.1 hzU)) hz.2 z ⟨hz.1, rfl⟩

end FurtherProofs.MonopoleKnot.SpincBundle.Family
