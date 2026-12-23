/-
The generators and trajectories of the instanton complex as critical connections and trajectories
of a slice.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.OfficialSigns
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.TrajectoryOperator

/-!
# Representatives

Orientation data represent each generator of the instanton complex by a connection.  On the bundle
of a slice it is a critical connection of the slice, and a flow line from it, which is a trajectory
of the complex, is a trajectory of the slice.

## Main results

* `FurtherProofs.InstantonKnot.FloerSlice.exists_representative`: the critical connections.
* `FurtherProofs.InstantonKnot.FloerSlice.exists_isTrajectory`: the trajectories and their ends.
-/

open scoped Manifold Quaternion
open Set InstantonWeb InstantonFloer.Admissible

noncomputable section

namespace FurtherProofs.InstantonKnot.FloerSlice

variable {N : FloerSlice} {d : OrientationData N.data}

/-- **The representatives of the generators** as critical connections. -/
theorem exists_representative (hd : Official.IsOnBundle d N.reference)
    (s : N.datum.CriticalClass) : ∃ X : {B // N.datum.term.IsCritical B}, ⟦X⟧ = s ∧
      X.1 = Official.toForm (I := 𝓡 3) N.data.metric N.data.isOriented
        (fun i => (N.data.isPositive i).1) ((d.rep (N.classEquiv s)).form - N.reference.form) := by
  let := borel N.Space
  have : BorelSpace N.Space := ⟨rfl⟩
  obtain ⟨B, hB, h⟩ := hd (N.classEquiv s)
  have h1 := (Official.isCritical_toForm_iff N.data.metric N.data.isOriented
    (fun i => (N.data.isPositive i).1) N.reference.isConnection N.exists_term.choose_spec.2 hB).2
    (Eq.subst (motive := fun c : MarkedConnection N.data.atlas univ _ =>
      c.form ∈ criticalForms N.data.metric N.data.perturbation c.spin) h
        (d.representative (N.classEquiv s)).1.2)
  have h2 := Official.classEquiv_toForm (fun i => (N.data.isPositive i).1)
    N.marked.isTransverseCurve N.exists_term.choose_spec.2 hB h1 h
  exact ⟨⟨_, h1⟩, N.classEquiv.injective (h2.trans (d.representative (N.classEquiv s)).2),
    by rw [h]⟩

/-- **The end of a trajectory** as a critical connection. -/
theorem exists_isTrajectory (hd : Official.IsOnBundle d N.reference)
    {s t : N.datum.CriticalClass} {k : ℤ} {X : {B // N.datum.term.IsCritical B}}
    (hX : X.1 = Official.toForm (I := 𝓡 3) N.data.metric N.data.isOriented
      (fun i => (N.data.isPositive i).1) ((d.rep (N.classEquiv s)).form - N.reference.form))
    {a : ℝ → N.datum.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (ha : (fun r => N.connection (a r)) ∈ d.trajectories (N.classEquiv s) (N.classEquiv t) k)
    (ha' : N.datum.bundle.cylinder.IsConnection (pathForm a))
    {β : FrameOneForm N.data.atlas} (hβ : N.reference.bundle.IsConnection β)
    (h : IsFlowLine N.data.metric N.data.perturbation (d.rep (N.classEquiv s)).spin
      (d.rep (N.classEquiv s)).form β fun r => N.connection (a r)) :
    ∃ Y : {B // N.datum.term.IsCritical B}, ⟦Y⟧ = t ∧
      Y.1 = Official.toForm (I := 𝓡 3) N.data.metric N.data.isOriented
        (fun i => (N.data.isPositive i).1) (β - N.reference.form) ∧
      N.datum.term.IsTrajectory X.1 Y.1 a := by
  let := borel N.Space
  have : BorelSpace N.Space := ⟨rfl⟩
  obtain ⟨-, -, Y, hY, h1⟩ := (hd.mem_trajectories_iff (fun i => (N.data.isPositive i).1)
    N.marked.isTransverseCurve N.exists_term.choose_spec.2).1 ha
  have h2 (r : ℝ) : N.datum.bundle.IsConnection (a r) :=
    ha'.isConnectionPath_timeSlice.isConnection r
  obtain ⟨α, hα, e⟩ := hd (N.classEquiv s)
  rw [e] at h
  have h3 := Official.isTrajectory_of_isFlowLine N.data.metric N.data.isOriented
    (fun i => (N.data.isPositive i).1) N.reference.isConnection N.exists_term.choose_spec.2 hα hβ h
  simp only [connection, Official.toForm_ofForm_add N.data.metric N.data.isOriented
    (fun i => (N.data.isPositive i).1) N.reference.isConnection (h2 _)] at h1 h3
  exact ⟨Y, N.classEquiv.injective hY, funext fun p => tendsto_nhds_unique (h1.tendsto_atTop p)
    (h3.tendsto_atTop p), hX ▸ h1⟩

end FurtherProofs.InstantonKnot.FloerSlice
