/-
Regular perturbations over a closed three-orbifold have data of instanton homology.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.NormalSlice
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.NormalSigns
import Canon.Lemmas.FurtherProofs.Orbifold.Detection.Clocks
import Canon.Lemmas.FurtherProofs.Orbifold.Detection.Exists
import Canon.Lemmas.FurtherProofs.Orbifold.Parity.Cylinder
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.UnitForms
import Canon.Lemmas.FurtherProofs.Orbifold.Trajectory.Onto
import Canon.Lemmas.FurtherProofs.Orbifold.Trajectory.Orbits

/-!
# Slices with data of instanton homology

Let the perturbed Chern-Simons function of a closed three-orbifold have non-degenerate critical
connections and regular trajectories.  Then there are degrees, coherent orientations and numbers of
trajectories.  If only the critical connections are non-degenerate, a perturbation which vanishes
near them makes the trajectories regular.

## Main results

* `FurtherProofs.Orbifold.SliceDatum.exists_floerSlice_isCritical`: the same for some perturbation
  with the same critical connections.
-/

open scoped Manifold Quaternion
open Set Module TopologicalSpace
open InstantonFloer.Closed (OrientedFrame Form)

noncomputable section

namespace FurtherProofs.Orbifold.SliceDatum

open OrbifoldSpace

variable {N : SliceDatum (𝓡 3)} [ConnectedSpace N.Slice]

variable {U : Opens (RegularPart (𝓡 3) N.Slice)} {o : Manifold.Orientation (𝓡 3) U}
  {e : OrientedFrame o} {A₀ : Form U}

/-- **Data of instanton homology** exist over a slice with a regular perturbation and regular
solutions over the cylinder. -/
theorem exists_floerSlice_of_isRegularTo (hJ : IsLocallyDouble (𝓡 3) N.Slice)
    (hN : N.term.IsSmoothTerm) (hr : N.term.IsRegular)
    (hR : ∀ x : ∀ k, (Sum.elim (fun _ : Fin 1 => N) (fun _ : Fin 1 => N) k).CriticalClass,
      N.perturbation.problem.IsRegularTo {z | z.2 ∈ N.cylinder.withLimits x} 2)
    (hT : ∃ 𝓣 : Set (SliceTerm N.bundle), 𝓣.Countable ∧ (∀ S ∈ 𝓣, S.IsSmoothTerm) ∧
      SliceTerm.Detects 𝓣)
    (hc : ∀ s, ∃ S : SliceTerm N.bundle, S.IsSmoothTerm ∧ N.IsClock S s) {u : N.UnitForm}
    (hu : u.IsSmooth) :
    ∃ M : FloerSlice, (⟨M.datum, M.unitForm⟩ : Σ N : SliceDatum (𝓡 3), N.UnitForm) = ⟨N, u⟩ := by
  obtain ⟨d, hd⟩ := exists_hasParity_cylinder hr
  obtain ⟨σ, o, ho, hod⟩ := exists_isNormal hr u hd
  obtain ⟨M, hM⟩ := exists_floerSlice_of_isNormal hJ hN hr hR hT hc hu hd ⟨σ, ho⟩ hod
  exact ⟨M, congrArg (fun K : Σ N : SliceDatum (𝓡 3), N.UnitForm × (N.CriticalClass → ZMod 2) ×
    N.Signs => (⟨K.1, K.2.1⟩ : Σ N : SliceDatum (𝓡 3), N.UnitForm)) hM⟩

/-- **Data of instanton homology** exist over a slice with a regular perturbation and regular
trajectories. -/
theorem exists_floerSlice (hJ : IsLocallyDouble (𝓡 3) N.Slice) (hN : N.term.IsSmoothTerm)
    (hr : N.term.IsRegular)
    (ht : ∀ X Y a (ha : N.term.IsTrajectory X Y a),
      N.term.IsOntoAlong ha.isFlowLine.isConnectionPath)
    (hT : ∃ 𝓣 : Set (SliceTerm N.bundle), 𝓣.Countable ∧ (∀ S ∈ 𝓣, S.IsSmoothTerm) ∧
      SliceTerm.Detects 𝓣)
    (hc : ∀ s, ∃ S : SliceTerm N.bundle, S.IsSmoothTerm ∧ N.IsClock S s) {u : N.UnitForm}
    (hu : u.IsSmooth) :
    ∃ M : FloerSlice, (⟨M.datum, M.unitForm⟩ : Σ N : SliceDatum (𝓡 3), N.UnitForm) = ⟨N, u⟩ :=
  exists_floerSlice_of_isRegularTo hJ hN hr (SliceDatum.isRegularTo finrank_euclideanSpace_fin hr
    fun hb _ hK _ hC _ => (hb.isOntoAlong_iff_surjective finrank_euclideanSpace_fin hr hK hC).1
      (ht _ _ _ hb)) hT hc hu

/-- **Data of instanton homology** exist over a slice with non-degenerate critical connections, for
a perturbation with the same critical connections. -/
theorem exists_floerSlice_isCritical (hJ : IsLocallyDouble (𝓡 3) N.Slice)
    (hU : N.bundle.IsPart e A₀) (hN : N.term.IsSmoothTerm) (hr : N.term.IsRegular)
    {w : N.Slice → PiLp 2 fun _ : Fin 3 => ℝ}
    (hw : (MetricBundle.trivial N.frame ℝ).forms.IsSmooth w) (h1 : ∀ x, ‖w x‖ = 1) :
    ∃ (M : FloerSlice) (S : SliceTerm N.bundle), M.datum = { N with term := S } ∧
      (∀ A, S.IsCritical A ↔ N.term.IsCritical A) ∧
        Nat.card M.Generator = Nat.card N.CriticalClass := by
  obtain ⟨D, B, hD⟩ := hr.exists_cylinderData_isRegularWith_empty hN hU
  obtain ⟨δ, hδ, s, hs, -⟩ := NNReal.exists_pos_sum_of_countable one_ne_zero ℕ
  obtain ⟨-, W, -, hW, -, hr', hc, -, ht⟩ := hD (fun i => δ i / (1 + B i))
    (fun i => by have := hδ i; positivity) (NNReal.summable_of_le (fun i => by
      rw [div_mul_eq_mul_div]
      exact div_le_of_le_mul₀ zero_le zero_le (mul_le_mul' le_rfl le_add_self)) hs.summable)
  let N' : SliceDatum (𝓡 3) := { N with term := N.term + W }
  have : ConnectedSpace N'.Slice := inferInstanceAs (ConnectedSpace N.Slice)
  obtain ⟨u, hu⟩ := exists_unitForm_of_isSmooth (N := N') hw h1
  obtain ⟨𝓣, h3, h4, h5⟩ := hU.exists_countable_detects
  have h2 : (N.term + W).IsSmoothTerm := SliceTerm.isSmoothTerm_ofField (hN.add hW)
  obtain ⟨M, hM⟩ := exists_floerSlice (N := N') (u := u) hJ h2 hr'
    (fun X Y a ha => ha.isOntoAlong finrank_euclideanSpace_fin hr' ht)
    ⟨𝓣, h3, h4, fun a ha hi b hb hd => h5 a b ha hb hi hd⟩
    (QuaternionBundle.IsPart.exists_isClock (N := N') hU hr') (by rwa [UnitForm.IsSmooth, hu])
  refine ⟨M, N.term + W, congrArg Sigma.fst hM, hc, ?_⟩
  have h6 := congrArg (fun K : Σ N : SliceDatum (𝓡 3), N.UnitForm => Nat.card K.1.CriticalClass) hM
  exact h6.trans (Nat.card_congr (Quotient.congr (Equiv.subtypeEquivRight hc) fun _ _ => .rfl))

end FurtherProofs.Orbifold.SliceDatum
