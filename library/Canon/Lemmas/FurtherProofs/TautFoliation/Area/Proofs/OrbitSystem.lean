/-
Systems of orbits between the saddles of a flow.
-/
import Canon.Lemmas.FurtherProofs.TautFoliation.Area.Proofs.Cycle
import Canon.Lemmas.FurtherProofs.TautFoliation.Area.Proofs.OrbitIntegral
import Canon.Lemmas.FurtherProofs.TautFoliation.FlowDiagram.Proofs.Foot

/-!
# Systems of orbits

In a diagram read off from a flow the generators are the systems of orbits that join the saddles of
index one to those of index two.  The action of a generator is the sum of the integrals of a
one-form along its orbits.  So the system with the least sum is a cocycle or, for the opposite form,
a cycle.

## Main results

* `FurtherProofs.TautFoliation.FlowReading.exists_isOrbitSystem`: the orbits of a generator;
* `FurtherProofs.TautFoliation.FlowReading.points_eq`: they are determined by their feet.
-/

noncomputable section

open Set Filter Topology Function
open Canon (LinearZeroFlow)
open FloerAnalysis HeegaardFloer
open scoped Manifold ContDiff

namespace FurtherProofs.TautFoliation

variable {M : Canon.ClosedOrientedManifold 3} {H : LinearZeroFlow M}

namespace FlowReading

variable {D : PointedDiagram} (R : FlowReading H D)

/-- **The orbits of a generator**: its points are their feet. -/
theorem exists_isOrbitSystem (y : D.Generator) : ∃ σ v, IsOrbitSystem H σ v ∧
    (∀ q ∈ H.zeros 1, R.collar (R.foot (v q), 0) = v q) ∧
      SymmetricProductSpace.points y.1 = (H.zeros 1).val.map fun q => R.foot (v q) := by
  classical
  obtain ⟨⟨P, hP, hPx⟩, P', hP', hPx'⟩ := y.2
  obtain ⟨τ, hτ⟩ := (SymmetricProductSpace.mk_eq_mk_iff P P').1 (hPx.trans hPx'.symm)
  set σ : H.zeros 1 ≃ H.zeros 2 := R.lowIndex.symm.trans (τ.symm.trans R.highIndex)
  set v : M.carrier → M.carrier := fun q =>
    if h : q ∈ H.zeros 1 then R.collar (P (R.lowIndex.symm ⟨q, h⟩), 0) else q
  have hv : ∀ q : H.zeros 1, v q = R.collar (P (R.lowIndex.symm q), 0) := fun q => dif_pos q.2
  set s : M.carrier → M.carrier := fun q => if h : q ∈ H.zeros 1 then σ ⟨q, h⟩ else q
  have hs : ∀ q : H.zeros 1, s q = σ q := fun q => dif_pos q.2
  refine ⟨s, v, ⟨⟨fun q hq => ?_, fun q hq q' hq' h => ?_, fun q hq => ?_⟩, fun q hq => ?_,
    fun q hq => ?_⟩, fun q hq => ?_, ?_⟩
  · rw [hs ⟨q, hq⟩]
    exact (σ _).2
  · rw [hs ⟨q, hq⟩, hs ⟨q', hq'⟩] at h
    exact congrArg Subtype.val (σ.injective (Subtype.ext h))
  · exact ⟨σ.symm ⟨q, hq⟩, (σ.symm ⟨q, hq⟩).2, by rw [hs, σ.apply_symm_apply]⟩
  · have h := (R.range_lower _).subset (hP (R.lowIndex.symm ⟨q, hq⟩))
    rw [Equiv.apply_symm_apply] at h
    rw [hv ⟨q, hq⟩]
    exact R.isFlowCollar.tendsto_atBot_iff.2 h
  · have h := (R.range_upper _).subset (hP' (τ.symm (R.lowIndex.symm ⟨q, hq⟩)))
    rw [hτ, comp_apply, Equiv.apply_symm_apply] at h
    rw [hv ⟨q, hq⟩, hs ⟨q, hq⟩]
    exact R.isFlowCollar.tendsto_atTop_iff.2 h
  · rw [hv ⟨q, hq⟩, R.foot_collar]
  · have h1 : (H.zeros 1).val =
        (Finset.univ : Finset (Fin D.d)).val.map fun i => (R.lowIndex i).1 := by
      have h2 := congrArg Finset.val (Finset.map_univ_equiv R.lowIndex)
      rw [Finset.map_val] at h2
      have h3 := congrArg (Multiset.map Subtype.val) h2
      rw [Multiset.map_map, Finset.univ_eq_attach, Finset.attach_val, Multiset.attach_map_val] at h3
      exact h3.symm
    rw [← hPx, SymmetricProductSpace.points_mk, h1, Multiset.map_map, ← Fin.univ_val_map]
    exact Multiset.map_congr rfl fun i _ => by
      simp only [comp_apply, hv, R.foot_collar, Equiv.symm_apply_apply]

/-- The sum of a function over a generator is one over its orbits. -/
theorem tupleSum_eq {y : D.Generator} {v : M.carrier → M.carrier}
    (h : SymmetricProductSpace.points y.1 = (H.zeros 1).val.map fun q => R.foot (v q))
    (f : D.Surface → ℝ) : tupleSum f y.1 = ∑ q ∈ H.zeros 1, f (R.foot (v q)) := by
  rw [tupleSum, h, Multiset.map_map]
  rfl

/-- Orbits whose feet are points of a generator are the orbits of the generator. -/
theorem points_eq {x : D.Generator} {σ u : M.carrier → M.carrier} (hu : IsOrbitSystem H σ u)
    (hx : ∀ q ∈ H.zeros 1, R.foot (u q) ∈ SymmetricProductSpace.points x.1) :
    SymmetricProductSpace.points x.1 = (H.zeros 1).val.map fun q => R.foot (u q) := by
  obtain ⟨τ, v, hv, hv0, h⟩ := R.exists_isOrbitSystem x
  rw [h]
  refine Multiset.map_congr rfl fun q hq => ?_
  have h1 := hx q hq
  rw [h, Multiset.mem_map] at h1
  obtain ⟨q', hq', he⟩ := h1
  have hr : ∀ {σ u : M.carrier → M.carrier}, IsOrbitSystem H σ u → ∀ q ∈ H.zeros 1,
      u q ∈ range R.collar := fun hu q hq => R.isFlowCollar.mem_range_of_tendsto hq le_rfl
    (hu.bijOn.mapsTo hq) le_rfl (hu.tendsto_atBot q hq) (hu.tendsto_atTop q hq)
  obtain ⟨t, ht⟩ := (R.foot_eq_iff (hr hv q' hq') (hr hu q hq)).1 he
  have h2 := hu.tendsto_atBot q hq
  rw [← ht, H.tendsto_atBot_flow_iff] at h2
  rw [← he, tendsto_nhds_unique h2 (hv.tendsto_atBot q' hq')]

end FlowReading

end FurtherProofs.TautFoliation

end
