/-
The sign of a twisted trajectory changes with the orientations of its ends.
-/
import Canon.Lemmas.GaugeAnalysis.TwistedOrientedPoint.Sections
import Canon.Lemmas.FloerApplications.Taubes.FramingReversal

/-!
# Reversing the orientation of an end of a trajectory

The sign of a trajectory compares its framing followed by that of the start point with a complex
framing followed by that of the end point.  So reversing one equation of the framing of either end,
which reverses the orientation of that end, reverses the sign of the trajectory.  In particular a
count that gives every trajectory the sign `1` is not the differential.

## Main results

* `GaugeAnalysis.TwistedOrientation.isTrajectorySign_negRow_left`: the start point.
* `GaugeAnalysis.TwistedOrientation.isTrajectorySign_negRow_right`: the end point.
-/

open Set
open InstantonWeb FarTopology.Excision FarTopology.Excision.TwistedFloerData
open SingularInstanton (Border TransportSign)
open FarFloer.Taubes.Reversal (exists_append_negRow)

noncomputable section

namespace GaugeAnalysis.TwistedOrientation

variable {X : TwistedLink} {φ : AddSubgroup (signClasses X.Y)} {a : TwistedFloerData X φ}
  {p p' q q' : a.OrientedPoint} {B : ℝ → FrameOneForm a.atlas} {σ : ℤ}

/-- A border carried along keeps a reversed equation. -/
theorem exists_transport_negRow {U T : Type*} (f : T → T) (f' : U → U) (b : Border U T)
    (i : Fin b.n) :
    ∃ k : Fin (b.transport f f').n,
      (b.negRow i).transport f f' = (b.transport f f').negRow k := by
  obtain ⟨m, n, ψ, Q, M⟩ := b
  exact ⟨i, rfl⟩

/-- **Reversing the orientation of the start point reverses the sign of a trajectory.** -/
theorem isTrajectorySign_negRow_left (h : IsTrajectorySign p q B σ) (hp : p'.point = p.point)
    {i : Fin p.framing.n} (hf : p'.framing = p.framing.negRow i) :
    IsTrajectorySign p' q B (-σ) := by
  obtain ⟨c, b', hb'⟩ := p'
  obtain rfl : c = p.point := hp
  obtain rfl : b' = p.framing.negRow i := hf
  obtain ⟨bB, cB, h1, h2, T₀, hT⟩ := h
  refine ⟨bB, cB, h1, h2, T₀, fun T hT₀ => ?_⟩
  obtain ⟨j, hj⟩ := exists_transport_negRow (translate (-T)) (translate T) p.framing i
  obtain ⟨k, hk⟩ := exists_append_negRow (bB.transport (translate T) (translate (-T)))
    (p.framing.transport (translate (-T)) (translate T)) j
  show TransportSign _ _ _ _ _ _ (-σ)
  rw [hj, hk]
  have hts := hT T hT₀
  obtain ⟨-, F, hF⟩ := hts.1 0 ⟨le_rfl, zero_le_one⟩
  exact hts.negRow_left (fun r hr => neg_mem_pointEvaluations hr) (hF ▸ F.zero_mem)
    (fun v hv w hw => by rw [← hF] at hv hw ⊢; exact F.sub_mem hv hw) k

/-- **Reversing the orientation of the end point reverses the sign of a trajectory.** -/
theorem isTrajectorySign_negRow_right (h : IsTrajectorySign p q B σ) (hq : q'.point = q.point)
    {i : Fin q.framing.n} (hf : q'.framing = q.framing.negRow i) :
    IsTrajectorySign p q' B (-σ) := by
  obtain ⟨c, b', hb'⟩ := q'
  obtain rfl : c = q.point := hq
  obtain rfl : b' = q.framing.negRow i := hf
  obtain ⟨bB, cB, h1, h2, T₀, hT⟩ := h
  refine ⟨bB, cB, h1, h2, T₀, fun T hT₀ => ?_⟩
  obtain ⟨j, hj⟩ := exists_transport_negRow (translate T) (translate (-T)) q.framing i
  obtain ⟨k, hk⟩ := exists_append_negRow (cB.transport (translate (-T)) (translate T))
    (q.framing.transport (translate T) (translate (-T))) j
  show TransportSign _ _ _ _ _ _ (-σ)
  rw [hj, hk]
  have hts := hT T hT₀
  obtain ⟨⟨S, hS, hlin⟩, -⟩ := hts.1 1 ⟨zero_le_one, le_rfl⟩
  rw [← hS] at hts ⊢
  exact hts.negRow_right hlin (fun r hr => neg_mem_pointEvaluations hr) k

end GaugeAnalysis.TwistedOrientation

end
