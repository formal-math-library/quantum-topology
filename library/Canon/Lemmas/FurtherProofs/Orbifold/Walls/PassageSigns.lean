/-
The signs of the necks in the parts between walls.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.NormalSystems
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.ReindexedFrames
import Canon.Lemmas.FurtherProofs.Orbifold.Triangle.NeckSigns
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.Passage

/-!
# The signs of necks between walls

The neck at a wall in the part between two other walls becomes longer and longer.  The orientations
for joined families are the products of those on both sides, up to a sign for each length.

## Main results

* `FurtherProofs.Orbifold.Passage.Neck.exists_isSign`: **the signs exist**.
* `FurtherProofs.Orbifold.Passage.Neck.IsSign.exists_isNeckSign`: the signs for the ends in a
  given order.
-/

open scoped Manifold ContDiff NNReal
open Set Manifold Filter TopologicalSpace
open FurtherProofs.InstantonKnot (Slab)

noncomputable section

namespace FurtherProofs.Orbifold

open Bordism QuaternionBundle.Ends

variable {M : Type} [TopologicalSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M] {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4}
  {F : QuaternionBundle T} {r : ℝ}

namespace Passage

variable {N N' N'' : FloerSlice} {w : Wall F N.datum r} {w' : Wall F N'.datum r}
  {w'' : Wall F N''.datum r} {p : Passage w w''} {a : Passage w w'} {b : Passage w' w''}

/-- **Necks have signs.** -/
theorem Neck.exists_isSign (n : p.Neck a b) (S : Slab r) : ∃ χ, n.IsSign S χ := by
  have hQ := p.isLateTerm
  obtain ⟨τ⟩ := Bordism.nonempty_signSystem (p.ends.inFrames n.metric_eq_one)
    (p.late.inFrames p.ends n.metric_eq_one) (r := fun _ => 0) (r' := fun _ => 0)
    (Function.injective_of_subsingleton _) (Function.injective_of_subsingleton _)
  obtain ⟨σ, hσ⟩ := SignSystem.exists_isInFrames n.metric_eq_one p.signs τ
    (Sum.rec (fun _ => N.isRegular) fun _ => N''.isRegular)
  have ht : (p.ends.inFrames n.metric_eq_one).time = p.ends.time := funext fun _ => sub_zero _
  obtain ⟨χ, h1, h2⟩ := exists_isNeckSign n.joinsEnds n.hasOuterEnds S (fun t : ℝ≥0 => t.2) σ
    a.signs b.signs n.isReindexed_outerEnds n.isReindexed_leftEnds n.isReindexed_rightEnds
    (NNReal.tendsto_coe_atTop.2 tendsto_id) one_pos
    (fun x hx => (hQ.le_time x hx).trans_eq (congrFun ht x).symm)
    (ht ▸ hQ.isLocalOver.stretch _ _)
    fun k => isSliceTermAfter_stretch _ le_rfl n.metric_eq_one (p.isSliceTermAfter k)
  have h3 (t : ℝ≥0) : IsUnit (χ t) := .of_mul_eq_one _ (h1 t)
  exact ⟨fun t => (h3 t).unit, σ, hσ, h2⟩

/-- The signs of the neck for the ends in the given order. -/
theorem Neck.IsSign.exists_isNeckSign {n : p.Neck a b} {S : Slab r} {χ : ℝ≥0 → ℤˣ}
    (h : n.IsSign S χ) {V' : a.bundle.Ends _ _} {V'' : b.bundle.Ends _ _}
    {V : (p.bundle.stretch n.metric).Ends _ _}
    (hV' : V'.IsReindexed a.ends (Equiv.sumComm Unit Unit))
    (hV'' : V''.IsReindexed b.ends (Equiv.refl _))
    (hV : V.IsReindexed (p.ends.inFrames n.metric_eq_one) (Equiv.refl _)) :
    ∃ (hX : n.neck.JoinsEnds (p.bundle.stretch n.metric) V' V'')
      (hXV : n.neck.HasOuterEnds V' V'' V) (σ : SignSystem (p.ends.inFrames n.metric_eq_one)
        (p.late.inFrames p.ends n.metric_eq_one) (fun _ => 0) fun _ => 0),
      σ.IsInFrames n.metric_eq_one p.signs ∧ LongNeck.IsNeckSign hX hXV S atTop
        (fun t : ℝ≥0 => t.2) (incomingFirst σ hV) (outgoingFirst a.signs hV')
          (incomingFirst b.signs hV'') fun t => χ t := by
  obtain rfl := hV'.unique n.isReindexed_leftEnds
  obtain rfl := hV''.unique n.isReindexed_rightEnds
  obtain rfl := hV.unique n.isReindexed_outerEnds
  exact ⟨n.joinsEnds, n.hasOuterEnds, h⟩

end Passage

end FurtherProofs.Orbifold
