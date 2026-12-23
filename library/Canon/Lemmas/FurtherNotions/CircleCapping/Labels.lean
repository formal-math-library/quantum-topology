/-
Labels of the surfaces that turn closed boundaries into open ones.
-/
import Canon.Lemmas.ChainFactorization.Cellular.FreeBranes.Gluing
import Canon.Lemmas.FurtherNotions.CircleCapping.Precaps
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.FreeBoundary
import Canon.Lemmas.StatementNotions.OpenModuli.Capped.OrderedEnds

/-!
# Labels of caps

The free boundaries of the annuli between circles and intervals have the labels of the intervals.

## Main results

* `FurtherNotions.CircleCapping.IsCapping.hasLabels`, `FurtherNotions.CircleCapping.IsPrecapping.hasLabels`
-/

open Set Manifold OpenClosedTFT StatementNotions.OpenModuli ChainFactorization
open FurtherNotions.OpenClosedModuli (HasLabels)
open scoped Manifold ContDiff

universe u

noncomputable section

namespace FurtherNotions.CircleCapping

/-- The edge of the half-disc belongs to the annulus. -/
theorem edgePoint_mem_annulus {u : ℝ} (hu : |u| < 160) : edgePoint u ∈ annulus 1 := by
  refine ⟨?_, (norm_edgePoint u).trans_lt hu⟩
  have h := PiLp.norm_apply_le ((edgePoint u).1 - !₂[9, 0]) 0
  refine lt_of_lt_of_le ?_ h
  norm_num [edgePoint_val]

variable {L : Type u} {α : OpenClosedBoundary L} {β : OpenBoundary L} {S : Set L}
  {e : Fin α.numClosed ⊕ Fin α.numOpen ≃ Fin β.1.numOpen}

theorem IsCapping.hasLabels {A : OpenClosedFamily α β.1 0}
    {g : Fin α.numClosed → EuclideanHalfSpace 2 → A.carrier} (hA : IsCapping A e g)
    (hα : α.branes ⊆ S) (hβ : β.1.branes ⊆ S) : HasLabels S A := by
  intro p
  let b : ExtendedSimplex 0 := Classical.arbitrary _
  obtain ⟨k, x, hx, hp⟩ | ⟨k, z, hz⟩ := hA.mem_range b p.1
  · have hd {y} (hy : y ∈ annulus 1) : g k y ∈ (𝓡∂ 2).boundary A.carrier ↔ y.1 0 = 0 :=
      ((hA.isLocalDiffeomorphAt k _ hy).isBoundaryPoint_iff (by simp)).symm.trans
        HalfSpace.mem_boundary_iff
    have hx' : x = edgePoint (x.1 1) := by
      refine Subtype.ext (PiLp.ext fun i => ?_)
      fin_cases i
      exacts [(hd hx).1 (hp ▸ p.2), rfl]
    have hu : |x.1 1| < 160 := by
      rw [← norm_edgePoint, ← hx']
      exact hx.2
    have huv : ∀ w ∈ uIcc (x.1 1) 40, |w| < 160 := fun w hw =>
      abs_lt.2 (ordConnected_Ioo.uIcc_subset (abs_lt.1 hu) (by norm_num) hw)
    let z : halfAnnulus := ⟨edgePoint 2, show 1 < ‖(edgePoint 2).1‖ ∧ ‖(edgePoint 2).1‖ < 8 by
      norm_num [norm_edgePoint]⟩
    have hz : A.outgoing (.inr (e (.inl k))) b z = g k (edgePoint 40) := by
      refine (hA.outgoing_closed k b z).trans (congrArg (g k) (Subtype.ext ?_))
      rw [coe_dilation, edgePoint_val, edgePoint_val, smul_smul]
      norm_num
    let q : (𝓡∂ 2).boundary A.carrier :=
      ⟨g k (edgePoint 40), (hd (edgePoint_mem_annulus (by norm_num))).2 rfl⟩
    have h : ConnectedComponents.mk p = .mk q := by
      refine mk_eq_mk_of_isPreconnected (A := g k '' (edgePoint '' uIcc (x.1 1) 40))
        ((isPreconnected_uIcc.image _ continuous_edgePoint.continuousOn).image _ ?_) ?_
        ⟨_, ⟨_, left_mem_uIcc, hx'.symm⟩, hp⟩ ⟨_, ⟨_, right_mem_uIcc, rfl⟩, rfl⟩
      · rintro _ ⟨w, hw, rfl⟩
        exact (hA.isLocalDiffeomorphAt k _ (edgePoint_mem_annulus (huv w hw))
          ).contMDiffAt.continuousAt.continuousWithinAt
      · rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
        exact (hd (edgePoint_mem_annulus (huv w hw))).2 rfl
    rw [A.isLocallyConstant_label.apply_eq_of_isPreconnected isPreconnected_connectedComponent
      mem_connectedComponent (ConnectedComponents.coe_eq_coe'.1 h.symm),
      A.label_outgoing _ b z q hz.symm]
    split_ifs
    exacts [hβ (.inl ⟨_, rfl⟩), hβ (.inr ⟨_, rfl⟩)]
  · rw [A.label_incoming k b z p hz.symm]
    split_ifs
    exacts [hα (.inl ⟨k, rfl⟩), hα (.inr ⟨k, rfl⟩)]

theorem IsPrecapping.hasLabels {W : OpenClosedFamily β.1 α 0}
    {g : Fin α.numClosed → EuclideanHalfSpace 2 → W.carrier} (hW : IsPrecapping W e g)
    (hα : α.branes ⊆ S) (hβ : β.1.branes ⊆ S) : HasLabels S W :=
  hW.2.hasLabels (β := turnedOpen β) (fun _ h => hα h.symm) fun _ h => hβ h.symm

end FurtherNotions.CircleCapping

end
