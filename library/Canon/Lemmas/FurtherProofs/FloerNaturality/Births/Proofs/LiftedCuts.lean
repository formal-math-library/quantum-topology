/-
Cuts of a capped surface that come from the surface before surgery.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.BodySystems
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.LiftedDuals

/-!
# Cuts before surgery

A circle of a capped surface off the two new points is a circle of the surface before surgery, which
can be cut with the same band.

## Main results

* `FurtherProofs.FloerNaturality.Cut.exists_isAlong_of_disjoint`.
-/

noncomputable section

open Set Function Canon Canon.SimpleClosedCurve
open scoped Manifold ContDiff Topology

namespace FurtherProofs.FloerNaturality.Cut

open BasedSurface

variable {F : BasedSurface}

/-- **A cut of the capped surface** off the two new points is a cut of the surface before surgery,
with the same band near the circle. -/
theorem exists_isAlong_of_disjoint {K : Cut F} (L' : Cut K.base)
    (h : Disjoint K.cap.centres L'.curve.range) : ∃ (K' : Cut F) (r : ℝ), K.IsAlong K' L' r := by
  obtain ⟨δ, hδK, hδ⟩ := exists_curve_invFun K.cap L'.curve h
  have hδr : K.cap.toFun '' δ.range = L'.curve.range :=
    (range_comp K.cap.toFun _).symm.trans (congrArg Set.range (funext hδ).symm)
  have hoff : L'.curve.range ⊆ K.cap.centresᶜ := fun y hy hy' => Set.disjoint_left.1 h hy' hy
  have hδK' : δ.range ⊆ K.curve.rangeᶜ := fun x hx hx' => Set.disjoint_left.1 hδK hx hx'
  obtain ⟨r, hr, hrm⟩ := L'.cap.isAnnularBand_band.exists_pos_forall_strip_mem
    CutAndCap.isOpen_compl_centres fun t => by
      rw [L'.cap.band_core]
      exact hoff ⟨t, rfl⟩
  obtain ⟨σ, hσ, hσ', hσi, hσr⟩ := SmoothReparam.exists_clamp (half_pos hr) (half_lt_self hr)
  have hb := Band.isAnnularBand_comp_prod L'.cap.isAnnularBand_band (u := id) contDiff_id
    (fun _ => rfl) (fun x => by simp) hσ hσ'
  have hbr : Set.range (L'.cap.band ∘ Prod.map id σ) ⊆ K.cap.centresᶜ := by
    rintro _ ⟨q, rfl⟩
    exact hrm _ _ (hσr q.2).le
  have hσ0 : σ 0 = 0 := hσi 0 (by rw [abs_zero]; exact (half_pos hr).le)
  obtain ⟨c, hcb⟩ := δ.exists_cutAndCap_band
    (CutAndCap.isAnnularBand_invFun_comp (c := K.cap) hb hbr) fun t => by
      have h1 : L'.cap.band (t, σ 0) = K.cap.toFun (δ t) := by
        rw [hσ0, L'.cap.band_core]
        exact hδ t
      exact (congrArg K.cap.invFun h1).trans (K.cap.leftInvOn (hδK' ⟨t, rfl⟩))
  have hconn : IsConnected δ.rangeᶜ := by
    have h1 := K.isConnected_compl_union (hδr.symm ▸ L'.curve.isCompact_range.isClosed) hδK
      (hδr.symm ▸ L'.isConnected)
    rw [union_comm, compl_union] at h1
    exact h1.subset_closure inter_subset_left
      ((dense_compl_range_curve K.curve).open_subset_closure_inter
        δ.isCompact_range.isClosed.isOpen_compl)
  have hband : ∀ q : ℝ × ℝ, c.band q = K.cap.invFun (L'.cap.band (q.1, σ q.2)) := fun q =>
    congrFun hcb q
  have hq : ∀ q : ℝ × ℝ, L'.cap.band (q.1, σ q.2) ∈ K.cap.centresᶜ := fun q => hbr ⟨q, rfl⟩
  refine ⟨⟨δ, fun h' => L'.notMem (hδr ▸ mem_image_of_mem _ h'), hconn, c⟩, r / 2, half_pos hr,
    hδK.symm, hδr.symm, fun q _ => ?_, fun q hqr => ?_⟩
  · exact (hband q).symm ▸ K.cap.mapsTo_invFun (hq q)
  · refine Eq.trans ?_ (congrArg K.cap.toFun (hband q)).symm
    rw [K.cap.rightInvOn (hq q), hσi q.2 hqr.le]

end FurtherProofs.FloerNaturality.Cut

end
