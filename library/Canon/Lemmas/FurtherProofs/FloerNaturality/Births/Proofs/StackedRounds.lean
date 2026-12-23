/-
The two round dual circles of a second handle below a foot of the first one.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.RoundHandle
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.StackedTurns

/-!
# Round dual circles of the second handle

Two handles stand on one band, the second one below a foot of the first. The halves of the circle of
the band between the feet of the second handle are the arcs of two dual circles, on the surface with
both handles and on the one with the second handle only.

## Main results

* `FurtherProofs.FloerNaturality.Cut.IsStacked.exists_round`.
-/

noncomputable section

open Set Filter Topology Canon
open scoped Manifold ContDiff

namespace FurtherProofs.FloerNaturality.Cut

open BasedSurface

variable {F : BasedSurface} {K K' : Cut F} {L' : Cut K.base} {L : Cut K'.base}
  {h : Diffeo L'.base L.base} {B : ℝ × ℝ → L.base}

/-- **The round dual circles** of the second handle run along the band. -/
theorem IsStacked.exists_round (hS : K.IsStacked K' L' L h B) :
    ∃ (m m' : K'.Dual) (μ μ' : L'.Dual), m.IsCarried μ ∧ m'.IsCarried μ' ∧
      m.arc = L.cap.invFun '' (B '' (Icc 0 (1 / 2) ×ˢ {-1})) ∧
        m'.arc = L.cap.invFun '' (B '' (Icc (1 / 2) 1 ×ˢ {-1})) := by
  obtain ⟨B₁, hB₁, hsub, hBB⟩ := hS.exists_lowerBand
  have hcen : range B₁ ⊆ L.cap.centresᶜ := hsub.trans inter_subset_right
  have h0 : ∀ x, B₁ (x, 0) = B (x, -1) := fun x => by rw [hBB x 0 (by simp), zero_sub]
  obtain ⟨m, m', hr⟩ := K'.exists_isRound
    (SimpleClosedCurve.CutAndCap.isAnnularBand_invFun_comp hB₁ hcen) (fun ⟨q, hq⟩ =>
      (hS.range_subset (hsub ⟨q, rfl⟩).1).1 ((L.cap.rightInvOn (hcen ⟨q, rfl⟩)).symm.trans
        (congrArg L.cap.toFun hq))) fun b => by
      filter_upwards [hS.isBelow b, eventually_abs_foot_lt b (abs_zero.trans_lt one_half_pos)]
        with v h1 h2
      exact h1.trans (congrArg L.cap.invFun ((congrArg B (by simp [foot, sub_eq_neg_add])).trans
        (hBB _ _ h2.le).symm))
  have key : ∀ {m : K'.Dual} {x y : ℝ}, m.arc = L.cap.invFun ∘ B₁ '' (Icc x y ×ˢ {0}) →
      (∃ μ : L'.Dual, m.IsCarried μ) ∧ m.arc = L.cap.invFun '' (B '' (Icc x y ×ˢ {-1})) := by
    intro m x y hm
    refine ⟨m.exists_isCarried (Set.disjoint_left.2 fun z hz hzK => ?_) hS.isSquare.disjoint.symm
      hS.isSquare.image_curve'.symm, hm.trans ((image_comp _ _ _).trans
        (congrArg (L.cap.invFun '' ·) (Subset.antisymm ?_ ?_)))⟩
    · have hzK' : z ∉ K'.curve.range := Set.disjoint_left.1 hS.isSquare.disjoint hzK
      obtain ⟨q, -, hq⟩ := hm ▸ (m.toFun_mem_arc_iff hzK').2 hz
      refine L.cap.mapsTo_invFun (hcen ⟨q, rfl⟩) ?_
      rw [← hS.isSquare.image_curve]
      exact ⟨z, hzK, hq.symm⟩
    · rintro _ ⟨⟨u, s⟩, ⟨hu, rfl⟩, rfl⟩
      exact ⟨(u, -1), ⟨hu, rfl⟩, (h0 u).symm⟩
    · rintro _ ⟨⟨u, s⟩, ⟨hu, rfl⟩, rfl⟩
      exact ⟨(u, 0), ⟨hu, rfl⟩, h0 u⟩
  obtain ⟨⟨μ, hμ⟩, ha⟩ := key hr.arc
  obtain ⟨⟨μ', hμ'⟩, ha'⟩ := key hr.arc'
  exact ⟨m, m', μ, μ', hμ, hμ', ha, ha'⟩

end FurtherProofs.FloerNaturality.Cut

end
