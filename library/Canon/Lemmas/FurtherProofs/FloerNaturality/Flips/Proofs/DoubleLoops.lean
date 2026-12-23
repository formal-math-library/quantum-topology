/-
The loops of the double do not depend on the maps to the surface.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Flips.Proofs.DiscMaps
import Canon.Lemmas.FurtherProofs.FloerNaturality.Flips.Proofs.DoubleMaps

/-!
# The loops of the double

The maps from the boundary of the complement of a lens to the surface are given by their properties
above some height, and they keep the part below it. When this part lies in a disc, all of them
induce the same maps of fundamental groups.

## Main results

* `FurtherProofs.FloerNaturality.SideReading.Lens.IsCollapse.loops_eq`;
* `FurtherProofs.FloerNaturality.SideReading.Lens.IsUpperCollapse.loops_eq`.
-/

noncomputable section

open CategoryTheory Set Function Topology Canon FloerAnalysis FundamentalGroup
  FurtherTheory.FloerNaturality
open scoped Manifold ContDiff

universe u v

namespace FurtherProofs.FloerNaturality.SideReading.Lens

open BasedSurface

variable {X : BasedThreeManifold} {C : Type u} [Category.{v} C] {S : SideFunctor X C}
  {T : BendTheory C} {V : BasedSide X} {R : SideReading S T} {L : R.Lens V}

/-- **All maps of the double for the side give the same loops**, when the hole is in a disc. -/
theorem IsCollapse.loops_eq {p q p' q' : C(R.surface L.side, R.surface V)} (h : L.IsCollapse p q)
    (h' : L.IsCollapse p' q') [(T.upper (R.pair V)).Normal]
    {d : EuclideanSpace ℝ (Fin 2) → R.surface V} (hd : IsOpenEmbedding d)
    (hdL : ∀ x, L.height x ≤ -1 / 2 → x ∈ range d) : h.loops = h'.loops := by
  obtain rfl : q = q' := ContinuousMap.ext fun y => by
    obtain ⟨t, -, ht⟩ := h.exists_flow_eq y
    obtain ⟨t', -, ht'⟩ := h'.exists_flow_eq y
    exact (L.eq_of_flow_eq (ht.symm.trans ht')).2
  have h1 := mapOfEq_eq_of_disc h.map_point.1 h'.map_point.1 (A := {y | L.height (q y) ≤ -1 / 2})
    (isClosed_le (L.isLensHeight.isMorseFunction.1.continuous.comp q.continuous) continuous_const)
    hd (fun y hy => hdL _ (h.hole y hy)) (fun y hy => hdL _ (h'.hole y hy)) fun y hy => by
      have hy' : -1 / 2 ≤ L.height (q y) := (not_le.1 hy).le
      by_cases hyq : R.incl L.side y = R.incl V (q y)
      · rw [h.lower y hy' hyq, h'.lower y hy' hyq]
      · rw [h.upper y hy' hyq, h'.upper y hy' hyq]
  exact congrArg (fun f => MonoidHom.prod f _) h1

section IsUpperCollapse

variable {c : ℝ} (hc : 0 < c) {σ : R.surface (otherSide V) ≃ₘ⟮𝓡 2, 𝓡 2⟯ R.surface V}
  {p q p' q' : C(R.surface L.side, R.surface (otherSide V))} (h : L.IsUpperCollapse c σ p q)
  (h' : L.IsUpperCollapse c σ p' q') {d : EuclideanSpace ℝ (Fin 2) → R.surface V}
  (hd : IsOpenEmbedding d) (hdL : ∀ x, L.height x ≤ c → x ∈ range d)
include hc hd hdL

/-- All maps of the double for the other side induce the same maps of fundamental groups, when the
low part of the surface is in a disc. -/
theorem IsUpperCollapse.mapOfEq_eq :
    mapOfEq p h.map_point.1 = mapOfEq p' h'.map_point.1 ∧
      mapOfEq q h.map_point.2 = mapOfEq q' h'.map_point.2 := by
  have key : ∀ y, ∃ t, R.incl L.side y = L.flow t (R.incl V (L.foot (R.incl L.side y))) ∧
      L.time (R.incl L.side y) ∈ Icc (-16 : ℝ) 16 := fun y => by
    obtain ⟨x, t, ht, -, hy⟩ := L.range_incl_side.le (mem_range_self y)
    have ht' := Icc_subset_Icc (show (-16 : ℝ) ≤ -4 by norm_num) (show (4 : ℝ) ≤ 16 by norm_num) ht
    have hy' : L.time (R.incl L.side y) ∈ Icc (-16 : ℝ) 16 := by rwa [← hy, L.time_flow ht']
    exact ⟨_, (L.flow_foot hy').symm, hy'⟩
  have hA : IsClosed {y | L.height (L.foot (R.incl L.side y)) ≤ c} :=
    isClosed_le (L.isLensHeight.isMorseFunction.1.continuous.comp
      (L.continuousOn_foot.comp_continuous (R.incl L.side).continuous fun y => by
        obtain ⟨-, -, h⟩ := key y
        exact h))
        continuous_const
  have hσd : IsOpenEmbedding (σ.symm ∘ d) := σ.symm.toHomeomorph.isOpenEmbedding.comp hd
  have hr : ∀ z, L.height (σ z) ≤ c → z ∈ range (σ.symm ∘ d) := fun z hz => by
    obtain ⟨w, hw⟩ := hdL _ hz
    exact ⟨w, (congrArg σ.symm hw).trans (σ.symm_apply_apply z)⟩
  have hfar : ∀ y, ¬L.height (L.foot (R.incl L.side y)) ≤ c → p y = p' y ∧ q y = q' y := by
    intro y hy
    obtain ⟨t, ht, -⟩ := key y
    have hy' := not_le.1 hy
    refine ⟨σ.injective ?_, σ.injective ?_⟩
    · rcases L.eq_zero_or_eq (by linarith) ht with rfl | rfl
      · rw [L.isCollared.isFlowOf.map_zero] at ht
        exact (h.lower y _ hy' ht).trans (h'.lower y _ hy' ht).symm
      · exact (h.upper y _ hy' ht).trans (h'.upper y _ hy' ht).symm
    · exact (h.apply_eq y _ t hy' ht).trans (h'.apply_eq y _ t hy' ht).symm
  have hlow : ∀ {p q : C(R.surface L.side, R.surface (otherSide V))}, L.IsUpperCollapse c σ p q →
      ∀ y, L.height (L.foot (R.incl L.side y)) ≤ c →
        p y ∈ range (σ.symm ∘ d) ∧ q y ∈ range (σ.symm ∘ d) := fun h y hy => by
    obtain ⟨t, ht, -⟩ := key y
    exact ⟨hr _ (h.le y _ t hy ht).1, hr _ (h.le y _ t hy ht).2⟩
  exact ⟨mapOfEq_eq_of_disc h.map_point.1 h'.map_point.1 hA hσd (fun y hy => (hlow h y hy).1)
      (fun y hy => (hlow h' y hy).1) fun y hy => (hfar y hy).1,
    mapOfEq_eq_of_disc h.map_point.2 h'.map_point.2 hA hσd (fun y hy => (hlow h y hy).2)
      (fun y hy => (hlow h' y hy).2) fun y hy => (hfar y hy).2⟩

/-- **All maps of the double for the other side give the same loops**, when the low part of the
surface is in a disc. -/
theorem IsUpperCollapse.loops_eq [(T.upper (R.pair (otherSide V))).Normal] : h.loops = h'.loops :=
  congrArg₂ (fun f g => MonoidHom.prod f ((QuotientGroup.mk' _).comp g))
    (h.mapOfEq_eq hc h' hd hdL).1 (h.mapOfEq_eq hc h' hd hdL).2

end IsUpperCollapse

end FurtherProofs.FloerNaturality.SideReading.Lens

end
