/-
Graphs whose ribbons end at extended coupons are recoloured.
-/
import Canon.Lemmas.DGGPR.Operations.Basic
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Foams.Retract.Figure
import Canon.Lemmas.RibbonGraph.LegDirection

/-!
# Graphs whose ribbons end at extended coupons are recoloured

A graph in a bordism, coloured by pairs of an object and a retract of it, is recoloured if its small
coupons are the big ones between the retracts and every ribbon with two different colours ends at an
extended coupon.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.RetractPair.isRecoloured_of_exists_leg`: the criterion.
* `FurtherTheorems.GeneralisedOrbifolds.RetractPair.isRecoloured_of_legs`: when all coupons are
  extended.
-/

open CategoryTheory MonoidalCategory DGGPR RibbonGraphB RibbonGraphB.Diagram Set

noncomputable section

universe v u

namespace FurtherTheorems.GeneralisedOrbifolds.RetractPair

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S S' : DecoratedSurface (RetractPair C)} {W : BordismB S.surface S'.surface}

/-- **Graphs are recoloured** if every ribbon with two different colours ends at an extended
coupon. -/
theorem isRecoloured_of_exists_leg (G : CobordismGraph (S := S) (S' := S') W)
    (hG : ∀ c, IsCut (G.diagram.colouring.coupon c))
    (hleg : ∀ r, ¬ IsIso (G.diagram.colouring.ribbon r).retract.i →
      ∃ e c top, (r, e) ∈ G.diagram.graph.legs c top ∧ IsExtended (G.diagram.colouring.coupon c)) :
    IsRecoloured G.figure := by
  refine ⟨fun w hw => ?_, fun b hb hc => ?_⟩
  · obtain ⟨h, _, ⟨c, rfl⟩, e, -⟩ := (G.mem_figure_snd_iff w).1 hw
    rw [e]
    exact hG c
  · rintro _ ⟨z, hz, rfl, hi⟩
    obtain ⟨h, _, ⟨r, s, hs, α, hα, β, hβ, γ, rfl⟩, hcube, rfl⟩ := (G.mem_figure_fst_iff z).1 hz
    obtain ⟨e, c, top, hl, hext⟩ := hleg r hi
    obtain ⟨x, hx, hat, -⟩ := exists_isLegAt G.diagram hl
    have hJ : ∀ u ∈ uIcc s (level e), u ∈ Icc (0 : ℝ) 1 ∧ G.diagram.strand r u ∈ openCube := by
      intro u hu
      have hu' : u ∈ Icc (0 : ℝ) 1 := uIcc_subset_Icc hs (level_mem e) hu
      refine ⟨hu', ?_⟩
      by_cases hne : u = s
      · exact hne ▸ hcube
      · refine G.diagram.strand_mem_openCube r u hu' fun e' he' he => hne ?_
        obtain rfl : e' = !e := Bool.eq_not.2 fun h => he'.2 c top (h ▸ hl)
        subst he
        cases e
        · rw [show level false = 0 from rfl, uIcc_of_ge hs.1] at hu
          exact hu.2.antisymm hs.2
        · rw [show level true = 1 from rfl, uIcc_of_le hs.2] at hu
          exact (hu.1.antisymm hs.1).symm
    have hmem : ∀ u ∈ uIcc s (level e), G.chart h (G.diagram.strand r u) ∈ differing G.figure :=
      fun u hu => ⟨_, (G.mem_figure_fst_iff _).2 ⟨h, _, ⟨r, u, (hJ u hu).1, 1, one_pos, 1, one_pos,
        0, rfl⟩, (hJ u hu).2, rfl⟩, rfl, hi⟩
    have hcont : ContinuousOn (fun u => G.chart h (G.diagram.strand r u)) (uIcc s (level e)) := by
      exact (G.contMDiffOn_chart h).continuousOn.comp
        (G.diagram.strand_contDiff r).continuous.continuousOn fun u hu =>
          G.support_subset_nhd ⟨Or.inl (mem_iUnion.2 ⟨r, u, (hJ u hu).1, rfl⟩), (hJ u hu).2⟩
    have key := isPreconnected_uIcc.constant (hb.comp hcont hmem) left_mem_uIcc right_mem_uIcc
    refine Eq.trans key ?_
    have hend := hmem _ right_mem_uIcc
    rw [hat] at hend
    exact (congrArg (fun z => b (G.chart h z)) hat).trans
      (hc (G.chart h ∘ unitSquare.domRestrict (G.diagram.plaque c), Arrow.mk _)
        ((G.mem_figure_snd_iff _).2 ⟨h, _, ⟨c, rfl⟩, rfl, .refl _⟩) hext
        ⟨_, mem_unitSquare_level hx top⟩ hend)

/-- **Graphs with extended coupons are recoloured**, if every ribbon ends at a coupon. -/
theorem isRecoloured_of_legs (G : CobordismGraph (S := S) (S' := S') W)
    (hG : ∀ c, IsExtended (G.diagram.colouring.coupon c))
    (hleg : ∀ r, ∃ e c top, (r, e) ∈ G.diagram.graph.legs c top) : IsRecoloured G.figure :=
  isRecoloured_of_exists_leg G (fun c => (hG c).isCut) fun r _ =>
    let ⟨e, c, top, h⟩ := hleg r
    ⟨e, c, top, h, hG c⟩

end FurtherTheorems.GeneralisedOrbifolds.RetractPair

end
