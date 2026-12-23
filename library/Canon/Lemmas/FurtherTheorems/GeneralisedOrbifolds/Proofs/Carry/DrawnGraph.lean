/-
A graph in a bordism carried to a diagram in a given chart.
-/
import Canon.DGGPR.Proofs.Local.ChartDiffeo
import Canon.Homfly.GraphBasis.Proofs.Spanning.Upright
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Carry.ChartReading

/-!
# Graphs carried into a chart

A graph in a bordism whose inner points are in the image of an open part of the open cube, which
reaches the marked points straight, is up to an equivalence of the bordism the image of a diagram.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.exists_drawnDiagram`.
-/

open BordismB CategoryTheory DGGPR DGGPR.Gluing DGGPR.Spanning Filter Manifold Metric
  MonoidalCategory RibbonGraphB RibbonGraphB.Diagram Set
open SkeinStructure.GraphBasis (CarriesEnd exists_diagram_map exists_upright_diffeomorph
  figure_eq_empty innerFigure)
open scoped ContDiff Manifold Topology

noncomputable section

universe v u

namespace FurtherTheorems.GeneralisedOrbifolds

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S S' : DecoratedSurface C} {W : BordismB S.surface S'.surface} {V : Set (ℝ × ℝ × ℝ)}
  {χ : ℝ × ℝ × ℝ → W.carrier}

/-- **A graph carried into a chart.** -/
theorem exists_drawnDiagram (hV : IsOpen V) (hVc : V ⊆ openCube)
    (hχ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞ χ V) (hχi : InjOn χ V)
    (hχo : ∀ p ∈ V, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      W.orientation χ p) {A' B' : Boundary C}
    (hbot : ∀ b ∈ A'.pts, ∃ p ∈ S.marks, IsProductEnd W.inCollar V χ false b p)
    (hbot' : ∀ p ∈ S.marks, ∃ b ∈ A'.pts, IsProductEnd W.inCollar V χ false b p)
    (htop : ∀ b ∈ B'.pts, ∃ p ∈ S'.marks, IsProductEnd W.outCollar V χ true b p)
    (htop' : ∀ p ∈ S'.marks, ∃ b ∈ B'.pts, IsProductEnd W.outCollar V χ true b p)
    (T : CobordismGraph (S := S) (S' := S') W)
    (hT : ∀ h, ∀ x ∈ T.diagram.support ∩ openCube, T.chart h x ∈ χ '' V) :
    ∃ (D : Diagram A' B') (ψ : W.carrier ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ W.carrier),
      D.support ∩ openCube ⊆ V ∧ CGP.IsBordismEquiv W W ψ ∧
        T.figure.map ψ = Figure.image (𝓡∂ (2 + 1)) χ (innerFigure D.figure) := by
  set D := T.diagram
  -- the map of space
  obtain ⟨Θ, hΘ, hinj, hmem, hdet, hends, hcov, hfigΘ⟩ : ∃ Θ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ,
      ContDiff ℝ ∞ Θ ∧ InjOn Θ D.support ∧ (∀ x ∈ D.support, x ∈ openCube → Θ x ∈ V) ∧
      (∀ x ∈ D.support, 0 < det3 (fderiv ℝ Θ x (1, 0, 0)) (fderiv ℝ Θ x (0, 1, 0))
        (fderiv ℝ Θ x (0, 0, 1))) ∧
      (∀ top, ∀ a ∈ (if top then T.top else T.bottom).pts,
        ∃ b ∈ (if top then B' else A').pts, CarriesEnd Θ top a b) ∧
      (∀ top, ∀ b ∈ (if top then B' else A').pts,
        ∃ a ∈ (if top then T.top else T.bottom).pts,
          Θ (a.1.1, a.1.2, level top) = (b.1.1, b.1.2, level top)) ∧
      T.figure = Figure.image (𝓡∂ (2 + 1)) χ ((innerFigure D.figure).map Θ) := by
    by_cases h : T.nhd.Nonempty
    · exact exists_chartReading hV hVc hχ hχi hχo hbot hbot' htop htop' T h (hT h)
    · have hnone : ∀ x ∈ D.support, x ∈ openCube → False := fun x hx hc =>
        h ⟨x, T.support_subset_nhd ⟨hx, hc⟩⟩
      refine ⟨id, contDiff_id, injOn_id _, fun x hx hc => (hnone x hx hc).elim, fun x _ => ?_,
        fun top a ha => ?_, fun top b hb => ?_, ?_⟩
      · rw [fderiv_id]
        norm_num [det3]
      · cases top
        · obtain ⟨_, -, h', -⟩ := T.bottom_end a ha
          exact absurd h' h
        · obtain ⟨_, -, h', -⟩ := T.top_end a ha
          exact absurd h' h
      · cases top
        · obtain ⟨p, hp, -⟩ := hbot b hb
          obtain ⟨_, -, h', -⟩ := T.marks_bottom p hp
          exact absurd h' h
        · obtain ⟨p, hp, -⟩ := htop b hb
          obtain ⟨_, -, h', -⟩ := T.marks_top p hp
          exact absurd h' h
      · rw [figure_eq_empty T h]
        refine Prod.ext (eq_empty_of_forall_notMem ?_).symm (eq_empty_of_forall_notMem ?_).symm
        · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
          exact hnone _ (D.fst_mem_support_of_mem_figure hz.1) hz.2
        · rintro _ ⟨_, ⟨_, ⟨c, rfl⟩, rfl⟩, -⟩
          exact hnone (D.plaque c ((0 : ℝ), (0 : ℝ))) (D.plaque_mem_support c
            ⟨⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩) (D.plaque_mem_openCube c
              ((0 : ℝ), (0 : ℝ)) ⟨⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩)
  -- the coupons set upright
  have hΘd : Differentiable ℝ Θ := hΘ.differentiable (by simp)
  obtain ⟨g, K, hK, hKV, hfix, hgdet, hup⟩ := exists_upright_diffeomorph
    (f := fun c q => Θ (D.plaque c q)) (fun c => hΘ.comp (D.plaque_contDiff c))
    (fun c q hq x y hxy => by
      have hκ := (D.plaque_contDiff c).differentiable (by simp) q
      rw [fderiv_comp_space (hΘd _) hκ, fderiv_comp_space (hΘd _) hκ] at hxy
      exact D.plaque_immersion c q hq
        (injective_of_det3_pos _ (hdet _ (D.plaque_mem_support c hq)) hxy))
    (fun c c' q hq q' hq' e => D.plaque_injective c c' q q' hq hq'
      (hinj (D.plaque_mem_support c hq) (D.plaque_mem_support c' hq') e))
    hV fun c q hq => hmem _ (D.plaque_mem_support c hq) (D.plaque_mem_openCube c q hq)
  obtain ⟨H, hH, happ, hgV, hHout⟩ := exists_chartDiffeo hV hχ hχi hχo g hgdet hK hKV hfix
  have hgd : Differentiable ℝ g := g.contMDiff.contDiff.differentiable (by simp)
  have hface : ∀ (top : Bool) (q : ℝ × ℝ), ((q.1, q.2, level top) : ℝ × ℝ × ℝ) ∉ openCube :=
    fun top q hq => by
      have := hq.2
      cases top <;> simp [level] at this
  -- near the faces nothing moves
  have hnear : ∀ top (b : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool),
      (g : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) =ᶠ[𝓝 (b.1.1, b.1.2, level top)] id := fun top b =>
    eventually_of_mem (hK.isClosed.isOpen_compl.mem_nhds fun hb => hface top b.1 (hVc (hKV hb)))
      hfix
  obtain ⟨E, hE⟩ := exists_diagram_map (A' := A') (B' := B') (Θ := g ∘ Θ) D
    (g.contMDiff.contDiff.comp hΘ) (g.injective.comp_injOn hinj)
    (fun x hx hc => hVc (hgV _ (hmem x hx hc)))
    (fun x hx => by
      rw [fderiv_comp x (hgd _) (hΘd _)]
      simp only [ContinuousLinearMap.coe_comp, Function.comp_apply]
      rw [det3_map]
      exact mul_pos (hgdet _) (hdet x hx))
    hup
    (fun top a ha => by
      obtain ⟨b, hb, hc⟩ := hends top a ha
      refine ⟨b, hb, hc.congr ?_⟩
      exact (hΘ.continuous.continuousAt (x := (a.1.1, a.1.2, level top))).eventually
        (show ∀ᶠ y in 𝓝 (Θ (a.1.1, a.1.2, level top)), g y = y by
          rw [hc.2.1]
          exact hnear top b))
    (fun top b hb => by
      obtain ⟨a, ha, e⟩ := hcov top b hb
      exact ⟨a, ha, (congrArg g e).trans (hnear top b).self_of_nhds⟩)
  have hcube : ∀ x ∈ D.support, g (Θ x) ∈ openCube → x ∈ openCube := fun x hx hc => by
    rcases mem_openCube_or_face D hx with h | ⟨top, a, ha, rfl⟩
    · exact h
    obtain ⟨b, -, hb⟩ := hends top a ha
    rw [hb.2.1, (hnear top b).self_of_nhds] at hc
    exact absurd hc (hface top b.1)
  have hinner : innerFigure E.figure = ((innerFigure D.figure).map Θ).map g := by
    rw [Figure.map_map hΘd hgd, hE]
    refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) rfl
    · rintro ⟨⟨z₀, hz₀, rfl⟩, hc⟩
      exact ⟨z₀, ⟨hz₀, hcube _ (D.fst_mem_support_of_mem_figure hz₀) hc⟩, rfl⟩
    · rintro ⟨z₀, ⟨hz₀, hc⟩, rfl⟩
      exact ⟨mem_image_of_mem _ hz₀, hVc (hgV _ (hmem _ (D.fst_mem_support_of_mem_figure hz₀) hc))⟩
  refine ⟨E, H, CobordismGraph.support_inter_subset E ?_ ?_, hH, ?_⟩
  · intro z hz hc
    rw [hE] at hz
    obtain ⟨z₀, hz₀, rfl⟩ := hz
    have hs := D.fst_mem_support_of_mem_figure hz₀
    exact hgV _ (hmem _ hs (hcube _ hs hc))
  · intro w hw q
    rw [hE] at hw
    obtain ⟨_, ⟨c, rfl⟩, rfl⟩ := hw
    exact hgV _ (hmem _ (D.plaque_mem_support c q.2) (D.plaque_mem_openCube c q q.2))
  · have key := map_sup_figureImage hV hχ hgd hgV hK hKV H happ hHout ⊥
      (fun z hz => hz.elim) (fun w hw => hw.elim) ((innerFigure D.figure).map Θ)
      (by
        rintro _ ⟨z, hz, rfl⟩
        exact hmem _ (D.fst_mem_support_of_mem_figure hz.1) hz.2)
      (by
        rintro _ ⟨_, ⟨c, rfl⟩, rfl⟩ q
        exact hmem _ (D.plaque_mem_support c q.2) (D.plaque_mem_openCube c q q.2))
    rw [bot_sup_eq, bot_sup_eq, ← hinner] at key
    rw [hfigΘ]
    exact key

end FurtherTheorems.GeneralisedOrbifolds

end
