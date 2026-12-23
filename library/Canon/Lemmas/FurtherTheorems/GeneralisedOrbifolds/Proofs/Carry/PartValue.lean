/-
Graphs with the values of parts of a given graph.
-/
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Carry.ColouredFigure
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Carry.EndColours

/-!
# Graphs with the values of parts of a given graph

A graph in a bordism that is drawn near a given graph, with ends at some of its ends, has under a
local function the value of some ribbons of the given graph with colours of their own.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.GraphFrame.exists_isPart`.
-/

open CategoryTheory DGGPR DGGPR.Spanning MonoidalCategory RibbonGraphB Set SkeinStructure.GraphBasis

noncomputable section

universe v u v' u'

namespace FurtherTheorems.GeneralisedOrbifolds

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C} {D : Diagram A B}
  {C' : Type u'} [Category.{v'} C'] [MonoidalCategory C'] [RightRigidCategory C']

/-- A ribbon with a free base has a tube that goes on to a face. -/
theorem isSome_freeSide {r : Fin D.graph.ribbons} {e : Bool} (h : D.graph.IsFree (r, e)) :
    (freeSide D r).isSome := by
  unfold freeSide
  split_ifs with h₁ h₂
  · rfl
  · rfl
  · by_cases he : e = D.graph.dir r
    exacts [(h₁ (he ▸ h)).elim, (h₂ (Bool.eq_not.2 he ▸ h)).elim]

/-- The inner part of the figure of a part of a diagram. -/
theorem innerFigure_of_isPart {A' B' : Boundary C'} {D' : Diagram A' B'}
    {r : Fin D'.graph.ribbons → Fin D.graph.ribbons}
    {q : Fin D'.graph.coupons ≃ Fin D.graph.coupons} (h : IsPart D D' r q)
    {col : Fin D.graph.ribbons → Option C'} (hr : range r = {ρ | (col ρ).isSome})
    (hcol : ∀ ρ, D'.colouring.ribbon ρ ∈ col (r ρ))
    {f : ∀ c, partColour D col c false ⟶ partColour D col c true}
    (hf : ∀ c, Arrow.mk (D'.colouring.coupon c) = Arrow.mk (f (q c))) :
    innerFigure D'.figure = colouredFigure D col f := by
  refine Prod.ext (Set.ext fun z => ?_) (Set.ext fun w => ?_)
  · constructor
    · rintro ⟨⟨ρ, s, hs, x, hx, y, hy, k, rfl⟩, hc⟩
      refine ⟨r ρ, ⟨hc, r ρ, s, hs, x, hx, y, hy, k, ?_⟩, hcol ρ⟩
      simp only [h.strand, h.framing, h.dir]
    · rintro ⟨_, ⟨hc, ρ₀, s, hs, x, hx, y, hy, k, e⟩, hY⟩
      simp only [Prod.mk.injEq] at e
      obtain ⟨e₁, e₂, e₃, rfl⟩ := e
      obtain ⟨ρ, rfl⟩ := hr.symm.subset (Option.isSome_iff_exists.2 ⟨_, hY⟩)
      refine ⟨⟨ρ, s, hs, x, hx, y, hy, k, ?_⟩, hc⟩
      rw [h.strand, h.framing, h.dir]
      exact Prod.ext e₁ (Prod.ext e₂ (Prod.ext e₃
        (Option.some_injective _ (hY.symm.trans (hcol ρ)))))
  · constructor
    · rintro ⟨c, rfl⟩
      exact ⟨q c, by simp only [h.plaque, hf]⟩
    · rintro ⟨c, rfl⟩
      obtain ⟨c, rfl⟩ := q.surjective c
      exact ⟨c, by simp only [h.plaque, hf]⟩

variable [BraidedCategory C'] [Preadditive C'] {k : Type*} [CommRing k] [Linear k C']
  {θ : 𝟭 C' ≅ 𝟭 C'} {S S' : DecoratedSurface C'} {M : DecoratedCobordism S S'} {N : Type*}
  [AddCommGroup N] [Module k N] {v : DecoratedCobordism S S' → N}

/-- **A graph near a given graph has the value of a part of it.** -/
theorem GraphFrame.exists_isPart (hv : IsLocalFunction k θ v)
    (hbase : ∀ r, ∃ e c top, (r, e) ∈ D.graph.legs c top) (F : GraphFrame D (drawingSpace M))
    (hM : M.graph.diagram.support ∩ openCube ⊆ F.V)
    (hpts : ∀ top : Bool, ∀ b ∈ (if top then M.graph.top else M.graph.bottom).pts,
      ∃ a ∈ (if top then B else A).pts, ∃ Y, b = (a.1, a.2.1, Y, a.2.2.2)) :
    ∃ (D' : Diagram M.graph.bottom M.graph.top) (r : _) (q : _)
      (hD' : D'.support ∩ openCube ⊆ M.graph.nhd), IsPart D D' r q ∧
        v M = v ⟨M.toBordismB, M.graph.redraw D' hD', M.weight⟩ := by
  obtain ⟨x, hx⟩ := exists_isEndColouring hbase M.graph.bottom M.graph.top
  obtain ⟨col, f, hcol, hsh, hval⟩ := F.exists_colouredFigure hv
    (isShown_innerFigure M.graph.diagram M.graph.support_subset_nhd)
    ⟨fun z hz => hM ⟨M.graph.diagram.fst_mem_support_of_mem_figure hz.1, hz.2⟩, by
      rintro _ ⟨c, rfl⟩ q
      exact hM ⟨M.graph.diagram.plaque_mem_support c q.2,
        M.graph.diagram.plaque_mem_openCube c q q.2⟩⟩
    fun r up hr => F.exists_straight_end inter_subset_right M.graph.diagram hpts hx hr
  obtain ⟨D', r, q, hpart, hr, hc, hf⟩ := exists_partDiagram col f (A' := M.graph.bottom)
    (B' := M.graph.top) fun top => Set.ext fun b => by
      constructor
      · intro hb
        obtain ⟨a, ha, Y, rfl⟩ := hpts top b hb
        obtain ⟨b, hb', hs⟩ := D.boundary_covered top a ha
        exact ⟨a, ha, b, hb', hs, Y, (hcol _ (isSome_freeSide hb')).symm ▸
          (hx b.1 b.2 top a ha hb' hs Y).2 hb, rfl⟩
      · rintro ⟨a, ha, b, hb, hs, Y, hY, rfl⟩
        exact (hx b.1 b.2 top a ha hb hs Y).1 (hcol _ (isSome_freeSide hb) ▸ hY)
  have hfig := innerFigure_of_isPart hpart hr hc hf
  have hD' : D'.support ∩ openCube ⊆ M.graph.nhd := by
    have h := hfig ▸ hsh.mem_drawingSpace
    exact CobordismGraph.support_inter_subset D' (fun z hz hc => (h.1 z ⟨hz, hc⟩).1)
      fun w hw q => (h.2 w hw q).1
  exact ⟨D', r, q, hD', hpart, (hv.figureValue_eq M.graph.diagram M.graph.support_subset_nhd
    (.refl _) (map_refl _).symm).symm.trans (hval.trans (hv.figureValue_eq D' hD' (.refl _)
      (hfig.trans (map_refl _).symm)))⟩

end FurtherTheorems.GeneralisedOrbifolds

end
