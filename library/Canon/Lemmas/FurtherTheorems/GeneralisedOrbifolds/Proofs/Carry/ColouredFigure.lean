/-
Figures near a graph with the values of coloured parts of the graph.
-/
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Carry.TubeState

/-!
# Figures near a graph

In the neighbourhood of a frame of a graph every figure has, under a local function, the value of
some ribbons of the graph with colours of their own: first there is one strand in every tube, and
then the balls round the coupons are read as coupons.

## Main definitions

* `FurtherTheorems.GeneralisedOrbifolds.colouredFigure`: the figure of some ribbons and all coupons.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.GraphFrame.exists_colouredFigure`.
-/

open CategoryTheory DGGPR DGGPR.Spanning MonoidalCategory RibbonGraphB Set SkeinStructure.GraphBasis

noncomputable section

universe v u v' u'

namespace FurtherTheorems.GeneralisedOrbifolds

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C} {D : Diagram A B}
  {C' : Type u'} [Category.{v'} C'] [MonoidalCategory C'] [RightRigidCategory C']

/-- The figure of the ribbons of a diagram with the colours `col`, where there are any, and of all
coupons, with the morphisms `f`. -/
def colouredFigure (D : Diagram A B) (col : Fin D.graph.ribbons → Option C')
    (f : ∀ c, partColour D col c false ⟶ partColour D col c true) : Figure C' :=
  (colouredPoints D col, range fun c => (unitSquare.domRestrict (D.plaque c), Arrow.mk (f c)))

variable [BraidedCategory C'] [Preadditive C'] {k : Type*} [CommRing k] [Linear k C']
  {θ : 𝟭 C' ≅ 𝟭 C'} {S S' : DecoratedSurface C'} {M : DecoratedCobordism S S'} {N : Type*}
  [AddCommGroup N] [Module k N] {v : DecoratedCobordism S S' → N}

/-- **Balls read as coupons.**  A figure that is straight in the middles of all tubes has the value
of the graph with the colours in the tubes and some morphisms at the coupons. -/
theorem GraphFrame.exists_colouredFigure_of_straight (hv : IsLocalFunction k θ v)
    (F : GraphFrame D (drawingSpace M)) {G : Figure C'} (hG : IsShown M G) (hGV : PointsIn G F.V)
    {col : Fin D.graph.ribbons → Option C'}
    (hs : ∀ r, IsStraightOver (F.tube r) (tubeWindow (freeSide D r)) (col r) G) :
    ∃ f, IsShown M (colouredFigure D col f) ∧
      figureValue v M G = figureValue v M (colouredFigure D col f) := by
  have hcore : ∀ {r}, (∀ z, z.1 ∈ F.tube r '' tubeCore D r →
      (z ∈ G.1 ↔ z ∈ colouredPoints D col)) ∧ ∀ w ∈ G.2, ∀ q, w.1 q ∉ F.tube r '' tubeCore D r :=
    fun {r} => by
      obtain ⟨h, h'⟩ := (F.isStraightOver_iff (tubeWindow_subset _)).1 (hs r)
      have hsub := image_mono (f := F.tube r) (tubeCore_subset_window r)
      exact ⟨fun z hz => h z (hsub hz), fun w hw q hq => h' w hw q (hsub hq)⟩
  have hsplit := eq_outsidePart_sup G (K := F.region)
    (fun c p hp => ((F.region_chart c).bijective_fderiv ((F.region_chart c).2.1 hp)).2)
    fun c w hw => mem_column_or_notMem (F.region_chart c) (isOpen_middleBox F.δ)
      (middleBox_subset_column _ F.δ_pos) (hG.continuous_coupon hw) fun q ⟨p, hp, e⟩ =>
        ⟨p, (F.capture c p hp (e ▸ hGV.2 w hw q)).resolve_right fun ⟨r, hr⟩ =>
          hcore.2 w hw q (e ▸ hr), e⟩
  set P : Fin D.graph.coupons → Set (Figure C') := fun c => {Δ | InColumn Δ ∧
    ∃ f : partColour D col c false ⟶ partColour D col c true, Δ.map (F.region c) =
      ({z ∈ colouredPoints D col | z.1 ∈ F.region c '' columnSlab},
        {(unitSquare.domRestrict (D.plaque c), Arrow.mk f)})} with hP
  have hG' := hG
  rw [hsplit] at hG'
  have key := mem_closure_regions (figureValue v M) (ClosureOperator.id _) F.region
    F.region_disjoint (fun c => columnPart G (F.region c)) P (fun c => inColumn_columnPart G _)
    (fun c Δ hΔ => hΔ.1) (fun c rest hrest hsh => ?_) (avoids_outsidePart G F.region) hG'
  · obtain ⟨Δ, hΔ, hsh, he⟩ := key
    choose f hf using fun c => (hΔ c).2
    have e : outsidePart G F.region ⊔ ⨆ c, (Δ c).map (F.region c) = colouredFigure D col f := by
      simp only [hf]
      refine Prod.ext (Set.ext fun z => ?_) (Set.ext fun w => ?_)
      · simp only [Prod.fst_sup, Prod.fst_iSup, iSup_eq_iUnion, sup_eq_union, mem_union,
          mem_iUnion]
        constructor
        · rintro (⟨hz, h⟩ | ⟨c, h⟩)
          · obtain ⟨r, hr⟩ := (F.cover z.1 (hGV.1 z hz)).resolve_left fun ⟨c, hc⟩ => h c hc
            exact (hcore.1 z hr).1 hz
          · exact h.1
        · intro hz
          by_cases h : ∃ c, z.1 ∈ F.region c '' columnSlab
          · exact Or.inr (h.imp fun c hc => ⟨hz, hc⟩)
          · obtain ⟨r', hr'⟩ := id hz
            obtain ⟨r, hr⟩ := (F.cover z.1 (F.mem_V hr'.1)).resolve_left h
            exact Or.inl ⟨(hcore.1 z hr).2 hz, fun c hc => h ⟨c, hc⟩⟩
      · simp only [Prod.snd_sup, Prod.snd_iSup, iSup_eq_iUnion, sup_eq_union, mem_union,
          mem_iUnion, mem_singleton_iff]
        refine ⟨fun h => ?_, fun ⟨c, h⟩ => Or.inr ⟨c, h.symm⟩⟩
        rcases h with ⟨hw, h⟩ | ⟨c, h⟩
        · have q : unitSquare := ⟨(0, 0), by simp [unitSquare]⟩
          rcases F.cover _ (hGV.2 w hw q) with ⟨c, hc⟩ | ⟨r, hr⟩
          · exact absurd (image_mono columnSlab_subset_column hc) (h c q)
          · exact absurd hr (hcore.2 w hw q)
        · exact ⟨c, h.symm⟩
    rw [e] at hsh he
    exact ⟨f, hsh, (congrArg _ hsplit).trans he⟩
  · obtain ⟨hU, hcol, hsm, hinj, hmaps, hdet⟩ := F.region_chart c
    obtain ⟨L, hL, e, he⟩ := hv.exists_ballMap (F.isStraightBall hGV hs c) hU hcol hsm hinj hmaps
      hdet hrest.1 hrest.2 hsh
    obtain ⟨f, D', G', hdef, hfig, hmap⟩ := exists_couponBall F.toCouponColumns col c e
    obtain ⟨h₁, h₂⟩ := hL D' (RibbonDiagramB.coupon _ _ e) ⟨G', hdef, hfig⟩
    rw [RibbonDiagramB.eval_coupon] at h₂
    exact ⟨diagramColumnFigure D', ⟨⟨fun z hz => hz.2, (mem_column_diagramColumnFigure D').2⟩, f,
      hmap⟩, h₁, he.trans h₂.symm⟩

/-- **A figure near a graph has the value of a coloured part of the graph**, if it is straight near
the faces, with the colours `x` or nothing. -/
theorem GraphFrame.exists_colouredFigure (hv : IsLocalFunction k θ v)
    (F : GraphFrame D (drawingSpace M)) {G : Figure C'} (hG : IsShown M G) (hGV : PointsIn G F.V)
    {x : Fin D.graph.ribbons → Option C'}
    (hend : ∀ r up, freeSide D r = some up → ∃ z₀ ∈ tubeMid (freeSide D r),
      IsStraightOver (F.tube r) (tubeHeights (freeSide D r) ∩ beyond up z₀) (x r) G) :
    ∃ (col : Fin D.graph.ribbons → Option C') (f : _),
      (∀ r, (freeSide D r).isSome → col r = x r) ∧ IsShown M (colouredFigure D col f) ∧
        figureValue v M G = figureValue v M (colouredFigure D col f) := by
  obtain ⟨G', hG', hGV', h₁, h₂, he⟩ := mem_closure_straight_tubes (M := M)
    (fun h hg => hv.figureValue_map h hg) (ClosureOperator.id _) (P := univ)
    (fun X _ _ _ hK hrest hsh => by
      obtain ⟨Δ, hΔ, h⟩ := hv.fusion_obj X hK hrest hsh
      exact ⟨Δ, ⟨_, mem_univ _, hΔ⟩, h⟩) F.tube_chart F.tube_disjoint F.isOpen_V F.V_subset
    (s := 1 / 2) (by norm_num) le_rfl
    (fun r p hp => (F.tube_mem r p hp).trans mem_openSquare_iff_abs)
    (fun r up hr => by
      obtain ⟨e, top, a, -, -, -, hlim⟩ := F.exists_face hr
      refine ⟨level top, fun p hp => ?_, hlim⟩
      have := (F.V_subset hp).2.2
      cases top
      exacts [this.1.ne', this.2.ne]) hG hGV hend
  have key : ∀ r, ∃ c, ((freeSide D r).isSome → c = x r) ∧
      IsStraightOver (F.tube r) (tubeWindow (freeSide D r)) c G' := fun r => by
    by_cases hr : (freeSide D r).isSome
    · exact ⟨x r, fun _ => rfl, h₁ r hr⟩
    · obtain ⟨c, -, hc⟩ := h₂ r (Option.not_isSome_iff_eq_none.1 hr)
      exact ⟨some c, fun h => absurd h hr, hc⟩
  choose col hcol hst using key
  obtain ⟨f, h, h'⟩ := F.exists_colouredFigure_of_straight hv hG' hGV' hst
  exact ⟨col, f, hcol, h, he.trans h'⟩

end FurtherTheorems.GeneralisedOrbifolds

end
