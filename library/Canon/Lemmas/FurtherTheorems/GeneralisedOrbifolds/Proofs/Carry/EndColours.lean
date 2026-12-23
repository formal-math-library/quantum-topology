/-
Diagrams over some of the ends of a graph near the faces of the cube.
-/
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Carry.TubeState
import Canon.Lemmas.RibbonGraph.HeightMaps

/-!
# Colours at the free ends of a graph

A diagram that ends at some of the ends of a graph, with colours of its own, gives these colours to
the ribbons of the graph with a free base.  Near the faces the diagram is the graph with them.

## Main definitions

* `FurtherTheorems.GeneralisedOrbifolds.IsEndColouring`: the colours of a boundary at the free bases.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.exists_isEndColouring`
* `FurtherTheorems.GeneralisedOrbifolds.GraphFrame.exists_straight_end`
-/

open CategoryTheory DGGPR.Spanning MonoidalCategory RibbonGraphB Set SkeinStructure.GraphBasis

noncomputable section

universe v u v' u'

namespace FurtherTheorems.GeneralisedOrbifolds

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C} (D : Diagram A B)

/-- **Near a face the ribbons lie over their ends.** -/
theorem exists_collar_strand : ∃ δ > (0 : ℝ), ∀ top r, ∀ s ∈ Icc (0 : ℝ) 1,
    |(D.strand r s).2.2 - level top| ≤ δ → ∃ e, ∃ a ∈ (if top then B else A).pts,
      D.graph.IsFree (r, e) ∧ D.strand r (level e) = (a.1.1, a.1.2, level top) ∧
        (D.strand r s).1 = a.1.1 ∧ (D.strand r s).2.1 = a.1.2 := by
  obtain ⟨δ, hδ, -, hin, hout, -⟩ := D.exists_collar_abs
  refine ⟨δ, hδ, fun top r s hs hz => ?_⟩
  have hfig : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, ((D.strand r s,
      ((1 : ℝ) * outward (D.graph.dir r)) • deriv (D.strand r) s,
      (1 : ℝ) • D.framing r s + (0 : ℝ) • deriv (D.strand r) s, D.colouring.ribbon r) : _) ∈
        D.figure.1 := fun r s hs => ⟨r, s, hs, 1, one_pos, 1, one_pos, 0, rfl⟩
  obtain ⟨a, ha, t, ht, x, hx, y, hy, w, e⟩ := hin top _ (hfig r s hs) hz
  obtain ⟨e, -⟩ := Prod.ext_iff.1 e
  simp only at e
  -- the segment to the face is in one ribbon
  set I : Set (ℝ × ℝ × ℝ) := (fun u => (a.1.1, a.1.2, u)) '' uIcc t (level top) with hI
  have hIc : _root_.IsPreconnected I :=
    isPreconnected_uIcc.image _ (Continuous.continuousOn (by fun_prop))
  have hcl : ∀ r, IsClosed (D.strand r '' Icc 0 1) := fun r =>
    (isCompact_Icc.image (D.strand_contDiff r).continuous).isClosed
  have hcov : I ⊆ D.strand r '' Icc 0 1 ∪ ⋃ r' ∈ ({r}ᶜ : Set (Fin D.graph.ribbons)),
      D.strand r' '' Icc 0 1 := by
    rintro _ ⟨u, hu, rfl⟩
    have hu' : u ∈ Icc (0 : ℝ) 1 := uIcc_subset_Icc ht (level_mem_Icc top) hu
    obtain ⟨r', s', hs', _, -, _, -, _, e'⟩ := hout top ((a.1.1, a.1.2, u),
      (0, 0, 1 * outward a.2.2.2), (1 * a.2.1.1, 1 * a.2.1.2, 0), a.2.2.1)
      ⟨a, ha, u, hu', 1, one_pos, 1, one_pos, 0, rfl⟩
      ((abs_sub_left_of_mem_uIcc (uIcc_comm t _ ▸ hu)).trans (by rwa [e] at hz))
    have e' := (Prod.ext_iff.1 e').1
    by_cases h : r' = r
    · exact Or.inl ⟨s', hs', h ▸ e'.symm⟩
    · exact Or.inr (mem_iUnion₂.2 ⟨r', h, s', hs', e'.symm⟩)
  have hdisj : ∀ x ∈ D.strand r '' Icc 0 1, x ∉ ⋃ r' ∈ ({r}ᶜ : Set (Fin D.graph.ribbons)),
      D.strand r' '' Icc 0 1 := by
    rintro _ ⟨s, hs, rfl⟩ h
    obtain ⟨r', hr', s', hs', e'⟩ := mem_iUnion₂.1 h
    exact hr' (D.strand_injective r' r s' s hs' hs e').1
  obtain ⟨s', hs', e'⟩ := ((isPreconnected_iff_subset_of_disjoint_closed.1 hIc _ _ (hcl r)
    ((toFinite _).isClosed_biUnion fun r' _ => hcl r') hcov (eq_empty_of_forall_notMem
      fun x hx => hdisj x hx.2.1 hx.2.2)).resolve_right fun h => hdisj _ ⟨s, hs, rfl⟩
        (h ⟨t, left_mem_uIcc, e.symm⟩)) ⟨level top, right_mem_uIcc, rfl⟩
  obtain ⟨f, hf, rfl⟩ : ∃ f, D.graph.IsFree (r, f) ∧ s' = level f := by
    by_contra! h
    have := (D.strand_mem_openCube r s' hs' h).2
    rw [e'] at this
    cases top <;> simp [level] at this
  exact ⟨f, a, ha, hf, e', congrArg Prod.fst e, congrArg (fun p => p.2.1) e⟩

variable {C' : Type u'} {D}

/-- The colours `x` of the ribbons of a diagram are, at its free bases, those of the points of `A'`
and `B'` there, and are missing where there is no such point. -/
def IsEndColouring (D : Diagram A B) (A' B' : Boundary C') (x : Fin D.graph.ribbons → Option C') :
    Prop :=
  ∀ r e top, ∀ a ∈ (if top then B else A).pts, D.graph.IsFree (r, e) →
    D.strand r (level e) = (a.1.1, a.1.2, level top) →
      ∀ Y, Y ∈ x r ↔ (a.1, a.2.1, Y, a.2.2.2) ∈ (if top then B' else A').pts

/-- Two boundaries give colours to the ribbons if every ribbon has a base on a coupon. -/
theorem exists_isEndColouring (hbase : ∀ r, ∃ e c top, (r, e) ∈ D.graph.legs c top)
    (A' B' : Boundary C') : ∃ x, IsEndColouring D A' B' x := by
  classical
  have huniq : ∀ {r e e' top top' a a'}, a ∈ (if top then B else A).pts →
      a' ∈ (if top' then B else A).pts → D.graph.IsFree (r, e) → D.graph.IsFree (r, e') →
      D.strand r (level e) = (a.1.1, a.1.2, level top) →
      D.strand r (level e') = (a'.1.1, a'.1.2, level top') → top' = top ∧ a' = a := by
    intro r e e' top top' a a' ha ha' he he' h h'
    obtain ⟨e₀, c, t, hl⟩ := hbase r
    have h₀ : ∀ {e}, D.graph.IsFree (r, e) → e = !e₀ := fun {e} he =>
      Bool.eq_not.2 fun h => he.2 c t (h ▸ hl)
    rw [h₀ he] at h
    rw [h₀ he', h] at h'
    simp only [Prod.mk.injEq] at h'
    obtain rfl : top' = top := by
      have := h'.2.2
      revert this
      cases top' <;> cases top <;> simp [level]
    exact ⟨rfl, (if top' then B else A).position_injective a' ha' a ha
      (Prod.ext h'.1.symm h'.2.1.symm)⟩
  have key : ∀ r, ∃ x : Option C', ∀ e top, ∀ a ∈ (if top then B else A).pts,
      D.graph.IsFree (r, e) → D.strand r (level e) = (a.1.1, a.1.2, level top) →
        ∀ Y, Y ∈ x ↔ (a.1, a.2.1, Y, a.2.2.2) ∈ (if top then B' else A').pts := fun r => by
    by_cases h : ∃ Y e top, ∃ a ∈ (if top then B else A).pts, D.graph.IsFree (r, e) ∧
      D.strand r (level e) = (a.1.1, a.1.2, level top) ∧
        (a.1, a.2.1, Y, a.2.2.2) ∈ (if top then B' else A').pts
    · obtain ⟨Y₀, e₀, top₀, a₀, ha₀, he₀, hend₀, h₀⟩ := h
      refine ⟨some Y₀, fun e top a ha he hend Y => ?_⟩
      obtain ⟨rfl, rfl⟩ := huniq ha ha₀ he he₀ hend hend₀
      rw [Option.mem_some_iff]
      exact ⟨fun h => h ▸ h₀, fun h => congrArg (fun a => a.2.2.1)
        ((if top₀ then B' else A').position_injective _ h₀ _ h rfl)⟩
    · exact ⟨none, fun e top a ha he hend Y => iff_of_false (by simp) fun hY =>
        h ⟨Y, e, top, a, ha, he, hend, hY⟩⟩
  choose x hx using key
  exact ⟨x, hx⟩

/-- **Near the faces a diagram is the graph with its colours.**  In a tube that goes on to a face a
diagram over some of the ends of the graph is straight near the face. -/
theorem GraphFrame.exists_straight_end [Category.{v'} C'] [MonoidalCategory C']
    [RightRigidCategory C'] {O : Set (ℝ × ℝ × ℝ)} (F : GraphFrame D O) (hO : O ⊆ openCube)
    {A' B' : Boundary C'} (E : Diagram A' B')
    (hpts : ∀ top : Bool, ∀ b ∈ (if top then B' else A').pts, ∃ a ∈ (if top then B else A).pts, ∃ Y,
      b = (a.1, a.2.1, Y, a.2.2.2))
    {x : Fin D.graph.ribbons → Option C'} (hx : IsEndColouring D A' B' x)
    {r : Fin D.graph.ribbons} {up : Bool} (hr : freeSide D r = some up) :
    ∃ z₀ ∈ tubeMid (freeSide D r),
      IsStraightOver (F.tube r) (tubeHeights (freeSide D r) ∩ beyond up z₀) (x r)
        (innerFigure E.figure) := by
  obtain ⟨-, top, -, -, -, -, hlim⟩ := F.exists_face hr
  obtain ⟨δ, hδ, hover⟩ := exists_collar_strand D
  obtain ⟨δ₁, hδ₁, -, hin₁, hout₁, -⟩ := D.exists_collar_abs
  obtain ⟨δ₂, hδ₂, -, hin₂, hout₂, hoff⟩ := E.exists_collar_abs
  obtain ⟨z₀, hz₀, hnear⟩ := hlim (min δ (min δ₁ δ₂)) (lt_min hδ (lt_min hδ₁ hδ₂))
  have hcol : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, |(D.strand r s).2.2 - level top| ≤ δ →
      ∀ a ∈ (if top then B else A).pts, (D.strand r s).1 = a.1.1 → (D.strand r s).2.1 = a.1.2 →
        ∀ Y, Y ∈ x r ↔ (a.1, a.2.1, Y, a.2.2.2) ∈ (if top then B' else A').pts := by
    intro r s hs hz a ha h₁ h₂
    obtain ⟨f, a', ha', hf, hend, h₁', h₂'⟩ := hover top r s hs hz
    obtain rfl := (if top then B else A).position_injective a' ha' a ha
      (Prod.ext (h₁'.symm.trans h₁) (h₂'.symm.trans h₂))
    exact hx r f top a' ha' hf hend
  refine ⟨z₀, hz₀, (F.isStraightOver_iff inter_subset_left).2 ⟨?_, ?_⟩⟩
  · rintro ⟨y, τ, ν, Y⟩ ⟨p, hp, hpy⟩
    have hz := hnear p hp
    have hc := hO ((F.tube_chart r).2.2.2.2.1 ((F.tube_chart r).2.1
      (overSquare_mono inter_subset_left hp)))
    rw [hpy] at hz hc
    rw [lt_min_iff, lt_min_iff] at hz
    constructor
    · rintro ⟨h, -⟩
      obtain ⟨b, hb, t, ht, α, hα, β, hβ, w, e⟩ := hin₂ top _ h hz.2.2.le
      obtain ⟨a, ha, Y, rfl⟩ := hpts top b hb
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, rfl, rfl⟩ := e
      obtain ⟨r', s, hs, ξ, hξ, η, hη, κ, e⟩ := hout₁ top _
        ⟨a, ha, t, ht, α, hα, β, hβ, w, rfl⟩ hz.2.1.le
      simp only [Prod.mk.injEq] at e
      obtain ⟨e₁, e₂, e₃, -⟩ := e
      rw [e₁] at hz
      refine ⟨r', ⟨hc, r', s, hs, ξ, hξ, η, hη, κ, ?_⟩, (hcol r' s hs hz.1.le a ha
        (congrArg Prod.fst e₁).symm (congrArg (fun p => p.2.1) e₁).symm Y).2 hb⟩
      simp only [e₁, e₂, e₃]
    · rintro ⟨r', ⟨-, r'', s, hs, ξ, hξ, η, hη, κ, e⟩, hY⟩
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl, rfl, rfl⟩ := e
      obtain ⟨a, ha, t, ht, α, hα, β, hβ, w, e⟩ := hin₁ top _
        ⟨r', s, hs, ξ, hξ, η, hη, κ, rfl⟩ hz.2.1.le
      simp only [Prod.mk.injEq] at e
      obtain ⟨e₁, e₂, e₃, -⟩ := e
      refine ⟨hout₂ top _ ⟨(a.1, a.2.1, Y, a.2.2.2), (hcol r' s hs hz.1.le a ha
        (congrArg Prod.fst e₁) (congrArg (fun p => p.2.1) e₁) Y).1 hY, t, ht, α, hα, β, hβ, w, ?_⟩
        hz.2.2.le, hc⟩
      simp only [e₁, e₂, e₃]
  · rintro w hw q ⟨p, hp, e⟩
    have hz := (lt_min_iff.1 (lt_min_iff.1 (hnear p hp)).2).2
    obtain ⟨h₁, h₂⟩ := hoff w hw q
    rw [e, abs_lt] at hz
    cases top
    · rw [show level false = 0 from if_neg Bool.false_ne_true] at hz
      linarith [hz.2]
    · rw [show level true = 1 from if_pos rfl] at hz
      linarith [hz.1]

end FurtherTheorems.GeneralisedOrbifolds

end
