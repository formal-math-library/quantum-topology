/-
Recoloured graphs glued along points with two colours.
-/
import Canon.DGGPR.Proofs.Spanning.Neck.SeamFigure
import Canon.Lemmas.DGGPR.LawsHold.GraphCollar
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Foams.Retract.Figure

/-!
# Recoloured graphs glued along points with two colours

A graph coloured by pairs of an object and a retract of it may have ribbons with two different
colours that end at the boundary only.  It is glued to a recoloured graph at the other side of these
points, and the result is recoloured.

## Main definitions

* `FurtherTheorems.GeneralisedOrbifolds.RetractPair.IsRecolouredUpTo`: every ribbon with two different
  colours ends at an extended coupon or at one of the given points.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.RetractPair.IsRecolouredUpTo.glue`: gluing.
-/

open CategoryTheory MonoidalCategory DGGPR BordismB RibbonGraphB Set Manifold Filter Topology
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace FurtherTheorems.GeneralisedOrbifolds.RetractPair

section Figures

variable {C : Type u} [Category.{v} C] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M]

/-- The conditions for figures whose ribbons with two different colours may also end at the points
of `P`. -/
structure IsRecolouredUpTo (F : ManifoldFigure (RetractPair C) I M) (P : Set M) : Prop where
  isCut : ∀ w ∈ F.2, IsCut w.2.hom
  eq_true : ∀ b : M → Bool, ContinuousOn b (differing F ∪ P) → (∀ x ∈ P, b x = true) →
    (∀ w ∈ F.2, IsExtended w.2.hom → ∀ q, w.1 q ∈ differing F → b (w.1 q) = true) →
      ∀ x ∈ differing F, b x = true

theorem IsRecoloured.upTo {F : ManifoldFigure (RetractPair C) I M} (h : IsRecoloured F)
    (P : Set M) : IsRecolouredUpTo F P :=
  ⟨h.isCut, fun b hb _ => h.eq_true b (hb.mono subset_union_left)⟩

theorem IsRecolouredUpTo.isRecoloured {F : ManifoldFigure (RetractPair C) I M} {P : Set M}
    (h : IsRecolouredUpTo F P) (hP : P = ∅) : IsRecoloured F := by
  subst hP
  exact ⟨h.isCut, fun b hb hc => h.eq_true b (by rwa [union_empty]) (by simp) hc⟩

end Figures

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The marked points with two different colours. -/
def differingMarks (S : DecoratedSurface (RetractPair C)) : Set S.surface.carrier :=
  {x | ∃ p ∈ S.marks, p.pt = x ∧ ¬ IsIso p.colour.retract.i}

variable {S S' S'' : DecoratedSurface (RetractPair C)} {A : DecoratedCobordism S S'}
  {B : DecoratedCobordism S' S''} {X : DecoratedCobordism S S''}

omit [MonoidalCategory C] [RightRigidCategory C] in
private theorem mem_closure_of_isStraightBelow {F : ClosedOrientedManifold 2}
    [MonoidalCategory C] [RightRigidCategory C] {S S' : DecoratedSurface (RetractPair C)}
    {W : BordismB S.surface S'.surface} {T : CobordismGraph (S := S) (S' := S') W}
    {c : EuclideanHalfSpace 1 × F.carrier → W.carrier} (hc : Continuous c) {top : Bool}
    {P : Set (MarkedPoint (RetractPair C) F)} {ε : ℝ} (hε : 0 < ε)
    (hT : T.IsStraightBelow c top P ε) {p : MarkedPoint (RetractPair C) F} (hp : p ∈ P)
    (hi : ¬ IsIso p.colour.retract.i) :
    c (halfLineMk 0, p.pt) ∈ closure (differing T.figure) := by
  have h : Tendsto (fun u => c (halfLineMk u, p.pt)) (𝓝[>] 0) (𝓝 (c (halfLineMk 0, p.pt))) :=
    ((hc.comp (continuous_halfLineMk.prodMk continuous_const)).tendsto 0).mono_left
      nhdsWithin_le_nhds
  refine mem_closure_of_tendsto h ?_
  filter_upwards [Ioo_mem_nhdsGT hε] with u hu
  have hv : -outward top * (-outward top * u) = u := outward_mul_self top u
  obtain ⟨hz, -⟩ := hT.2.1.ge (mem_ribbonsOver_iff.2 ⟨p, hp, -outward top * u, by
    rwa [mem_ofPred_eq, hv], 1, one_pos, 1, one_pos, 0, rfl⟩)
  exact ⟨_, hz, by rw [collarLine, hv], hi⟩

/-- A ribbon comes to every outgoing marked point. -/
theorem outEnd_mem_closure {x : S'.surface.carrier} (hx : x ∈ differingMarks S') :
    A.toBordismB.outEnd x ∈ closure (differing A.graph.figure) := by
  obtain ⟨p, hp, rfl, hi⟩ := hx
  obtain ⟨ε, hε, hS⟩ := A.graph.exists_isStraightBelow_outCollar
  exact mem_closure_of_isStraightBelow
    A.toBordismB.isLocalDiffeomorph_outCollar.contMDiff.continuous hε hS hp hi

/-- A ribbon comes to every incoming marked point. -/
theorem inEnd_mem_closure {x : S'.surface.carrier} (hx : x ∈ differingMarks S') :
    B.toBordismB.inEnd x ∈ closure (differing B.graph.figure) := by
  obtain ⟨p, hp, rfl, hi⟩ := hx
  obtain ⟨ε, hε, hS⟩ := B.graph.exists_isStraightBelow_inCollar
  exact mem_closure_of_isStraightBelow
    B.toBordismB.isLocalDiffeomorph_inCollar.contMDiff.continuous hε hS hp hi

/-- **Recoloured graphs are glued to recoloured graphs**, also along points with two colours, when
one of the two is recoloured without the other. -/
theorem IsRecolouredUpTo.glue
    (hA : IsRecolouredUpTo A.graph.figure (A.toBordismB.outEnd '' differingMarks S'))
    (hB : IsRecolouredUpTo B.graph.figure (B.toBordismB.inEnd '' differingMarks S'))
    (hAB : IsRecoloured A.graph.figure ∨ IsRecoloured B.graph.figure) (h : A.IsGluing B X) :
    IsRecoloured X.graph.figure := by
  obtain ⟨j₁, j₂, hg, hsupp, hfst, hsnd, -⟩ := h
  have h₁ : MapsTo j₁ (differing A.graph.figure) (differing X.graph.figure) := by
    rintro _ ⟨z, hz, rfl, hi⟩
    exact ⟨_, (hfst.ge (Or.inl ⟨z, hz, rfl⟩)).1, rfl, hi⟩
  have h₂ : MapsTo j₂ (differing B.graph.figure) (differing X.graph.figure) := by
    rintro _ ⟨z, hz, rfl, hi⟩
    exact ⟨_, (hfst.ge (Or.inr ⟨z, hz, rfl⟩)).1, rfl, hi⟩
  have hseam : ∀ x ∈ differingMarks S', j₁ (A.toBordismB.outEnd x) ∈ differing X.graph.figure := by
    rintro _ ⟨p, hp, rfl, hi⟩
    obtain ⟨hz, -⟩ := (DecoratedCobordism.figure_seam hg X.graph hsupp hfst).ge
      (mem_ribbonsOver_iff.2 ⟨p, hp, 0, rfl, 1, one_pos, 1, one_pos, 0, rfl⟩)
    refine ⟨_, hz, ?_, hi⟩
    simp only [bicollar_of_nonpos le_rfl, neg_zero]
    rfl
  have heq : ∀ x, j₁ (A.toBordismB.outEnd x) = j₂ (B.toBordismB.inEnd x) := fun x =>
    (hg.eq_iff _ _).2 ⟨x, rfl, rfl⟩
  refine ⟨fun w hw => ?_, fun b hb hc => ?_⟩
  · obtain ⟨w', hw', rfl⟩ | ⟨w', hw', rfl⟩ := hsnd.le hw
    exacts [hA.isCut w' hw', hB.isCut w' hw']
  have hcA : ∀ w ∈ A.graph.figure.2, IsExtended w.2.hom → ∀ q,
      w.1 q ∈ differing A.graph.figure → b (j₁ (w.1 q)) = true := fun w hw he q hq =>
    hc _ (hsnd.ge (Or.inl ⟨w, hw, rfl⟩)) he q (h₁ hq)
  have hcB : ∀ w ∈ B.graph.figure.2, IsExtended w.2.hom → ∀ q,
      w.1 q ∈ differing B.graph.figure → b (j₂ (w.1 q)) = true := fun w hw he q hq =>
    hc _ (hsnd.ge (Or.inr ⟨w, hw, rfl⟩)) he q (h₂ hq)
  have hD : ∀ x ∈ differingMarks S', b (j₁ (A.toBordismB.outEnd x)) = true := by
    have key {Y : Type} [TopologicalSpace Y] {j : Y → X.toBordismB.carrier} (hj : Continuous j)
        {s : Set Y} (hs : MapsTo j s (differing X.graph.figure)) (ht : ∀ y ∈ s, b (j y) = true)
        {y : Y} (hy : y ∈ closure s) (hy' : j y ∈ differing X.graph.figure) : b (j y) = true := by
      have h := ((hb _ hy').mono hs.image_subset).mem_closure
        (image_closure_subset_closure_image hj ⟨y, hy, rfl⟩)
        (t := {true}) (by rintro _ ⟨y, hy, rfl⟩; exact ht y hy)
      simpa using h
    intro x hx
    obtain h | h := hAB
    · exact key hg.continuous_left h₁ (h.eq_true (b ∘ j₁)
        (hb.comp hg.continuous_left.continuousOn h₁) hcA) (outEnd_mem_closure hx) (hseam x hx)
    · refine (congrArg b (heq x)).trans (key hg.continuous_right h₂ (h.eq_true (b ∘ j₂)
        (hb.comp hg.continuous_right.continuousOn h₂) hcB) (inEnd_mem_closure hx) ?_)
      exact heq x ▸ hseam x hx
  rintro _ ⟨z, hz, rfl, hi⟩
  by_cases hs : z.1 ∈ range (j₁ ∘ A.toBordismB.outEnd)
  · obtain ⟨p, hp, v, rfl, hz'⟩ := mem_ribbonsOver_iff.1
      ((DecoratedCobordism.figure_seam hg X.graph hsupp hfst).le ⟨hz, hs⟩)
    have hc' : z.2.2.2 = p.colour := by
      obtain ⟨-, -, -, -, -, rfl⟩ := hz'
      rfl
    have hp' := hD p.pt ⟨p, hp, rfl, hc' ▸ hi⟩
    rw [fst_of_mem_coreFigure hz', bicollar_of_nonpos le_rfl, neg_zero]
    exact hp'
  obtain ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩ := hfst.le ⟨hz, hs⟩
  · refine hA.eq_true (b ∘ j₁) (hb.comp hg.continuous_left.continuousOn ?_) ?_ hcA _
      ⟨y, hy, rfl, hi⟩
    · exact h₁.union (by rintro _ ⟨x, hx, rfl⟩; exact hseam x hx)
    · rintro _ ⟨x, hx, rfl⟩
      exact hD x hx
  · refine hB.eq_true (b ∘ j₂) (hb.comp hg.continuous_right.continuousOn ?_) ?_ hcB _
      ⟨y, hy, rfl, hi⟩
    · exact h₂.union (by rintro _ ⟨x, hx, rfl⟩; exact heq x ▸ hseam x hx)
    · rintro _ ⟨x, hx, rfl⟩
      exact (congrArg b (heq x)).symm.trans (hD x hx)

end FurtherTheorems.GeneralisedOrbifolds.RetractPair

end
