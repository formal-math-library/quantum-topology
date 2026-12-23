/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.ChangeTracks
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.FrameExists
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.FrontStar

/-!
# Other maps and paths in a choice for the matrix

Two choices for the matrix of a coloured cobordism with the same tracks have homotopic maps.  Along
the homotopy the paths to the base point correspond on the ends and in front of the strata.  Behind
the strata they differ by loops.

## Main results

* `FurtherTheory.GraphHQFT.ColouredCobordism.Choice.exists_sum_path`: the state sums of both.
-/

open Set CategoryTheory MonoidalCategory TensorCat DefectTQFT HQFT HQFT.StateSum RibbonGraphB
open FurtherTheorems.GraphHQFT (Region)
open scoped Manifold

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {γ : Grading G C} [RightRigidCategory γ.GCentre]
  {S : BraidedGCrossed k G γ.GCentre}

section

variable {φ : FundamentalGroup.Concat X x ≃* G} {M : ColouredSurface S φ} {P : ColouredXGraph S φ}
  {o : Bool} {r : M.EndIso P o} {a : Frame M} {g g' : P.mapClass.Rep} {η : ∀ q, Path (g.1.1 q) x}
  {η' : ∀ q, Path (g'.1.1 q) x}

/-- A homotopy between two maps that agree on an end is constant there up to homotopy. -/
theorem ColouredSurface.EndIso.Choice.homotopic_path (c : r.Choice a g η) (c' : r.Choice a g' η')
    (H : g'.1.1.HomotopyRel g.1.1 (Subtype.val ⁻¹' (boundaryPoints P.space ∪ P.points)))
    (m : ↥M.marksᶜ) : (η' (r.offMarks m)).Homotopic
      ((H.toHomotopy.evalAt (r.offMarks m)).trans (η (r.offMarks m))) := by
  have key : ∀ {y y' z z' : X} {α : Path y' z'} {β : Path y z} {e : Path y' y} {h : Path z' z}
      {ρ' : Path z' x} {ρ : Path z x} (_ : ∀ t, α t = β t) (_ : ∀ t, ρ' t = ρ t)
      (_ : ∀ t, e t = y) (_ : (α.trans h).Homotopic (e.trans β)), ρ'.Homotopic (h.trans ρ) := by
    intro y y' z z' α β e h ρ' ρ hα hρ he H
    obtain rfl : y' = y := by simpa using hα 0
    obtain rfl : z' = z := by simpa using hα 1
    obtain rfl : α = β := Path.ext (funext hα)
    obtain rfl : ρ' = ρ := Path.ext (funext hρ)
    obtain rfl : e = .refl y' := Path.ext (funext he)
    have H := Path.Homotopic.Quotient.eq.2 (H.trans ⟨.reflTrans _⟩)
    rw [Path.Homotopic.Quotient.mk_trans] at H
    refine Path.Homotopic.Quotient.eq.1 ?_
    rw [Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.refl_trans (.mk h),
      ← Path.Homotopic.Quotient.symm_trans (.mk α), Path.Homotopic.Quotient.trans_assoc _ _ (.mk h),
      H, Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]
  obtain ⟨p, ⟨δ⟩⟩ := Tiles.exists_point M.toMarkedSurface m
  have hp : ∀ t, H (t, r.offMarks p.1) = x := fun t =>
    (H.eq_fst t (r.point p).2).trans (g'.1.2 _ (r.point p).2)
  refine key (fun t => ?_) (fun t => (c'.path_eq m _ rfl t).trans (c.path_eq m _ rfl t).symm)
    (fun t => ?_) (Path.Homotopic.map_trans_evalAt H.toHomotopy (δ.map r.offMarks.continuous))
  · exact (c'.map_eq _ _ rfl).trans (c.map_eq _ _ rfl).symm
  · exact (hp t).trans (g.1.2 _ (r.point p).2).symm

end

namespace ColouredCobordism.Choice

variable [RightRigidCategory C] [PivotalCategoryB C] [IsAdditiveSpherical k C]
  [PivotalCategoryB γ.GCentre]

section

variable {φ : FundamentalGroup.Concat X x ≃* G} {M N : ColouredSurface S φ}
  {P : ColouredCobordism M N} {a : Frame M} {b : Frame N} (d d' : P.Choice a b)

/-- The corners of the triangles are on the boundary or at the strata. -/
theorem vertex_cases (i : d.region.Index) (m : Fin 3) :
    d.region.face i (stdSimplex.vertex m) ∈ (𝓡∂ (2 + 1)).boundary P.space.W ∨
      ∃ e z, d.region.face i (stdSimplex.vertex m) =
        P.graph.thick e (1 / 2, 1 / 2, outward z) := by
  rcases i with c | t | t
  · have h : d.sheet c (stdSimplex.vertex m) = _ := RibbonGraph.StripMap.face_vertex _ _ _ _
    change d.sheet c (stdSimplex.vertex m) ∈ _ ∨ ∃ e z, d.sheet c (stdSimplex.vertex m) = _
    rw [h, RibbonGraph.corner]
    obtain ⟨s, z⟩ := RibbonGraph.cornerBit (d.rises c.1) c.2 m
    obtain ⟨⟨e, o⟩, near⟩ := c
    cases s
    · exact .inr ⟨_, z, RibbonGraph.sheet_arc (e, o) z⟩
    · by_cases hl : ∃ l : P.graph.Leg, l.tip = e
      · obtain ⟨l, rfl⟩ := hl
        exact .inr ⟨_, z, RibbonGraph.sheet_coupon l o z⟩
      · exact .inl ((RibbonGraph.sheet_mem_boundary_iff
          ⟨RibbonGraph.level_mem true, RibbonGraph.outward_mem z⟩).2 ⟨hl, rfl⟩)
  · exact .inl (P.source.mem_boundary _)
  · exact .inl (P.target.mem_boundary _)

variable {d d'}

omit [IsAdditiveSpherical k C] [PivotalCategoryB γ.GCentre] in
/-- Choices with the same tracks have the same colours. -/
theorem dress_eq (hS : IsGCentreConstruction γ S) (hp : d'.point = d.point)
    (ht : d'.track ≍ d.track) : d'.dress hS = d.dress hS := by
  obtain ⟨g', η', s', t', p', τ', h₁, A', h₂, ρ'⟩ := d'
  obtain rfl : p' = d.point := hp
  obtain rfl : τ' = d.track := eq_of_heq ht
  have key : ∀ {M : ColouredSurface S φ} {o : Bool} (r : M.EndIso P.toColouredXGraph o)
      (a : Frame M) (m : M.marks) {q p p' : P.Point} (δ : P.Track q (.inl (r.tip m).1))
      {τ : P.Track p (.inl (r.tip m).1)} {τ' : P.Track p' (.inl (r.tip m).1)}
      (h : MarkedSurface.MapsTrack r.toFun (a.track m) τ)
      (h' : MarkedSurface.MapsTrack r.toFun (a.track m) τ') (e : Bool) (A : C),
      P.pass hS δ τ e A ≫ (signedIso (𝟭 _) ((r.colourIso (a.track m) τ h).symm ≪≫ a.objectIso m)
        (rfl : e = e)).hom.f ▷ A = P.pass hS δ τ' e A ≫ (signedIso (𝟭 _)
          ((r.colourIso (a.track m) τ' h').symm ≪≫ a.objectIso m) rfl).hom.f ▷ A := by
    intro M o r a m q p p' δ τ τ' h h' e A
    obtain rfl := r.eq_point h
    obtain rfl := r.eq_point h'
    obtain rfl := r.mapsTrack_iff.1 h
    obtain rfl := r.mapsTrack_iff.1 h'
    rfl
  have h : (Choice.dress ⟨g', η', s', t', d.point, d.track, h₁, A', h₂, ρ'⟩ hS).pass =
      (d.dress hS).pass := by
    funext h A
    rcases h with l | m | n
    · rfl
    · exact key P.source a m _ _ _ _ A
    · exact key P.target b n _ _ _ _ A
  exact congrArg (fun p => (⟨_, _, p, _⟩ : Dress (Grading.GCentre.forget γ) P.graph P.tip)) h

variable (H : d'.map.1.1.HomotopyRel d.map.1.1
  (Subtype.val ⁻¹' (boundaryPoints P.space ∪ P.points)))

omit [RightRigidCategory C] [PivotalCategoryB C] [IsAdditiveSpherical k C]
  [PivotalCategoryB γ.GCentre]

/-- A homotopy between the maps of both choices carries the paths along a track to each other. -/
theorem homotopic_path {e : P.graph.Stratum} (h : (⟨_, d'.track e⟩ : Σ p, P.Track p e) =
      ⟨_, d.track e⟩) : (d'.path (P.graph.copy e)).Homotopic
        ((H.toHomotopy.evalAt (P.graph.copy e)).trans (d.path (P.graph.copy e))) := by
  have h₁ : Path.Homotopic.Quotient.mk (d'.path (P.graph.copy e)) =
      (GGraph.image d'.map (d.track e)).symm := by
    rw [d'.path_copy]
    exact congrArg (fun t : Σ p, P.Track p e => (GGraph.image d'.map t.2).symm) h
  have key : ∀ {y y' : X} (α : Path.Homotopic.Quotient x y) (h : Path y y'),
      α.symm = (Path.Homotopic.Quotient.mk h).trans (α.trans (.mk h)).symm := by
    intro y y' α h
    induction α using Path.Homotopic.Quotient.ind with | mk α =>
    rw [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_symm (α.trans h),
      Path.trans_symm, Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.trans_assoc,
      Path.Homotopic.Quotient.mk_symm h, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.refl_trans, Path.Homotopic.Quotient.mk_symm]
  refine Path.Homotopic.Quotient.eq.1 ?_
  rw [h₁, Path.Homotopic.Quotient.mk_trans, d.path_copy, GGraph.image_eq_trans_evalAt H.toHomotopy
    fun t => (H.eq_fst t (d.point e).2).trans (d'.map.1.2 _ (d.point e).2)]
  exact key _ _

theorem homotopic_path_end {q : ↥P.graph.supportᶜ}
    (hq : (q : P.space.W) ∈ (𝓡∂ (2 + 1)).boundary P.space.W) :
    (d'.path q).Homotopic ((H.toHomotopy.evalAt q).trans (d.path q)) := by
  obtain ⟨q, hs⟩ := q
  rcases P.range_union.symm.subset hq with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · exact d.source.homotopic_path d'.source H ⟨m, fun hm => hs ((P.source.mem_marks m).2 hm)⟩
  · exact d.target.homotopic_path d'.target H ⟨m, fun hm => hs ((P.target.mem_marks m).2 hm)⟩

end

variable {T : PointedEilenbergMacLaneOne G X x} {M N : ColouredSurface S T.fundamentalGroupEquiv}
  {P : ColouredCobordism M N} {a : Frame M} {b : Frame N} {hS : IsGCentreConstruction γ S}
  {R : Reps k γ} [Nonempty R.Label] (hR : IsStandard hS R) (hP : P.graph.IsTied)
  (ha : P.source.Fits a) (hb : P.target.Fits b) (d : P.Choice a b)

include hR hP ha hb

/-- **The state sum for another map and other paths** with the same tracks is one with the given
map, where the paths behind the strata are changed by loops. -/
theorem exists_sum_path (d' : P.Choice a b) (hp : d'.point = d.point)
    (ht : ∀ e, d'.track e ≍ d.track e) (hs : d'.strips = d.strips) (hr : d'.rises = d.rises) :
    ∃ l : ↥P.graph.supportᶜ → Path x x, (∀ q : ↥P.graph.supportᶜ,
        (∀ e, (q : P.space.W) ≠ P.graph.thick e (1 / 2, 1 / 2, -1)) → l q = .refl x) ∧
      ∀ (j : b.State R) (i : a.State R), (d'.region.sum T.fundamentalGroupEquiv R fun χ s =>
          d'.region.frozen (.inr ∘ .inr) j.1 χ s * d'.region.frozen (.inr ∘ .inl) i.1 χ s *
            (d'.dress hS).weight d'.rises (Sum.elim (fun _ => false) fun _ => true)
              (Sum.elim (fun m => i.2 m) fun n => j.2 n) R d'.sheet χ s) =
        (d.region.withMap d.region.graph d.map.1.1 fun q => (d.path q).trans (l q)).sum
          T.fundamentalGroupEquiv R fun χ s =>
            d.region.frozen (.inr ∘ .inr) j.1 χ s * d.region.frozen (.inr ∘ .inl) i.1 χ s *
              (d.dress hS).weight d.rises (Sum.elim (fun _ => false) fun _ => true)
                (Sum.elim (fun m => i.2 m) fun n => j.2 n) R d.sheet χ s := by
  classical
  have hd := dress_eq hS hp (Function.hfunext rfl fun e e' he => by
    obtain rfl := eq_of_heq he
    exact ht e)
  obtain ⟨H⟩ : d'.map.1.1.HomotopicRel d.map.1.1
    (Subtype.val ⁻¹' (boundaryPoints P.space ∪ P.points)) :=
      Quotient.exact (d'.map.2.trans d.map.2.symm)
  let l : ↥P.graph.supportᶜ → Path x x := fun q =>
    if ∃ e, (q : P.space.W) = P.graph.thick e (1 / 2, 1 / 2, -1) then
      (d.path q).symm.trans ((H.toHomotopy.evalAt q).symm.trans (d'.path q)) else .refl x
  have key : ∀ q : ↥P.graph.supportᶜ, ((q : P.space.W) ∈ (𝓡∂ (2 + 1)).boundary P.space.W ∨
      ∃ e z, (q : P.space.W) = P.graph.thick e (1 / 2, 1 / 2, outward z)) →
        (d'.path q).Homotopic ((H.toHomotopy.evalAt q).trans ((d.path q).trans (l q))) := by
    intro q hq
    by_cases hb : ∃ e, (q : P.space.W) = P.graph.thick e (1 / 2, 1 / 2, -1)
    · rw [show l q = _ from if_pos hb]
      refine Path.Homotopic.Quotient.eq.1 ?_
      simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm]
      rw [← Path.Homotopic.Quotient.trans_assoc (.mk (d.path q)),
        Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans,
        ← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
        Path.Homotopic.Quotient.refl_trans]
    · rw [show l q = _ from if_neg hb]
      refine Path.Homotopic.trans (?_ : (d'.path q).Homotopic
        ((H.toHomotopy.evalAt q).trans (d.path q))) (.hcomp (.refl _) ⟨(.symm (.transRefl _))⟩)
      rcases hq with hq | ⟨e, z | z, hq⟩
      · exact homotopic_path_end H hq
      · exact (hb ⟨e, hq⟩).elim
      · obtain rfl : q = P.graph.copy e := Subtype.ext hq
        exact homotopic_path H (Sigma.ext (congrFun hp e) (ht e))
  refine ⟨l, fun q hq => if_neg fun ⟨e, he⟩ => hq e he, fun j i => ?_⟩
  rw [hd]
  obtain ⟨g', η', s', t', p', τ', h₂, A', h₃, ρ'⟩ := d'
  obtain rfl : A' = d.strips := hs
  obtain rfl : ρ' = d.rises := hr
  let Q := d.region.withMap d.region.graph d.map.1.1 fun q => (d.path q).trans (l q)
  let Q' := Q.withMap Q.graph g'.1.1 η'
  let K : (Q'.map.comp Region.offInclusion).Homotopy (Q.map.comp (Region.offMap (Q := Q') (f := id)
      continuousOn_id fun _ _ h => h)) :=
    { toFun := fun p => H (p.1, Region.offInclusion p.2)
      continuous_toFun := by fun_prop
      map_zero_left := fun q => H.apply_zero _
      map_one_left := fun q => H.apply_one _ }
  have hQ := d.isRegular_region hP ha hb
  exact (Region.sum_withMap (P := Q) (hQ.withMap hQ.graph_inter_subset hQ.vertex_notMem)
    hR.isGFusion hR.categoryDim_ne_zero hQ.graph_inter_subset subset_rfl K
      (fun q i m hq => key _ (hq ▸ d.vertex_cases i m)) hQ.vertex_notMem
        (d.isWeight_frozen_mul _ j i)).symm

end ColouredCobordism.Choice

end FurtherTheory.GraphHQFT

end
