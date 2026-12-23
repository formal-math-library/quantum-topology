/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.ChoiceIso
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.FittedChoice
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.FittedSum
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.RegularRegion

/-!
# The matrices of isomorphic coloured cobordisms

An isomorphism of coloured cobordisms carries the boxes of the one to boxes of the other after an
isotopy.  If the boxes of both end in the same tiles, then the isotopy need not move the ends of the
graph, and the state sums of both exteriors are equal.

## Main results

* `FurtherTheory.GraphHQFT.ColouredCobordism.Same.exists_entry_eq`
-/

open Set CategoryTheory TensorCat DefectTQFT HQFT.StateSum RibbonGraphB
open FurtherTheorems.GraphHQFT (unitTile Region)
open FurtherTheorems.GraphHQFT.Thickening (Fitting)
open scoped Manifold

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {γ : Grading G C} [RightRigidCategory γ.GCentre]
  {S : BraidedGCrossed k G γ.GCentre}

/-- The choice at an end that is carried to an end. -/
def ColouredSurface.EndIso.Choice.pull {φ : FundamentalGroup.Concat X x ≃* G}
    {M : ColouredSurface S φ} {P Q : ColouredXGraph S φ} {o : Bool} {r : M.EndIso P o}
    {s : M.EndIso Q o} {f : P.toXGraph.Iso Q.toXGraph}
    (h : ∀ m, s.toFun m = f.toDiffeomorph (r.toFun m)) (F : Fitting f) {a : Frame M}
    {g : Q.mapClass.Rep} {η : ∀ q, Path (g.1.1 q) x} (c : s.Choice a g η) :
    r.Choice a (F.rep g) (F.path g.1.1 η) where
  map_eq m w hw := c.map_eq m (F.offGraph 0 w) (by rw [F.coe_offGraph_zero, hw, h])
  path_eq m w hw t :=
    (congrArg (fun p : Path (g.1.1 (F.offGraph 0 w)) x => p t)
      (F.path_of_mem g.1.1 η (hw ▸ r.mem_boundary m))).trans
        (c.path_eq m (F.offGraph 0 w) (by rw [F.coe_offGraph_zero, hw, h]) t)
  point m := r.point (a.point m)
  track m := r.track (a.track m)
  mapsTrack _ := r.mapsTrack_iff.2 rfl

namespace ColouredCobordism

variable {T : PointedEilenbergMacLaneOne G X x} {M N : ColouredSurface S T.fundamentalGroupEquiv}

/-- Every end of an arc is at one place on a coupon or at one marked point. -/
theorem bijective_endOf (P : ColouredCobordism M N) : Function.Bijective (endOf P.tip) := by
  refine ⟨RibbonGraph.Leg.injective_tip.sumElim P.injective_tip fun l m h => ?_, fun e => ?_⟩
  · obtain ⟨c, top, h⟩ := RibbonGraph.exists_leg_iff.1 ⟨l, h⟩
    exact P.tip_notMem m c top h
  · by_cases h : ∃ l : P.graph.Leg, l.tip = e
    · exact ⟨.inl h.choose, h.choose_spec⟩
    · obtain ⟨m, hm⟩ := P.exists_tip_eq h
      exact ⟨.inr m, hm⟩

variable {P Q : ColouredCobordism M N} {a : Frame M} {b : Frame N}

/-- If every coupon has an arc, then so it is in an isomorphic coloured cobordism. -/
theorem Same.isTied (h : P.Same Q) (hP : P.graph.IsTied) : Q.graph.IsTied := fun c => by
  obtain ⟨f, -⟩ := h
  obtain ⟨c, rfl⟩ := f.coupon.surjective c
  obtain ⟨top, h⟩ := hP c
  exact ⟨top, by simpa [f.legs_eq] using h⟩

/-- An isomorphism of coloured cobordisms whose boxes end in the same tiles is fitted to the boxes
by an isotopy that does not move the tiles. -/
theorem CarriesEnds.exists_fitting {f : P.toColouredXGraph.Iso Q.toColouredXGraph} (hf :
    P.CarriesEnds Q f.toDiffeomorph fun _ _ _ _ τ τ' g => ∃ hr h, g = f.colourIso hr τ τ' h)
    (ha : P.source.Fits a) (hb : P.target.Fits b) (ha' : Q.source.Fits a) (hb' : Q.target.Fits b) :
    ∃ F : Fitting f.toGraphIso, ∀ u, ∀ w ∈ P.graph.body,
      w ∈ (𝓡∂ (2 + 1)).boundary P.space.W → F.move u w = f.toDiffeomorph w := by
  obtain ⟨F, -, hF⟩ := FurtherTheorems.GraphHQFT.Thickening.exists_fitting f.toGraphIso isClosed_empty
    (by simp) (by simp)
  refine ⟨F, fun u w hw hwb => ?_⟩
  rcases P.graph.mem_body_iff.1 hw with ⟨c, p, hp, rfl⟩ | ⟨r, p, hp, rfl⟩
  · obtain ⟨U, -, hU, -, -, H⟩ := P.graph.isThick_coupon c
    obtain ⟨e, he, -⟩ := (H p ⟨hU hp, by simp [within]⟩).2.1.1 hwb
    exact he.elim
  obtain ⟨e, he, hl⟩ := RibbonGraph.level_of_mem_boundary hp hwb
  refine hF r e he (fun p hp hl => ?_) p hp hl u
  obtain ⟨m, hm⟩ := P.exists_tip_eq fun h => by
    obtain ⟨c, top, h⟩ := RibbonGraph.exists_leg_iff.1 h
    exact he c top h
  have hq : (p.1, p.2.2) ∈ unitTile := ⟨hp.1, hp.2.2⟩
  have h₁ := frameTile_eq ha hb m hq
  have h₂ := frameTile_eq ha' hb' m hq
  have h₃ : Q.frameTile a b m (p.1, p.2.2) = f.toDiffeomorph (P.frameTile a b m (p.1, p.2.2)) := by
    cases m
    exacts [hf.1.1 _, hf.2.1 _]
  rw [hf.tip_eq, hm] at h₂
  rw [hm] at h₁
  have h₄ : p = (p.1, level e, p.2.2) := by rw [← hl]
  rw [h₄]
  exact h₂.symm.trans (h₃.trans (congrArg f.toDiffeomorph h₁))

variable [RightRigidCategory C] [PivotalCategoryB C] [IsAdditiveSpherical k C]
  [PivotalCategoryB γ.GCentre]

/-- **Isomorphic coloured cobordisms whose boxes end in the same tiles have the same entries** for
some choices. -/
theorem Same.exists_entry_eq (h : P.Same Q) {hS : IsGCentreConstruction γ S} {R : Reps k γ}
    [Nonempty R.Label] (hR : IsStandard hS R) (hP : P.graph.IsTied) (ha : P.source.Fits a)
    (hb : P.target.Fits b) (ha' : Q.source.Fits a) (hb' : Q.target.Fits b) :
    ∃ (d : P.Choice a b) (d' : Q.Choice a b), d'.entry hS R = d.entry hS R := by
  have hQ := h.isTied hP
  obtain ⟨f, hf⟩ := h
  obtain ⟨F, hF⟩ := hf.exists_fitting ha hb ha' hb'
  obtain ⟨d₀⟩ := Q.nonempty_choice a b
  have h₀ : ∀ e, ∃ (p : P.Point) (τ : P.Track p e),
      f.MapsTrack τ (d₀.track (e.map f.arc f.coupon)) := fun e => by
    obtain ⟨p, hp⟩ := f.exists_point' (d₀.point (e.map f.arc f.coupon))
    obtain ⟨E, hE⟩ := f.exists_equiv_track hp e
    obtain ⟨τ, hτ⟩ := E.surjective (d₀.track (e.map f.arc f.coupon))
    exact ⟨p, τ, (hE _ _).2 hτ⟩
  choose p τ hτ using h₀
  let d' : Q.Choice a b :=
    { d₀ with
      source := { d₀.source with
        point := fun m => Q.source.point (a.point m)
        track := fun m => Q.source.track (a.track m)
        mapsTrack := fun _ => Q.source.mapsTrack_iff.2 rfl }
      target := { d₀.target with
        point := fun m => Q.target.point (b.point m)
        track := fun m => Q.target.track (b.track m)
        mapsTrack := fun _ => Q.target.mapsTrack_iff.2 rfl }
      strips := .refl _
      strips_eq := fun _ _ _ => rfl }
  let d : P.Choice a b :=
    { map := F.rep d₀.map
      path := F.path d₀.map.1.1 d₀.path
      source := d₀.source.pull hf.1.1 F
      target := d₀.target.pull hf.2.1 F
      point := p
      track := τ
      path_copy := fun e => F.path_copy rfl (hτ e) (d₀.path_copy _)
      strips := .refl _
      strips_eq := fun _ _ _ => rfl
      rises := fun e => d₀.rises (Prod.map (Prod.map f.arc id) id e) }
  refine ⟨d, d', ?_⟩
  let D : (d.dress hS).Iso (d'.dress hS) := Choice.dressIso hf hτ
    (fun _ => P.source.mapsTrack_track Q.source _ hf.1.1 _)
    (fun _ => P.target.mapsTrack_track Q.target _ hf.2.1 _) hS
  have hw {P : ColouredCobordism M N} (e : P.Choice a b) (j : b.State R) (i : a.State R) :
      e.region.IsWeight R fun χ s =>
        e.region.frozen (.inr ∘ .inr) j.1 χ s * e.region.frozen (.inr ∘ .inl) i.1 χ s *
          (e.dress hS).weight e.rises (Sum.elim (fun _ => false) fun _ => true)
            (Sum.elim (fun m => i.2 m) fun n => j.2 n) R e.sheet χ s := by
    simpa only [mul_assoc] using Region.IsWeight.frozen_mul _ _ (Region.IsWeight.frozen_mul _ _
      (e.isWeight_weight hS _))
  ext j i
  refine congrArg (HMul.hMul _) ?_
  refine F.sum_eq (iUnion_range_frameTri ha hb) hF
    (fun w hw => Path.Homotopic.Quotient.eq.1 (congrArg _ (F.path_of_mem _ _ hw)))
    (fun w hw => Path.Homotopic.Quotient.eq.1 (congrArg _ (F.path_of_notMem _ _ hw))) ?_
    (e := (f.arc.prodCongr (.refl _) |>.prodCongr (.refl _)).prodCongr (.refl _)) ?_ ?_
    (d.isRegular_region hP ha hb) (d'.isRegular_region hQ ha' hb') hR.isGFusion
    hR.categoryDim_ne_zero (hw d j i) (hw d' j i) ?_
  · exact fun i q => ((RibbonGraph.iUnion_range_sheetFace hQ d'.rises).le
      (mem_iUnion.2 ⟨i, q, rfl⟩)).2
  · exact fun i q => (F.move_sheetFace i.1 _ i.2 q).symm
  · rintro (i | i) q
    exacts [hf.1.1 _, hf.2.1 _]
  · intro χ χ' n n' h₁ h₂ h₃ h₄
    have := M.finite_marks.to_subtype
    have := N.finite_marks.to_subtype
    exact congrArg₂ (· * ·) (congrArg₂ (· * ·)
      (Region.frozen_congr _ (fun t => h₂ (.inr t)) fun t => h₄ (.inr t))
      (Region.frozen_congr _ (fun t => h₂ (.inl t)) fun t => h₄ (.inl t)))
      (D.weight_eq P.bijective_endOf hR.isGFusion R _ _ (fun _ => rfl) h₁ h₃)

end ColouredCobordism

end FurtherTheory.GraphHQFT

end
