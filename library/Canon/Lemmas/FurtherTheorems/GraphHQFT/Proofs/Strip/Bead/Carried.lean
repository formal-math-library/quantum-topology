/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Bead.Sides
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Move
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.ShiftRegion

/-!
# The exterior of a graph with an inserted coupon, shifted to that without it

The fronts and backs of the sheets stay fixed.  The state sum of the exterior of the new graph is
one of that of the old graph, with the triangles that are carried to it.

## Main results

* `FurtherTheory.GraphHQFT.RibbonGraph.Insertion.follow_outward`: the fixed points.
* `FurtherTheory.GraphHQFT.ColouredCobordism.exists_carried`: the triangles and the state sum.
-/

open Set CategoryTheory TensorCat DefectTQFT RibbonGraphB HQFT.StateSum
open FurtherTheorems.GraphHQFT (Shift Region)
open FurtherTheory.GraphHQFT.RibbonGraph (corner level_mem sheet sheetFace vertex_sum_corner)
open scoped Manifold

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

namespace RibbonGraph.Insertion

variable {W : HQFT.Cobordism.{0} 2} {Γ Γ' : RibbonGraph W} (J : Γ.Insertion Γ')
  (hm : Γ'.arc (J.piece true) (1 / 2, 1 / 2, 0) = Γ.arc J.whole (1 / 2, 1 / 2, 0)) (a : Γ'.Flank)
  (z : Bool) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)

include hm hs

/-- The fronts and backs of the new sheets are on strips of both graphs. -/
theorem sheet_outward_mem : sheet a (s, outward z) ∈ Γ'.core ∩ Γ.exterior := by
  have hp : (s, outward z) ∈ stripBox := ⟨hs, outward_mem z⟩
  rw [sheet_outward]
  refine ⟨mem_iUnion.2 ⟨a, (s, 0, outward z), ⟨hs, rfl, hp.2⟩, rfl⟩, ?_⟩
  obtain ⟨b, t, ht, e⟩ : ∃ b : Fin Γ.arcs × Bool, ∃ t ∈ Icc (0 : ℝ) 1,
      strip a.1 (s, outward z) = strip b (t, outward z) := by
    rcases J.half_cases a.1 with ⟨b, hb⟩ | ⟨e, he⟩
    · obtain ⟨g, -, hg, h₀, h₁, -, H⟩ := J.exists_stretch hm b
      exact ⟨b, g s, ⟨h₀.trans (hg.monotoneOn (by norm_num) hs hs.1),
        h₁ ▸ hg.monotoneOn hs (by norm_num) hs.2⟩, hb ▸ H true _ hp⟩
    · exact he ▸ ⟨_, J.exists_upper hm e hp⟩
  rw [show block a (s, 0, outward z) = _ from (block_eq_strip a hp).trans e]
  intro h
  have := ((block_mem_interior_iff (a := (b, true)) (mem_box_of_mem_stripBox
    (p := (t, outward z)) ⟨ht, hp.2⟩)).1 h).2
  cases z <;> norm_num [outward] at this

/-- **The fronts and backs of the new sheets stay fixed** under a shift to the exterior of the old
graph. -/
theorem follow_outward {K : Set W.W}
    (σ : Shift W Γ.support (Γ'.core ∩ Γ.exterior ∪ K) Γ'.exterior Γ.exterior) :
    σ.follow id (sheet a (s, outward z)) = sheet a (s, outward z) :=
  σ.follow_eq_self (.inl (J.sheet_outward_mem hm a z hs))

end RibbonGraph.Insertion

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
  [IsAdditiveSpherical k C] {γ : Grading G C} [RightRigidCategory γ.GCentre]
  [PivotalCategoryB γ.GCentre] {S : BraidedGCrossed k G γ.GCentre}
  {T : PointedEilenbergMacLaneOne G X x} {M N : ColouredSurface S T.fundamentalGroupEquiv}

/-- **The exterior of a graph with an inserted coupon, carried to that without it.**  The triangles
of the frames stay fixed.  The state sum is that of the exterior of the old graph, with the weight
of any isomorphic colours and coupons of the new one. -/
theorem ColouredCobordism.exists_carried {P : ColouredCobordism M N} {Γ : RibbonGraph P.space}
    (J : P.graph.Insertion Γ) (h : Disjoint P.points Γ.support) {s t}
    (hst : P.CarriesEnds ⟨P.toColouredXGraph.stabilise J h, s, t⟩ id
      fun _ _ _ _ _ _ g => ∃ e, g = eqToIso e) (hP : P.graph.IsTied) {a : Frame M} {b : Frame N}
    (ha : P.source.Fits a) (hb : P.target.Fits b) (ha' : s.Fits a) (hb' : t.Fits b)
    (hm : Γ.arc (J.piece true) (1 / 2, 1 / 2, 0) = P.graph.arc J.whole (1 / 2, 1 / 2, 0))
    (σ : Shift P.space P.graph.support
      (Γ.core ∩ P.graph.exterior ∪ (𝓡∂ (2 + 1)).boundary P.space.W) Γ.exterior P.graph.exterior)
    (d : P.Choice a b) (d' : Choice (P := ⟨P.toColouredXGraph.stabilise J h, s, t⟩) a b)
    (hd : ∀ w r, d'.path w r = d.path (J.incl w) r) (hA : d'.strips = .refl _)
    (hρ : d'.rises = fun a => a.2 != a.1.2) {hS : IsGCentreConstruction γ S}
    {D : Dress (Grading.GCentre.forget γ) Γ (tip ⟨P.toColouredXGraph.stabilise J h, s, t⟩)}
    (φ : D.Iso (d'.dress hS)) (hφ : φ.arc = .refl _) {R : Reps k γ} [Nonempty R.Label]
    (hR : IsStandard hS R) :
    ∃ f : (Γ.Flank × Bool) ⊕ (a.Tri ⊕ b.Tri) → C(stdSimplex ℝ (Fin 3), P.space.W),
      (∀ c q, f (.inl c) q = σ.follow id (sheetFace c.1 (c.1.2 != c.1.1.2) c.2 q)) ∧
      (∀ i, f (.inr i) = d.region.face (.inr i)) ∧
      (P.graph.region d.map.1.1 d.path f).IsRegular ∧ ∀ (j : b.State R) (i : a.State R),
        (d'.region.sum T.fundamentalGroupEquiv R fun χ s =>
          d'.region.frozen (.inr ∘ .inr) j.1 χ s * d'.region.frozen (.inr ∘ .inl) i.1 χ s *
            (d'.dress hS).weight d'.rises (Sum.elim (fun _ => false) fun _ => true)
              (Sum.elim (fun m => i.2 m) fun n => j.2 n) R d'.sheet χ s) =
          (P.graph.region d.map.1.1 d.path f).sum T.fundamentalGroupEquiv R fun χ s =>
            (P.graph.region d.map.1.1 d.path f).frozen (.inr ∘ .inr) j.1 χ s *
              (P.graph.region d.map.1.1 d.path f).frozen (.inr ∘ .inl) i.1 χ s *
              D.weight (fun a => a.2 != a.1.2) (Sum.elim (fun _ => false) fun _ => true)
                (Sum.elim (fun m => i.2 m) fun n => j.2 n) R (fun c => f (.inl c)) χ s := by
  have hreg : d'.region.IsRegular := d'.isRegular_region (J.isTied hP) ha' hb'
  have hreg₀ := d.isRegular_region hP ha hb
  have hσ : ContinuousOn (σ.follow id) Γ.exterior := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp σ.map.continuous).congr fun y => (σ.follow_of_mem y.2).symm
  let f : d'.region.Index → C(stdSimplex ℝ (Fin 3), P.space.W) := fun i =>
    ⟨fun q => σ.follow id (d'.region.face i q), hσ.comp_continuous (d'.region.face i).continuous
      (hreg.isProper.face_mem i)⟩
  have hfr : ∀ i, (∀ q, d'.region.face (.inr i) q = d.region.face (.inr i) q) ∧
      ∀ q, d.region.face (.inr i) q ∈ (𝓡∂ (2 + 1)).boundary P.space.W := by
    rintro (i | i)
    · exact ⟨fun q => hst.1.1 _, fun q => P.space.range_union.subset (.inl (mem_range_self _))⟩
    · exact ⟨fun q => hst.2.1 _, fun q => P.space.range_union.subset (.inr (mem_range_self _))⟩
  have hK : ∀ i l, d'.region.face i (stdSimplex.vertex l) ∈
      Γ.core ∩ P.graph.exterior ∪ (𝓡∂ (2 + 1)).boundary P.space.W := by
    rintro (c | i) l
    · have e : d'.region.face (.inl c) (stdSimplex.vertex l) =
          sheet c.1 (d'.strips.map c.1.1 (corner (d'.rises c.1) c.2 l)) :=
        congrArg (fun p => sheet c.1 (d'.strips.map c.1.1 p)) (vertex_sum_corner _ _ _)
      rw [e, hA]
      exact .inl (J.sheet_outward_mem hm c.1 _ (level_mem _))
    · exact .inr ((hfr i).1 _ ▸ (hfr i).2 _)
  refine ⟨f, fun c q => ?_, fun i => ContinuousMap.ext fun q => ?_,
    RibbonGraph.isRegular_region_follow J.support_subset σ (fun _ _ => rfl) hK hreg₀ hreg,
    fun j i => ?_⟩
  · show σ.follow id (d'.strips.face d'.rises c q) = _
    rw [hA, hρ]
    rfl
  · exact (σ.follow_eq_self (.inr ((hfr i).1 q ▸ (hfr i).2 q))).trans ((hfr i).1 q)
  · refine RibbonGraph.sum_region_follow J.support_subset σ (fun _ _ => rfl) hK hreg₀ hreg
      (fun w w' h t => (hd w' t).trans (congrArg (fun w => d.path w t) (Subtype.ext h)))
      hR.isGFusion hR.categoryDim_ne_zero ?_ ?_ fun χ χ' r r' hχ hr => ?_
    · simp only [mul_assoc]
      exact Region.IsWeight.frozen_mul _ _ (Region.IsWeight.frozen_mul _ _ fun χ χ' s s' hχ hs =>
        D.weight_congr _ _ _ R (fun c => hχ (.inl c)) fun c => hs (.inl c))
    · simp only [mul_assoc]
      exact Region.IsWeight.frozen_mul _ _
        (Region.IsWeight.frozen_mul _ _ (d'.isWeight_weight hS _))
    · have := M.finite_marks.to_subtype
      have := N.finite_marks.to_subtype
      refine congrArg₂ (· * ·) (congrArg₂ (· * ·)
        (Region.frozen_congr _ (fun i => hχ (.inr (.inr i))) fun i => hr (.inr (.inr i)))
        (Region.frozen_congr _ (fun i => hχ (.inr (.inl i))) fun i => hr (.inr (.inl i)))) ?_
      refine Eq.trans ?_ (D.weight_congr (k := k) (fun a => a.2 != a.1.2) _ _ R
        (fun c => hχ (.inl c)) fun c => hr (.inl c))
      refine (φ.weight_eq (k := k) (bijective_endOf _) hR.isGFusion R _ _ (A := d'.strips)
        (ρ := d'.rises) (χ := χ) (s := r) (fun a => by rw [hφ]; rfl) (fun c m => by rw [hφ]; rfl)
        fun c => by rw [hφ]; rfl).symm.trans ?_
      exact congrArg (fun ρ => D.weight ρ _ _ R d'.sheet χ r) hρ

end FurtherTheory.GraphHQFT

end
