/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Ears.Page
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Fold.Carried
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Fold.LongLoop
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Fold.RimTracks
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Fold.StripSides
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Slide.Region
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Regular

/-!
# The triangles of the pages are isotopic to those of the strips

The exterior of an upright graph in a closed manifold has triangles on the pages of its coupons.
There is an isotopy on its boundary to the triangles of the strips.

## Main definitions

* `FurtherTheory.GraphHQFT.RibbonGraph.IsUpright.pageRegion`: the exterior with its pages.

## Main results

* `FurtherTheory.GraphHQFT.RibbonGraph.IsUpright.nonempty_rimIsotopy`
-/

open Set RibbonGraphB
open HQFTExterior (arcOuter)
open FurtherTheorems.GraphHQFT (CutGraph Region IsCarriedAlong)
open FieldTheoryResults.SurgeryHQFT (box)
open DefectTQFT.TetraSystem (edgeCurve)
open FurtherTheorems.GraphHQFT (equivalence_isCarriedAlong ringWeight_edgeCurve ring_eq_ring_iff_weight
  stdFace_eq_stdFace_iff)
open scoped Manifold unitInterval

universe v'

noncomputable section

namespace FurtherTheory.GraphHQFT.RibbonGraph.IsUpright

variable {W : HQFT.Cobordism.{0} 2} {Γ : RibbonGraph W} (h : Γ.IsUpright)

theorem quarter_mem (right : Bool) (t : I) :
    quarter right t ∈ arcOuter ∧ (quarter right t).2.2 ≠ 0 := by
  obtain ⟨h₀, h₁⟩ := t.2
  rcases max_cases (0 : ℝ) (t - 1 / 2) with h | h <;>
    rcases min_cases (1 : ℝ) (200 / 9999 + 2 * t) with h' | h' <;>
    cases right <;> simp only [quarter, cond_true, cond_false, arcOuter, box, h.1, h'.1] <;>
    refine ⟨⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩, ?_⟩ <;> try norm_num <;> try linarith

theorem turn_mem (v : h.cutGraph.Corner) (t : I) : h.turn v t ∈ Γ.body ∩ Γ.exterior := by
  rw [← h.body_cutGraph, ← h.exterior_cutGraph]
  rcases v with ⟨c, b⟩ | ⟨r, b⟩
  · rw [CutGraph.body_inter_exterior]
    refine .inl (mem_iUnion.2 ⟨c, mem_image_of_mem _
      ⟨FurtherProofs.HQFTComparison.poleBox_mem b, ?_⟩⟩)
    cases b <;> simp [FieldTheoryResults.CutExterior.poleBox]
  · exact CutGraph.Halves.thick_mem_exterior r (quarter_mem b t).1

theorem turn_notMem (v : h.cutGraph.Corner) (t : I) : h.turn v t ∈ h.cutGraph.supportᶜ := by
  rcases v with p | ⟨r, b⟩
  · exact h.cutGraph.corner_mem (.inl p)
  · exact h.cutGraph.arc_notMem _ _ (quarter_mem b t).1.1 (quarter_mem b t).2

theorem continuous_turn (v : h.cutGraph.Corner) : Continuous (h.turn v) := by
  rcases v with p | ⟨r, b⟩
  · exact continuous_const
  · refine (h.cutGraph.continuousOn_arc _ _).comp_continuous ?_ fun t => (quarter_mem b t).1.1
    cases b <;> simp only [quarter, cond_true, cond_false] <;> fun_prop

/-- The way of a corner off the graph. -/
def turnPath (v : h.cutGraph.Corner) :
    Path (⟨h.cutGraph.corner v, h.cutGraph.corner_mem v⟩ : ↥h.cutGraph.supportᶜ)
      ⟨h.stripCorner v, h.turn_one v ▸ h.turn_notMem v 1⟩ where
  toFun t := ⟨h.turn v t, h.turn_notMem v t⟩
  continuous_toFun := (h.continuous_turn v).subtype_mk _
  source' := Subtype.ext (h.turn_zero v)
  target' := Subtype.ext (h.turn_one v)

theorem bijective_stripCell : Function.Bijective h.stripCell := by
  have hm : ∀ b : Bool, Function.Bijective fun m : Fin 4 =>
      ((![b, b, !b, !b] m, ![true, false, false, true] m) : Bool × Bool) := by decide
  constructor
  · rintro ⟨c, b, j, m⟩ ⟨c', b', j', m'⟩ e
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 e
    obtain ⟨h₁, h₃⟩ := Prod.ext_iff.1 h₁
    have hl := Leg.injective_tip h₁
    obtain ⟨rfl, hl⟩ := Sigma.mk.inj_iff.1 hl
    obtain ⟨rfl, hl⟩ := Sigma.mk.inj_iff.1 (eq_of_heq hl)
    obtain rfl : j = j' := Fin.cast_injective _ (eq_of_heq hl)
    obtain rfl := (hm b).1 (Prod.ext h₃ h₂)
    rfl
  · rintro ⟨⟨⟨r, e⟩, o⟩, near⟩
    obtain ⟨c, hc⟩ := h.1 r e
    obtain ⟨i, hi⟩ := List.get_of_mem hc
    obtain ⟨m, hm⟩ := (hm (!e)).2 (o, near)
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 hm
    refine ⟨⟨c, !e, i.cast (by cases e; exacts [(h.2 c).1, rfl]), m⟩,
      Prod.ext (Prod.ext ?_ h₁) h₂⟩
    exact hi

section Region

variable {X : Type v'} [TopologicalSpace X] {x : X} (g : C(↥h.cutGraph.supportᶜ, X))
  (η : ∀ q, Path (g q) x) {T : Type} (f : T → C(stdSimplex ℝ (Fin 3), W.W))

/-- **The exterior of an upright graph** with the triangles of its pages. -/
def pageRegion : Region X x where
  around := W
  carrier := h.cutGraph.exterior
  graph := h.cutGraph.support
  map := g
  path := η
  Index := h.cutGraph.Cell ⊕ T
  face := Sum.elim h.cutGraph.cellFace f

theorem rim_pageRegion [IsEmpty T] : (h.pageRegion g η f).rim = Γ.body ∩ Γ.exterior := by
  refine (iUnion_sum (s := fun i => range ((h.pageRegion g η f).face i))).trans
    ((congrArg₂ (· ∪ ·) ?_ (iUnion_of_empty _)).trans (union_empty _))
  rw [← h.body_cutGraph, ← h.exterior_cutGraph, ← CutGraph.iUnion_range_sheet]
  refine Subset.antisymm (iUnion_subset fun x => ?_) (iUnion₂_subset fun c b => ?_)
  · rintro _ ⟨q, rfl⟩
    exact mem_iUnion₂.2 ⟨x.1, x.2.1, mem_range_self _⟩
  · rintro _ ⟨z, rfl⟩
    obtain ⟨i, q, hq⟩ := FieldTheoryResults.CutExterior.exists_stdFace_eq (h.cutGraph.size_pos c) z.2
    obtain ⟨j, m, rfl⟩ := FieldTheoryResults.CutExterior.exists_cellTriangle_eq i
    exact mem_iUnion.2 ⟨⟨c, b, j, m⟩, q, congrArg (h.cutGraph.sheet c b) (Subtype.ext hq)⟩

variable {g η f} [IsEmpty T] (hW : (𝓡∂ (2 + 1)).boundary W.W = ∅)
  (hP : (h.pageRegion g η f).IsRegular)

include hW hP

/-- The edge of the thickened graph is moved so that its triangles go to those of the strips. -/
theorem exists_stripHomeomorph : ∃ e : (h.pageRegion g η f).rim ≃ₜ (h.pageRegion g η f).rim,
    ∀ y q, (e ((h.pageRegion g η f).rimFace (.inl y) q)).1 = h.stripFace y q := by
  have hΓ : ∀ c, ∃ top, Γ.legs c top ≠ [] := fun c =>
    ⟨false, List.ne_nil_of_length_pos (h.cutGraph.size_pos c)⟩
  obtain ⟨e, he⟩ := hP.exists_rimHomeomorph
    (isRegular_region rises hΓ (.const _ ()) (fun _ => .refl ()) hW).backwards
    ((Equiv.sumEmpty _ _).trans (.ofBijective _ h.bijective_stripCell)) (by
      rintro (y | t) q (y' | t') q' e
      · exact h.stripFace_eq e
      all_goals exact isEmptyElim ‹T›)
  refine ⟨e.trans (.setCongr ?_), fun y q => congrArg Subtype.val (he (.inl y) q)⟩
  exact (Region.rim_backwards _).trans ((iUnion_range_sheetFace hΓ rises).trans
    ((inter_comm _ _).trans (h.rim_pageRegion g η f).symm))

/-- **The triangles of the pages are isotopic to those of the strips** on the edge of the thickened
graph, with paths to the base point that are led along the ways of the corners. -/
theorem nonempty_rimIsotopy {η' : ∀ q, Path (g q) x}
    (hη : ∀ v, (η ⟨h.cutGraph.corner v, h.cutGraph.corner_mem v⟩).Homotopic
      (((h.turnPath v).map g.continuous).trans (η' _))) :
    Nonempty ((h.pageRegion g η f).RimIsotopy (Sum.elim h.stripFace f) η') := by
  obtain ⟨e, he⟩ := h.exists_stripHomeomorph hW hP
  let P := h.pageRegion g η f
  have hr : P.rim = Γ.body ∩ Γ.exterior := h.rim_pageRegion g η f
  have hv : ∀ y l, (P.rimFace (.inl y) (stdSimplex.vertex l)).1 =
      h.cutGraph.corner (h.cutGraph.cellVertex y l) := h.cutGraph.cellFace_vertex
  -- the ways
  have hτ : ∀ q : P.rim, ∃ p : Path q (e q), ∀ y l, q = P.rimFace (.inl y) (stdSimplex.vertex l) →
      ∀ t, (p t).1 = h.turn (h.cutGraph.cellVertex y l) t := by
    have hj : ∀ y l, ∃ p : Path (P.rimFace (.inl y) (stdSimplex.vertex l))
        (e (P.rimFace (.inl y) (stdSimplex.vertex l))),
        ∀ t, (p t).1 = h.turn (h.cutGraph.cellVertex y l) t := fun y l =>
      ⟨{  toFun := fun t => ⟨h.turn (h.cutGraph.cellVertex y l) t, hr.symm.subset (h.turn_mem _ t)⟩
          continuous_toFun := (h.continuous_turn _).subtype_mk _
          source' := Subtype.ext ((h.turn_zero _).trans (hv y l).symm)
          target' := Subtype.ext ((h.turn_one _).trans
            ((h.stripFace_vertex y l).symm.trans (he y _).symm)) }, fun _ => rfl⟩
    intro q
    by_cases hq : ∃ y l, q = P.rimFace (.inl y) (stdSimplex.vertex l)
    · obtain ⟨y, l, rfl⟩ := hq
      obtain ⟨p, hp⟩ := hj y l
      refine ⟨p, fun y' l' e t => (hp t).trans ?_⟩
      rw [h.cutGraph.corner_injective
        ((hv y l).symm.trans ((congrArg Subtype.val e).trans (hv y' l')))]
    · obtain ⟨_, hq'⟩ := q
      obtain ⟨y | t, z, rfl⟩ := mem_iUnion.1 hq'
      · have hz : Joined (P.rimFace (.inl y) z) (P.rimFace (.inl y) (stdSimplex.vertex 0)) :=
          ⟨(PathConnectedSpace.somePath z _).map (P.rimFace (.inl y)).continuous⟩
        exact ⟨(hz.trans (.trans ⟨(hj y 0).choose⟩ (hz.symm.map e.continuous))).somePath,
          fun y l e => (hq ⟨y, l, e⟩).elim⟩
      · exact (IsEmpty.false t).elim
  choose τ hτ using hτ
  -- the sides
  let C (y : h.cutGraph.Cell) (l l' : Fin 3) : Prop :=
    IsCarriedAlong (h := ⟨e, e.continuous⟩) τ ((edgeCurve l l').map (P.rimFace (.inl y)).continuous)
  have hC : ∀ {y l l'}, h.IsTurned y l l' → C y l l' := by
    rintro y l l' ⟨D, hD, hs, hD₁, hD₂⟩
    have hτ' : ∀ l t, (τ (P.rimFace (.inl y) (stdSimplex.vertex l)) t).1 = h.turn _ t :=
      fun l => hτ _ y l rfl
    refine .of_isSimplyConnected (i := fun q : P.rim => q.1) Topology.IsEmbedding.subtypeVal
      (hD.trans (hr.symm.subset.trans Subtype.range_coe.superset)) hs
      (fun t => ⟨(hD₁ t).1, ?_⟩) fun t => ⟨?_, ?_⟩
    · exact (he y (edgeCurve l l' t)).symm ▸ (hD₁ t).2
    · exact (hτ' l t).symm ▸ (hD₂ t).1
    · exact (hτ' l' t).symm ▸ (hD₂ t).2
  have hC : ∀ y l l', C y l l' := h.side_induction
    (fun y => equivalence_isCarriedAlong (P.rimFace (.inl y)))
    (fun hm h₁ h₂ H => H.congr fun t => Subtype.ext (congrArg (h.cutGraph.sheet _ _)
      (stdFace_eq_stdFace_iff.2 (ring_eq_ring_iff_weight.2
        ⟨ringWeight_edgeCurve h₁ h₂ t, fun e => absurd e hm⟩)).symm))
    (fun hj H => H.congr fun t => e.injective (Subtype.ext ((he _ _).trans
      ((h.stripFace_next _ _ hj t).trans (he _ _).symm)))) hC
  refine hP.nonempty_rimIsotopy ?_ e ?_ τ ?_ ?_
  · have key : ∀ S : Set W.W, S = h.cutGraph.body ∩ h.cutGraph.exterior → ∀ q : S,
        Nontrivial (FundamentalGroup S q) := by
      rintro _ rfl
      exact h.cutGraph.nontrivial_fundamentalGroup rfl
    exact key _ (hr.trans (congrArg₂ (· ∩ ·) h.body_cutGraph h.exterior_cutGraph).symm)
  · rintro (y | t) q
    · exact (he y q).symm
    · exact isEmptyElim t
  · rintro (y | t) l l'
    · exact ⟨_, ⟨_, rfl⟩, hC y l l'⟩
    · exact isEmptyElim t
  · rintro (y | t) l
    · have key : ∀ v (q₀ q₁ : ↥h.cutGraph.supportᶜ), q₀.1 = h.cutGraph.corner v →
          q₁.1 = h.stripCorner v → ∃ p : Path q₀ q₁, (∀ t, (p t).1 = h.turn v t) ∧
            (η q₀).Homotopic ((p.map g.continuous).trans (η' q₁)) := by
        rintro v ⟨_, _⟩ ⟨_, _⟩ rfl rfl
        exact ⟨h.turnPath v, fun _ => rfl, hη v⟩
      have h₀ := h.cutGraph.cellFace_vertex y l
      have h₁ := h.stripFace_vertex y l
      have n₀ : h.cutGraph.cellFace y (stdSimplex.vertex l) ∈ h.cutGraph.supportᶜ :=
        h₀ ▸ h.cutGraph.corner_mem _
      have n₁ : h.stripFace y (stdSimplex.vertex l) ∈ h.cutGraph.supportᶜ :=
        h₁.trans (h.turn_one _).symm ▸ h.turn_notMem _ 1
      obtain ⟨p, hp, hp'⟩ := key _ ⟨_, n₀⟩ ⟨_, n₁⟩ h₀ h₁
      exact ⟨n₀, n₁, p, fun t => (hτ _ y l rfl t).trans (hp t).symm, hp'⟩
    · exact isEmptyElim t

end Region

end FurtherTheory.GraphHQFT.RibbonGraph.IsUpright

end
