/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.EmptyCobordism
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.PatternSum.Whole
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Seam.Tracks
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Seam.Value
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Values.EmptyGraph

/-!
# Graphs on the same lines

A coloured graph with cut arcs is embedded onto another one.  So both have the same coupons, and
their arcs run on the same lines, at other speeds.  Then the state sums of their exteriors are
equal.  For this the larger graph is glued from the smaller one and a graph without points.

## Main definitions

* `FurtherTheorems.GraphHQFT.CutGraph.Embedding.IsWhole`: embeddings onto a graph.

## Main results

* `FurtherTheorems.GraphHQFT.ColouredCutGraph.value_eq`: the state sums are equal.
-/

open Function Set CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat HQFT HQFT.StateSum
open DefectTQFT TensorCat.Grading TensorCat.Grading.GCentre CenterInduction
open CategoryTheory.PivotalCategoryB FieldTheoryResults.DeltaSurface
open scoped Manifold

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT

namespace CutGraph.Embedding

variable {V W E : HQFT.Cobordism.{0} 2} {Γ : CutGraph V} {Δ : CutGraph W}

/-- **An embedding onto a graph**: the manifolds and the coupons are the same, and an arc is cut in
both graphs or in none. -/
structure IsWhole (F : Γ.Embedding Δ) : Prop where
  surjective_map : Surjective F.map
  bijective_coupon : Bijective F.coupon
  mem_cut : ∀ a ∈ Γ.cut, ∀ e, F.arc a e ∈ Δ.cut

variable (E Δ) in
/-- A graph without points is embedded in every graph. -/
def ofIsEmpty [IsEmpty E.W] : (CutGraph.empty E).Embedding Δ where
  coupon := Fin.elim0
  size_eq c := c.elim0
  notMem_cut a := a.1.elim0
  perm_eq a := a.1.elim0
  map := ⟨isEmptyElim, continuous_iff_continuousAt.2 isEmptyElim⟩
  injective_map v := isEmptyElim v
  isLocalCycleAt v := isEmptyElim v
  map_coupon c := c.elim0
  exists_map_arc a := a.1.elim0
  map_tile a := a.1.elim0

namespace IsWhole

variable {F : Γ.Embedding Δ} (h : F.IsWhole)

include h

/-- The larger graph is glued from the embedded one and a graph without points. -/
theorem isGlued [IsEmpty E.W] : F.IsGlued (ofIsEmpty E Δ) where
  bijective_coupon := ⟨h.bijective_coupon.1.sumElim (fun c => c.elim0) fun _ c => c.elim0,
    fun c => (h.bijective_coupon.2 c).elim fun c' hc => ⟨.inl c', hc⟩⟩
  range_union := by rw [h.surjective_map.range_eq, univ_union]
  mem_boundary _ v := isEmptyElim v
  goesOn a ha e he := (he (h.mem_cut a ha e)).elim
  goesOn' a := a.1.elim0

theorem surjective_arc (e : Bool) : Surjective (F.arc · e) := fun b => by
  have hF : ∀ b, ∃ a, F.slot a = b := fun ⟨c, i⟩ => by
    obtain ⟨c, rfl⟩ := h.bijective_coupon.2 c
    exact ⟨⟨c, i.cast (F.size_eq c).symm⟩, rfl⟩
  cases e
  · exact hF b
  · obtain ⟨a, ha⟩ := hF (Δ.perm b)
    refine ⟨Γ.perm.symm a, ?_⟩
    show Δ.perm.symm (F.slot (Γ.perm (Γ.perm.symm a))) = b
    rw [Γ.perm.apply_symm_apply, ha, Δ.perm.symm_apply_apply]

theorem surjective_strand : Surjective F.strand := fun r => by
  obtain ⟨a, ha : F.arc a r.1.2 = r.1.1⟩ := h.surjective_arc r.1.2 r.1.1
  exact ⟨Γ.strand a r.1.2, by rw [F.strand_strand, ha, Δ.strand_val]⟩

theorem surjective_corner : Surjective F.corner :=
  Sum.map_surjective.2 ⟨h.bijective_coupon.2.prodMap surjective_id,
    h.surjective_strand.prodMap surjective_id⟩

theorem mem_cut_strand {r : Γ.Strand} (hr : r.1.1 ∈ Γ.cut) : (F.strand r).1.1 ∈ Δ.cut := by
  rw [Part.strand, Δ.strand_fst]
  exact h.mem_cut _ hr _

theorem bijective_whole : Bijective F.whole := by
  constructor
  · intro r r' hr
    have key : ∀ r, (F.whole r).1.1.1 = F.slot r.1.1.1 := fun r =>
      (Δ.strand_fst _ _).trans (F.arc_of_notMem r.2 _)
    have ha := F.injective_slot h.bijective_coupon.1 ((key r).symm.trans (hr ▸ key r'))
    have hb : ∀ r : {r : Γ.Strand // r.1.1 ∉ Γ.cut}, r.1.1.2 = false := fun r =>
      Bool.eq_false_iff.2 fun h => r.2 (r.1.2 h)
    exact Subtype.ext (Subtype.ext (Prod.ext ha ((hb r).trans (hb r').symm)))
  · rintro ⟨r, hr⟩
    obtain ⟨r, rfl⟩ := h.surjective_strand r
    exact ⟨⟨r, fun hr' => hr (h.mem_cut_strand hr')⟩, rfl⟩

end IsWhole

end CutGraph.Embedding

attribute [local instance] leftDualPairing summandPairing

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
  [IsAdditiveSpherical k C] {γ : Grading G C} {hγ : γ.IsGFusion k} {R : Reps k γ}
  [IsIdempotentComplete C] [∀ (g : G) (V : C), HasBiproduct (summand (R.S g) (duals (R.S g)) V)]
  {cr : ∀ (g : G) (A : γ.GCentre), Crossing γ g A} {φ : FundamentalGroup.Concat X x ≃* G}
  {Q P : ColouredCutGraph (Crossing.structure' hγ.anchor cr) φ}
  {F : Q.graph.Embedding P.graph} (hF : F.IsWhole)
  (E : F.toPart.ColouringIso Q.colouring P.colouring) {D : P.Splits R} {m : P.CutSlits R}
  {m' : Q.CutSlits R} (hm : ∀ r hr h, m' r hr = (m (F.strand r) h).ofIso (E.iso r))

namespace ColouredCutGraph

include hF hm in
/-- The weights of graphs on the same lines. -/
theorem weight_eq {χ' : Q.space.W → R.Label} {χ : P.space.W → R.Label} {s' : Q.space.W → ℕ}
    {s : P.space.W → ℕ} (hχ : AgreeOnSheets F.toPart χ' χ) (hs : AgreeOnSheets F.toPart s' s) :
    P.weight D m χ s = Q.weight (E.splits D) m' χ' s' := by
  obtain ⟨Z, hZ⟩ := FurtherTheory.GraphHQFT.exists_isEmpty_xCobordism x
  let P₂ := ofXCobordism (Crossing.structure' hγ.anchor cr) φ Z
  let F₂ : P₂.graph.Embedding P.graph := .ofIsEmpty Z.toCobordism P.graph
  let E₂ : F₂.toPart.ColouringIso P₂.colouring P.colouring :=
    { iso := fun r => r.1.1.1.elim0
      degree_eq := fun r => r.1.1.1.elim0
      inElem_eq := fun c => c.elim0
      outElem_eq := fun c => c.elim0
      hom_heq := fun c => c.elim0 }
  refine (weight_eq_sum E E₂ (hF.isGlued (E := Z.toCobordism)).bijective_coupon hχ hs
    (χ₂ := fun z => hZ.elim z) (s₂ := fun z => hZ.elim z) (fun c => c.elim0) (fun c => c.elim0)
    D m (N := Empty) (fun n => n.elim) ?_ (fun _ => m') (fun _ r => r.1.1.1.elim0) ?_
    fun _ r => r.1.1.1.elim0).trans ?_
  · refine ⟨(hF.bijective_whole.1.sumElim (fun r => r.1.1.1.1.elim0)
      fun _ r => r.1.1.1.1.elim0).sumElim (fun n => n.elim) fun _ n => n.elim, fun r => ?_⟩
    obtain ⟨r, rfl⟩ := hF.bijective_whole.2 r
    exact ⟨.inl (.inl r), rfl⟩
  · exact fun κ r hr => (hm r hr (hF.mem_cut_strand hr)).trans
      (congrArg (SlitMap.ofIso _) (dif_pos _).symm)
  · exact (Fintype.sum_unique _).trans
      ((congrArg (_ * ·) (weight_ofXCobordism Z _ _ _ _)).trans (mul_one _))

variable {T : Type} {f : T → C(stdSimplex ℝ (Fin 3), Q.space.W)} {η : ∀ q, Path (Q.map q) x}
  {η' : ∀ q, Path (P.map q) x} {hs : ∀ v ∉ Q.graph.support, F.map v ∉ P.graph.support}
  {hg : ∀ v, P.map (F.offMap hs v) = Q.map v} (hu : F.TracksAgree hs hg Q.colouring P.colouring)
  (hQ : (Q.region f η).IsRegular) (hP : (P.region (fun t => F.map.comp (f t)) η').IsRegular)
  (hf : ∀ t q, F.map.comp (f t) q ∈ (𝓡∂ (2 + 1)).boundary P.space.W)
  (hη : ∀ v, (η ⟨_, Q.graph.corner_mem v⟩).Homotopic (Q.colouring.cornerPath v))
  (hη' : ∀ v, (η' ⟨_, P.graph.corner_mem v⟩).Homotopic (P.colouring.cornerPath v))
  (hη'' : ∀ v : ↥Q.graph.supportᶜ, (∃ t l, f t (stdSimplex.vertex l) = v) →
    (η' (F.offMap hs v)).Homotopic ((η v).cast (hg v) rfl))
  [Nonempty R.Label] (hc : categoryDim k (R.S 1) ≠ 0)

include hF hm hu hQ hP hf hη hη' hη'' hc in
/-- **Graphs on the same lines have the same state sums.** -/
theorem value_eq {Φ : (Q.space.W → R.Label) → (Q.space.W → ℕ) → k} (hΦ : SeesOnly f Φ) :
    P.value D m (fun t => F.map.comp (f t)) η' (fun χ s => Φ (χ ∘ F.map) (s ∘ F.map)) =
      Q.value (E.splits D) m' f η Φ := by
  obtain ⟨Z, hZ⟩ := FurtherTheory.GraphHQFT.exists_isEmpty_xCobordism x
  have g := hF.isGlued (E := Z.toCobordism)
  obtain ⟨H, hH⟩ : ∃ H : P.graph.Halves, F.IsOver H := ⟨_, g.isOver⟩
  -- the paths to the base point on the larger graph
  have hex : ∀ w, ∃ p : Path (P.map w) x, ∀ v (h : F.offMap hs v = w),
      p = (η v).cast ((congrArg P.map h).symm.trans (hg v)) rfl := fun w => by
    obtain ⟨v, hv⟩ := hF.surjective_map w
    refine ⟨(η ⟨v, fun h => w.2 (hv ▸ g.map_mem_support_iff.2 h)⟩).cast
      ((congrArg P.map (Subtype.ext hv)).symm.trans (hg _)) rfl, fun ⟨v', _⟩ h => ?_⟩
    obtain rfl : v' = v := F.injective_map ((congrArg Subtype.val h).trans hv.symm)
    rfl
  choose ζ hζ using hex
  have hcorner : ∀ v, (η' ⟨_, P.graph.corner_mem v⟩).Homotopic
      (((H.way v).map P.map.continuous).trans (ζ ⟨_, H.corner_mem v⟩)) := fun v => by
    obtain ⟨v, rfl⟩ := hF.surjective_corner v
    refine (hη' _).trans ((hu.cornerPath_homotopic hH v).trans
      ((Path.Homotopic.refl _).hcomp ?_))
    rw [hζ ⟨_, H.corner_mem (F.corner v)⟩ ⟨_, Q.graph.corner_mem v⟩
      (Subtype.ext (hH.corner_corner v).symm)]
    exact ((hη v).pathCast _ _).symm
  have houter : ∀ t l, (η' ⟨_, hP.vertex_notMem (.inr t) l⟩).Homotopic
      (ζ ⟨_, hP.vertex_notMem (.inr t) l⟩) := fun t l => by
    have key := hη'' ⟨f t (stdSimplex.vertex l), hQ.vertex_notMem (.inr t) l⟩ ⟨t, l, rfl⟩
    rw [← hζ _ _ rfl] at key
    exact key
  have hwP : (P.region (fun t => F.map.comp (f t)) η').IsWeight R fun χ s =>
      Φ (χ ∘ F.map) (s ∘ F.map) * P.weight D m χ s := fun χ χ' s s' hχ hs =>
    congrArg₂ (· * ·) (hΦ (fun t => hχ (.inr t)) fun t => hs (.inr t))
      (P.isWeight_weight m _ η' hχ hs)
  have hwQ : (Q.region f η).IsWeight R fun χ s => Φ χ s * Q.weight (E.splits D) m' χ s :=
    fun χ χ' s s' hχ hs => congrArg₂ (· * ·) (hΦ (fun t => hχ (.inr t)) fun t => hs (.inr t))
      (Q.isWeight_weight m' f η hχ hs)
  let p := F.regionPart (f := f) (η := η) (f' := fun t => F.map.comp (f t)) (η' := η')
    (face := Sum.elim H.cellFace fun t => F.map.comp (f t)) (η'' := ζ)
    (image_subset_iff.1 g.image_exterior_subset) hs
    (fun v w e => (congrArg P.map (Subtype.ext e)).trans (hg v)) hQ.inner_subset fun v w e => by
      rw [hζ w v (Subtype.ext e.symm)]
      rfl
  have hp : p.IsWhole := by
    refine ⟨fun w hw => ?_, ?_, ?_⟩
    · obtain h | ⟨v, -⟩ := g.exterior_eq.subset hw
      exacts [h, isEmptyElim v]
    · rintro (y | t)
      exacts [⟨.inl (F.cell y), hH.cellFace_cell y⟩, ⟨.inr t, fun _ => rfl⟩]
    · rintro (y | t)
      · obtain ⟨y | y, rfl⟩ := (F.bijective_cell g.bijective_coupon).2 y
        exacts [⟨.inl y, hH.cellFace_cell y⟩, y.1.elim0]
      · exact ⟨.inr t, fun _ => rfl⟩
  have key := hp.sum_eq hQ
    ((P.nonempty_rimIsotopy H hf hcorner _ houter).some.isRegular hP) hγ hc hwQ
  refine (P.sum_move H hf hcorner hP hc houter hwP).symm.trans (Eq.trans ?_ key)
  refine congrArg (Region.sum _ φ R) (funext₂ fun χ s => congrArg₂ (· * ·) ?_ ?_)
  · exact hΦ (fun t l => congrArg χ (H.move_of_mem_boundary (hf t _)))
      fun t => congrArg s (H.move_of_mem_boundary (hf t _))
  · exact weight_eq hF E hm (Gluing.agreeOnSheets_move hH χ)
      (Gluing.agreeOnSheets_move hH s)

end ColouredCutGraph

end FurtherTheorems.GraphHQFT

end
