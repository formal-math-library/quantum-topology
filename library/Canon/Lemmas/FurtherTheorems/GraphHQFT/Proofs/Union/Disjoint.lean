/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.Union
import Canon.Lemmas.Manifold.LocalCyclePush
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.PatternSum.Glue
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.PatternSum.Homotopy
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Union.Restriction
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Union.Weight

/-!
# The state sum of a disjoint union of coloured graphs

Coloured graphs with cut arcs are placed on complementary components of a manifold.  The exterior of
the graph that they form is the disjoint union of theirs, and its state sum is the product of the
two state sums.

## Main definitions

* `FurtherTheorems.GraphHQFT.ColouredCutGraph.Restriction`: coloured graphs on some components.
* `FurtherTheorems.GraphHQFT.ColouredCutGraph.Restriction.gluing`: the region of a disjoint union.

## Main results

* `FurtherTheorems.GraphHQFT.ColouredCutGraph.Restriction.cornerPath_eq`: the paths to the base point
  along the tracks of the colourings.
* `FurtherTheorems.GraphHQFT.ColouredCutGraph.Restriction.weight_eq_mul`: the weight of a disjoint
  union.
* `FurtherTheorems.GraphHQFT.ColouredCutGraph.Restriction.value_eq_mul`: its state sum.
-/

open Set Function CategoryTheory CategoryTheory.Limits TensorCat DefectTQFT HQFT HQFT.StateSum
open TensorCat.Grading TensorCat.Grading.GCentre CenterInduction FurtherProofs.HQFTComparison
open AlgebraicTopology
open scoped Manifold ContDiff

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {φ : FundamentalGroup.Concat X x ≃* G}

namespace ColouredCutGraph

section

variable {B : Type u} [Category.{v} B] [Preadditive B] [Linear k B] [MonoidalCategory B]
  {S : BraidedGCrossed k G B}

/-- **A coloured graph on some components** of the manifold of another one. -/
structure Restriction (P Q : ColouredCutGraph S φ) where
  /-- The part. -/
  part : P.graph.Part Q.graph
  /-- The components. -/
  place : C(P.space.W, Q.space.W)
  isRestriction : part.IsRestriction place
  contMDiff : ContMDiff (𝓡∂ (2 + 1)) (𝓡∂ (2 + 1)) ∞ place
  isPreserving : P.space.orientation.IsPreserving Q.space.orientation place
  map_eq : ∀ q h h', Q.map ⟨place q, h'⟩ = P.map ⟨q, h⟩
  /-- The isomorphisms of the colours. -/
  colouringIso : part.ColouringIso P.colouring Q.colouring

namespace Restriction

variable {P Q : ColouredCutGraph S φ} (E : P.Restriction Q)

theorem place_notMem {q : P.space.W} (h : q ∉ P.graph.support) : E.place q ∉ Q.graph.support :=
  fun h' => h (E.isRestriction.preimage_support.subset h')

/-- Paths to the base point for both graphs that agree at a point. -/
def AgreeAt (η : ∀ q, Path (P.map q) x) (ζ : ∀ q, Path (Q.map q) x) (q : P.space.W) : Prop :=
  ∀ h h', (η ⟨q, h⟩).Homotopic ((ζ ⟨E.place q, h'⟩).cast (E.map_eq q h h').symm rfl)

/-- **The paths along the tracks** from the corners of the sheets are the same if the tracks are. -/
theorem cornerPath_eq
    (hc : ∀ c s, Q.colouring.couponTrack (E.part.coupon c) s = P.colouring.couponTrack c s)
    (hs : ∀ r s, Q.colouring.strandTrack (E.part.strand r) s = P.colouring.strandTrack r s)
    (v : P.graph.Corner) (s : unitInterval) :
    Q.colouring.cornerPath (E.part.corner v) s = P.colouring.cornerPath v s := by
  rw [CutGraph.Colouring.cornerPath, CutGraph.Colouring.cornerPath, Path.trans_apply,
    Path.trans_apply]
  split_ifs
  · exact (congrArg Q.map (Subtype.ext (E.isRestriction.cornerCurve_eq v _))).trans
      (E.map_eq _ _ (E.place_notMem (P.graph.cornerCurve v _).2))
  · rcases v with ⟨c, b⟩ | ⟨r, b⟩
    exacts [hc c _, hs r _]

/-- Local fundamental cycles go to such cycles. -/
theorem isLocalCycleAt_place {A : Set P.space.W} {q : A}
    (hq : (q : P.space.W) ∈ (𝓡∂ (2 + 1)).interior P.space.W) {c : singularChain A 3}
    (hc : Manifold.IsLocalCycleAt P.space.orientation.toOrientation
      (singularChainPush 3 ⟨Subtype.val, continuous_subtype_val⟩ c) q) :
    Manifold.IsLocalCycleAt Q.space.orientation.toOrientation
      (singularChainPush 3 ⟨A.domRestrict E.place, E.place.continuous.continuousOn.domRestrict⟩ c)
      (E.place q) := by
  have hd := (E.contMDiff q.1).mdifferentiableAt (by simp)
  have := hc.push finrank_euclideanSpace_fin E.place hq
    (hd.isInteriorPoint_of_surjective_mfderiv (E.isPreserving.bijective_mfderiv q.1).2 hq) hd
    ((P.space.orientation.preservesAt_toOrientation_iff Q.space.orientation q.1).2
      (E.isPreserving q)) fun y hy => E.isRestriction.injective hy
  rwa [← singularChainPush_comp] at this

/-- **The region of a coloured graph on some components** is a part of that of the larger graph. -/
def regionPart {T U : Type} {f : T → C(stdSimplex ℝ (Fin 3), P.space.W)}
    {g : U → C(stdSimplex ℝ (Fin 3), Q.space.W)} {η : ∀ q, Path (P.map q) x}
    {ζ : ∀ q, Path (Q.map q) x} (hP : (P.region f η).IsRegular)
    (hη : ∀ i l, E.AgreeAt η ζ ((P.region f η).face i (stdSimplex.vertex l))) :
    (P.region f η).Part (Q.region g ζ) φ :=
  .ofEq (Q := P.region f η) (P := Q.region g ζ) E.place E.place.continuous.continuousOn
    E.isRestriction.injective.injOn (fun _ hq => E.isRestriction.preimage_exterior.superset hq)
    (fun q hq _ => E.isLocalCycleAt_place (hP.inner_subset ⟨q.2, hq⟩))
    (fun _ _ h => E.place_notMem h) (fun q => (E.map_eq q.1 q.2.2 (E.place_notMem q.2.2)).symm)
    fun q i l hq => (hq ▸ hη i l : E.AgreeAt η ζ q.1) _ _

variable {P' : ColouredCutGraph S φ} (E' : P'.Restriction Q)
  (h : IsCompl (range E.place) (range E'.place))

include h in
theorem mem_or_mem (q : Q.space.W) : q ∈ range E.place ∨ q ∈ range E'.place :=
  h.codisjoint.top_le trivial

include h in
/-- The coupons of a graph are those on complementary components. -/
theorem bijective_coupon : Bijective (Sum.elim E.part.coupon E'.part.coupon) := by
  have hp : ((1 / 2 : ℝ), (1 / 2 : ℝ), (0 : ℝ)) ∈ FieldTheoryResults.SurgeryHQFT.box := by
    norm_num [FieldTheoryResults.SurgeryHQFT.box]
  refine ⟨E.isRestriction.injective_coupon.sumElim E'.isRestriction.injective_coupon
    fun c c' hc => h.disjoint.ne_of_mem (mem_range_self _) (mem_range_self _)
      ((E.isRestriction.coupon_eq c _ hp).symm.trans
        ((congrFun (congrArg _ hc) _).trans (E'.isRestriction.coupon_eq c' _ hp))), fun c => ?_⟩
  rcases E.mem_or_mem E' h (Q.graph.coupon c (1 / 2, 1 / 2, 0)) with hq | hq
  · obtain ⟨c', rfl⟩ := E.isRestriction.exists_coupon c _ hp hq
    exact ⟨.inl c', rfl⟩
  · obtain ⟨c', rfl⟩ := E'.isRestriction.exists_coupon c _ hp hq
    exact ⟨.inr c', rfl⟩

include h in
/-- The triangles on the sheets of a graph are those on complementary components. -/
theorem exists_cell (y : Q.graph.Cell) :
    (∃ z, E.part.cell z = y) ∨ ∃ z, E'.part.cell z = y := by
  obtain ⟨c, b, j, l⟩ := y
  obtain ⟨c | c, rfl⟩ := (E.bijective_coupon E' h).2 c
  · exact .inl ⟨⟨c, b, j.cast (E.part.size_eq c).symm, l⟩, rfl⟩
  · exact .inr ⟨⟨c, b, j.cast (E'.part.size_eq c).symm, l⟩, rfl⟩

variable {T T₁ T₂ : Type} {f : T → C(stdSimplex ℝ (Fin 3), Q.space.W)}
  {f₁ : T₁ → C(stdSimplex ℝ (Fin 3), P.space.W)} {f₂ : T₂ → C(stdSimplex ℝ (Fin 3), P'.space.W)}
  (hf₁ : ∀ t, E.place.comp (f₁ t) ∈ range f) (hf₂ : ∀ t, E'.place.comp (f₂ t) ∈ range f)
  (hf : ∀ t, (∃ t₁, E.place.comp (f₁ t₁) = f t) ∨ ∃ t₂, E'.place.comp (f₂ t₂) = f t)
  {ζ : ∀ q, Path (Q.map q) x} {η₁ : ∀ q, Path (P.map q) x} {η₂ : ∀ q, Path (P'.map q) x}
  (hP : (P.region f₁ η₁).IsRegular) (hP' : (P'.region f₂ η₂).IsRegular)
  (hη₁ : ∀ i l, E.AgreeAt η₁ ζ ((P.region f₁ η₁).face i (stdSimplex.vertex l)))
  (hη₂ : ∀ i l, E'.AgreeAt η₂ ζ ((P'.region f₂ η₂).face i (stdSimplex.vertex l)))

/-- **The region of a disjoint union** of coloured graphs is glued from theirs. -/
def gluing : Region.Gluing (P.region f₁ η₁) (P'.region f₂ η₂) (Q.region f ζ) φ where
  left := E.regionPart hP hη₁
  right := E'.regionPart hP' hη₂
  carrier_subset q hq := by
    rcases E.mem_or_mem E' h q with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · exact .inl ⟨q, E.isRestriction.preimage_exterior.subset hq, rfl⟩
    · exact .inr ⟨q, E'.isRestriction.preimage_exterior.subset hq, rfl⟩
  Common := Empty
  first := Empty.elim
  second := Empty.elim
  injective_first := fun c => c.elim
  injective_second := fun c => c.elim
  face_eq c := c.elim
  exists_of_eq q₀ _ q₁ _ e :=
    absurd e (h.disjoint.ne_of_mem (mem_range_self q₀) (mem_range_self q₁))
  exists_left := by
    rintro (y | t) -
    · exact ⟨.inl (E.part.cell y), E.isRestriction.cellFace_eq y⟩
    · obtain ⟨t', ht⟩ := hf₁ t
      exact ⟨.inr t', fun q => congrArg (fun g => g q) ht⟩
  exists_right := by
    rintro (y | t) -
    · exact ⟨.inl (E'.part.cell y), E'.isRestriction.cellFace_eq y⟩
    · obtain ⟨t', ht⟩ := hf₂ t
      exact ⟨.inr t', fun q => congrArg (fun g => g q) ht⟩
  face_cases := by
    have hl : ∀ i : (P.region f₁ η₁).Index, i ∉ range (Empty.elim : Empty → _) := fun i ⟨c, _⟩ =>
      c.elim
    have hr : ∀ i : (P'.region f₂ η₂).Index, i ∉ range (Empty.elim : Empty → _) := fun i ⟨c, _⟩ =>
      c.elim
    rintro (y | t)
    · rcases E.exists_cell E' h y with ⟨z, rfl⟩ | ⟨z, rfl⟩
      · exact .inl ⟨.inl z, hl _, E.isRestriction.cellFace_eq z⟩
      · exact .inr ⟨.inl z, hr _, E'.isRestriction.cellFace_eq z⟩
    · obtain ⟨t', ht⟩ | ⟨t', ht⟩ := hf t
      · exact .inl ⟨.inr t', hl _, fun q => congrArg (fun g => g q) ht.symm⟩
      · exact .inr ⟨.inr t', hr _, fun q => congrArg (fun g => g q) ht.symm⟩

end Restriction

end

attribute [local instance] PivotalCategoryB.leftDualPairing summandPairing

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
  [IsAdditiveSpherical k C] {γ : Grading G C} {hγ : γ.IsGFusion k} {R : Reps k γ}
  [IsIdempotentComplete C] [∀ (g : G) (V : C), HasBiproduct (summand (R.S g) (duals (R.S g)) V)]
  {cr : ∀ (g : G) (A : γ.GCentre), Crossing γ g A}

namespace Restriction

variable {P P' Q : ColouredCutGraph (Crossing.structure' hγ.anchor cr) φ} (E : P.Restriction Q)
  (E' : P'.Restriction Q) (h : IsCompl (range E.place) (range E'.place)) (D : Q.Splits R)
  (m : Q.CutSlits R)

/-- The slits at the cut strands on some components. -/
def cutSlits : P.CutSlits R := fun r hr =>
  (m (E.part.strand r) (E.isRestriction.mem_cut_strand hr)).ofIso (E.colouringIso.iso r)

omit [IsAdditiveSpherical k C] in
theorem agreeOnSheets {J : Type*} (χ : Q.space.W → J) :
    AgreeOnSheets E.part (χ ∘ E.place) χ := fun c b _ _ hz =>
  congrArg χ (E.isRestriction.sheet_eq c b hz)

include h in
/-- **The weight of a disjoint union** is the product of the weights. -/
theorem weight_eq_mul (χ : Q.space.W → R.Label) (s : Q.space.W → ℕ) : Q.weight D m χ s =
    P.weight (E.colouringIso.splits D) (E.cutSlits m) (χ ∘ E.place) (s ∘ E.place) *
      P'.weight (E'.colouringIso.splits D) (E'.cutSlits m) (χ ∘ E'.place) (s ∘ E'.place) := by
  have hs : ∀ {P : ColouredCutGraph (Crossing.structure' hγ.anchor cr) φ} (E : P.Restriction Q)
      (κ : ∀ r, (D r).ι) r hr, E.cutSlits m r hr = E.colouringIso.slits (Q.slits D m κ) r :=
    fun E κ r hr => congrArg (SlitMap.ofIso _) (dif_pos (E.isRestriction.mem_cut_strand hr)).symm
  refine (weight_eq_sum E.colouringIso E'.colouringIso (E.bijective_coupon E' h)
    (E.agreeOnSheets χ) (E.agreeOnSheets s) (E'.agreeOnSheets χ) (E'.agreeOnSheets s) D m
    (N := Empty) Empty.elim ⟨?_, fun r => ?_⟩ (fun _ => E.cutSlits m) (fun _ => E'.cutSlits m)
    (hs E) (hs E')).trans (Fintype.sum_unique _)
  · refine Injective.sumElim (E.isRestriction.injective_whole.sumElim
      E'.isRestriction.injective_whole fun r r' e => ?_) (fun n => n.elim) fun _ n => n.elim
    have he := congrArg (fun r : {r : Q.graph.Strand // _} => r.1.1.1.1) e
    simp only [CutGraph.Part.whole, CutGraph.Part.strand, Q.graph.strand_fst,
      E.part.arc_of_notMem r.2, E'.part.arc_of_notMem r'.2] at he
    exact Sum.inl_ne_inr ((E.bijective_coupon E' h).1 (a₁ := .inl _) (a₂ := .inr _) he)
  · obtain ⟨c | c, hc⟩ := (E.bijective_coupon E' h).2 r.1.1.1.1
    · obtain ⟨r', hr⟩ := E.isRestriction.exists_whole r hc
      exact ⟨.inl (.inl r'), hr⟩
    · obtain ⟨r', hr⟩ := E'.isRestriction.exists_whole r hc
      exact ⟨.inl (.inr r'), hr⟩

variable [Nonempty R.Label] {T T₁ T₂ : Type} {f : T → C(stdSimplex ℝ (Fin 3), Q.space.W)}
  {f₁ : T₁ → C(stdSimplex ℝ (Fin 3), P.space.W)} {f₂ : T₂ → C(stdSimplex ℝ (Fin 3), P'.space.W)}
  {ζ : ∀ q, Path (Q.map q) x} {η₁ : ∀ q, Path (P.map q) x} {η₂ : ∀ q, Path (P'.map q) x}

include h in
/-- **The state sum of a disjoint union** of coloured graphs is the product of theirs. -/
theorem value_eq_mul (hc : PivotalCategoryB.categoryDim k (R.S 1) ≠ 0)
    (hf₁ : ∀ t, E.place.comp (f₁ t) ∈ range f) (hf₂ : ∀ t, E'.place.comp (f₂ t) ∈ range f)
    (hf : ∀ t, (∃ t₁, E.place.comp (f₁ t₁) = f t) ∨ ∃ t₂, E'.place.comp (f₂ t₂) = f t)
    (hP : (P.region f₁ η₁).IsRegular) (hP' : (P'.region f₂ η₂).IsRegular)
    (hQ : (Q.region f ζ).IsRegular)
    (hη₁ : ∀ i l, E.AgreeAt η₁ ζ ((P.region f₁ η₁).face i (stdSimplex.vertex l)))
    (hη₂ : ∀ i l, E'.AgreeAt η₂ ζ ((P'.region f₂ η₂).face i (stdSimplex.vertex l)))
    {Φ₁ : (P.space.W → R.Label) → (P.space.W → ℕ) → k}
    {Φ₂ : (P'.space.W → R.Label) → (P'.space.W → ℕ) → k}
    (hΦ₁ : (P.region f₁ η₁).IsWeight R Φ₁) (hΦ₂ : (P'.region f₂ η₂).IsWeight R Φ₂) :
    Q.value D m f ζ (fun χ s => Φ₁ (χ ∘ E.place) (s ∘ E.place) *
        Φ₂ (χ ∘ E'.place) (s ∘ E'.place)) =
      P.value (E.colouringIso.splits D) (E.cutSlits m) f₁ η₁ Φ₁ *
        P'.value (E'.colouringIso.splits D) (E'.cutSlits m) f₂ η₂ Φ₂ := by
  let g := E.gluing E' h hf₁ hf₂ hf hP hP' hη₁ hη₂
  have : IsEmpty g.Common := ⟨Empty.elim⟩
  have : Fintype g.Common := .ofIsEmpty
  have hl : ∀ i, ∃ j, ∀ q, (Q.region f ζ).face j q = E.place ((P.region f₁ η₁).face i q) := fun i =>
    g.exists_left i fun ⟨c, _⟩ => isEmptyElim c
  have hr : ∀ i, ∃ j, ∀ q, (Q.region f ζ).face j q = E'.place ((P'.region f₂ η₂).face i q) :=
    fun i => g.exists_right i fun ⟨c, _⟩ => isEmptyElim c
  have hΨ₁ : (P.region f₁ η₁).IsWeight R fun χ s =>
      Φ₁ χ s * P.weight (E.colouringIso.splits D) (E.cutSlits m) χ s := fun χ χ' s s' hχ hs =>
    congrArg₂ (· * ·) (hΦ₁ hχ hs) (P.isWeight_weight _ f₁ η₁ hχ hs)
  have hΨ₂ : (P'.region f₂ η₂).IsWeight R fun χ s =>
      Φ₂ χ s * P'.weight (E'.colouringIso.splits D) (E'.cutSlits m) χ s := fun χ χ' s s' hχ hs =>
    congrArg₂ (· * ·) (hΦ₂ hχ hs) (P'.isWeight_weight _ f₂ η₂ hχ hs)
  refine Eq.trans (congrArg (Region.sum _ φ R) (funext₂ fun χ s => ?_))
    (g.sum_mul_of_isEmpty hP hP' hQ hγ hc hΨ₁ hΨ₂ fun χ χ' s s' hχ hs =>
      congrArg₂ (· * ·) (hΨ₁ (fun i l => ?_) fun i => ?_) (hΨ₂ (fun i l => ?_) fun i => ?_))
  · exact (congrArg (_ * ·) (E.weight_eq_mul E' h D m χ s)).trans (mul_mul_mul_comm _ _ _ _)
  · obtain ⟨j, hj⟩ := hl i
    exact (congrArg χ (hj _)).symm.trans ((hχ j l).trans (congrArg χ' (hj _)))
  · obtain ⟨j, hj⟩ := hl i
    exact (congrArg s (hj _)).symm.trans ((hs j).trans (congrArg s' (hj _)))
  · obtain ⟨j, hj⟩ := hr i
    exact (congrArg χ (hj _)).symm.trans ((hχ j l).trans (congrArg χ' (hj _)))
  · obtain ⟨j, hj⟩ := hr i
    exact (congrArg s (hj _)).symm.trans ((hs j).trans (congrArg s' (hj _)))

end Restriction

end ColouredCutGraph

end FurtherTheorems.GraphHQFT

end
