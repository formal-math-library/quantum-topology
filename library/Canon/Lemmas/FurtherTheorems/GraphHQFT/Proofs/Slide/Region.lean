/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Cut.Rim
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Matrix.GraphWeight
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Slide.Isotopy
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Slide.Sheets

/-!
# The state sum of a cut graph does not see how its arcs are run through

The triangles on the sheets of a coloured graph with cut arcs are replaced by those over other
halves of the arcs on the same lines.  The corners of the triangles move along the arcs, and the
paths to the base point there are led along.  The state sum of the exterior stays the same.

## Main definitions

* `FurtherTheorems.GraphHQFT.CutGraph.Halves.corner`: the corners of the triangles over other halves.
* `FurtherTheorems.GraphHQFT.CutGraph.Halves.way`: the ways to them from the old corners.

## Main results

* `FurtherTheorems.GraphHQFT.ColouredCutGraph.sum_halves`: the state sums.
-/

open Function Set CategoryTheory MonoidalCategory TensorCat HQFT HQFT.StateSum DefectTQFT
  TensorCat.Grading TensorCat.Grading.GCentre CenterInduction
open FieldTheoryResults.DeltaSurface
open HQFTExterior (arcOuter)
open FieldTheoryResults.SurgeryHQFT (box)
open FieldTheoryResults.CutExterior (endBox)
open FurtherProofs.HQFTComparison (boxMix poleBox_mem)
open scoped unitInterval Manifold

universe w w' v' v u

noncomputable section

namespace FurtherTheorems.GraphHQFT

namespace CutGraph.Halves

variable {W : HQFT.Cobordism.{0} 2} {Γ : CutGraph W} (H : Γ.Halves)

theorem endPlace_mem_arcOuter (r : Γ.Strand) (b : Bool) : Γ.endPlace r b ∈ arcOuter :=
  ⟨Γ.endPlace_mem r b, by cases b <;> simp [endPlace, endBox]⟩

/-- The place in the box of a strand to which an end of its slit moves. -/
def endPlace (r : Γ.Strand) (b : Bool) : ℝ × ℝ × ℝ :=
  atHeight ⟨_, endPlace_mem_arcOuter r b⟩ (H.height r ⟨_, endPlace_mem_arcOuter r b⟩)

/-- **A corner of the triangles** over other halves of the arcs. -/
def corner : Γ.Corner → W.W :=
  Sum.elim (fun p => Γ.corner (.inl p)) fun p => Γ.thick p.1 (H.endPlace p.1 p.2)

theorem endPlace_mem (r : Γ.Strand) (b : Bool) : H.endPlace r b ∈ box :=
  (atHeight _ _).2.1

theorem mix_notMem (r : Γ.Strand) (b : Bool) (t : I) :
    Γ.arc r.1.1 r.1.2 (boxMix (Γ.endPlace r b) (H.endPlace r b) t) ∈
      Γ.supportᶜ :=
  Γ.arcMix_notMem _ _ (Γ.endPlace_mem r b) (H.endPlace_mem r b)
    (by cases b <;> norm_num [endPlace, CutGraph.endPlace, atHeight, endBox]) t

theorem corner_mem : ∀ v, H.corner v ∈ Γ.supportᶜ
  | .inl p => Γ.corner_mem (.inl p)
  | .inr (r, b) => show Γ.arc r.1.1 r.1.2 (H.endPlace r b) ∈ _ by
      simpa [boxMix] using H.mix_notMem r b 1

/-- **The way from an old corner to a new one.** -/
def way : ∀ v, Path (⟨Γ.corner v, Γ.corner_mem v⟩ : ↥Γ.supportᶜ) ⟨H.corner v, H.corner_mem v⟩
  | .inl p => (Path.refl (⟨Γ.corner (.inl p), Γ.corner_mem _⟩ : ↥Γ.supportᶜ)).cast rfl rfl
  | .inr p => (Γ.boxSegment (Γ.continuousOn_arc p.1.1.1 p.1.1.2) (Γ.endPlace_mem p.1 p.2)
      (H.endPlace_mem p.1 p.2) (H.mix_notMem p.1 p.2)).cast (Subtype.ext rfl) (Subtype.ext rfl)

/-- The long sides of the strands are on the boundary of the exterior. -/
theorem thick_mem_exterior (r : Γ.Strand) {p : ℝ × ℝ × ℝ} (hp : p ∈ arcOuter) :
    Γ.thick r p ∈ Γ.body ∩ Γ.exterior := by
  rw [body_inter_exterior]
  exact .inr (mem_iUnion₂.2 ⟨_, _, mem_image_of_mem _ hp⟩)

/-- What else is on the body is on the coupons. -/
theorem body_inter_exterior_subset :
    Γ.body ∩ Γ.exterior ⊆ (⋃ r, Γ.thick r '' arcOuter) ∪ ⋃ c, Γ.coupon c '' box := by
  rw [body_inter_exterior]
  refine union_subset (iUnion_subset fun c => ?_) (iUnion₂_subset fun a e => ?_)
  · exact (image_mono fun p hp => hp.1).trans ((subset_iUnion (fun c => Γ.coupon c '' box) c).trans
      subset_union_right)
  · rw [← Γ.thick_strand]
    exact (subset_iUnion (fun r => Γ.thick r '' arcOuter) _).trans subset_union_left

section Motion

variable {B : Set W.W} (hB : ∀ r, ∀ p ∈ arcOuter, Γ.thick r p ∈ B)
  (hB' : B ⊆ (⋃ r, Γ.thick r '' arcOuter) ∪
    ((⋃ c, Γ.coupon c '' box) ∪ (𝓡∂ (2 + 1)).boundary W.W))

/-- The corners run along the ways. -/
theorem motion_corner (v : Γ.Corner) {y : B} (hy : (y : W.W) = Γ.corner v) (t : I) :
    (H.motion hB hB' (t, y) : W.W) = H.way v t := by
  rcases v with ⟨c, b⟩ | ⟨r, b⟩
  · rw [H.motion_eq_self hB hB' t (.inl (mem_iUnion.2 ⟨c, _, poleBox_mem b,
      hy.symm⟩)), hy]
    rfl
  · obtain rfl : y = tube hB (r, ⟨_, endPlace_mem_arcOuter r b⟩) := Subtype.ext hy
    refine (H.motion_thick hB hB' t r _).trans (congrArg (Γ.thick r) ?_)
    show _ = boxMix (Γ.endPlace r b) (H.endPlace r b) t
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
      simp only [atHeight, mixHeight, outerHeight, boxMix, endPlace, Prod.fst_add, Prod.snd_add,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;> ring

end Motion

/-- **The corners of the triangles over other halves.** -/
theorem cellFace_vertex (x : Γ.Cell) (l : Fin 3) :
    H.cellFace x (stdSimplex.vertex l) = H.corner (Γ.cellVertex x l) := by
  have hB : ∀ r, ∀ p ∈ arcOuter, Γ.thick r p ∈ Γ.body ∩ Γ.exterior :=
    fun r _ => thick_mem_exterior r
  have hB' : Γ.body ∩ Γ.exterior ⊆ (⋃ r, Γ.thick r '' arcOuter) ∪
      ((⋃ c, Γ.coupon c '' box) ∪ (𝓡∂ (2 + 1)).boundary W.W) :=
    body_inter_exterior_subset.trans (union_subset_union_right _ subset_union_left)
  have hm : Γ.cellFace x (stdSimplex.vertex l) ∈ Γ.body ∩ Γ.exterior := by
    rw [← iUnion_range_sheet]
    exact mem_iUnion₂.2 ⟨x.1, x.2.1, mem_range_self _⟩
  refine (H.motion_sheet hB hB' x.1 x.2.1 _ (y := ⟨_, hm⟩) rfl).symm.trans ?_
  rw [H.motion_corner hB hB' _ (Γ.cellFace_vertex x l), Path.target]

end CutGraph.Halves

namespace ColouredCutGraph

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
  [IsAdditiveSpherical k C] [IsIdempotentComplete C] {γ : Grading G C} {hγ : γ.IsGFusion k}
  {cr : ∀ (g : G) (A : γ.GCentre), Crossing γ g A}
  {φ : FundamentalGroup.Concat X x ≃* G}
  (P : ColouredCutGraph (Crossing.structure' hγ.anchor cr) φ) (H : P.graph.Halves)
  {T : Type} {f : T → C(stdSimplex ℝ (Fin 3), P.space.W)}
  (hf : ∀ t q, f t q ∈ (𝓡∂ (2 + 1)).boundary P.space.W) {η η' : ∀ q, Path (P.map q) x}
  (hη : ∀ v, (η ⟨_, P.graph.corner_mem v⟩).Homotopic
    (((H.way v).map P.map.continuous).trans (η' ⟨_, H.corner_mem v⟩)))

omit [IsAdditiveSpherical k C] in
/-- The triangles on the sheets cover the boundary of the exterior on the body. -/
theorem rim_region : (P.region f η).rim = (P.graph.body ∩ P.graph.exterior) ∪ ⋃ t, range (f t) := by
  refine (iUnion_sum (s := fun i => range ((P.region f η).face i))).trans
    (congrArg (· ∪ _) ?_)
  rw [← CutGraph.iUnion_range_sheet]
  refine Subset.antisymm (iUnion_subset fun x => ?_) (iUnion₂_subset fun c b => ?_)
  · rintro _ ⟨q, rfl⟩
    exact mem_iUnion₂.2 ⟨x.1, x.2.1, mem_range_self _⟩
  · rintro _ ⟨z, rfl⟩
    obtain ⟨i, q, hq⟩ := FieldTheoryResults.CutExterior.exists_stdFace_eq (P.graph.size_pos c) z.2
    obtain ⟨j, m, rfl⟩ := FieldTheoryResults.CutExterior.exists_cellTriangle_eq i
    exact mem_iUnion.2 ⟨⟨c, b, j, m⟩, q, congrArg (P.graph.sheet c b) (Subtype.ext hq)⟩

include hf hη in
omit [IsAdditiveSpherical k C] in
/-- The triangles on the sheets move to those over the other halves. -/
theorem nonempty_rimIsotopy (hv : ∀ t l, f t (stdSimplex.vertex l) ∉ P.graph.support)
    (hη' : ∀ t l, (η ⟨_, hv t l⟩).Homotopic (η' ⟨_, hv t l⟩)) :
    Nonempty ((P.region f η).RimIsotopy (Sum.elim H.cellFace f) η') := by
  have hB : ∀ r, ∀ p ∈ arcOuter, P.graph.thick r p ∈ (P.region f η).rim := fun r _ hp => by
    rw [rim_region]
    exact .inl (CutGraph.Halves.thick_mem_exterior r hp)
  have hB' : (P.region f η).rim ⊆ (⋃ r, P.graph.thick r '' arcOuter) ∪
      ((⋃ c, P.graph.coupon c '' box) ∪ (𝓡∂ (2 + 1)).boundary P.space.W) := by
    refine P.rim_region.trans_subset ((union_subset_union
      CutGraph.Halves.body_inter_exterior_subset (iUnion_subset fun t => ?_)).trans
        (union_assoc _ _ _).subset)
    rintro _ ⟨q, rfl⟩
    exact hf t q
  exact ⟨{
    map := H.motion hB hB'
    map_zero := H.motion_zero hB hB'
    bijective := H.bijective_motion hB hB'
    face_eq := by
      rintro (x | t) q
      · exact (H.motion_sheet hB hB' x.1 x.2.1 _ rfl).symm
      · exact congrArg Subtype.val
          (H.motion_eq_self hB hB' 1 (y := (P.region f η).rimFace (.inr t) q) (.inr (hf t q))).symm
    exists_way := by
      refine fun i l => Region.RimIsotopy.exists_way_of_eq ?_
      obtain x | t := i
      · have key : ∀ (v : P.graph.Corner) (a b : P.space.W) (_ : a = P.graph.corner v)
            (_ : b = H.corner v), ∃ (h : a ∉ P.graph.support) (h' : b ∉ P.graph.support)
              (p : Path (⟨a, h⟩ : ↥P.graph.supportᶜ) ⟨b, h'⟩),
                (∀ t, (p t : P.space.W) = H.way v t) ∧
                  (η ⟨a, h⟩).Homotopic ((p.map P.map.continuous).trans (η' ⟨b, h'⟩)) := by
          rintro v _ _ rfl rfl
          exact ⟨_, _, H.way v, fun _ => rfl, hη v⟩
        obtain ⟨h, h', p, hp, e⟩ := key _ _ _ (P.graph.cellFace_vertex x l) (H.cellFace_vertex x l)
        exact ⟨h, h', p, fun t => (hp t).trans
          (H.motion_corner hB hB' _ (P.graph.cellFace_vertex x l) t).symm, e⟩
      · exact ⟨hv t l, hv t l, Path.refl _, fun s => congrArg Subtype.val (H.motion_eq_self hB hB' s
          (y := (P.region f η).rimFace (.inr t) (stdSimplex.vertex l)) (.inr (hf t _))).symm,
          (hη' t l).trans (Path.Homotopic.refl_trans _).symm⟩ }⟩

variable {R : Reps k γ} [Nonempty R.Label] {Ψ Ψ' : (P.space.W → R.Label) → (P.space.W → ℕ) → k}

include hf hη in
/-- **The state sum of the exterior with the triangles over other halves of the arcs.** -/
theorem sum_halves (hP : (P.region f η).IsRegular)
    (hc : PivotalCategoryB.categoryDim k (R.S 1) ≠ 0)
    (hη' : ∀ t l, (η ⟨_, hP.vertex_notMem (.inr t) l⟩).Homotopic
      (η' ⟨_, hP.vertex_notMem (.inr t) l⟩))
    (hw : (P.region f η).IsWeight R Ψ)
    (hw' : ((P.region f η).withFaces (Sum.elim H.cellFace f) η').IsWeight R Ψ')
    (hΨ : ∀ ⦃χ χ' s s'⦄,
      (∀ x m, χ (P.graph.cellFace x (sideMiddlePoint m)) = χ' (H.cellFace x (sideMiddlePoint m))) →
        (∀ t m, χ (f t (sideMiddlePoint m)) = χ' (f t (sideMiddlePoint m))) →
        (∀ x, s (P.graph.cellMiddle x) = s' (H.cellFace x stdSimplex.barycenter)) →
        (∀ t, s (f t stdSimplex.barycenter) = s' (f t stdSimplex.barycenter)) → Ψ χ s = Ψ' χ' s') :
    ((P.region f η).withFaces (Sum.elim H.cellFace f) η').sum φ R Ψ' =
      (P.region f η).sum φ R Ψ :=
  (P.nonempty_rimIsotopy H hf hη (fun t l => hP.vertex_notMem (.inr t) l) hη').some.sum_eq
    (fun _ _ _ _ h h' => hΨ (fun x => h (.inl x)) (fun t => h (.inr t)) (fun x => h' (.inl x))
      fun t => h' (.inr t)) hP hγ hc hw hw'

end ColouredCutGraph

end FurtherTheorems.GraphHQFT

end
