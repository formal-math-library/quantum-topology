/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Plexus.SixJ
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Matched
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.RegularRegion

/-!
# States at the incoming marked points

The sheets at the incoming end of an arc have the labels of the sides of the tile there.  So the
weight of the graph is zero if a state at an incoming marked point is beyond the rank in the frame.

## Main results

* `FurtherTheory.GraphHQFT.ColouredCobordism.Choice.weight_eq_zero`: the weight is zero for a state
  beyond the rank.
-/

open Set CategoryTheory MonoidalCategory TensorCat DefectTQFT HQFT HQFT.StateSum RibbonGraphB
open FurtherTheorems.GraphHQFT (unitTile)
open FieldTheoryResults.CutOpen (edge_mem)
open FieldTheoryResults.DeltaSurface (sideMiddlePoint sideMiddlePoint_apply)

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT.ColouredCobordism.Choice

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] {γ : Grading G C} [RightRigidCategory γ.GCentre]
  {S : BraidedGCrossed k G γ.GCentre}
  {φ : FundamentalGroup.Concat X x ≃* G} {M N : ColouredSurface S φ} {P : ColouredCobordism M N}
  {a : Frame M} {b : Frame N} (d : P.Choice a b)

/-- **The side of a tile** at the incoming end of an arc is the end of a sheet. -/
theorem sheet_side (ha : P.source.Fits a) (m : M.marks) (κ : Bool) :
    d.sheet ((P.source.tip m, κ == (P.source.tip m).2), true) (sideMiddlePoint 1) =
      P.source.toFun (a.tri (a.side (m, κ)).1 (sideMiddlePoint (a.side (m, κ)).2)) := by
  have hmid : ∀ s : Fin 3, stdSimplex.map s.succAbove stdSimplex.barycenter = sideMiddlePoint s :=
    fun s => stdSimplex.ext (funext fun r => by
      rw [sideMiddlePoint_apply]
      rcases Fin.eq_self_or_eq_succAbove s r with rfl | ⟨m, rfl⟩
      · rw [if_pos rfl]
        exact stdSimplex.map_succAbove_apply_self _ _
      · rw [if_neg (Fin.succAbove_ne _ _)]
        exact (stdSimplex.map_succAbove_apply _ _ _).trans (by simp))
  have h₀ : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have h := edge_mem h₀
  have hm : rimPoint κ 0 ∈ unitTile := by
    refine ⟨?_, h.2⟩
    cases κ <;> simp only [rimPoint, outward] <;> constructor <;> norm_num <;>
      linarith [h.1.1, h.1.2]
  have hfree : ¬ ∃ l : P.graph.Leg, l.tip = P.source.tip m := fun h => by
    obtain ⟨c, top, h⟩ := RibbonGraph.exists_leg_iff.1 h
    exact P.source.tip_notMem m c top h
  have hs : d.strips.map (P.source.tip m) (1, 0) = (1, 0) := d.strips_eq (.inl m) 0 h₀
  have hu : (stdSimplex.barycenter : stdSimplex ℝ (Fin 2)) 1 -
      (stdSimplex.barycenter : stdSimplex ℝ (Fin 2)) 0 = 0 :=
    sub_eq_zero.2 ((stdSimplex.barycenter_apply 1).trans (stdSimplex.barycenter_apply 0).symm)
  rw [← hmid (a.side (m, κ)).2, a.isRimPattern.tri_side, hu, (ha m).self_of_nhdsSet _ hm]
  refine (d.strips.face_near d.rises _).trans ?_
  rw [hs]
  change RibbonGraph.block _ (1, FieldTheoryResults.CutOpen.edge 0) = _
  rw [RibbonGraph.block_free hfree, RibbonGraph.armBlock]
  simp only [rimPoint, AffineMap.lineMap_apply_one]
  cases κ <;> cases (P.source.tip m).2 <;> rfl

variable [RightRigidCategory C] [PivotalCategoryB C] [IsAdditiveSpherical k C] {R : Reps k γ}
  {c : FurtherTheorems.GraphHQFT.Colouring a.tri a.degree R} {χ : P.space.W → R.Label}

/-- The objects next to an incoming marked point are those of the frame. -/
theorem obj_eq_beside (ha : P.source.Fits a)
    (h : ∀ t i, χ (P.source.toFun (a.tri t (sideMiddlePoint i))) = c.label t i) (m : M.marks)
    (o : Bool) :
    R.obj (χ (d.sheet ((P.source.tip m, !o), true) (sideMiddlePoint 1))) = a.beside c m (!o) := by
  have hκ : (((!o) != M.sign m) == (P.source.tip m).2) = !o := by
    rw [P.source.sign_eq]
    cases o <;> cases (P.source.tip m).2 <;> rfl
  rw [← hκ, d.sheet_side ha, hκ]
  exact congrArg R.obj (h _ _)

/-- **The weight is zero for a state beyond the rank** of an incoming marked point. -/
theorem weight_eq_zero [PivotalCategoryB γ.GCentre] (hS : IsGCentreConstruction γ S)
    (ha : P.source.Fits a)
    (h : ∀ t i, χ (P.source.toFun (a.tri t (sideMiddlePoint i))) = c.label t i)
    {n : M.marks ⊕ N.marks → ℕ} {m : M.marks} (hm : a.rank c m ≤ n (.inl m)) (s : P.space.W → ℕ) :
    (d.dress hS).weight (k := k) d.rises (Sum.elim (fun _ => false) fun _ => true) n R d.sheet χ s =
      0 := by
  have := M.finite_marks.to_subtype
  have := N.finite_marks.to_subtype
  refine (finsum_congr fun _ => finsum_congr fun _ => ?_).trans
    ((finsum_congr fun _ => finsum_zero).trans finsum_zero)
  refine (congrArg _ (finprod_eq_zero _ (.inl m) ?_ (toFinite _))).trans (mul_zero _)
  refine (if_neg Bool.false_ne_true).trans ?_
  rw [vec_eq_zero, Limits.zero_comp, map_zero]
  have h₁ : _ = a.beside c m true := d.obj_eq_beside ha h m false
  have h₂ : _ = a.beside c m false := d.obj_eq_beside ha h m true
  have hs : M.sign m = ((P.source.tip m).2 != true) :=
    (P.source.sign_eq m).trans (by cases (P.source.tip m).2 <;> rfl)
  rw [Frame.rank, ← h₁, ← h₂, hs] at hm
  exact hm

end FurtherTheory.GraphHQFT.ColouredCobordism.Choice

end
