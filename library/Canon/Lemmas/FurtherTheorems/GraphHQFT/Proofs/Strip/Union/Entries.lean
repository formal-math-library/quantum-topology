/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Move
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Union.Dresses
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Union.Region
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Union.Weight

/-!
# The entries of a cobordism with complementary pieces

The boxes of a piece end in the tiles of the frames if those of the whole cobordism do.

## Main results

* `FurtherTheory.GraphHQFT.ColouredCobordism.Piece.entry_eq_mul`: an entry is the product of entries
  of complementary pieces.
-/

open Set Function Topology CategoryTheory MonoidalCategory TensorCat RibbonGraphB HQFT HQFT.StateSum
open DefectTQFT
open FurtherTheorems.GraphHQFT (Region unitTile)
open scoped unitInterval

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]

/-- The boxes of the arcs of a part end in the tiles of a part of the frame. -/
theorem ColouredSurface.EndIso.Fits.comap [MonoidalPreadditive C] [MonoidalLinear k C]
    {γ : Grading G C} [RightRigidCategory γ.GCentre] {S : BraidedGCrossed k G γ.GCentre}
    {φ : FundamentalGroup.Concat X x ≃* G} {M L : ColouredSurface S φ} {U : Set L.M}
    {i : M.IsoOnto L U} {P : ColouredXGraph S φ} {o : Bool} {r : L.EndIso P o} {f : Frame L}
    (hf : r.Fits f) {g : P.mapClass.Rep} {V : HQFT.Cobordism.{0} 2} {u : V.W → P.space.W}
    (hu : IsInclusion u) (e : EndMap M.toPointedClosedManifold V o)
    (h : ∀ m, u (e.toFun m) = r.toFun (i.toFun m)) {a : Frame M} (ha : a.IsPart i f) :
    (EndIso.comap g hu i r e h).Fits a := fun m => by
  filter_upwards [hf (i.mark m)] with q hq
  have h₁ : P.graph.arc (P.graph.partArc (range u) (EndIso.partTip g hu i r e h m).1)
      (q.1, level (r.tip (i.mark m)).2, q.2) = u (e.toFun (a.tile m q)) := by
    rw [← EndIso.tip_eq_partArc, ← hq, ha.tile_eq, h]
  have : Nonempty V.W := ⟨e.toFun m⟩
  exact (leftInverse_invFun hu.injective _).symm.trans (congrArg (invFun u) h₁.symm)

/-- The graph on some components of the manifold is tied if the whole graph is. -/
theorem RibbonGraph.IsTied.comap {V W : HQFT.Cobordism.{0} 2} {Γ : RibbonGraph W} (h : Γ.IsTied)
    {u : V.W → W.W} (hu : IsInclusion u) : (Γ.comap hu).IsTied := fun c => by
  obtain ⟨top, h⟩ := h (Γ.partCoupon (range u) c).1
  refine ⟨top, fun hc => h ?_⟩
  rw [← Γ.map_partLegs hu.isClopen_range, show Γ.partLegs _ _ top = [] from hc, List.map_nil]

namespace ColouredCobordism

variable [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
  [IsAdditiveSpherical k C] {γ : Grading G C} [RightRigidCategory γ.GCentre]
  [PivotalCategoryB γ.GCentre] {S : BraidedGCrossed k G γ.GCentre}
  {T : PointedEilenbergMacLaneOne G X x}
  {M M' N N' L L' : ColouredSurface S T.fundamentalGroupEquiv}
  {hS : IsGCentreConstruction γ S} {R : Reps k γ}

section

variable {P : ColouredCobordism M N} {a : Frame M} {b : Frame N} (d : P.Choice a b)

variable (hS) in
/-- The summands of an entry. -/
def Choice.summand (j : b.State R) (i : a.State R) (χ : P.space.W → R.Label) (η : P.space.W → ℕ) :
    k :=
  d.region.frozen (.inr ∘ .inr) j.1 χ η * d.region.frozen (.inr ∘ .inl) i.1 χ η *
    (d.dress hS).weight d.rises (Sum.elim (fun _ => false) fun _ => true)
      (Sum.elim (fun m => i.2 m) fun n => j.2 n) R d.sheet χ η

/-- The summands of an entry are weights of labels and states on the triangles. -/
theorem Choice.isWeight_summand (j : b.State R) (i : a.State R) :
    d.region.IsWeight R (d.summand hS j i) := by
  refine Eq.mpr (congrArg (d.region.IsWeight R) (funext₂ fun χ η => mul_assoc _ _ _)) ?_
  exact .frozen_mul _ _ (.frozen_mul _ _ (d.isWeight_weight hS _))

end

namespace Piece

variable {D : M.DisjointUnion N L} {D' : M'.DisjointUnion N' L'} {Q : ColouredCobordism L L'}
  (A : Q.Piece D.i D'.i) (B : Q.Piece D.j D'.j) (h : IsCompl (range A.map) (range B.map))
  {a : Frame M} {a' : Frame M'} {b : Frame N} {b' : Frame N'} {f : Frame L} {f' : Frame L'}
  (ha : a.IsPart D.i f) (ha' : a'.IsPart D'.i f') (hb : b.IsPart D.j f) (hb' : b'.IsPart D'.j f')
  {d : Q.Choice f f'} (hd : d.strips = .refl _) [Nonempty R.Label]

include h hd in
omit [Nonempty R.Label] in
/-- **The weight of the graph** is the product of the weights on complementary pieces. -/
theorem weight_eq_mul (hγ : γ.IsGFusion k) {s : a.State R} {t : b.State R} {r : f.State R}
    (hr : Frame.IsPair D s t r) {s' : a'.State R} {t' : b'.State R} {r' : f'.State R}
    (hr' : Frame.IsPair D' s' t' r') (χ : Q.space.W → R.Label) (η : Q.space.W → ℕ) :
    (d.dress hS).weight d.rises (Sum.elim (fun _ => false) fun _ => true)
        (Sum.elim (fun m => r.2 m) fun n => r'.2 n) R d.sheet χ η =
      ((A.choice ha ha' d).dress hS).weight (A.choice ha ha' d).rises
          (Sum.elim (fun _ => false) fun _ => true) (Sum.elim (fun m => s.2 m) fun n => s'.2 n) R
          (A.choice ha ha' d).sheet (χ ∘ A.map) (η ∘ A.map) *
        ((B.choice hb hb' d).dress hS).weight (B.choice hb hb' d).rises
          (Sum.elim (fun _ => false) fun _ => true) (Sum.elim (fun m => t.2 m) fun n => t'.2 n) R
          (B.choice hb hb' d).sheet (χ ∘ B.map) (η ∘ B.map) := by
  have := L.finite_marks.to_subtype
  have := L'.finite_marks.to_subtype
  have he : Bijective (Sum.elim (Sum.map D.i.mark D'.i.mark) (Sum.map D.j.mark D'.j.mark)) := by
    convert (D.bijective_mark.sumMap D'.bijective_mark).comp (Equiv.sumSumSumComm _ _ _ _).bijective
    ext ((m | m) | (m | m)) <;> rfl
  have hb₀ : (Sum.elim (fun m => (r.2 m : ℕ)) fun n => r'.2 n) ∘ Sum.map D.i.mark D'.i.mark =
      Sum.elim (fun m => s.2 m) fun n => s'.2 n := by
    ext (m | m)
    exacts [hr.left m, hr'.left m]
  have hb₁ : (Sum.elim (fun m => (r.2 m : ℕ)) fun n => r'.2 n) ∘ Sum.map D.j.mark D'.j.mark =
      Sum.elim (fun m => t.2 m) fun n => t'.2 n := by
    ext (m | m)
    exacts [hr.right m, hr'.right m]
  refine (Dress.weight_union (A.dressPart ha ha' d hS) (B.dressPart hb hb' d hS)
    (A.bijective_arc B h) (A.bijective_coupon B h) he (by rintro (m | m) <;> exact ⟨_, rfl⟩)
    (by rintro (m | m) <;> exact ⟨_, rfl⟩) (Sum.elim (fun _ => false) fun _ => true) _ hγ d.rises
    (A.cob d.map).bijective_endOf (B.cob d.map).bijective_endOf R d.strips
    (A.sheet_flank ha ha' hd) (B.sheet_flank hb hb' hd) χ η).trans ?_
  rw [hb₀, hb₁, Sum.elim_comp_map, Sum.elim_comp_map]
  rfl

include h hd in
/-- **An entry is the product of entries of complementary pieces.** -/
theorem entry_eq_mul (hR : IsStandard hS R) (hQ : Q.graph.IsTied) (hf : Q.source.Fits f)
    (hf' : Q.target.Fits f') {s : a.State R} {t : b.State R} {r : f.State R}
    (hr : Frame.IsPair D s t r) {s' : a'.State R} {t' : b'.State R} {r' : f'.State R}
    (hr' : Frame.IsPair D' s' t' r') : d.entry hS R r' r =
      (A.choice ha ha' d).entry hS R s' s * (B.choice hb hb' d).entry hS R t' t := by
  have hA := (A.choice ha ha' d).isRegular_region (hQ.comap A.isInclusion)
    (hf.comap A.isInclusion A.source A.map_source ha)
    (hf'.comap A.isInclusion A.target A.map_target ha')
  have hB := (B.choice hb hb' d).isRegular_region (hQ.comap B.isInclusion)
    (hf.comap B.isInclusion B.source B.map_source hb)
    (hf'.comap B.isInclusion B.target B.map_target hb')
  let g := A.gluing B h ha ha' hb hb' hd hA hB hr.isUnion hr'.isUnion
  have : IsEmpty g.Common := ⟨Empty.elim⟩
  have : Fintype g.Common := .ofIsEmpty
  have hE : d.summand hS r' r = fun χ η =>
      (A.choice ha ha' d).summand hS s' s (χ ∘ A.map) (η ∘ A.map) *
        (B.choice hb hb' d).summand hS t' t (χ ∘ B.map) (η ∘ B.map) := funext₂ fun χ η => by
    have h₁ := hr'.isUnion.frozen_eq (k := k) (P := d.region) (P₀ := (A.choice ha ha' d).region)
      (P₁ := (B.choice hb hb' d).region) (ι := .inr ∘ .inr) (ι₀ := .inr ∘ .inr) (ι₁ := .inr ∘ .inr)
      (e₀ := A.map) (e₁ := B.map)
      (fun t₀ t h q => (congrArg Q.target.toFun (h q)).trans (A.map_target _).symm)
      (fun t₀ t h q => (congrArg Q.target.toFun (h q)).trans (B.map_target _).symm) χ η
    have h₂ := hr.isUnion.frozen_eq (k := k) (P := d.region) (P₀ := (A.choice ha ha' d).region)
      (P₁ := (B.choice hb hb' d).region) (ι := .inr ∘ .inl) (ι₀ := .inr ∘ .inl) (ι₁ := .inr ∘ .inl)
      (e₀ := A.map) (e₁ := B.map)
      (fun t₀ t h q => (congrArg Q.source.toFun (h q)).trans (A.map_source _).symm)
      (fun t₀ t h q => (congrArg Q.source.toFun (h q)).trans (B.map_source _).symm) χ η
    refine (congrArg₂ (· * ·) (congrArg₂ (· * ·) h₁ h₂)
      (A.weight_eq_mul B h ha ha' hb hb' hd hR.isGFusion hr hr' χ η)).trans ?_
    exact (congrArg (· * _) (mul_mul_mul_comm _ _ _ _)).trans (mul_mul_mul_comm _ _ _ _)
  have key := g.sum_mul_of_isEmpty hA hB (d.isRegular_region hQ hf hf') hR.isGFusion
    hR.categoryDim_ne_zero ((A.choice ha ha' d).isWeight_summand (hS := hS) s' s)
    ((B.choice hb hb' d).isWeight_summand (hS := hS) t' t) (hE ▸ d.isWeight_summand r' r)
  let := Fintype.ofFinite f.Tri
  let := Fintype.ofFinite a.Tri
  let := Fintype.ofFinite b.Tri
  have hn := hr.isUnion.norm_eq D.i.injective D.j.injective D.isCompl_range.disjoint
  exact (congrArg₂ (· * ·) hn ((congrArg (d.region.sum _ R) hE).trans key)).trans
    (mul_mul_mul_comm _ _ _ _)

end Piece

end ColouredCobordism

end FurtherTheory.GraphHQFT

end
