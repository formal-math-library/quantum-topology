/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.FurtherTheory.GraphHQFT.Gluing.Closed
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.PatternSum.Change
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Choices
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Regular
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.RegularRegion
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Standard
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Weight

/-!
# The matrix of a graph in a closed manifold

A coloured graph in a closed manifold is a cobordism between empty surfaces.  Its matrix has one
entry, the state sum of the exterior of the graph.

## Main definitions

* `FurtherTheory.GraphHQFT.ColouredXGraph.closedChoice`: the choice of a map, paths, tracks and
  diagonals.

## Main results

* `FurtherTheory.GraphHQFT.ColouredXGraph.entry_closedChoice`: the entry is a state sum.
-/

open Set CategoryTheory MonoidalCategory TensorCat DefectTQFT HQFT HQFT.StateSum
open FurtherTheorems.GraphHQFT (Region)
open scoped Manifold

universe w w' v' v'' v u' u

noncomputable section

namespace FurtherTheorems.GraphHQFT.Region

variable {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]
  {φ : FundamentalGroup.Concat X x ≃* G} {k : Type w} [Field k] {C : Type u} [Category.{v} C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [IsAdditiveSpherical k C] {γ : Grading G C}
  {R : Reps k γ} [Nonempty R.Label]

/-- The state sum of a region does not depend on the names of its triangles. -/
theorem sum_withTriangles_comp {P : Region X x} {ι : Type} (e : ι ≃ P.Index)
    (h : (P.withTriangles fun i => P.face (e i)).IsRegular) (hP : P.IsRegular)
    (hγ : γ.IsGFusion k) (hc : PivotalCategoryB.categoryDim k (R.S 1) ≠ 0)
    {Ψ : (P.around.W → R.Label) → (P.around.W → ℕ) → k}
    (hΨ : (P.withTriangles fun i => P.face (e i)).IsWeight R Ψ) :
    P.sum φ R Ψ = (P.withTriangles fun i => P.face (e i)).sum φ R Ψ := by
  let f : (P.withTriangles fun i => P.face (e i)).Part P φ := .ofEq id continuousOn_id (injOn_id _)
    (mapsTo_id _) (fun q hq c hc => hc) (fun _ _ h => h) (fun _ => rfl) fun q i l _ => .refl _
  have hf : f.IsWhole := ⟨fun q hq => ⟨q, hq, rfl⟩, fun i => ⟨e i, fun _ => rfl⟩, fun j =>
    ⟨e.symm j, fun q => congrArg (fun j => P.face j q) (e.apply_symm_apply j).symm⟩⟩
  exact hf.sum_eq h hP hγ hc hΨ

end FurtherTheorems.GraphHQFT.Region

namespace FurtherTheory.GraphHQFT

section Dress

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] [IsAdditiveSpherical k C] {D : Type u'} [Category.{v''} D]
  [MonoidalCategory D] [RightRigidCategory D] [PivotalCategoryB D] {F : D ⥤ C} [F.Monoidal]
  {W : HQFT.Cobordism.{0} 2} {Γ : RibbonGraph W} {ι : Type} [IsEmpty ι]
  {tip : ι → Fin Γ.arcs × Bool} (d : Dress F Γ tip) (ρ : Γ.Flank → Bool) (out : ι → Bool)
  (b : ι → ℕ)

/-- **The weight of a dressed graph without ends on the boundary.** -/
theorem Dress.weight_of_isEmpty {G : Type w'} [Group G] {γ : Grading G C} (R : Reps k γ)
    (tri : Γ.Flank × Bool → C(stdSimplex ℝ (Fin 3), W.W)) (χ : W.W → R.Label) (s : W.W → ℕ) :
    d.weight ρ out b R tri χ s = sheetWeight F (fun l => d.near (.inl l)) d.mid
      (fun l => d.pass (.inl l)) d.hom ρ R tri χ s := by
  refine finsum_congr fun m => ?_
  let e : (Γ.Leg → ℕ) ≃ (Γ.Leg ⊕ ι → ℕ) := (Equiv.sumEmpty Γ.Leg ι).symm.arrowCongr (.refl ℕ)
  refine (finsum_comp_equiv e).symm.trans (finsum_congr fun n => ?_)
  refine (congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ rfl) (finprod_of_isEmpty _)).trans (mul_one _)
  exact (finprod_comp_equiv (Equiv.sumEmpty Γ.Leg ι).symm).symm.trans (finprod_eq_prod_of_fintype _)

end Dress

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
  [IsAdditiveSpherical k C] {γ : Grading G C} [RightRigidCategory γ.GCentre]
  [PivotalCategoryB γ.GCentre] {S : BraidedGCrossed k G γ.GCentre}
  {φ : FundamentalGroup.Concat X x ≃* G}

/-- A choice at an empty end. -/
def ColouredSurface.EndIso.Choice.ofIsEmpty {M : ColouredSurface S φ} [IsEmpty M.M]
    {P : ColouredXGraph S φ} {o : Bool} (f : M.EndIso P o) (a : Frame M) (g : P.mapClass.Rep)
    (η : ∀ q, Path (g.1.1 q) x) : f.Choice a g η where
  map_eq m := isEmptyElim m.1
  path_eq m := isEmptyElim m.1
  point m := isEmptyElim m.1
  track m := isEmptyElim m.1
  mapsTrack m := isEmptyElim m.1

/-- Paths to the base point, constant where the map has this value. -/
theorem exists_paths [PathConnectedSpace X] {M : Type} (g : M → X) :
    ∃ η : ∀ q, Path (g q) x, ∀ q (h : g q = x), η q = (Path.refl x).cast h rfl := by
  classical
  exact ⟨fun q => if h : g q = x then (Path.refl x).cast h rfl else
    PathConnectedSpace.somePath _ _, fun q h => dif_pos h⟩

namespace ColouredXGraph

open RibbonGraph

variable {T : PointedEilenbergMacLaneOne G X x} (P : ColouredXGraph S T.fundamentalGroupEquiv)
  (h : (𝓡∂ (2 + 1)).boundary P.space.W = ∅) (g : P.mapClass.Rep)
  {η : ∀ q, Path (g.1.1 q) x} {p : P.graph.Stratum → P.Point} {t : ∀ e, P.Track (p e) e}
  (ht : ∀ e, Path.Homotopic.Quotient.mk (η (P.graph.copy e)) = (GGraph.image g (t e)).symm)
  (ρ : P.graph.Flank → Bool) (a b : Frame (ColouredSurface.empty S T.fundamentalGroupEquiv))

/-- **The choice for a graph in a closed manifold**: of a map, of paths that follow tracks, and of
diagonals. -/
def closedChoice : (P.toCobordism h).Choice a b where
  map := g
  path := η
  source := .ofIsEmpty _ a g η
  target := .ofIsEmpty _ b g η
  point := p
  track := t
  path_copy := ht
  strips := .refl _
  strips_eq m := isEmptyElim (m.elim (·.1) (·.1))
  rises := ρ

variable {P} (hS : IsGCentreConstruction γ S) {R : Reps k γ} [Nonempty R.Label]

/-- **The entry of a graph in a closed manifold** is the state sum of its exterior. -/
theorem entry_closedChoice (hR : IsStandard hS R) (hP : P.graph.IsTied) (j i) :
    (P.closedChoice h g ht ρ a b).entry hS R j i =
      (P.graph.region g.1.1 η fun a : P.graph.Flank × Bool => sheetFace a.1 (ρ a.1) a.2).sum
        T.fundamentalGroupEquiv R
        (sheetWeight (Grading.GCentre.forget γ)
          (fun l => P.colouring.colour (GGraph.leg (t (.inr l.1)) l.2.1 l.2.2))
          (fun r => P.colouring.colour (t (.inl r)))
          (fun l => P.pass hS (t (.inl l.tip.1)) (GGraph.leg (t (.inr l.1)) l.2.1 l.2.2)
            (l.tip.2 != false))
          (fun c => P.colouring.hom (t (.inr c))) ρ R fun a => sheetFace a.1 (ρ a.1) a.2) := by
  have : IsEmpty a.Tri := ⟨fun t => isEmptyElim (a.tri t (stdSimplex.vertex 0))⟩
  have : IsEmpty b.Tri := ⟨fun t => isEmptyElim (b.tri t (stdSimplex.vertex 0))⟩
  have : IsEmpty (ColouredSurface.empty S T.fundamentalGroupEquiv).marks :=
    ⟨fun m => isEmptyElim m.1⟩
  let d := P.closedChoice h g ht ρ a b
  refine Eq.trans ?_ (Region.sum_withTriangles_comp (P := d.region) (Equiv.sumEmpty _ _).symm
    (isRegular_region ρ hP g.1.1 η h) (d.isRegular_region hP isEmptyElim isEmptyElim)
    hR.isGFusion hR.categoryDim_ne_zero (isWeight_sheetWeight ..))
  have hn : letI := Fintype.ofFinite a.Tri; i.1.norm = 1 := by
    simp [FurtherTheorems.GraphHQFT.Colouring.norm]
  refine (congrArg (· * _) hn).trans ((one_mul _).trans
    (congrArg (d.region.sum _ R) (funext fun χ => funext fun s => ?_)))
  refine (congrArg (· * _) (congrArg₂ (· * ·) (if_pos ⟨isEmptyElim, isEmptyElim⟩)
    (if_pos ⟨isEmptyElim, isEmptyElim⟩))).trans ?_
  rw [one_mul, one_mul]
  exact (d.dress hS).weight_of_isEmpty ρ _ _ R _ χ s

end ColouredXGraph

end FurtherTheory.GraphHQFT

end
