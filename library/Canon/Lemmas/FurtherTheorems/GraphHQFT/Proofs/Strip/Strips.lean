/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.EndIso.Tips
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Choices
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Standard
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.StripMap

/-!
# The entries do not depend on the coordinates of the strips

The triangles of the sheets move with the coordinates of the strips, while those of the frames stay.
Labels and states move with them.

## Main definitions

* `FurtherTheory.GraphHQFT.ColouredCobordism.Choice.straight`: the given coordinates.

## Main results

* `FurtherTheory.GraphHQFT.ColouredCobordism.Choice.isRegular_region_of_straight`: the exterior of
  the graph is regular if it is with the given coordinates.
* `FurtherTheory.GraphHQFT.ColouredCobordism.Choice.isWeight_weight`: the weight of the graph is one
  of labels and states on the triangles.
* `FurtherTheory.GraphHQFT.ColouredCobordism.Choice.entry_strips`: the entries do not depend on the
  coordinates.
-/

open Set CategoryTheory MonoidalCategory TensorCat DefectTQFT HQFT HQFT.StateSum RibbonGraphB
open FurtherTheorems.GraphHQFT (Region)
open FieldTheoryResults.DeltaSurface (sideMiddlePoint)
open scoped Manifold unitInterval

universe w w' v' v v'' u u'

noncomputable section

namespace FurtherTheory.GraphHQFT

open scoped Classical in
/-- Freezing a colouring depends on the labels and states on the triangles only. -/
theorem _root_.FurtherTheorems.GraphHQFT.Region.frozen_congr {X : Type v'} [TopologicalSpace X] {x : X}
    {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
    [PivotalCategoryB C] [IsAdditiveSpherical k C] {G : Type w'} [Group G] {γ : Grading G C}
    {R : Reps k γ} {J Y : Type} [TopologicalSpace Y] {tri : J → C(stdSimplex ℝ (Fin 3), Y)}
    {e : J → Fin 3 → G} (c : FurtherTheorems.GraphHQFT.Colouring tri e R) {P Q : Region X x}
    {ι : J → P.Index} {κ : J → Q.Index} {χ χ' s s'}
    (hχ : ∀ i m, χ (P.face (ι i) (sideMiddlePoint m)) = χ' (Q.face (κ i) (sideMiddlePoint m)))
    (hs : ∀ i, s (P.face (ι i) stdSimplex.barycenter) = s' (Q.face (κ i) stdSimplex.barycenter)) :
    (P.frozen ι c χ s : k) = Q.frozen κ c χ' s' :=
  if_congr (and_congr (forall₂_congr fun i m => by rw [hχ]) (forall_congr' fun i => by rw [hs]))
    rfl rfl

/-- The weight depends on the labels and states on the sheets only. -/
theorem Dress.weight_congr {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [RightRigidCategory C] [PivotalCategoryB C] [IsAdditiveSpherical k C] {D : Type u'}
    [Category.{v''} D] [MonoidalCategory D] [RightRigidCategory D] [PivotalCategoryB D] {F : D ⥤ C}
    [F.Monoidal] {W : HQFT.Cobordism.{0} 2} {Γ : RibbonGraph W} {ι : Type}
    {tip : ι → Fin Γ.arcs × Bool} (d : Dress F Γ tip) (rises : Γ.Flank → Bool)
    (out : ι → Bool) (b : ι → ℕ)
    {G : Type w'} [Group G] {γ : Grading G C} (R : Reps k γ)
    {tri tri' : Γ.Flank × Bool → C(stdSimplex ℝ (Fin 3), W.W)} {χ χ' : W.W → R.Label}
    {s s' : W.W → ℕ}
    (hχ : ∀ i m, χ (tri i (sideMiddlePoint m)) = χ' (tri' i (sideMiddlePoint m)))
    (hs : ∀ i, s (tri i stdSimplex.barycenter) = s' (tri' i stdSimplex.barycenter)) :
    d.weight rises out b R tri χ s = d.weight rises out b R tri' χ' s' := by
  simp only [Dress.weight, hχ, hs]

namespace ColouredCobordism

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
  [IsAdditiveSpherical k C] {γ : Grading G C} [RightRigidCategory γ.GCentre]
  [PivotalCategoryB γ.GCentre] {S : BraidedGCrossed k G γ.GCentre}
  {T : PointedEilenbergMacLaneOne G X x} {M N : ColouredSurface S T.fundamentalGroupEquiv}
  (P : ColouredCobordism M N)

omit [RightRigidCategory C] [PivotalCategoryB C] [IsAdditiveSpherical k C]
  [PivotalCategoryB γ.GCentre] in
/-- The free ends of the arcs are at the marked points. -/
theorem exists_tip_eq {h : Fin P.graph.arcs × Bool} (hh : ¬ ∃ l : P.graph.Leg, l.tip = h) :
    ∃ m, P.tip m = h := by
  obtain ⟨E, hE⟩ := P.exists_equiv_tip
  rw [RibbonGraph.exists_leg_iff] at hh
  push Not at hh
  exact ⟨E.symm ⟨h, hh⟩, (hE _).symm.trans (congrArg Subtype.val (E.apply_symm_apply _))⟩

variable {P} {a : Frame M} {b : Frame N} (d : P.Choice a b)

namespace Choice

/-- The choice with the given coordinates of the strips. -/
def straight : P.Choice a b :=
  { d with
    strips := .refl P.graph
    strips_eq := fun _ _ _ => rfl }

/-- **The triangles of a choice** are moved to those in the given coordinates of the strips. -/
theorem nonempty_rimIsotopy :
    Nonempty (d.straight.region.RimIsotopy d.region.face d.path) := by
  refine d.strips.nonempty_rimIsotopy_of_boundary (fun h hh => ?_) d.rises d.map.1.1 d.path
    (fun c => ⟨.inl c, rfl⟩) ?_
  · obtain ⟨m, rfl⟩ := P.exists_tip_eq hh
    exact d.strips_eq m
  · rintro (c | t | t)
    · exact .inl ⟨c, rfl, rfl⟩
    · exact .inr ⟨rfl, fun q => P.range_union.subset (.inl (mem_range_self _)), fun l h =>
        a.tri_mem t _ ((P.source.mem_marks _).1 h)⟩
    · exact .inr ⟨rfl, fun q => P.range_union.subset (.inr (mem_range_self _)), fun l h =>
        b.tri_mem t _ ((P.target.mem_marks _).1 h)⟩

/-- The exterior of the graph is regular if it is with the given coordinates of the strips. -/
theorem isRegular_region_of_straight (hd : d.straight.region.IsRegular) : d.region.IsRegular :=
  d.nonempty_rimIsotopy.some.isRegular hd

variable {hS : IsGCentreConstruction γ S} {R : Reps k γ}

variable (hS) in
/-- The weight of the graph is one of labels and states on the triangles. -/
theorem isWeight_weight (n : M.marks ⊕ N.marks → ℕ) : d.region.IsWeight R fun χ s =>
    (d.dress hS).weight d.rises (Sum.elim (fun _ => false) fun _ => true) n R d.sheet χ s :=
  fun _ _ _ _ hχ hs => (d.dress hS).weight_congr _ _ _ R (fun c => hχ (.inl c)) fun c => hs (.inl c)

variable [Nonempty R.Label] (hR : IsStandard hS R)

include hR

/-- The entries in the given coordinates of the strips. -/
theorem entry_straight (hd : d.straight.region.IsRegular) :
    d.straight.entry hS R = d.entry hS R := by
  obtain ⟨h⟩ := d.nonempty_rimIsotopy
  ext j i
  have hw (e : P.Choice a b) : e.region.IsWeight R fun χ s =>
      e.region.frozen (.inr ∘ .inr) j.1 χ s * e.region.frozen (.inr ∘ .inl) i.1 χ s *
        (e.dress hS).weight e.rises (Sum.elim (fun _ => false) fun _ => true)
          (Sum.elim (fun m => i.2 m) fun n => j.2 n) R e.sheet χ s := by
    simpa only [mul_assoc] using Region.IsWeight.frozen_mul _ _ (Region.IsWeight.frozen_mul _ _
      (e.isWeight_weight hS _))
  exact congrArg (_ * ·) (h.sum_eq (fun χ χ' s s' hχ hs => congrArg₂ (· * ·) (congrArg₂ (· * ·)
    (Region.frozen_congr _ (fun t => hχ (.inr (.inr t))) fun t => hs (.inr (.inr t)))
    (Region.frozen_congr _ (fun t => hχ (.inr (.inl t))) fun t => hs (.inr (.inl t))))
    ((d.dress hS).weight_congr _ _ _ R (fun c => hχ (.inl c)) fun c => hs (.inl c)))
      hd hR.isGFusion hR.categoryDim_ne_zero (hw d.straight) (hw d)).symm

/-- **The entries do not depend on the coordinates of the strips.** -/
theorem entry_strips (hd : d.straight.region.IsRegular) (A : P.graph.StripMap)
    (hA : ∀ m, ∀ ζ ∈ Icc (-1 : ℝ) 1, A.map (P.tip m) (1, ζ) = (1, ζ)) :
    ({ d with strips := A, strips_eq := hA } : P.Choice a b).entry hS R = d.entry hS R :=
  (entry_straight { d with strips := A, strips_eq := hA } hR hd).symm.trans (d.entry_straight hR hd)

end Choice

end ColouredCobordism

end FurtherTheory.GraphHQFT

end
