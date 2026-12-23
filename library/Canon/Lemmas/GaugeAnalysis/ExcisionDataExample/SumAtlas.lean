/-
Bifold structures, metrics, fields and marked connections on a disjoint union.
-/
import Canon.TopologicalTheories.Excision.TwistedComplex
import Canon.Lemmas.InstantonFloer.Webs.NoPerturbation
import Canon.Lemmas.GaugeAnalysis.Marking.CodimTwo
import Canon.Lemmas.GaugeAnalysis.UnionAtlas
import Canon.Lemmas.Manifold.Orientation.Sum

/-!
# Bifolds without singular points on a disjoint union

The charts of two bifolds without singular points give one on their disjoint union; no change of
charts joins the two parts, so metrics and unit fields are given part by part.  A marked
connection on the union restricts to one on the second part, and a critical one to a critical one.

## Main definitions

* `GaugeAnalysis.ExcisionDataExample.sumAtlas`, `sumMetric`, `sumField`: the structures on the union.

## Main results

* `GaugeAnalysis.ExcisionDataExample.not_mem_criticalSet_sum`: if no marked connection of the second
  part is critical without a perturbation, then none of the union is.
-/

noncomputable section

namespace GaugeAnalysis.ExcisionDataExample

open scoped Manifold ContDiff Topology Quaternion
open Set Filter Module
open InstantonWeb InstantonWeb.FlatModel FarTopology.Excision

variable {M M' : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M']
  {A : BifoldAtlas 3 (𝓡 3) M (∅ : Set M)} {B : BifoldAtlas 3 (𝓡 3) M' (∅ : Set M')}

variable (A B) in
/-- The charts of both parts. -/
abbrev sumAtlas : BifoldAtlas 3 (𝓡 3) (M ⊕ M') (∅ : Set (M ⊕ M')) :=
  unionAtlas A B ∅ (fun _ => iff_of_false (notMem_empty _) (notMem_empty _))
    fun _ => iff_of_false (notMem_empty _) (notMem_empty _)

/-- The union is oriented if both parts are. -/
theorem isOriented_sumAtlas (hA : A.IsOriented) (hB : B.IsOriented) :
    (sumAtlas A B).IsOriented := by
  rintro (i | i) (j | j) V ψ hl r hr
  · exact hA i j V ψ (isLift_left hl) r hr
  · exact absurd (hl.2.2.2.2 r hr) Sum.inr_ne_inl
  · exact absurd (hl.2.2.2.2 r hr) Sum.inl_ne_inr
  · exact hB i j V ψ (isLift_right hl) r hr

/-- The union is positive if both parts are. -/
theorem isPositiveAtlas_sumAtlas [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ M']
    {o : Manifold.Orientation (𝓡 3) M} {o' : Manifold.Orientation (𝓡 3) M'}
    (hA : IsPositiveAtlas o A) (hB : IsPositiveAtlas o' B) :
    IsPositiveAtlas (o.sum o') (sumAtlas A B) := by
  rintro (i | j) x hx
  · simp only [Sum.elim_inl, Function.comp_apply, Manifold.mfderiv_inl_comp]
    exact hA i x hx
  · simp only [Sum.elim_inr, Function.comp_apply, Manifold.mfderiv_inr_comp]
    exact hB j x hx

/-- Metrics of the parts give one of the union. -/
abbrev sumMetric (g : BifoldMetric A) (g' : BifoldMetric B) : BifoldMetric (sumAtlas A B) :=
  unionMetric _ _ g g'

/-- Unit fields of the parts give one of the union. -/
abbrev sumField {g : BifoldMetric A} {g' : BifoldMetric B} (ξ : OrbifoldField g)
    (η : OrbifoldField g') : OrbifoldField (sumMetric g g') where
  toFun := Sum.elim ξ.toFun η.toFun
  contDiffOn_toFun := Sum.rec ξ.contDiffOn_toFun η.contDiffOn_toFun
  unit := Sum.rec ξ.unit η.unit
  fderiv_lift := by
    rintro (i | i) (j | j) U ψ hl r hr
    · exact ξ.fderiv_lift i j U ψ (isLift_left hl) r hr
    · exact absurd (hl.2.2.2.2 r hr) Sum.inr_ne_inl
    · exact absurd (hl.2.2.2.2 r hr) Sum.inl_ne_inr
    · exact η.fderiv_lift i j U ψ (isLift_right hl) r hr

/-- The opposite of a unit field. -/
abbrev negField {g : BifoldMetric A} (ξ : OrbifoldField g) : OrbifoldField g where
  toFun i x := -ξ.toFun i x
  contDiffOn_toFun i := (ξ.contDiffOn_toFun i).neg
  unit i x hx := by simpa using ξ.unit i x hx
  fderiv_lift i j U ψ hl r hr := by rw [map_neg, ξ.fderiv_lift i j U ψ hl r hr]

/-! ### Marked connections on the union -/

/-- The second part of a bundle on the union. -/
def restrictBundle (P : BifoldBundle (sumAtlas A B)) : BifoldBundle B where
  transition i j := P.transition (Sum.inr i) (Sum.inr j)
  isRotation _ _ x y hx hy e := P.isRotation _ _ x y hx hy (congrArg Sum.inr e)
  transition_self i := P.transition_self (Sum.inr i)
  transition_comp _ _ _ x y z hx hy hz e e' :=
    P.transition_comp _ _ _ x y z hx hy hz (congrArg Sum.inr e) (congrArg Sum.inr e')
  exists_extension _ _ U ψ hl := P.exists_extension _ _ U ψ (isLift_union_right hl)
  nontrivial_action i := P.nontrivial_action (Sum.inr i)

variable {P : BifoldBundle (sumAtlas A B)}

/-- A piece of a chart of the second part as one of the union. -/
abbrev toUnion (p : B.Index × Set (Coord 3)) : (sumAtlas A B).Index × Set (Coord 3) :=
  (Sum.inr p.1, p.2)

/-- The second part of a lift. -/
def restrictSpin {R : Set (M ⊕ M')} {R' : Set M'} (L : SpinLift P R)
    (hR : ∀ m, Sum.inr m ∈ R ↔ m ∈ R') : SpinLift (restrictBundle P) R' where
  pieces := {p | toUnion p ∈ L.pieces}
  isOpen_piece p hp := ⟨(L.isOpen_piece _ hp).1, fun x hx =>
    ⟨((L.isOpen_piece _ hp).2 x hx).1, (hR _).1 ((L.isOpen_piece _ hp).2 x hx).2⟩⟩
  exists_piece m hm := by
    obtain ⟨⟨i | j, s⟩, hp, x, hx, e⟩ := L.exists_piece _ ((hR m).2 hm)
    · exact absurd e Sum.inl_ne_inr
    · exact ⟨(j, s), hp, x, hx, Sum.inr_injective e⟩
  lift p q := L.lift (toUnion p) (toUnion q)
  liftsRotation p hp q hq x hx y hy e :=
    L.liftsRotation _ hp _ hq x hx y hy (congrArg Sum.inr e)
  lift_comp p hp q hq o ho x hx y hy z hz e e' :=
    L.lift_comp _ hp _ hq _ ho x hx y hy z hz (congrArg Sum.inr e) (congrArg Sum.inr e')
  continuousOn_lift p hp q hq U ψ hl := L.continuousOn_lift _ hp _ hq U ψ (isLift_union_right hl)

/-- A function of two pieces of the second part, extended by `1` to those of the union. -/
def extendPair (f : B.Index × Set (Coord 3) → B.Index × Set (Coord 3) → Coord 3 → Coord 3 → ℍ[ℝ]) :
    (sumAtlas A B).Index × Set (Coord 3) → (sumAtlas A B).Index × Set (Coord 3) →
      Coord 3 → Coord 3 → ℍ[ℝ]
  | (Sum.inr i, s), (Sum.inr j, t) => f (i, s) (j, t)
  | _, _ => fun _ _ => 1

/-- A lift over a set of the second part is one over its image in the union. -/
def extendSpin {N : Set M'} (L : SpinLift (restrictBundle P) N) : SpinLift P (Sum.inr '' N) where
  pieces := toUnion '' L.pieces
  isOpen_piece := by
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨(L.isOpen_piece p hp).1, fun x hx =>
      ⟨((L.isOpen_piece p hp).2 x hx).1, _, ((L.isOpen_piece p hp).2 x hx).2, rfl⟩⟩
  exists_piece := by
    rintro _ ⟨m, hm, rfl⟩
    obtain ⟨p, hp, x, hx, rfl⟩ := L.exists_piece m hm
    exact ⟨_, ⟨p, hp, rfl⟩, x, hx, rfl⟩
  lift := extendPair L.lift
  liftsRotation := by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ x hx y hy e
    exact L.liftsRotation p hp q hq x hx y hy (Sum.inr_injective e)
  lift_comp := by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ _ ⟨o, ho, rfl⟩ x hx y hy z hz e e'
    exact L.lift_comp p hp q hq o ho x hx y hy z hz (Sum.inr_injective e) (Sum.inr_injective e')
  continuousOn_lift := by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ U ψ hl
    exact L.continuousOn_lift p hp q hq U ψ (isLift_right hl)

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [TopologicalSpace M']
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] in
/-- A point off two curves lies in the second part exactly when it is there off the second. -/
theorem inr_mem_off {C : Set M} {C' : Set M'} (m : M') :
    (Sum.inr m : M ⊕ M') ∈ univ \ (∅ ∪ (Sum.inl '' C ∪ Sum.inr '' C')) ↔
      m ∈ univ \ (∅ ∪ C') := by
  simp

/-- The second part of a marking is a marking. -/
theorem isMarking_restrictSpin {C : Set M} {C' : Set M'}
    {L : SpinLift P (univ \ (∅ ∪ (Sum.inl '' C ∪ Sum.inr '' C')))}
    (hL : L.IsMarking univ (Sum.inl '' C ∪ Sum.inr '' C')) :
    (restrictSpin L inr_mem_off).IsMarking univ C' := by
  refine ⟨rfl, fun m hm => ⟨?_, fun N hN hmN hsub L' => ?_⟩⟩
  · have hmw : (Sum.inr m : M ⊕ M') ∈ Sum.inl '' C ∪ Sum.inr '' C' := Or.inr (mem_image_of_mem _ hm.1.1)
    have h := Marking.isCodimTwoAt_preimage Topology.IsOpenEmbedding.inr
      (hL.2 (Sum.inr m) ⟨⟨hmw, mem_univ _⟩, notMem_empty _⟩).1 hmw
      (V' := univ \ ∅) (by simp)
    simpa [preimage_union, preimage_image_eq _ Sum.inr_injective] using h
  rintro ⟨u, h1, h2, h3⟩
  refine (hL.2 (Sum.inr m) ⟨⟨Or.inr (mem_image_of_mem _ hm.1.1), mem_univ _⟩, notMem_empty _⟩).2
    (Sum.inr '' N) (isOpenMap_inr _ hN) (mem_image_of_mem _ hmN)
    (fun y _ => ⟨mem_univ y, notMem_empty y⟩) (extendSpin L') ⟨extendPair u, ?_, ?_, ?_⟩
  · rintro ⟨i | i, s⟩ hp _ ⟨q, hq, rfl⟩ x hx y hy e hT
    · exact absurd e Sum.inl_ne_inr
    · obtain ⟨⟨m', hm', e'⟩, hw⟩ := hT
      exact h1 (i, s) hp q hq x hx y hy (Sum.inr_injective e)
        ⟨Sum.inr_injective e' ▸ hm', fun h => hw (Or.inr (mem_image_of_mem _ h))⟩
  · rintro ⟨i | i, s⟩ hp ⟨i' | i', s'⟩ hp' _ ⟨q, hq, rfl⟩ _ ⟨q', hq', rfl⟩
      x hx x' hx' y hy y' hy' e e1 e2 hT
    · exact absurd e1 Sum.inl_ne_inr
    · exact absurd e1 Sum.inl_ne_inr
    · exact absurd e Sum.inr_ne_inl
    · obtain ⟨⟨m', hm', e'⟩, hw⟩ := hT
      exact h2 (i, s) hp (i', s') hp' q hq q' hq' x hx x' hx' y hy y' hy' (Sum.inr_injective e)
        (Sum.inr_injective e1) (Sum.inr_injective e2)
        ⟨Sum.inr_injective e' ▸ hm', fun h => hw (Or.inr (mem_image_of_mem _ h))⟩
  · rintro ⟨i | i, s⟩ hp _ ⟨q, hq, rfl⟩ U ψ hl
    · exact fun r hr => absurd (hl.2.2.2.2 r hr.1.1) Sum.inr_ne_inl
    · refine (h3 (i, s) hp q hq U ψ (isLift_right hl)).mono ?_
      rintro r ⟨hr, hψ, ⟨m', hm', e'⟩, hw⟩
      exact ⟨hr, hψ, Sum.inr_injective e' ▸ hm', fun h => hw (Or.inr (mem_image_of_mem _ h))⟩

/-- If no marked connection of the second part is critical without a perturbation, then none of
the union is. -/
theorem not_mem_criticalSet_sum {g : BifoldMetric A} {g' : BifoldMetric B} {C : Set M}
    {C' : Set M'}
    (h : ∀ c : MarkedConnection B univ C',
      c.form ∉ criticalForms g' ([] : Perturbation B univ C') c.spin)
    (c : MarkedConnection (sumAtlas A B) univ (Sum.inl '' C ∪ Sum.inr '' C')) :
    c.form ∉ criticalForms (sumMetric g g') ([] : Perturbation (sumAtlas A B) univ _) c.spin := by
  rintro ⟨-, hvec⟩
  obtain ⟨h1, h2, h3, h4⟩ := c.isConnection
  have hB : (restrictBundle c.bundle).IsConnection fun j => c.form (Sum.inr j) :=
    ⟨fun j => h1 (Sum.inr j), fun j => h2 (Sum.inr j), fun j => h3 (Sum.inr j),
      fun i j U ψ hl => h4 _ _ U ψ (isLift_union_right hl)⟩
  refine h ⟨restrictBundle c.bundle, fun j => c.form (Sum.inr j), hB,
    restrictSpin c.spin inr_mem_off, isMarking_restrictSpin c.isMarking⟩
    ⟨hB, fun j x hx => ?_⟩
  have := hvec (Sum.inr j) x hx
  simp only [vectorField, gradient_nil_eq] at this ⊢
  exact this

end GaugeAnalysis.ExcisionDataExample

end
