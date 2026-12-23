/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.OfSystem
import Canon.Lemmas.FurtherTheory.GraphHQFT.Stabilisation

/-!
# Circles around an arc

The degree of an arc can be read off a circle around it at any place.

## Main definitions

* `FurtherTheory.GraphHQFT.RibbonGraph.circle`: the circle around an arc at a place.

## Main results

* `FurtherTheory.GraphHQFT.MappedGraph.degree_eq_of_circle`: the degree of an arc.
-/

open Set
open scoped unitInterval

universe w' v'

noncomputable section

namespace FurtherTheory.GraphHQFT

open FieldTheoryResults.SurgeryHQFT (box)

namespace RibbonGraph

variable {W : HQFT.Cobordism.{0} 2} (Γ : RibbonGraph W) (r : Fin Γ.arcs)

/-- A place on the middle line of the unit square. -/
def place {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : RibbonGraphB.unitSquare :=
  ⟨(1 / 2, t), by norm_num, ht.1.le, ht.2.le⟩

theorem circle_mem {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (s : ℝ) :
    Γ.arc r (1 / 2 - Real.sin (2 * Real.pi * s) / 2, t, Real.cos (2 * Real.pi * s)) ∈
      Γ.supportᶜ := by
  refine Γ.arc_notMem r ?_ ht fun h => ?_
  · exact ⟨(meridian_mem_box s).1, ⟨ht.1.le, ht.2.le⟩, (meridian_mem_box s).2.2⟩
  · obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
    have h₁ : Real.sin (2 * Real.pi * s) = 0 := by simpa using h₁
    have h₂ : Real.cos (2 * Real.pi * s) = 0 := h₂
    simpa [h₁, h₂] using Real.sin_sq_add_cos_sq (2 * Real.pi * s)

/-- The circle around an arc at a place, like the meridian in the middle. -/
def circle {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    Path (Γ.copyPoint (.inl r) (place ht)) (Γ.copyPoint (.inl r) (place ht)) where
  toFun s := ⟨_, Γ.circle_mem r ht s⟩
  continuous_toFun := ((Γ.continuousOn_thick (.inl r)).comp_continuous
    (f := fun s : I => (1 / 2 - Real.sin (2 * Real.pi * s) / 2, t, Real.cos (2 * Real.pi * s)))
      (by fun_prop) fun s => ⟨(meridian_mem_box s).1, ⟨ht.1.le, ht.2.le⟩,
        (meridian_mem_box s).2.2⟩).subtype_mk _
  source' := by simp [copyPoint, place, thick]
  target' := by simp [copyPoint, place, thick]

/-- The circle around an arc can be moved to the middle of the arc. -/
theorem circle_trans {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    (Path.Homotopic.Quotient.mk (Γ.circle r ht)).trans
        (.mk (Γ.copyPath (.inl r) (place ht) centre)) =
      (Path.Homotopic.Quotient.mk (Γ.copyPath (.inl r) (place ht) centre)).trans
        (.mk (Γ.meridian r)) := by
  have hl (τ : I) : AffineMap.lineMap t (1 / 2 : ℝ) (τ : ℝ) ∈ Ioo (0 : ℝ) 1 :=
    (convex_Ioo (0 : ℝ) 1).lineMap_mem ht (by norm_num) τ.2
  let H : C(I × I, ↥Γ.supportᶜ) := ⟨fun a => ⟨_, Γ.circle_mem r (hl a.2) a.1⟩,
    ((Γ.continuousOn_thick (.inl r)).comp_continuous
      (f := fun a : I × I => (1 / 2 - Real.sin (2 * Real.pi * a.1) / 2,
        AffineMap.lineMap t (1 / 2 : ℝ) (a.2 : ℝ), Real.cos (2 * Real.pi * a.1))) (by fun_prop)
      fun a => ⟨(meridian_mem_box a.1).1, ⟨(hl a.2).1.le, (hl a.2).2.le⟩,
        (meridian_mem_box a.1).2.2⟩).subtype_mk _⟩
  refine mk_trans_eq_of_square H _ _ _ _ (fun s => Subtype.ext (congrArg (Γ.arc r) ?_))
    (fun τ => Subtype.ext (congrArg (Γ.arc r) ?_)) (fun s => Subtype.ext (congrArg (Γ.arc r) ?_))
    fun τ => Subtype.ext (congrArg (Γ.arc r) ?_) <;> simp [place, centre]

end RibbonGraph

variable {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]
  (φ : FundamentalGroup.Concat X x ≃* G) {P : MappedGraph X x} {p : P.Point} {r : Fin P.graph.arcs}

/-- **The degree of an arc** is read off the circle around it at any place. -/
theorem MappedGraph.degree_eq_of_circle {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (γ : Path.Homotopic.Quotient p.1 (P.graph.copyPoint (.inl r) (RibbonGraph.place ht))) :
    GGraph.degree φ (p := p) (γ.trans (.mk (P.graph.copyPath (.inl r) _ RibbonGraph.centre))) =
      φ (.op (FundamentalGroup.fromPath (((image γ).trans
        ((Path.Homotopic.Quotient.mk (P.graph.circle r ht)).map P.map)).trans
          (image γ).symm))) := by
  have h := congrArg (Path.Homotopic.Quotient.map · P.map) (P.graph.circle_trans r ht)
  simp only [map_trans_class] at h
  rw [degree_eq φ _ (image _), quot_self, one_mul, inv_one, mul_one, imageDegree, quot, image_trans]
  refine congrArg (fun q => φ (.op (FundamentalGroup.fromPath q))) ?_
  simpa using conj_of_trans_eq (γ := image γ) rfl (by simpa using h)

end FurtherTheory.GraphHQFT
