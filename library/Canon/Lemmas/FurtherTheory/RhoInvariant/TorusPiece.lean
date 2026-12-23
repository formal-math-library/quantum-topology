/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.RhoInvariant.HoledTorus
import Canon.Lemmas.Manifold.FlatTorus
import Canon.Lemmas.Manifold.Orientation.Homological
import Canon.Lemmas.TopManifold.OrientationCriterion

/-!
# The two pieces of the 4-torus bounded by the 3-torus

A closed part `P` of the torus with a flat edge gives the 4-manifold `P × T²`, bounded by the
product of the edge with `T²`.  It is a part of the 4-torus, so it is orientable.

## Main results

* `FurtherTheory.RhoInvariant.isTopologicalManifold_torusPiece`,
  `FurtherTheory.RhoInvariant.mem_boundary_torusPiece`: the manifold and its boundary.
* `FurtherTheory.RhoInvariant.nonempty_orientation_torusPiece`: it is orientable.
-/

open Set Metric Topology TopManifold AlgebraicTopology
open Manifold (FlatTorus)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.RhoInvariant

variable {P : Set (Circle × Circle)}

/-- The product of a part of the torus with a flat edge and of a torus is a 4-manifold. -/
theorem isTopologicalManifold_torusPiece (hP : ∀ x ∈ frontier P, IsFlatSideAt 1 P x) :
    IsTopologicalManifold 4 (P × FlatTorus 2) :=
  (isTopologicalManifold_of_flatSide (n := 1) exists_chart_circle_prod_circle hP).prod
    (k := 2) (m := 2) fun x => ⟨chartAt _ x, mem_chart_source _ x⟩

/-- Its boundary lies over the edge. -/
theorem mem_boundary_torusPiece (hP : ∀ x ∈ frontier P, IsFlatSideAt 1 P x)
    (p : P × FlatTorus 2) :
    p ∈ boundary 4 (P × FlatTorus 2) ↔ (p.1 : Circle × Circle) ∈ frontier P := by
  have h := mem_boundary_prod_iff (k := 2) (m := 2) (y := p.1) (x := p.2)
    ((isTopologicalManifold_of_flatSide (n := 1) exists_chart_circle_prod_circle
      hP).exists_halfSpace_chart p.1) ⟨chartAt _ p.2, mem_chart_source _ p.2⟩
  refine h.trans ?_
  rw [show boundary 2 P = _ from boundary_of_flatSide (n := 1) exists_chart_circle_prod_circle hP]
  exact Iff.rfl

/-- The product is orientable: its interior is a part of the 4-torus. -/
theorem nonempty_orientation_torusPiece (hP : ∀ x ∈ frontier P, IsFlatSideAt 1 P x) :
    Nonempty (TopManifold.Orientation 4 (P × FlatTorus 2)) := by
  obtain ⟨ν⟩ : Nonempty (ROrientation ℤ 4 (FlatTorus 4)) := by
    have h := (Manifold.isOrientableB_iff_nonempty_rOrientation (I := 𝓡 4)
      (M := FlatTorus 4)).1 ⟨FlatTorus.orientation 4⟩
    rwa [finrank_euclideanSpace_fin] at h
  let c : Circle ≃ₜ AddCircle (1 : ℝ) := (AddCircle.homeomorphCircle one_ne_zero).symm
  let T : (Circle × Circle) × FlatTorus 2 ≃ₜ FlatTorus 4 :=
    (((c.prodCongr c).trans (Homeomorph.piFinTwo fun _ => AddCircle (1 : ℝ)).symm).prodCongr
      (Homeomorph.refl (Fin 2 → AddCircle (1 : ℝ)))).trans (Fin.appendHomeomorph 2 2)
  have hmem : ∀ p : P × FlatTorus 2, p ∈ manifoldInterior 4 (P × FlatTorus 2) ↔
      (p.1 : Circle × Circle) ∈ interior P := fun p => by
    have h := mem_boundary_torusPiece hP p
    refine ⟨fun hp => ?_, fun hp {_} hb => (h.1 hb).2 hp⟩
    by_contra hi
    exact hp (h.2 ⟨subset_closure p.1.2, hi⟩)
  have hval : IsOpenEmbedding fun x : ↥(manifoldInterior 4 (P × FlatTorus 2)) =>
      ((x.1.1 : Circle × Circle), x.1.2) := by
    refine ⟨(IsEmbedding.subtypeVal.prodMap IsEmbedding.id).comp IsEmbedding.subtypeVal, ?_⟩
    convert (isOpen_interior (s := P)).prod (isOpen_univ (X := FlatTorus 2))
    ext ⟨u, q⟩
    refine ⟨fun ⟨x, hx⟩ => ⟨?_, trivial⟩, fun h => ?_⟩
    · rw [show u = (x.1.1 : Circle × Circle) from (congrArg Prod.fst hx).symm]
      exact (hmem x.1).1 x.2
    · exact ⟨⟨(⟨u, interior_subset h.1⟩, q), (hmem _).2 h.1⟩, rfl⟩
  have hg := T.isOpenEmbedding.comp hval
  obtain ⟨ρ, -⟩ := ROrientation.exists_map_eq _ hg ν
  refine ⟨⟨fun x => ρ.toFun x, fun x => ?_⟩⟩
  obtain ⟨e₀, he₀⟩ := (isTopologicalManifold_torusPiece hP).exists_chart_manifoldInterior x
  obtain ⟨e, hx, het⟩ := exists_chart_target_eq_univ e₀ he₀
  obtain ⟨r, hr, μB, hB, hμB⟩ := homologyAlong.exists_ball_of_isLocallyConsistent ℤ
    ρ.isLocallyConsistent (fun y => (ρ.toFun y).span_eq_top) e hx
  exact ⟨e, hx, het, r, hr, μB, hB, hμB⟩

/-- The 3-torus as the part of the 4-torus over the circle that cuts the torus. -/
def torusEdge (hP : frontier P = range edgeCircle) (hc : IsClosed P) :
    C(FlatTorus 3, P × FlatTorus 2) where
  toFun q := (⟨edgeCircle (AddCircle.toCircle (q 0)), hc.frontier_subset (hP ▸ mem_range_self _)⟩,
    fun j => q j.succ)
  continuous_toFun := by
    have h : ∀ j, Continuous fun q : FlatTorus 3 => q j := fun j =>
      continuous_apply (A := fun _ : Fin 3 => AddCircle (1 : ℝ)) j
    exact ((edgeCircle.continuous.comp (AddCircle.continuous_toCircle.comp (h 0))).subtype_mk
      _).prodMk (continuous_pi fun j => h j.succ)

/-- The 3-torus is embedded. -/
theorem isEmbedding_torusEdge (hP : frontier P = range edgeCircle) (hc : IsClosed P) :
    IsEmbedding (torusEdge hP hc) := by
  refine ((torusEdge hP hc).continuous.isClosedEmbedding fun q q' h => ?_).isEmbedding
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  refine funext fun j => Fin.cases ?_ (fun j => congrFun h2 j) j
  exact AddCircle.injective_toCircle one_ne_zero
    (edgeCircle_injective (congrArg (Subtype.val : P → Circle × Circle) h1))

/-- The 3-torus is the boundary. -/
theorem range_torusEdge (hP : frontier P = range edgeCircle) (hc : IsClosed P)
    (hf : ∀ x ∈ frontier P, IsFlatSideAt 1 P x) :
    range (torusEdge hP hc) = boundary 4 (P × FlatTorus 2) := by
  ext p
  rw [mem_boundary_torusPiece hf, hP]
  constructor
  · rintro ⟨q, rfl⟩
    exact mem_range_self _
  · rintro ⟨z, hz⟩
    refine ⟨Fin.cons ((AddCircle.homeomorphCircle one_ne_zero).symm z) p.2,
      Prod.ext (Subtype.ext (Eq.trans (congrArg edgeCircle ?_) hz)) rfl⟩
    exact (AddCircle.homeomorphCircle_apply one_ne_zero _).symm.trans
      ((AddCircle.homeomorphCircle one_ne_zero).apply_symm_apply z)

end FurtherTheory.RhoInvariant

end
