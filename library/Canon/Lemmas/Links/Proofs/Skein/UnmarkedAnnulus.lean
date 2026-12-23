import Canon.Lemmas.Links.Proofs.Skein.MullerDiagram
import Canon.Lemmas.QuantumTrace.ModelTriangle
import Canon.Lemmas.Skein.AnnulusArc
import Canon.Lemmas.Skein.AnnulusTopCharts
import Canon.Lemmas.Skein.ArcCrossing
import Canon.Lemmas.Skein.MullerBasisProof.Reduction.MullerDiagram

/-!
# Müller's diagrams on the annulus without marked points

The two definitions of Müller's diagrams agree on a marked surface with a marked point on every
boundary component.  They differ on the annulus without marked points.  A path along its boundary
leads from every boundary point to itself, so that no arc is allowed in
`Canon.Skein.StatedTangle.IsMullerDiagram`.  A chart at the boundary never shows a point before
itself, so that `Skein.StatedTangle.IsMullerDiagram` allows a radial arc, with one end on each
boundary circle.

## Main results

* `numArcs_eq_zero`: the diagrams of curves have no arcs.
* `exists_forall_not_isotopicB`: a diagram of bands that comes from no diagram of curves.
-/

open Set Function Topology
open Skein Skein.AnnulusArc
open Surface.CutExamples
open scoped Manifold ContDiff

noncomputable section

namespace Published.Links.MullerDiagram

/-- The closed annulus without marked points. -/
def annulus : Canon.MarkedSurface where
  carrier := Annulus
  orientation := annulusOrientation.toOther
  marked := ∅

/-- A path along the boundary of the annulus leads from every boundary point to itself. -/
theorem boundaryPrecedes_self {x : annulus.carrier} (hx : x ∈ annulus.boundary) :
    annulus.BoundaryPrecedes x x := by
  have key : ∀ {ψ : EuclideanHalfSpace 2 → annulus.carrier},
      IsOrientedHalfDisc annulusOrientation ψ → annulus.BoundaryPrecedes
        (ψ (HalfPlaneBoundary.bpt (2 * Real.pi))) (ψ (HalfPlaneBoundary.bpt 0)) := fun hψ =>
    Export.boundaryPrecedes_of_isOrientedHalfDisc (S := annulus) hψ
      (fun _ => Finset.notMem_empty _) (by positivity)
  obtain h | h := annulusHeight_eq_of_mem_boundary hx
  · obtain ⟨t, rfl⟩ := exists_eq_annulusPt h
    have := key (isOrientedHalfDisc_annulusChart one_pos le_rfl t)
    rw [annulusChart_bpt, annulusChart_bpt] at this
    simpa [annulusPt, Circle.exp_sub] using this
  · obtain ⟨t, rfl⟩ := exists_eq_annulusTopPt h
    have := key (isOrientedHalfDisc_annulusTopChart one_pos le_rfl t)
    rw [annulusTopChart_bpt, annulusTopChart_bpt] at this
    simpa [annulusTopPt, Circle.exp_add] using this

/-- In the sense of `Canon.Skein.StatedTangle.IsMullerDiagram`, the diagrams of Müller's basis on
the annulus without marked points have no arcs. -/
theorem numArcs_eq_zero {α : Canon.Skein.StatedTangle annulus.punctured}
    (hα : α.IsMullerDiagram) : α.numArcs = 0 := by
  by_contra h
  let e : α.End := (⟨0, Nat.pos_of_ne_zero h⟩, false)
  exact (hα.2.1 e e (boundaryPrecedes_self
    ((𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.1 (α.isTangleBand.end_boundary _ _)))).false

/-- The product of the interval and the circle is diffeomorphic to the annulus. -/
def annulusDiffeomorph :
    (Icc (0 : ℝ) 1 × Circle) ≃ₘ⟮(𝓡∂ 1).prod (𝓡 1), 𝓡∂ 2⟯ annulus.punctured :=
  let e : (Icc (0 : ℝ) 1 × Circle) ≃ₘ⟮(𝓡∂ 1).prod (𝓡 1), 𝓡∂ 2⟯ annulus.carrier :=
    (Diffeomorph.prodComm _ _ _ _ _).trans
      (Manifold.EuclideanProdOverHalfSpace.diffeomorph _ _ _ _)
  { toFun := fun x => ⟨e x, Finset.notMem_empty _⟩
    invFun := fun y => e.symm y
    left_inv := e.symm_apply_apply
    right_inv := fun y => Subtype.ext (e.apply_symm_apply y)
    contMDiff_toFun := Manifold.contMDiff_opens_iff.2 e.contMDiff
    contMDiff_invFun := e.symm.contMDiff.comp contMDiff_subtype_val }

/-- The radial segment of the annulus is a simple diagram. -/
theorem isSimpleDiagram_radialSegment :
    IsSimpleDiagram ((𝓡∂ 1).prod (𝓡 1)) radialSegment := by
  refine ⟨?_, fun x hx => ?_⟩
  · obtain ⟨P, n, m, c, γ, hc, hγ, h₁, h₂, h₃, hC, -⟩ := exists_isRelMulticurve_radialSegment
    refine ⟨n, m, c, γ, hc, hγ, h₁, h₂, h₃, hC, ?_⟩
    ext x
    rw [hC]
    constructor
    · rintro ⟨hx | hx, hb⟩
      · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
        exact absurd hb (disjoint_left.1 (hc i).2.2 hi)
      · obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hx
        exact ⟨j, (((hγ j).2 t).1 hb).imp (congrArg _ ·.symm) (congrArg _ ·.symm)⟩
    · rintro ⟨j, rfl | rfl⟩
      exacts [⟨.inr (mem_iUnion.2 ⟨j, 0, rfl⟩), ((hγ j).2 0).2 (.inl rfl)⟩,
        ⟨.inr (mem_iUnion.2 ⟨j, 1, rfl⟩), ((hγ j).2 1).2 (.inr rfl)⟩]
  · by_cases hxD : x ∈ radialSegment
    · rw [isPreconnected_radialSegment.connectedComponentIn hxD] at hx
      obtain ⟨ψ, hψ, hinj, hbd, h⟩ := hx
      exact image_cornerCurve_ne_radialSegment hψ hinj hbd h
    · rw [connectedComponentIn_eq_empty hxD] at hx
      exact hx.nonempty.ne_empty rfl

/-- A radial arc with the state `+` at both ends is a diagram of Müller's basis, in the sense of
`Skein.StatedTangle.IsMullerDiagram`. -/
theorem isMullerDiagram_radialTangle
    (o : Manifold.Orientation ((𝓡∂ 1).prod (𝓡 1)) (Icc (0 : ℝ) 1 × Circle)) :
    (radialTangle 0 0 1 one_pos (1 : ℤˣ) 1).IsMullerDiagram o := by
  refine ⟨?_, ordConnected_radialTangle one_pos 1 1, ?_,
    fun x _ l p hp _ => eq_of_mem_radialTangle_ends one_pos 1 hp,
    fun ψ _ => ⟨1, fun x _ l p hp _ => eq_of_mem_radialTangle_ends one_pos 1 hp⟩⟩
  · rw [fst_image_radialTangle]
    exact isSimpleDiagram_radialSegment
  · rintro p hp q hq ⟨ψ, hψ, x, hx, y, hy, hx0, hy0, hyx, hpx, hqy⟩
    have h := fst_eq_of_mem_radialTangle one_pos 1 1 hp hq
      (hpx ▸ hqy ▸ fst_eq_of_boundary_iff hψ.1.continuous hψ.2.2.2 hx0 hy0)
    rw [← hpx, ← hqy] at h
    exact absurd (hψ.2.2.1 hx hy h ▸ hyx) (lt_irrefl _)

/-- **The two definitions differ on the annulus without marked points.**  There is a diagram `T` of
Müller's basis, in the sense of `Skein.StatedTangle.IsMullerDiagram`, that is isotopic to the
vertical bands over no diagram of Müller's basis in the sense of
`Canon.Skein.StatedTangle.IsMullerDiagram`. -/
theorem exists_forall_not_isotopicB (o : Manifold.Orientation (𝓡∂ 2) annulus.punctured) :
    ∃ T : StatedSurfaceTangle (𝓡∂ 2) annulus.punctured, T.IsMullerDiagram o ∧
      ∀ (α : Canon.Skein.StatedTangle annulus.punctured)
        (T' : StatedSurfaceTangle (𝓡∂ 2) annulus.punctured),
        α.IsMullerDiagram → Export.IsDiagramLift α T' → ¬ T.IsotopicB T' := by
  obtain ⟨o₀, ho₀, -⟩ := Manifold.Orientation.existsUnique_preserves_diffeomorph (by simp) o
    annulusDiffeomorph.symm
  have h : IsMarkedEmbedding o₀ o _ _ annulusDiffeomorph :=
    .of_inverse annulusDiffeomorph.symm_apply_apply annulusDiffeomorph.apply_symm_apply
      annulusDiffeomorph.contMDiff annulusDiffeomorph.symm.contMDiff ho₀.diffeomorph_symm ho₀
  have h' : IsMarkedEmbedding o o₀ _ _ annulusDiffeomorph.symm :=
    .of_inverse annulusDiffeomorph.apply_symm_apply annulusDiffeomorph.symm_apply_apply
      annulusDiffeomorph.symm.contMDiff annulusDiffeomorph.contMDiff ho₀ ho₀.diffeomorph_symm
  refine ⟨(radialTangle 0 0 1 one_pos (1 : ℤˣ) 1).mapEmbedding h,
    (isMullerDiagram_radialTangle o₀).mapEmbedding h annulusDiffeomorph.toHomeomorph.isEmbedding
      (annulusDiffeomorph.surjective.range_eq ▸ isClopen_univ)
      fun ψ hψ _ => ⟨_, hψ.mapEmbedding h', funext fun x =>
        (annulusDiffeomorph.apply_symm_apply (ψ x)).symm⟩, fun α T' hα hT' hiso => ?_⟩
  obtain ⟨p, l, hp⟩ := hiso.endPoints_nonempty_iff.1
    ⟨_, 1, mem_image_of_mem _ (left_mem_radialTangle_ends one_pos 1 1)⟩
  obtain ⟨j, -⟩ := (forall_ends_iff hα.1.1 hT').1 l p hp
  exact (numArcs_eq_zero hα ▸ j).elim0

end Published.Links.MullerDiagram

end
