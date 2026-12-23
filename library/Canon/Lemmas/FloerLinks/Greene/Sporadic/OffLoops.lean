/-
The loops of the sporadic families in the surface and their words on the two sides.
-/
import Canon.Lemmas.FloerLinks.Greene.Sporadic.Loops

/-!
# Loops in the surface

Chart paths which close up in the surface give loops of the frontier of the first side, which
both sides read.  This turns the chains of steps into loops off the braid and the line.

## Main results

* `FloerLinks.Greene.Sporadic.Model.HasOffLoop.exists_loop`: the loops off the curves.
-/

open Manifold3 Manifold3.TunnelOne Surface Surface.PointPush
open scoped unitInterval

noncomputable section

namespace FloerLinks.Greene.Sporadic

open SolidTorusBraid

/-- The chart as a map to the surface. -/
def chartSurface : C(↥chartDomain, ↥(frontier sideOne)) :=
  ⟨fun p => ⟨chartMap p.1, mem_frontier_of_mem_sides p.2.mem_sideOne p.2.mem_sideTwo⟩,
    (chartMap.continuous.comp continuous_subtype_val).subtype_mk _⟩

/-- Chart points with one image are one point of the surface. -/
theorem chartSurface_eq {P Q : ↥chartDomain} (h : chartMap P = chartMap Q) :
    chartSurface P = chartSurface Q :=
  Subtype.ext h

/-- The picture of the surface on the first side. -/
def surfaceViewOne : C(↥(frontier sideOne), ↥twicePuncturedPlane) :=
  sideOneMap.comp
    ⟨Set.inclusion isSmoothHandlebody_sideOne.isCompact.isClosed.frontier_subset,
      continuous_inclusion _⟩

/-- The picture of the surface on the second side. -/
def surfaceViewTwo : C(↥(frontier sideOne), ↥twicePuncturedPlane) :=
  outerMap.comp
    ⟨Set.inclusion (isSmoothHeegaardSplitting_sides.inter_eq_frontier_fst ▸ Set.inter_subset_right),
      continuous_inclusion _⟩

/-- A chart path on the surface reads the quotient of the words of its ends on the first side. -/
theorem reading_viewOne {P Q : ↥chartDomain} (γ : Path P Q) :
    reading ((γ.map chartSurface.continuous).map surfaceViewOne.continuous) =
      (angleWord P)⁻¹ * angleWord Q :=
  reading_innerView γ

/-- A chart path on the surface reads its chart word on the second side. -/
theorem reading_viewTwo {P Q : ↥chartDomain} (γ : Path P Q) :
    reading ((γ.map chartSurface.continuous).map surfaceViewTwo.continuous) = chartReading γ :=
  rfl

/-- Two chart paths that meet in the surface. -/
def joinPath {P A B Q : ↥chartDomain} (γ : Path P A) (δ : Path B Q)
    (hAB : chartMap A = chartMap B) (hPQ : chartMap P = chartMap Q) :
    Path (chartSurface P) (chartSurface P) :=
  (γ.map chartSurface.continuous).trans
    ((δ.map chartSurface.continuous).cast (chartSurface_eq hAB) (chartSurface_eq hPQ))

/-- A point of two joined chart paths is on one of them. -/
theorem joinPath_mem {P A B Q : ↥chartDomain} (γ : Path P A) (δ : Path B Q)
    (hAB : chartMap A = chartMap B) (hPQ : chartMap P = chartMap Q) (t : I) :
    (∃ s, (joinPath γ δ hAB hPQ t : Knot.SphereTunnel.S3) = chartMap (γ s).1) ∨
      ∃ s, (joinPath γ δ hAB hPQ t : Knot.SphereTunnel.S3) = chartMap (δ s).1 := by
  rw [joinPath, Path.trans_apply]
  split_ifs
  exacts [Or.inl ⟨_, rfl⟩, Or.inr ⟨_, rfl⟩]

/-- Two joined chart paths read the product of their words. -/
theorem reading_joinPath (f : C(↥(frontier sideOne), ↥twicePuncturedPlane))
    {P A B Q : ↥chartDomain} (γ : Path P A) (δ : Path B Q)
    (hAB : chartMap A = chartMap B) (hPQ : chartMap P = chartMap Q) :
    reading ((joinPath γ δ hAB hPQ).map f.continuous) =
      reading ((γ.map chartSurface.continuous).map f.continuous) *
        reading ((δ.map chartSurface.continuous).map f.continuous) := by
  rw [joinPath, Path.map_trans, reading_trans]
  exact congrArg _ (reading_cast ((δ.map chartSurface.continuous).map f.continuous)
    (congrArg f (chartSurface_eq hAB)) (congrArg f (chartSurface_eq hPQ)))

/-- **A loop of the surface off the curves** with the words of its two chains. -/
theorem Model.HasOffLoop.exists_loop {M : Model} {P : ↥chartDomain}
    {inner outer : FreeGroup (Fin 2)} (h : M.HasOffLoop P inner outer) :
    ∃ γ : Path (chartSurface P) (chartSurface P),
      (∀ t, (γ t).1 ∉ M.braid.carrier ∧ ¬ M.OnLine (γ t).1) ∧
      reading (γ.map surfaceViewOne.continuous) = MulAut.conj (angleWord P)⁻¹ inner ∧
      reading (γ.map surfaceViewTwo.continuous) = outer := by
  obtain ⟨A, B, Q, u, v, ⟨γ, hγ, hu⟩, ⟨δ, hδ, hv⟩, hAB, hPQ, rfl, rfl⟩ := h
  refine ⟨joinPath γ δ hAB hPQ, fun t => ?_, ?_, ?_⟩
  · rcases joinPath_mem γ δ hAB hPQ t with ⟨s, e⟩ | ⟨s, e⟩ <;> rw [e]
    exacts [hγ s, hδ s]
  · rw [reading_joinPath, reading_viewOne, reading_viewOne, MulAut.conj_apply]
    group
  · rw [reading_joinPath, reading_viewTwo, reading_viewTwo, hu, hv]

end FloerLinks.Greene.Sporadic

end
