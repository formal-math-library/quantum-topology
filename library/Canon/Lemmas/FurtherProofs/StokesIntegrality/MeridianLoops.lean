/-
Every triangulation of a knot exterior has a meridian loop.
-/
import Canon.Lemmas.FurtherTheory.KnotResurgence.Peripheral.Meridian
import Canon.Lemmas.FurtherProofs.StokesIntegrality.TorusLoops
import Canon.Lemmas.TopManifold.DomainImage

/-!
# Meridian loops exist

In an ideal triangulation of the exterior of a tube of a knot whose cusps are tori, the truncation
surface is the boundary torus of the tube.  So some normal loop of the triangulation has a simple
curve that runs once around the knot and does not wind along it.
-/

noncomputable section

open TuraevViro TuraevViro.GluedTetrahedra Set Topology SpineCalculus.Peripheral
open scoped Manifold unitInterval

namespace FurtherProofs.StokesIntegrality

/-- An injective continuous map of the torus to itself is surjective. -/
theorem surjective_of_injective_torus {f : Circle × Circle → Circle × Circle} (hf : Continuous f)
    (hinj : Function.Injective f) : Function.Surjective f := by
  have ho := TopManifold.isOpenMap_of_injective_of_euclidean_charts
    TopManifold.exists_chart_circle_prod_circle TopManifold.exists_chart_circle_prod_circle hf hinj
  exact range_eq_univ.1 (IsClopen.eq_univ ⟨(isCompact_range hf).isClosed, ho.isOpen_range⟩
    (range_nonempty f))

/-- The truncation surface of a triangulation with torus cusps is every embedded torus in which it
lies. -/
theorem range_eq_truncationSurface {M : Type*} [TopologicalSpace M] [Nonempty M]
    {T : GluedTetrahedra M} (hT : T.IsTorusCusped) {e : Circle × Circle → M} (he : IsEmbedding e)
    (hsub : T.truncationSurface ⊆ range e) : range e = T.truncationSurface := by
  refine Subset.antisymm ?_ hsub
  obtain ⟨⟨t, -⟩, -⟩ := Quot.exists_rep (T.homeo.symm (Classical.arbitrary M))
  obtain ⟨F⟩ := nonempty_homeomorph_cuspTorus hT (T.cuspAt t 0)
  have hS : T.cuspTorus (T.cuspAt t 0) ⊆ T.truncationSurface :=
    (subset_iUnion T.cuspTorus _).trans (iUnion_cuspTorus hT.1.1).subset
  let g : Circle × Circle → Circle × Circle := fun w =>
    he.toHomeomorph.symm ⟨F.symm w, hsub (hS (F.symm w).2)⟩
  have hg : ∀ w, e (g w) = F.symm w := fun w =>
    congrArg Subtype.val (he.toHomeomorph.apply_symm_apply _)
  have hcont : Continuous g := by fun_prop
  rintro _ ⟨w, rfl⟩
  obtain ⟨v, rfl⟩ := surjective_of_injective_torus hcont (fun v v' h => F.symm.injective
    (Subtype.ext (by rw [← hg, ← hg, h]))) w
  exact hg v ▸ hS (F.symm v).2

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  (N : Knot.Tube K)

/-- The boundary torus of the exterior of a tube: the first circle runs around the knot, the second
along it. -/
def boundaryMap : C(Circle × Circle, ↥N.exterior) where
  toFun w := ⟨N.solidTorusMap 0 (⟨w.1, mem_closedBall_zero_iff.2 w.1.norm_coe.le⟩, w.2),
    N.boundaryTorus_subset_exterior 0
      (N.solidTorusMap_image_sphere 0 ▸ mem_image_of_mem _ w.1.norm_coe)⟩
  continuous_toFun := ((N.continuous_solidTorusMap 0).comp (by fun_prop)).subtype_mk _

/-- The boundary torus is embedded. -/
theorem isEmbedding_boundaryMap : IsEmbedding (boundaryMap N) :=
  ((boundaryMap N).continuous.isClosedEmbedding fun w w' h => by
    have h := N.injective_solidTorusMap 0 (congrArg Subtype.val h)
    exact Prod.ext
      (Circle.ext (congrArg (fun p : Metric.closedBall (0 : ℂ) 1 × Circle => (p.1 : ℂ)) h))
      (congrArg (fun p : Metric.closedBall (0 : ℂ) 1 × Circle => p.2) h)).isEmbedding

variable {T : GluedTetrahedra ↥N.exterior} (hT : T.IsTorusCusped)
include hT

/-- The truncation surface of a triangulation of a knot exterior is the boundary torus. -/
theorem range_boundaryMap : range (boundaryMap N) = T.truncationSurface := by
  have : Nonempty ↥N.exterior := ⟨boundaryMap N 1⟩
  refine range_eq_truncationSurface hT (isEmbedding_boundaryMap N) fun y hy => ?_
  have h := truncationSurface_subset_boundary hT hy
  rw [N.boundary_exterior_knot] at h
  have h' : (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ N.boundaryTorus 0 := h
  rw [← N.solidTorusMap_image_sphere 0] at h'
  obtain ⟨⟨w, v⟩, hw, hy⟩ := h'
  exact ⟨(⟨w, mem_sphere_zero_iff_norm.2 hw⟩, v), Subtype.ext hy⟩

/-- **Every triangulation of a knot exterior with torus cusps has a meridian loop.** -/
theorem exists_isMeridianLoop : ∃ L : T.CuspLoop, N.IsMeridianLoop T L := by
  have : Nonempty ↥N.exterior := ⟨boundaryMap N 1⟩
  obtain ⟨L, P, γ, hγ, a, b, hab, hb, ha⟩ :=
    exists_loop_along_fst hT (e := fun _ : Fin 1 => boundaryMap N)
      (fun _ => isEmbedding_boundaryMap N) (fun i j hij => absurd (Subsingleton.elim i j) hij)
      ((iUnion_const _).trans (range_boundaryMap N hT)) 0
  have hpath : ∀ s, (γ s : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      N 0 (b s, Complex.exp (a s * Complex.I)) := fun s => by
    rw [hab]
    show N.solidTorusMap 0 (_, Circle.exp (b s)) = _
    rw [N.solidTorusMap_exp]
    rfl
  exact ⟨L, P, γ, hγ, ha.imp
    (fun h => ⟨b, a, by simp [hb], by simpa using h, hpath⟩)
    fun h => ⟨b, a, by simp [hb], by simpa using h, hpath⟩⟩

end FurtherProofs.StokesIntegrality

end
