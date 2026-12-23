/-
Principal bundles for a discrete group whose projection is a local diffeomorphism are smooth
principal bundles; the line over the circle.
-/
import Canon.Geometry.Manifold.ChernSimons.Connection
import Canon.Lemmas.Topology.FiberBundle.LineOverCircle
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Smooth principal bundles for discrete groups

* `PrincipalBundle.isSmooth_of_isLocalDiffeomorph`: a principal bundle for a discrete group,
  whose projection is a local diffeomorphism and on whose total space every element of the group
  acts smoothly, is a smooth principal bundle: every local trivialisation is smooth with a smooth
  inverse.
* `PrincipalBundle.isSmooth_lineOverCircle`: the line over the circle `ℝ¹ / ℤ¹` is a smooth
  principal bundle for the integers, a manifold of dimension zero.
-/

open Bundle MulOpposite Set Filter Topology
open scoped Manifold ContDiff

universe u

namespace PrincipalBundle

section Discrete

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*}
  [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [DiscreteTopology G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  [IsManifold IM ∞ M] {P : PrincipalBundle.{u} G M} [ChartedSpace H' P.E] [IsManifold I' ∞ P.E]

/-- A principal bundle for a discrete group, whose projection is a local diffeomorphism and on
which every element of the group acts smoothly, is a smooth principal bundle. -/
theorem isSmooth_of_isLocalDiffeomorph (hproj : IsLocalDiffeomorph I' IM ∞ P.proj)
    (hsmul : ∀ g : G, ContMDiff I' I' ∞ fun p : P.E ↦ op g • p) : P.IsSmooth IM I I' := by
  refine ⟨hproj.contMDiff, fun b ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨e, hb, he⟩ := P.exists_trivialization b
    refine ⟨e, hb, he, fun p hp ↦ ?_, fun y hy ↦ ?_⟩
    · -- the first coordinate is the projection, the second one is locally constant
      have h1 : ContMDiffWithinAt I' IM ∞ (fun q ↦ (e q).1) e.source p :=
        (hproj.contMDiff p).contMDiffWithinAt.congr (fun q hq ↦ e.coe_fst hq) (e.coe_fst hp)
      have hc : ContinuousWithinAt (fun q ↦ (e q).2) e.source p :=
        (continuous_snd.comp_continuousOn e.continuousOn_toFun) p hp
      have h2 : ContMDiffWithinAt I' I ∞ (fun q ↦ (e q).2) e.source p :=
        contMDiffWithinAt_const.congr_of_eventuallyEq
          (hc ((isOpen_discrete {(e p).2}).mem_nhds rfl)) rfl
      exact h1.prodMk h2
    · -- near a point the inverse is a local inverse of the projection after the first coordinate
      obtain ⟨Φ, hq₀, hΦ⟩ := hproj (e.toOpenPartialHomeomorph.symm y)
      have hopen : IsOpen (e.target ∩ e.toOpenPartialHomeomorph.symm ⁻¹' Φ.source) :=
        e.toOpenPartialHomeomorph.continuousOn_symm.isOpen_inter_preimage e.open_target
          Φ.open_source
      have hev : e.toOpenPartialHomeomorph.symm =ᶠ[𝓝[e.target] y] fun z ↦ Φ.invFun z.1 := by
        filter_upwards [mem_nhdsWithin_of_mem_nhds (hopen.mem_nhds ⟨hy, hq₀⟩)] with z hz
        have h3 : Φ (e.toOpenPartialHomeomorph.symm z) = z.1 := by
          rw [← hΦ hz.2]
          exact e.proj_symm_apply hz.1
        rw [← h3]
        exact (Φ.left_inv' hz.2).symm
      have hy1 : y.1 ∈ Φ.target := by
        have h3 : Φ (e.toOpenPartialHomeomorph.symm y) = y.1 := by
          rw [← hΦ hq₀]
          exact e.proj_symm_apply hy
        rw [← h3]
        exact Φ.map_source' hq₀
      have h4 : ContMDiffAt (IM.prod I) I' ∞ (fun z : M × G ↦ Φ.invFun z.1) y :=
        ContMDiffAt.comp y (Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds hy1))
          contMDiffAt_fst
      refine h4.contMDiffWithinAt.congr_of_eventuallyEq hev ?_
      exact hev.self_of_nhdsWithin hy
  · -- near a point the action is the action of one element of the group
    have hev : (fun z : P.E × G ↦ op z.2 • z.1) =ᶠ[𝓝 x] fun z ↦ op x.2 • z.1 := by
      filter_upwards [(isOpen_discrete {x.2}).preimage continuous_snd |>.mem_nhds rfl] with z hz
      rw [show z.2 = x.2 from hz]
    exact (((hsmul x.2).comp contMDiff_fst) x).congr_of_eventuallyEq hev

end Discrete

section Line

attribute [local instance] intChartedSpace

/-- The line over the circle `ℝ¹ / ℤ¹` is a smooth principal bundle for the integers, a
manifold of dimension zero. -/
theorem isSmooth_lineOverCircle :
    lineOverCircle.IsSmooth (𝓡 1) 𝓘(ℝ, Fin 0 → ℝ) (𝓡 1) :=
  isSmooth_of_isLocalDiffeomorph (Manifold.FlatTorus.isLocalDiffeomorph_proj ∞) fun g ↦
    show ContMDiff (𝓡 1) (𝓡 1) ∞ fun x : EuclideanSpace ℝ (Fin 1) ↦
      x + ((Multiplicative.toAdd g : ℤ) : ℝ) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) from
    (contDiff_id.add contDiff_const).contMDiff

end Line

end PrincipalBundle
