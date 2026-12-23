/-
A shadow of the surface of a bordered diagram off its α-circles is a torus less finitely many
points.
-/
import Canon.Lemmas.FurtherProofs.ImmersedCurves.Proofs.AlphaSystems.CappedTorus
import Canon.Lemmas.Sutured.Slides.CappingExists
import Canon.Lemmas.Topology.FinitePunctureExtension

/-!
# The shadow of a bordered diagram of genus one boundary

A closed surface which is, less finitely many points, an injective continuous image of the surface
of a diagram less its α-circles is that surface capped along the circles: the map of the capped
surface less the centres is open by invariance of domain, and extends over the punctures.  The
capped surface is a torus.

These are lemmas of `Canon.Lemmas.FloerTheory.BorderedSides.Proofs.ShadowTorus`, over fewer files.

## Main results

* `FloerTheory.BorderedSides.hasConnectedPunctures_of_charts`: punctures in manifolds of dimension
  at least two.
* `FloerTheory.BorderedSides.nonempty_homeomorph_capped_of_shadow`: the shadow is the capped
  surface.
* `FloerTheory.BorderedSides.nonempty_homeomorph_torus_of_shadow`: over a pointed matched circle
  of genus one the shadow is a torus.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Metric BorderedFloer Sutured.Slides FloerTheory.BorderedUniqueness
open FurtherProofs.ImmersedCurves.FloerTheory.BorderedUniqueness

noncomputable section

namespace FurtherProofs.ImmersedCurves

namespace FloerTheory.BorderedSides

/-- A set of points of a manifold of dimension at least two has connected punctures. -/
theorem hasConnectedPunctures_of_charts {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] (hE : 1 < Module.rank ℝ E) [TopologicalSpace X] [ChartedSpace E X]
    (P : Set X) : TopologicalSpace.HasConnectedPunctures P := by
  intro p _
  let e := chartAt E p
  have hp : p ∈ e.source := mem_chart_source E p
  refine ⟨?_, fun N hN => ?_⟩
  · have : (𝓝[≠] e p).NeBot := inferInstance
    refine (this.map e.symm).mono (le_inf ?_ ?_)
    · exact (e.tendsto_symm hp).mono_left nhdsWithin_le_nhds
    · refine le_principal_iff.2 (mem_map.2 ?_)
      filter_upwards [nhdsWithin_le_nhds (e.open_target.mem_nhds (e.map_source hp)),
        self_mem_nhdsWithin] with y hy hne h
      exact hne (by rw [← e.right_inv hy, mem_singleton_iff.1 h]; rfl)
  · obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem (e.open_target.mem_nhds
      (e.map_source hp)) ((e.tendsto_symm hp) hN))
    refine ⟨e.symm '' ball (e p) r, ?_, ?_, ⟨e p, mem_ball_self hr, e.left_inv hp⟩, ?_⟩
    · rintro _ ⟨y, hy, rfl⟩
      exact (hball hy).2
    · exact e.isOpen_image_symm_of_subset_target isOpen_ball fun y hy => (hball hy).1
    · have h : e.symm '' ball (e p) r \ {p} = e.symm '' (ball (e p) r \ {e p}) := by
        ext x
        constructor
        · rintro ⟨⟨y, hy, rfl⟩, hne⟩
          exact ⟨y, ⟨hy, fun h =>
            hne ((congrArg e.symm (mem_singleton_iff.1 h)).trans (e.left_inv hp))⟩, rfl⟩
        · rintro ⟨y, ⟨hy, hne⟩, rfl⟩
          refine ⟨⟨y, hy, rfl⟩, fun h => hne ?_⟩
          rw [mem_singleton_iff, ← e.right_inv (hball hy).1, mem_singleton_iff.1 h]
      rw [h]
      exact (Metric.isPreconnected_ball_diff_center hE _ _).image _
        (e.continuousOn_symm.mono fun y hy => (hball hy.1).1)

/-- The plane has dimension more than one. -/
theorem one_lt_rank_plane {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (h : Module.finrank ℝ E = 2) : 1 < Module.rank ℝ E := by
  rw [← Module.finrank_eq_rank, h]
  norm_num

/-- A closed surface which is, less finitely many points, the injective continuous image of the
surface of a diagram less its α-circles, is homeomorphic to the surface capped along them. -/
theorem nonempty_homeomorph_capped_of_shadow {k : ℕ} {Z : PointedMatchedCircle k}
    (H : AnalyticBorderedDiagram Z) (C : Capping H.alpha) [CompactSpace C.Surface] {M : Type}
    [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
    {P : Set M} (hP : P.Finite) {sh : H.Surface → M}
    (hc : ContinuousOn sh (⋃ i, range (H.alpha i))ᶜ)
    (hi : InjOn sh (⋃ i, range (H.alpha i))ᶜ)
    (him : sh '' (⋃ i, range (H.alpha i))ᶜ = Pᶜ) :
    Nonempty (M ≃ₜ C.Surface) := by
  classical
  have := HeegaardFloer.SmoothEmbedding.isManifold_real H.Surface
  have : Nonempty H.Surface := ⟨H.puncture⟩
  set Q : Set C.Surface := range C.centre
  have hQ : Q.Finite := finite_range C.centre
  have : Nonempty C.Surface := ⟨C.incl H.puncture⟩
  set f : C.Surface → M := sh ∘ capBack C
  have hback : MapsTo (capBack C) Qᶜ (⋃ i, range (H.alpha i))ᶜ := fun z hz =>
    (capBack_spec C hz).1
  have hf : ContinuousOn f Qᶜ := hc.comp
    (fun z hz => (contMDiffAt_capBack C hz).continuousAt.continuousWithinAt) hback
  have hfinj : InjOn f Qᶜ := fun z hz z' hz' h => by
    rw [← (capBack_spec C hz).2, hi (hback hz) (hback hz') h, (capBack_spec C hz').2]
  have hfim : f '' Qᶜ = Pᶜ := by
    refine Subset.antisymm ?_ fun y hy => ?_
    · rintro _ ⟨z, hz, rfl⟩
      exact him.subset (mem_image_of_mem sh (hback hz))
    · obtain ⟨x, hx, rfl⟩ := him.symm.subset hy
      exact ⟨C.incl x, incl_notMem_centres C hx, congrArg sh (capBack_incl C hx)⟩
  have hopen : ∀ s : Set C.Surface, IsOpen s → IsOpen (f '' (s ∩ Qᶜ)) := by
    let U : TopologicalSpace.Opens C.Surface := ⟨Qᶜ, hQ.isClosed.isOpen_compl⟩
    have hmap : IsOpenMap fun u : U => f u := by
      refine Brouwer.isOpenMap_of_continuous_of_injective (E := ℂ)
        (F := EuclideanSpace ℝ (Fin 2)) (by simp) continuous_id injective_id (fun u => ?_)
        (fun y => ⟨chartAt _ y, mem_chart_source _ y⟩)
        (hf.comp_continuous continuous_subtype_val fun u => u.2)
        fun u v h => Subtype.ext (hfinj u.2 v.2 h)
      exact ⟨(chartAt ℂ (u : C.Surface)).subtypeRestr ⟨u⟩, by simp⟩
    intro s hs
    have h : f '' (s ∩ Qᶜ) = (fun u : U => f u) '' (Subtype.val ⁻¹' s) := by
      ext y
      constructor
      · rintro ⟨z, ⟨hz, hzQ⟩, rfl⟩
        exact ⟨⟨z, hzQ⟩, hz, rfl⟩
      · rintro ⟨⟨z, hzQ⟩, hz, rfl⟩
        exact ⟨z, ⟨hz, hzQ⟩, rfl⟩
    rw [h]
    exact hmap _ (hs.preimage continuous_subtype_val)
  have hfg : LeftInvOn f (invFunOn f Qᶜ) Pᶜ := fun y hy => invFunOn_eq (hfim.symm.subset hy)
  have hgm : MapsTo (invFunOn f Qᶜ) Pᶜ Qᶜ := fun y hy => invFunOn_mem (hfim.symm.subset hy)
  have hgf : LeftInvOn (invFunOn f Qᶜ) f Qᶜ := hfinj.leftInvOn_invFunOn
  have hg : ContinuousOn (invFunOn f Qᶜ) Pᶜ := by
    refine continuousOn_iff'.2 fun s hs => ⟨f '' (s ∩ Qᶜ), hopen s hs, ?_⟩
    ext y
    constructor
    · exact fun hy => ⟨⟨_, ⟨hy.1, hgm hy.2⟩, hfg hy.2⟩, hy.2⟩
    · rintro ⟨⟨z, hz, rfl⟩, hyP⟩
      exact ⟨by rw [mem_preimage, hgf hz.2]; exact hz.1, hyP⟩
  obtain ⟨Φ, -⟩ := TopologicalSpace.exists_homeomorph_of_compl_finite hP
    (hasConnectedPunctures_of_charts (one_lt_rank_plane finrank_euclideanSpace_fin) P) hQ
    (hasConnectedPunctures_of_charts (one_lt_rank_plane Complex.finrank_real_complex) Q)
    hg hgm hf (fun z hz => hfim.subset (mem_image_of_mem f hz)) hfg hgf
  exact ⟨Φ⟩

/-- Over a pointed matched circle of genus one, a closed surface which is, less finitely many
points, the injective continuous image of the surface of a diagram less its α-circles is a
torus. -/
theorem nonempty_homeomorph_torus_of_shadow {Z : PointedMatchedCircle 1}
    (H : AnalyticBorderedDiagram Z) {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M] {P : Set M} (hP : P.Finite) {sh : H.Surface → M}
    (hc : ContinuousOn sh (⋃ i, range (H.alpha i))ᶜ)
    (hi : InjOn sh (⋃ i, range (H.alpha i))ᶜ)
    (him : sh '' (⋃ i, range (H.alpha i))ᶜ = Pᶜ) :
    Nonempty (M ≃ₜ Circle × Circle) := by
  have := ChartedSpace.secondCountable_of_sigmaCompact ℂ H.Surface
  obtain ⟨C⟩ := Sutured.Slides.nonempty_capping (fun i => (H.circle_spec.2.1 i).1)
    H.circle_spec.2.2.2
  obtain ⟨Ψ⟩ := Baer.nonempty_diffeomorph_torus
    (AlphaSystem.mk' ⟨zero_lt_one, le_rfl⟩ (FloerTheory.BorderedMoves.AlphaCurves.self H)) C
  have := Ψ.symm.toHomeomorph.compactSpace
  obtain ⟨Φ⟩ := nonempty_homeomorph_capped_of_shadow H C hP hc hi him
  exact ⟨Φ.trans Ψ.toHomeomorph⟩

end FloerTheory.BorderedSides

end FurtherProofs.ImmersedCurves
