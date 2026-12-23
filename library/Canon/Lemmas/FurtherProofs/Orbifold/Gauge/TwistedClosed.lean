/-
The points at which the isotropy of an orbifold acts on the fibres of a bundle form a closed set.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.Series
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.ExtendSection
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.TwistedPoint
import Canon.Lemmas.FurtherProofs.Orbifold.LinearFrame

/-!
# The set of points with a twisted fibre

The values at a point of the sections which are smooth there are values of smooth sections.  If they
are all vectors of the fibre, then so it is near the point.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.exists_isSmooth_of_isSmoothAt`: the smooth sections.
* `FurtherProofs.Orbifold.QuaternionBundle.isClosed_setOf_isTwistedAt`: the set is closed.
-/

open scoped Topology Quaternion
open Set Filter Metric

namespace FurtherProofs.Orbifold.QuaternionBundle

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X] [T2Space X] {n : ℕ} {T : MetricFrame I X n}
  {F : QuaternionBundle T}

/-- **A section which is smooth at a point** has the value of a smooth section there. -/
theorem exists_isSmooth_of_isSmoothAt {f : X → ℍ[ℝ]} {x : X} (hf : F.IsSmoothAt f x) :
    ∃ g, F.IsSmooth g ∧ g x = f x := by
  obtain ⟨p, r, R, s, L, h, hp0, -⟩ :=
    T.exists_isLinearChart (T.cover.mem_source_index (lift x)) univ_mem one_pos
  obtain ⟨G, C, hG⟩ := h.exists_isLinearFrame F
  have h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ ball 0 R := mem_ball_self h.pos
  have hx : proj (p 0 : Cover I X) = x := by rw [hp0, proj_lift]
  obtain ⟨w, hw, -⟩ := hG.exists_section (fun _ => G 0 (f x)) 0
  have h1 {z} (hz : z ∈ ball 0 R) : G z (w (proj (p z : Cover I X))) = G 0 (f x) := by
    refine hw z hz fun m hm => ?_
    have h2 := hG.apply_section h0 h (hx.symm ▸ hf.isDiffAt) hm
    rwa [map_zero, hx] at h2
  obtain ⟨g, hg, hgw⟩ := MetricBundle.exists_isSmooth_eventuallyEq (F := F.toMetricBundle)
    (isClosed_singleton (x := x)) (isOpenMap_proj _ h.isUniformized.isOpen)
    (singleton_subset_iff.2 ⟨_, ⟨0, h0, rfl⟩, hx⟩) (w := w) (by
      rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      refine (hG.isSmoothAt_iff hz).2 ((contDiffAt_const (c := G 0 (f x))).congr_of_eventuallyEq ?_)
      filter_upwards [isOpen_ball.mem_nhds hz] with y hy using h1 hy)
  refine ⟨g, hg, (hgw x rfl).self_of_nhds.trans ((G 0).injective ?_)⟩
  rw [← h1 h0, hx]

/-- **The points with a twisted fibre** form a closed set. -/
theorem isClosed_setOf_isTwistedAt : IsClosed {x | F.IsTwistedAt x} := by
  refine ⟨isOpen_iff_mem_nhds.2 fun x hx => ?_⟩
  have h1 (v : ℍ[ℝ]) : ∃ g, F.IsSmooth g ∧ g x = v := by
    by_contra! h1
    refine hx ⟨v, fun f hf hfv => ?_⟩
    obtain ⟨g, hg, hgf⟩ := exists_isSmooth_of_isSmoothAt hf
    exact h1 g hg (hgf.trans hfv)
  let b := Module.finBasis ℝ ℍ[ℝ]
  choose g hg hgx using fun i => h1 (b i)
  have hk := T.cover.mem_source_index (lift x)
  set k := T.cover.index (lift x)
  have h2 : ∀ᶠ z in 𝓝 (lift x), LinearIndependent ℝ fun i => F.cover.turn k z (g i (proj z)) := by
    refine ContinuousAt.eventually_mem (f := fun z i => F.cover.turn k z (g i (proj z)))
      (continuousAt_pi.2 fun i => ((InstantonKnot.MetricBundle.isSmoothAt_iff hk).1
        ((hg i).isSmoothAt x)).continuousAt) (isOpen_setOfPred_linearIndependent.mem_nhds ?_)
    simp only [proj_lift, hgx]
    exact b.linearIndependent.map' (F.cover.turn k (lift x)).toLinearEquiv.toLinearMap
      (LinearEquiv.ker _)
  have h3 := isOpenMap_proj.image_mem_nhds h2
  rw [proj_lift] at h3
  filter_upwards [h3]
  rintro _ ⟨z, hz, rfl⟩ ⟨v, hv⟩
  have h4 : LinearIndependent ℝ fun i => g i (proj z) :=
    .of_comp (F.cover.turn k z).toLinearEquiv.toLinearMap hz
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1
    (h4.span_eq_top_of_card_eq_finrank' (by simp) ▸ Submodule.mem_top (x := v))
  have h5 : F.IsSmooth fun y => ∑ i, c i • g i y :=
    InstantonKnot.MetricBundle.isSmooth_sum _ fun i => (hg i).const_smul (c i)
  exact hv _ (h5.isSmoothAt _) hc

end FurtherProofs.Orbifold.QuaternionBundle
