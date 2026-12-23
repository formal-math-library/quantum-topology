/-
The dual circles of a cut are determined by their arcs.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.BasedGroupoid
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.CutInduces
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.CutLoops

/-!
# Dual circles and their arcs

A dual circle meets the circle of the cut in one point. Off this point it is the arc between the two
new points of the capped surface. So a diffeomorphism that carries the arcs along carries the dual
circles along, and the ray in which the arc leaves the first new point gives the crossing.

## Main results

* `FurtherProofs.FloerNaturality.Cut.Induces.image_eq_of_arc`;
* `FurtherProofs.FloerNaturality.Cut.Dual.inter_eq_of_ray`.
-/

noncomputable section

open Set Filter Function Topology Canon Canon.SimpleClosedCurve
open scoped Manifold ContDiff

namespace FurtherProofs.FloerNaturality

open BasedSurface

variable {F F' : BasedSurface}

namespace Cut

variable {K : Cut F} {K' : Cut F'}

/-- A dual circle is the closure of its part off the circle of the cut. -/
theorem Dual.subset_closure (e : K.Dual) :
    e.curve.range ⊆ closure (e.curve.range \ K.curve.range) := by
  rintro x hx
  by_cases hxK : x ∈ K.curve.range
  swap
  · exact _root_.subset_closure ⟨hx, hxK⟩
  obtain ⟨s, -, hs, hs', -⟩ := e.exists_param
  obtain ⟨t, rfl⟩ := hx
  obtain ⟨m, rfl⟩ := hs' _ hxK
  refine mem_closure_of_tendsto (b := 𝓝[>] (s + m)) (f := e.curve)
    (e.curve.contMDiff_toFun.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
  filter_upwards [Ioo_mem_nhdsGT (lt_add_one (s + m : ℝ))] with u hu
  refine ⟨⟨u, rfl⟩, fun h => ?_⟩
  obtain ⟨k, rfl⟩ := hs' _ h
  have h1 : (m : ℝ) < k := by linarith [hu.1]
  have h2 : (k : ℝ) < m + 1 := by linarith [hu.2]
  norm_cast at h1 h2
  omega

/-- The points of a dual circle off the circle of the cut are those of its arc. -/
theorem Dual.toFun_mem_arc_iff (e : K.Dual) {x : F} (hx : x ∉ K.curve.range) :
    K.cap.toFun x ∈ e.arc ↔ x ∈ e.curve.range := by
  refine ⟨?_, fun h => .inr ⟨x, ⟨h, hx⟩, rfl⟩⟩
  rintro (h | ⟨y, hy, h⟩)
  · exact (K.cap.mapsTo_toFun hx h).elim
  · exact K.cap.leftInvOn.injOn hy.2 hx h ▸ hy.1

/-- **A diffeomorphism that carries the arcs** of two dual circles along carries the dual circles
along. -/
theorem Induces.image_eq_of_arc {g : Diffeo F F'} {h : Diffeo K.base K'.base}
    (hK : K.Induces K' g h) {e : K.Dual} {e' : K'.Dual} (hh : h '' e.arc = e'.arc) :
    g '' e.curve.range = e'.curve.range := by
  have key : ∀ {F F' : BasedSurface} {K : Cut F} {K' : Cut F'} {g : Diffeo F F'}
      {h : Diffeo K.base K'.base}, K.Induces K' g h → ∀ {e : K.Dual} {e' : K'.Dual},
      h '' e.arc ⊆ e'.arc → g '' e.curve.range ⊆ e'.curve.range := by
    intro F F' K K' g h hK e e' hh
    have h1 : g '' (e.curve.range \ K.curve.range) ⊆ e'.curve.range := by
      rintro _ ⟨x, hx, rfl⟩
      have hgx : g x ∉ K'.curve.range := by
        rw [← hK.image_curve]
        exact fun ⟨y, hy, h⟩ => hx.2 (g.toDiffeomorph.injective h ▸ hy)
      rw [← e'.toFun_mem_arc_iff hgx, ← hK.apply_toFun x hx.2]
      exact hh (mem_image_of_mem h ((e.toFun_mem_arc_iff hx.2).2 hx.1))
    refine (image_mono e.subset_closure).trans ((image_closure_subset_closure_image
      g.toDiffeomorph.continuous).trans ?_)
    exact closure_minimal h1 e'.curve.isCompact_range.isClosed
  refine Subset.antisymm (key hK hh.subset) fun y hy => ⟨g.symm y, ?_,
    g.toDiffeomorph.apply_symm_apply y⟩
  refine key hK.symm ?_ (mem_image_of_mem g.symm hy)
  rw [← hh, image_image]
  exact ((image_congr fun x _ => h.toDiffeomorph.symm_apply_apply x).trans (image_id' _)).subset

/-- **The crossing of a dual circle** whose arc leaves the first new point along a ray is the point
of the circle of the cut with this angle. -/
theorem Dual.inter_eq_of_ray (e : K.Dual) {θ : ℝ}
    (h : ∀ᶠ r in 𝓝[>] 0, K.cap.disc₁ (turnPolar (θ, r)) ∈ e.arc) :
    K.curve.range ∩ e.curve.range = {K.curve θ} := by
  have h0 : K.curve θ ∈ K.curve.range ∩ e.curve.range := by
    refine ⟨⟨θ, rfl⟩, ?_⟩
    rw [← e.curve.isCompact_range.isClosed.closure_eq, ← K.cap.band_core]
    refine mem_closure_of_tendsto (b := 𝓝[>] (0 : ℝ)) (f := fun r => K.cap.band (θ, r))
      ((K.cap.isAnnularBand_band.contMDiff.continuous.comp (by fun_prop :
        Continuous fun r : ℝ => (θ, r))).continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [h, self_mem_nhdsWithin] with r hr (hr0 : 0 < r)
    rwa [← e.toFun_mem_arc_iff (K.band_notMem (q := (θ, r)) hr0.ne'),
      K.cap.toFun_band_pos (θ, r) hr0]
  obtain ⟨x, hx⟩ := e.crossing
  rw [hx] at h0 ⊢
  rw [mem_singleton_iff.1 h0]

end Cut

end FurtherProofs.FloerNaturality

end
