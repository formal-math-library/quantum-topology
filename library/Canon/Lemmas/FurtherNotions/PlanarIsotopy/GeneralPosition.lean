/-
General position of sketches.
-/
import Canon.Lemmas.FurtherNotions.PlanarIsotopy.Heights
import Canon.Lemmas.FurtherNotions.PlanarIsotopy.Nearby
import Canon.Lemmas.FurtherNotions.PlanarIsotopy.Spiral
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# General position of sketches

A small diffeomorphism carries a sketch onto a drawing, whose extrema are nondegenerate and have
different heights.

## Main results

* `FurtherNotions.PlanarIsotopy.eventually_isRegularAt_image`: regular points are stable under small
  vertical motions.
* `FurtherNotions.PlanarIsotopy.isRegularAt_or_of_shear`: nondegenerate extrema.
* `FurtherNotions.PlanarIsotopy.exists_shear`: the shear of a curve.
* `FurtherNotions.PlanarIsotopy.exists_isDrawing_of_nondegenerate`: different heights.
* `FurtherNotions.PlanarIsotopy.exists_isDrawing_image`: general position.
* `FurtherNotions.PlanarIsotopy.IsSketch.exists_isDrawing`: general position of sketches.
-/

open Set Filter Topology MeasureTheory ShadedPlanar
open scoped ContDiff Manifold

noncomputable section

namespace FurtherNotions.PlanarIsotopy

/-! ### Nondegenerate extrema after a small shear

Where a curve in the plane is the graph of a function of the real part, almost every shear
`z ↦ z + t re z i` makes the critical points of the height nondegenerate, by the theorem of Sard.
Cut off near the vertices and near the boundary of the box, where all points of a sketch are
regular, a small shear is a diffeomorphism and keeps the regular points regular. -/

section Shear

variable {ι : Type} {X : ι → Colour} {v v' : ι → ℂ} {S : Set ℂ} {z : ℂ}

/-! #### Graphs -/

/-- A map from the line to the plane is smooth if its two coordinates are. -/
theorem contDiff_mk {f g : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ fun x => (⟨f x, g x⟩ : ℂ) :=
  Complex.equivRealProdCLM.symm.contDiff.comp (hf.prodMk hg)

/-- A graph over the real part is parametrised by the real part. -/
theorem map_graph_re {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hz : z ∈ S)
    (h : ∀ᶠ w in 𝓝 z, w ∈ S ↔ w.im = g w.re) :
    map (fun x => (⟨x, g x⟩ : ℂ)) (𝓝 z.re) = 𝓝[S] z := by
  have hz' : (⟨z.re, g z.re⟩ : ℂ) = z := Complex.ext rfl (h.self_of_nhds.1 hz).symm
  have h1 := map_nhds_eq_of_family (J := Unit) (S := S) (γ := fun _ x => (⟨x, g x⟩ : ℂ))
    (r := Complex.re) (fun _ => (contDiff_mk contDiff_id hg).continuous) (fun _ _ => rfl)
    (j := ()) (u := z.re) Complex.continuous_re.continuousAt (fun _ _ => rfl) (by
      rw [hz']
      filter_upwards [h] with w hw
      exact hw.trans ⟨fun h => ⟨(), w.re, Complex.ext rfl h.symm⟩, fun ⟨_, x, hx⟩ => by rw [← hx]⟩)
  rwa [hz'] at h1

/-- A graph over the height is parametrised by the height. -/
theorem map_graph_im {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hz : z ∈ S)
    (h : ∀ᶠ w in 𝓝 z, w ∈ S ↔ w.re = g w.im) :
    map (fun y => (⟨g y, y⟩ : ℂ)) (𝓝 z.im) = 𝓝[S] z := by
  have hz' : (⟨g z.im, z.im⟩ : ℂ) = z := Complex.ext (h.self_of_nhds.1 hz).symm rfl
  have h1 := map_nhds_eq_of_family (J := Unit) (S := S) (γ := fun _ y => (⟨g y, y⟩ : ℂ))
    (r := Complex.im) (fun _ => (contDiff_mk hg contDiff_id).continuous) (fun _ _ => rfl)
    (j := ()) (u := z.im) Complex.continuous_im.continuousAt (fun _ _ => rfl) (by
      rw [hz']
      filter_upwards [h] with w hw
      exact hw.trans ⟨fun h => ⟨(), w.im, Complex.ext h.symm rfl⟩, fun ⟨_, x, hx⟩ => by rw [← hx]⟩)
  rwa [hz'] at h1

/-- A graph over the real part is regular where its slope does not vanish. -/
theorem isRegularAt_of_graph {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hz : z ∈ S)
    (h : ∀ᶠ w in 𝓝 z, w ∈ S ↔ w.im = g w.re) (hd : deriv g z.re ≠ 0) : IsRegularAt S z := by
  have hz' : (⟨z.re, g z.re⟩ : ℂ) = z := Complex.ext rfl (h.self_of_nhds.1 hz).symm
  have hc : ContDiff ℝ ∞ fun x => (⟨x, g x⟩ : ℂ) := contDiff_mk contDiff_id hg
  have h1 : (deriv (fun x => (⟨x, g x⟩ : ℂ)) z.re).im = deriv g z.re :=
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt z.re
      (hc.differentiable (by simp) z.re).hasDerivAt).deriv.symm
  have h2 := isRegularAt_of_map_nhds (S := S) hc (by rw [map_graph_re hg hz h, hz'])
    (h1.trans_ne hd)
  rwa [hz'] at h2

/-- A point of a curve is regular or lies on a graph over the real part. -/
theorem IsCurveAt.isRegularAt_or (h : IsCurveAt S z) : IsRegularAt S z ∨
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ ∀ᶠ w in 𝓝 z, w ∈ S ↔ w.im = g w.re := by
  obtain ⟨c, u, hc, hd, rfl, hS⟩ := h
  by_cases him : (deriv c u).im = 0
  · obtain ⟨g, hg, -, -, h⟩ := exists_graph_of_horizontal hc hS
      (fun hre => hd (Complex.ext hre him)) him
    exact .inr ⟨g, hg, h⟩
  · exact .inl (isRegularAt_of_map_nhds hc hS him)

/-- A set that is regular at a point is regular at all points nearby. -/
theorem IsRegularAt.eventually (h : IsRegularAt S z) : ∀ᶠ w in 𝓝 z, IsRegularAt S w := by
  obtain ⟨g, hg, h⟩ := h
  exact h.eventually_nhds.mono fun w hw => ⟨g, hg, hw⟩

/-! #### Vertical motions -/

section

variable {f : ℂ → ℝ} {φ : ℂ ≃ₜ ℂ}

/-- Small vertical motions with compact support are diffeomorphisms. -/
theorem eventually_exists_isOrientedDiffeo (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    ∀ᶠ t : ℝ in 𝓝 0, ∃ φ : ℂ ≃ₜ ℂ, PlanarAlgebra.IsOrientedDiffeo φ ∧
      ∀ z, φ z = ⟨z.re, z.im + t * f z⟩ := by
  obtain ⟨K, hK⟩ := hf.lipschitzWith_of_hasCompactSupport (𝕂 := ℝ) hc (by simp)
  have h : ∀ᶠ t : ℝ in 𝓝 0, K * ‖t • Complex.I‖₊ < 1 := by
    have hc : Continuous fun t : ℝ => K * ‖t • Complex.I‖₊ := by fun_prop
    exact hc.continuousAt.eventually_lt continuousAt_const (by simp)
  filter_upwards [h] with t ht
  obtain ⟨φ, hφ, h⟩ := PlaneDiffeo.exists_isOrientedDiffeo_step hf hK 0 _ ht
  refine ⟨φ, isOrientedDiffeo_iff.2 hφ, fun z => ?_⟩
  rw [h, sub_zero]
  apply Complex.ext <;> simp [mul_comm]

/-- The image of a set under a homeomorphism which is near `z` a vertical motion that depends on
the real part only. -/
theorem eventually_mem_image {k : ℝ → ℝ} {P : ℂ → Prop} (h : ∀ᶠ w in 𝓝 z, w ∈ S ↔ P w)
    (hφ : ∀ᶠ w in 𝓝 z, φ w = ⟨w.re, w.im + k w.re⟩) :
    ∀ᶠ w in 𝓝 (φ z), w ∈ φ '' S ↔ P ⟨w.re, w.im - k w.re⟩ := by
  have hc := φ.symm.continuous.tendsto (φ z)
  rw [φ.symm_apply_apply] at hc
  filter_upwards [hc.eventually h, hc.eventually hφ] with w h hw
  obtain ⟨w, rfl⟩ := φ.surjective w
  rw [φ.symm_apply_apply] at h hw
  rw [φ.injective.mem_set_image, h, hw, add_sub_cancel_right]

/-- **Regular points are stable**: a small vertical motion keeps the regular points of a compact
set regular. -/
theorem eventually_isRegularAt_image {L : Set ℂ} (hL : IsCompact L) (hS : IsClosed S)
    (h : ∀ z ∈ L, z ∈ S → IsRegularAt S z) (hf : ContDiff ℝ ∞ f) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ z ∈ L, z ∈ S → ∀ φ : ℂ ≃ₜ ℂ, (∀ w, φ w = ⟨w.re, w.im + t * f w⟩) →
      IsRegularAt (φ '' S) (φ z) := by
  refine hL.eventually_forall_of_forall_eventually fun z hz => ?_
  by_cases hzS : z ∈ S
  · obtain ⟨g, hg, hgS⟩ := h z hz hzS
    have hk : ContDiff ℝ ∞ fun y => f ⟨g y, y⟩ := hf.comp (contDiff_mk hg contDiff_id)
    have h1 : ∀ᶠ p : ℝ × ℂ in 𝓝 (0, z), 1 + p.1 * deriv (fun y => f ⟨g y, y⟩) p.2.im ≠ 0 := by
      have hc : Continuous fun p : ℝ × ℂ => 1 + p.1 * deriv (fun y => f ⟨g y, y⟩) p.2.im :=
        continuous_const.add (continuous_fst.mul ((hk.continuous_deriv (by simp)).comp
          (Complex.continuous_im.comp continuous_snd)))
      exact hc.continuousAt.eventually_ne (by simp)
    have h2 : ∀ᶠ p : ℝ × ℂ in 𝓝 (0, z), ∀ᶠ w in 𝓝 p.2, w ∈ S ↔ w.re = g w.im :=
      (continuous_snd.tendsto ((0 : ℝ), z)).eventually hgS.eventually_nhds
    filter_upwards [h1, h2] with ⟨t, w⟩ h1 h2 hw φ hφ
    have hc : ContDiff ℝ ∞ fun y => (⟨g y, y + t * f ⟨g y, y⟩⟩ : ℂ) :=
      contDiff_mk hg (contDiff_id.add (contDiff_const.mul hk))
    have hφc : ∀ y, φ ⟨g y, y⟩ = ⟨g y, y + t * f ⟨g y, y⟩⟩ := fun y => hφ _
    have hw' : (⟨g w.im, w.im⟩ : ℂ) = w := Complex.ext (h2.self_of_nhds.1 hw).symm rfl
    have h3 := congrArg (map φ) (map_graph_im hg hw h2)
    rw [φ.isEmbedding.map_nhdsWithin_eq, map_map, Function.comp_def, funext hφc] at h3
    have h4 : (deriv (fun y => (⟨g y, y + t * f ⟨g y, y⟩⟩ : ℂ)) w.im).im =
        1 + t * deriv (fun y => f ⟨g y, y⟩) w.im :=
      (Complex.imCLM.hasFDerivAt.comp_hasDerivAt w.im
        (hc.differentiable (by simp) w.im).hasDerivAt).unique ((hasDerivAt_id _).add
          ((hk.differentiable (by simp) w.im).hasDerivAt.const_mul t))
    have h5 := isRegularAt_of_map_nhds (S := φ '' S) hc (by rw [h3, ← hφc, hw']) (h4.trans_ne h1)
    rwa [← hφc, hw'] at h5
  · have h1 : ∀ᶠ p : ℝ × ℂ in 𝓝 (0, z), p.2 ∉ S :=
      (continuous_snd.tendsto ((0 : ℝ), z)).eventually (hS.isOpen_compl.mem_nhds hzS)
    exact h1.mono fun p hp h => absurd h hp

/-- Almost every shear makes all critical points of a function nondegenerate. -/
theorem volume_degenerate {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) :
    volume {t : ℝ | ∃ x, deriv g x + t = 0 ∧ deriv (deriv g) x = 0} = 0 := by
  have hg' : ContDiff ℝ ∞ (deriv g) := (contDiff_infty_iff_deriv.1 hg).2
  refine measure_mono_null ?_ (addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
    (f := fun x => -deriv g x) (s := {x | deriv (deriv g) x = 0}) (f' := fun _ => 0)
    (fun x hx => ?_) fun x _ => ?_)
  · rintro t ⟨x, hx, hx'⟩
    exact ⟨x, hx', by linarith⟩
  · have h := ((hg'.differentiable (by simp) x).hasDerivAt.neg).hasFDerivAt
    rw [show deriv (deriv g) x = 0 from hx] at h
    exact (h.congr_fderiv (by ext; simp)).hasFDerivWithinAt
  · simp [ContinuousLinearMap.det]

/-- After a general shear a point of a graph over the real part is regular or a nondegenerate
extremum. -/
theorem isRegularAt_or_of_shear {g : ℝ → ℝ} {t : ℝ} (hg : ContDiff ℝ ∞ g)
    (ht : ∀ x, deriv g x + t = 0 → deriv (deriv g) x ≠ 0) (hz : z ∈ S)
    (h : ∀ᶠ w in 𝓝 z, w ∈ S ↔ w.im = g w.re)
    (hφ : ∀ᶠ w in 𝓝 z, φ w = ⟨w.re, w.im + t * w.re⟩) :
    IsRegularAt (φ '' S) (φ z) ∨ IsMinAt (φ '' S) (φ z) ∨ IsMaxAt (φ '' S) (φ z) := by
  have hG : ContDiff ℝ ∞ fun x => g x + t * x := hg.add (contDiff_const.mul contDiff_id)
  have hG' : deriv (fun x => g x + t * x) = fun x => deriv g x + t := funext fun x =>
    ((hg.differentiable (by simp) x).hasDerivAt.add
      (((hasDerivAt_id x).const_mul t).congr_deriv (mul_one t))).deriv
  have hG'' : deriv (deriv fun x => g x + t * x) = deriv (deriv g) := by
    rw [hG']
    exact funext fun x => deriv_add_const _
  have h1 : ∀ᶠ w in 𝓝 (φ z), w ∈ φ '' S ↔ w.im = g w.re + t * w.re :=
    (eventually_mem_image h hφ).mono fun w hw => hw.trans sub_eq_iff_eq_add
  have hzS := mem_image_of_mem φ hz
  by_cases h0 : deriv g (φ z).re + t = 0
  · rcases (ht _ h0).lt_or_gt with h2 | h2
    · exact .inr (.inr ⟨_, hG, by rw [hG']; exact h0, by rw [hG'']; exact h2, h1⟩)
    · exact .inr (.inl ⟨_, hG, by rw [hG']; exact h0, by rw [hG'']; exact h2, h1⟩)
  · exact .inl (isRegularAt_of_graph hG hzS h1 (by rw [hG']; exact h0))

end

/-! #### Events -/

/-- Near a nondegenerate extremum all other points are regular. -/
theorem eventually_isRegularAt_of_graph {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hz : z ∈ S)
    (h : ∀ᶠ w in 𝓝 z, w ∈ S ↔ w.im = g w.re) (hd : deriv (deriv g) z.re ≠ 0) :
    ∀ᶠ w in 𝓝 z, w ∈ S → w = z ∨ IsRegularAt S w := by
  have hg' : ContDiff ℝ ∞ (deriv g) := (contDiff_infty_iff_deriv.1 hg).2
  have h1 : ∀ᶠ x in 𝓝[≠] z.re, deriv g x ≠ 0 :=
    (hg'.differentiable (by simp) z.re).hasDerivAt.eventually_ne hd
  filter_upwards [h.eventually_nhds, (Complex.continuous_re.tendsto z).eventually
    (eventually_nhdsWithin_iff.1 h1)] with w h2 h3 hw
  by_cases hwz : w.re = z.re
  · refine .inl (Complex.ext hwz ?_)
    rw [h2.self_of_nhds.1 hw, h.self_of_nhds.1 hz, hwz]
  · exact .inr (isRegularAt_of_graph hg hw h2 (h3 hwz))

/-- Near a vertex all other points are regular. -/
theorem IsVertexAt.eventually_isRegularAt {n : ℕ} (h : IsVertexAt n S z) :
    ∀ᶠ w in 𝓝 z, w ∈ S → w = z ∨ IsRegularAt S w := by
  filter_upwards [Eventually.eventually_nhds h] with w hw hwS
  by_cases him : w.im = z.im
  · have h1 := abs_re_le_im_of_mem_cone (hw.self_of_nhds.1 hwS)
    rw [Complex.sub_im, him, sub_self, abs_nonpos_iff, Complex.sub_re, sub_eq_zero] at h1
    exact .inl (Complex.ext h1 him)
  · obtain ⟨hlt, j, hj, hre⟩ := (sub_mem_cone_iff him).1 (hw.self_of_nhds.1 hwS)
    refine .inr (isRegularAt_of_graphs (finite_Iio n)
      (f := fun j y => z.re + (y - z.im) * ((markDir n j).re / (markDir n j).im))
      (fun j _ => contDiff_const.add ((contDiff_id.sub contDiff_const).mul contDiff_const))
      ?_ (mem_Iio.2 hj) hre fun i hi hij => ?_)
    · filter_upwards [hw, (continuousAt_const.eventually_lt Complex.continuous_im.continuousAt hlt)]
        with a ha ha'
      exact (ha.trans (sub_mem_cone_iff ha'.ne')).trans (and_iff_right ha')
    · have h1 := mul_left_cancel₀ (sub_ne_zero.2 him) (add_left_cancel hij)
      have h2 : ∀ a b : ℕ, a < b → b < n →
          (markDir n a).re / (markDir n a).im < (markDir n b).re / (markDir n b).im :=
        fun a b hab hb => by
          rw [markDir_eq, markDir_eq]
          refine dir_slope_lt (mark_mem (hab.trans hb)).1 ?_ (mark_mem hb).2
          gcongr
      rcases lt_trichotomy i j with h3 | h3 | h3
      · exact absurd h1 (h2 i j h3 hj).ne
      · exact h3
      · exact absurd h1 (h2 j i h3 hi).ne'

/-- A vertical translation near a regular point keeps it regular. -/
theorem IsRegularAt.image {φ : ℂ ≃ₜ ℂ} {b : ℝ} (h : IsRegularAt S z)
    (hφ : ∀ᶠ w in 𝓝 z, φ w = ⟨w.re, w.im + b⟩) : IsRegularAt (φ '' S) (φ z) := by
  obtain ⟨g, hg, h⟩ := h
  exact ⟨fun y => g (y - b), hg.comp (contDiff_id.sub contDiff_const),
    eventually_mem_image (k := fun _ => b) h hφ⟩

/-! #### The shear -/

/-- A set which meets every neighbourhood of `0` in a set of positive measure. -/
theorem exists_notMem_of_eventually {Z : Set ℝ} (hZ : volume Z = 0) {P : ℝ → Prop}
    (hP : ∀ᶠ t in 𝓝 0, P t) : ∃ t ∉ Z, P t := by
  by_contra! h
  exact (Measure.measure_pos_of_mem_nhds volume hP).ne'
    (measure_mono_null (fun t ht => by_contra fun htZ => h t htZ ht) hZ)

/-- A diffeomorphism which moves points vertically, and only those of a compact set in the open box
`|re| < r`, `s < im < t`. -/
structure IsVerticalMotion (s t r : ℝ) (φ : ℂ ≃ₜ ℂ) : Prop where
  isOrientedDiffeo : PlanarAlgebra.IsOrientedDiffeo φ
  re_apply : ∀ z, (φ z).re = z.re
  exists_isCompact : ∃ C, IsCompact C ∧ C ⊆ {z | |z.re| < r ∧ s < z.im ∧ z.im < t} ∧
    ∀ z ∉ C, φ z = z

/-- Only points of the box are moved. -/
theorem IsVerticalMotion.mem_of_ne {s t r : ℝ} {φ : ℂ ≃ₜ ℂ} (h : IsVerticalMotion s t r φ) {z : ℂ}
    (hz : φ z ≠ z) : |z.re| < r ∧ s < z.im ∧ z.im < t := by
  obtain ⟨C, -, hCO, hC⟩ := h.exists_isCompact
  exact hCO (by_contra fun h => hz (hC z h))

/-- Outside the box a set and its image are the same. -/
theorem IsVerticalMotion.mem_image_iff {s t r : ℝ} {φ : ℂ ≃ₜ ℂ} (h : IsVerticalMotion s t r φ)
    {z : ℂ} (hz : ¬(|z.re| < r ∧ s < z.im ∧ z.im < t)) : z ∈ φ '' S ↔ z ∈ S := by
  nth_rw 1 [← by_contra fun h' => hz (h.mem_of_ne h')]
  exact φ.injective.mem_set_image

/-- A composite of vertical motions is one. -/
theorem IsVerticalMotion.trans {s t r : ℝ} {φ ψ : ℂ ≃ₜ ℂ} (hφ : IsVerticalMotion s t r φ)
    (hψ : IsVerticalMotion s t r ψ) : IsVerticalMotion s t r (φ.trans ψ) := by
  obtain ⟨C, hC, hCO, hφC⟩ := hφ.exists_isCompact
  obtain ⟨D, hD, hDO, hψD⟩ := hψ.exists_isCompact
  refine ⟨isOrientedDiffeo_iff.2 ((isOrientedDiffeo_iff.1 hφ.isOrientedDiffeo).trans
    (isOrientedDiffeo_iff.1 hψ.isOrientedDiffeo)),
    fun z => by rw [Homeomorph.trans_apply, hψ.re_apply, hφ.re_apply],
    C ∪ D, hC.union hD, union_subset hCO hDO, fun z hz => ?_⟩
  rw [Homeomorph.trans_apply, hφC z fun h => hz (.inl h), hψD z fun h => hz (.inr h)]

/-- The open box. -/
theorem isOpen_box (s t r : ℝ) : IsOpen {z : ℂ | |z.re| < r ∧ s < z.im ∧ z.im < t} :=
  (isOpen_lt (continuous_abs.comp Complex.continuous_re) continuous_const).inter
    ((isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt Complex.continuous_im continuous_const))

/-- A graph over the real part does not contain a piece of a vertical line. -/
theorem frequently_notMem_of_graph {g : ℝ → ℝ} (hz : z ∈ S)
    (h : ∀ᶠ w in 𝓝 z, w ∈ S ↔ w.im = g w.re) {l : Filter ℝ} [l.NeBot] (hl : l ≤ 𝓝[≠] z.im) :
    ∃ᶠ y in l, (⟨z.re, y⟩ : ℂ) ∉ S := by
  have hc : Tendsto (fun y : ℝ => (⟨z.re, y⟩ : ℂ)) l (𝓝 z) :=
    ((contDiff_mk contDiff_const contDiff_id).continuous.tendsto' _ _ rfl).mono_left
      (hl.trans nhdsWithin_le_nhds)
  refine ((hc.eventually h).and (hl self_mem_nhdsWithin)).frequently.mono fun y hy hyS => hy.2 ?_
  exact (hy.1.1 hyS).trans (h.self_of_nhds.1 hz).symm

/-- **Curves have nondegenerate extrema after a small shear.** -/
theorem exists_shear [Finite ι] {s t r : ℝ} {A B : Set ℝ} {n : ι → ℕ} (hS : IsClosed S)
    (hr : ∀ z ∈ S, |z.re| < r) (hA : ∀ z : ℂ, z.im ≤ s → (z ∈ S ↔ z.re ∈ A))
    (hB : ∀ z : ℂ, t ≤ z.im → (z ∈ S ↔ z.re ∈ B)) (hv : ∀ i, IsVertexAt (n i) S (v i))
    (h : ∀ z ∈ S, (∃ i, v i = z) ∨ IsCurveAt S z) :
    ∃ φ : ℂ ≃ₜ ℂ, IsVerticalMotion s t r φ ∧ (∀ i, ∀ᶠ z in 𝓝 (v i), φ z = z) ∧
      ∀ z ∈ φ '' S, (∃ i, v i = z) ∨
        IsRegularAt (φ '' S) z ∨ IsMinAt (φ '' S) z ∨ IsMaxAt (φ '' S) z := by
  -- the points to be mended
  set N : Set ℂ := {z ∈ S | ¬IsRegularAt S z ∧ ∀ i, v i ≠ z} with hN
  have hgraph : ∀ z ∈ N, ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ ∀ᶠ w in 𝓝 z, w ∈ S ↔ w.im = g w.re :=
    fun z hz => (((h z hz.1).resolve_left fun ⟨i, hi⟩ =>
      hz.2.2 i hi).isRegularAt_or).resolve_left hz.2.1
  choose! g hg hgS using hgraph
  have hNc : IsClosed N := by
    refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun z hz => ?_)
    by_cases hzS : z ∈ S
    · by_cases hzr : IsRegularAt S z
      · exact hzr.eventually.mono fun w hw hwN => hwN.2.1 hw
      · obtain ⟨i, rfl⟩ : ∃ i, v i = z := by
          by_contra! hi
          exact hz ⟨hzS, hzr, hi⟩
        exact (hv i).eventually_isRegularAt.mono fun w hw hwN =>
          (hw hwN.1).elim (fun h => hwN.2.2 i h.symm) hwN.2.1
    · exact Filter.mem_of_superset (hS.isOpen_compl.mem_nhds hzS) fun w hw hwN => hw hwN.1
  have hNb : N ⊆ {z | |z.re| < r ∧ s < z.im ∧ z.im < t} := fun z hz => by
    refine ⟨hr z hz.1, not_le.1 fun hle => ?_, not_le.1 fun hle => ?_⟩
    · obtain ⟨y, hy, hlt⟩ := ((frequently_notMem_of_graph (l := 𝓝[<] z.im) hz.1 (hgS z hz)
        (nhdsWithin_mono z.im fun _ h => (mem_Iio.1 h).ne)).and_eventually
          self_mem_nhdsWithin).exists
      exact hy ((hA _ ((le_of_lt hlt).trans hle)).2 ((hA z hle).1 hz.1))
    · obtain ⟨y, hy, hlt⟩ := ((frequently_notMem_of_graph (l := 𝓝[>] z.im) hz.1 (hgS z hz)
        (nhdsWithin_mono z.im fun _ h => (mem_Ioi.1 h).ne')).and_eventually
          self_mem_nhdsWithin).exists
      exact hy ((hB _ (hle.trans (le_of_lt hlt))).2 ((hB z hle).1 hz.1))
  have hNK : IsCompact N := (isCompact_Icc.reProdIm isCompact_Icc).of_isClosed_subset hNc
    fun z hz => ⟨abs_le.1 (hNb hz).1.le, (hNb hz).2.1.le, (hNb hz).2.2.le⟩
  -- a function which is one near these points
  set U : Set ℂ := {z | |z.re| < r ∧ s < z.im ∧ z.im < t} \ range v with hU
  have hUo : IsOpen U := (isOpen_box s t r).sdiff (finite_range v).isClosed
  obtain ⟨C, hC, hNC, hCU⟩ := exists_compact_between hNK hUo fun z hz =>
    ⟨hNb hz, fun ⟨i, hi⟩ => hz.2.2 i hi⟩
  obtain ⟨χ, hχ1, hχ0, -⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior (n := ⊤) 𝓘(ℝ, ℂ) hNc hNC
  have hf : ContDiff ℝ ∞ fun z => χ z * z.re :=
    (contMDiff_iff_contDiff.1 χ.contMDiff).mul Complex.reCLM.contDiff
  have hfC : ∀ z ∉ C, χ z * z.re = 0 := fun z hz => by rw [hχ0 z hz, zero_mul]
  set V : ℂ → Set ℂ := fun p =>
    {z | (∀ᶠ w in 𝓝 z, χ w = 1) ∧ ∀ᶠ w in 𝓝 z, w ∈ S ↔ w.im = g p w.re} with hV
  have hVo : ∀ p, IsOpen (V p) := fun p =>
    isOpen_setOfPred_eventually_nhds.inter isOpen_setOfPred_eventually_nhds
  obtain ⟨T, hTN, hNT⟩ := hNK.elim_nhds_subcover V fun p hp =>
    (hVo p).mem_nhds ⟨hχ1.filter_mono (nhds_le_nhdsSet hp), hgS p hp⟩
  -- a small shear in general position
  have hL : IsCompact (C \ ⋃ p ∈ T, V p) := hC.diff (isOpen_biUnion fun p _ => hVo p)
  obtain ⟨τ, hτZ, ⟨φ, hφ, hφτ⟩, hτL⟩ := exists_notMem_of_eventually
    (Z := ⋃ p ∈ T, {τ | ∃ x, deriv (g p) x + τ = 0 ∧ deriv (deriv (g p)) x = 0})
    ((measure_biUnion_null_iff T.countable_toSet).2 fun p hp => volume_degenerate (hg p (hTN p hp)))
    ((eventually_exists_isOrientedDiffeo hf (HasCompactSupport.intro hC hfC)).and
      (eventually_isRegularAt_image hL hS (fun z hz hzS => by
        by_contra hzr
        exact hz.2 (hNT ⟨hzS, hzr, fun i hi => (hCU hz.1).2 ⟨i, hi⟩⟩)) hf))
  have hφC : ∀ z ∉ C, φ z = z := fun z hz => by
    rw [hφτ, hfC z hz, mul_zero, add_zero]
  have hφC' : ∀ z ∉ C, ∀ᶠ w in 𝓝 z, φ w = w := fun z hz =>
    Filter.mem_of_superset (hC.isClosed.isOpen_compl.mem_nhds hz) hφC
  refine ⟨φ, ⟨hφ, fun z => by rw [hφτ], C, hC, fun z hz => (hCU hz).1, hφC⟩,
    fun i => hφC' _ fun hi => (hCU hi).2 ⟨i, rfl⟩, ?_⟩
  rintro - ⟨z, hzS, rfl⟩
  by_cases hzv : ∃ i, v i = z
  · obtain ⟨i, rfl⟩ := hzv
    exact .inl ⟨i, (hφC _ fun hi => (hCU hi).2 ⟨i, rfl⟩).symm⟩
  refine .inr ?_
  by_cases hzV : z ∈ ⋃ p ∈ T, V p
  · obtain ⟨p, hp, h1, h2⟩ := mem_iUnion₂.1 hzV
    refine isRegularAt_or_of_shear (t := τ) (hg p (hTN p hp)) (fun x hx hx' => hτZ ?_) hzS h2
      (h1.mono fun w hw => by rw [hφτ, hw, one_mul])
    exact mem_iUnion₂.2 ⟨p, hp, x, hx, hx'⟩
  · by_cases hzC : z ∈ C
    · exact .inl (hτL z ⟨hzC, hzV⟩ hzS φ hφτ)
    · refine .inl (IsRegularAt.image (b := 0) ?_ ?_)
      · by_contra hzr
        exact hzV (hNT ⟨hzS, hzr, fun i hi => hzv ⟨i, hi⟩⟩)
      · exact (hφC' z hzC).mono fun w hw => by rw [hw, add_zero]

end Shear

/-! ### General position

After a small shear a sketch has, besides its vertices, only finitely many points which are not
regular, and these are nondegenerate extrema. A small vertical motion which is a translation near
each of them gives them different heights, so every sketch is carried onto a drawing. -/

section GeneralPosition

variable {ι : Type} {X : ι → Colour} {v : ι → ℂ} {S : Set ℂ} {s t r : ℝ} {A B : Set ℝ}

/-- A set with finitely many events at different heights is a drawing. -/
theorem exists_isDrawing_of_finite {E : Set ℂ} (hE : E.Finite) (hinj : InjOn Complex.im E)
    (hS : IsClosed S) (hr : ∀ z ∈ S, |z.re| < r) (hA : ∀ z : ℂ, z.im ≤ s → (z ∈ S ↔ z.re ∈ A))
    (hB : ∀ z : ℂ, t ≤ z.im → (z ∈ S ↔ z.re ∈ B)) (hreg : ∀ z ∈ S, z ∈ E ∨ IsRegularAt S z)
    (hv : ∀ i, v i ∈ E)
    (h : ∀ z ∈ E, ∃ g, IsEvent X v S g z ∧ ∀ i, v i = z → g.name? = some i) :
    ∃ w, IsDrawing X v s t r A w B S ∧ (discs w).Nodup ∧ ∀ i, i ∈ discs w := by
  classical
  have : Nonempty (Slice ι) := ⟨.min 0⟩
  choose! g hg hgv using h
  obtain ⟨T, hT⟩ := (hE.image Complex.im).exists_finset_coe
  have hTE : ∀ y ∈ T, ∃ z ∈ E, z.im = y := fun y hy => by
    rw [← Finset.mem_coe, hT] at hy
    exact hy
  choose! p hp hpy using hTE
  have hpE : ∀ z ∈ E, z.im ∈ T ∧ p z.im = z := fun z hz => by
    have h1 : z.im ∈ T := by
      rw [← Finset.mem_coe, hT]
      exact mem_image_of_mem _ hz
    exact ⟨h1, hinj (hp _ h1) hz (hpy _ h1)⟩
  set e : List ℂ := T.sort.map p with he
  have hmem : ∀ z, z ∈ e ↔ z ∈ E := fun z => by
    rw [he, List.mem_map]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hp y ((Finset.mem_sort _).1 hy)
    · exact fun hz => ⟨z.im, (Finset.mem_sort _).2 (hpE z hz).1, (hpE z hz).2⟩
  have hsort : e.Pairwise fun a b => a.im < b.im := by
    rw [he, List.pairwise_map]
    refine (T.sortedLT_sort.pairwise).imp_of_mem fun {a b} ha hb hab => ?_
    rwa [hpy _ ((Finset.mem_sort _).1 ha), hpy _ ((Finset.mem_sort _).1 hb)]
  have hdisc : ∀ z ∈ E, ∀ i, (g z).name? = some i → v i = z := fun z hz i hi => by
    obtain ⟨q, hq⟩ := exists_eq_disc hi
    have h1 := (hg z hz).2.2
    rw [hq] at h1
    exact h1.1
  refine ⟨e.map g, ⟨hS, hr, hA, hB, e, hsort, ?_, fun z hz => (hreg z hz).imp_left (hmem z).2⟩, ?_,
    fun i => ?_⟩
  · exact List.forall₂_map_left_iff.2 (List.forall₂_same.2 fun z hz => hg z ((hmem z).1 hz))
  · rw [discs, List.Nodup, List.pairwise_filterMap, List.pairwise_map]
    refine hsort.imp_of_mem fun {a b} ha hb hab i hi j hj hij => hab.ne ?_
    rw [← hdisc a ((hmem a).1 ha) i hi, ← hdisc b ((hmem b).1 hb) j hj, hij]
  · exact List.mem_filterMap.2 ⟨g (v i), List.mem_map_of_mem ((hmem _).2 (hv i)),
      hgv _ (hv i) i rfl⟩

/-- A smooth function with compact support in an open set which is constant near finitely many
points, with given values. -/
theorem exists_locally_constant {E O : Set ℂ} (hE : E.Finite) (hO : IsOpen O) (hEO : E ⊆ O)
    (a : ℂ → ℝ) : ∃ (f : ℂ → ℝ) (C : Set ℂ), ContDiff ℝ ∞ f ∧ IsCompact C ∧ C ⊆ O ∧
      (∀ z ∉ C, f z = 0) ∧ ∀ z ∈ E, ∀ᶠ w in 𝓝 z, f w = a z := by
  induction E, hE using Set.Finite.induction_on with
  | empty => exact ⟨0, ∅, contDiff_const, isCompact_empty, empty_subset _, fun _ _ => rfl, by simp⟩
  | @insert p E hp hE ih =>
    obtain ⟨f, C, hf, hC, hCO, hfC, hfE⟩ := ih ((subset_insert _ _).trans hEO)
    obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.1 (hO.sdiff hE.isClosed) p
      ⟨hEO (mem_insert _ _), hp⟩
    let β : ContDiffBump p := ⟨δ / 3, δ / 2, by positivity, by linarith⟩
    have hβ0 : ∀ z ∉ Metric.closedBall p (δ / 2), β z = 0 := fun z hz =>
      β.zero_of_le_dist (not_le.1 hz).le
    refine ⟨fun z => (1 - β z) * f z + β z * a p, C ∪ Metric.closedBall p (δ / 2),
      ((contDiff_const.sub β.contDiff).mul hf).add (β.contDiff.mul contDiff_const),
      hC.union (isCompact_closedBall _ _), union_subset hCO fun z hz =>
        (hsub (Metric.closedBall_subset_ball (half_lt_self hδ) hz)).1, fun z hz => ?_,
      fun z hz => ?_⟩
    · beta_reduce
      rw [hfC z fun h => hz (.inl h), hβ0 z fun h => hz (.inr h), mul_zero, zero_mul, add_zero]
    · rcases hz with rfl | hz
      · filter_upwards [Metric.closedBall_mem_nhds z β.rIn_pos] with w hw
        rw [β.one_of_mem_closedBall hw]
        ring
      · have h1 : z ∉ Metric.closedBall p (δ / 2) := fun h =>
          (hsub (Metric.closedBall_subset_ball (half_lt_self hδ) h)).2 hz
        filter_upwards [hfE z hz, Metric.isClosed_closedBall.isOpen_compl.mem_nhds h1] with w hw hw'
        rw [hβ0 w hw', hw]
        ring

section

variable {φ : ℂ ≃ₜ ℂ} {z : ℂ} {b : ℝ}

/-- A vertical translation near a minimum. -/
theorem IsMinAt.image (h : IsMinAt S z) (hφ : ∀ᶠ w in 𝓝 z, φ w = ⟨w.re, w.im + b⟩) :
    IsMinAt (φ '' S) (φ z) := by
  obtain ⟨g, hg, h1, h2, h⟩ := h
  have hd : deriv (fun x => g x + b) = deriv g := funext fun x => deriv_add_const _
  have hz : (φ z).re = z.re := by rw [hφ.self_of_nhds]
  exact ⟨fun x => g x + b, hg.add contDiff_const, by rw [hd, hz, h1], by rwa [hd, hz],
    (eventually_mem_image (k := fun _ => b) h hφ).mono fun w hw => hw.trans sub_eq_iff_eq_add⟩

/-- A vertical translation near a maximum. -/
theorem IsMaxAt.image (h : IsMaxAt S z) (hφ : ∀ᶠ w in 𝓝 z, φ w = ⟨w.re, w.im + b⟩) :
    IsMaxAt (φ '' S) (φ z) := by
  obtain ⟨g, hg, h1, h2, h⟩ := h
  have hd : deriv (fun x => g x + b) = deriv g := funext fun x => deriv_add_const _
  have hz : (φ z).re = z.re := by rw [hφ.self_of_nhds]
  exact ⟨fun x => g x + b, hg.add contDiff_const, by rw [hd, hz, h1], by rwa [hd, hz],
    (eventually_mem_image (k := fun _ => b) h hφ).mono fun w hw => hw.trans sub_eq_iff_eq_add⟩

/-- A vertical translation near a vertex. -/
theorem IsVertexAt.image {n : ℕ} (h : IsVertexAt n S z)
    (hφ : ∀ᶠ w in 𝓝 z, φ w = ⟨w.re, w.im + b⟩) : IsVertexAt n (φ '' S) (φ z) := by
  filter_upwards [eventually_mem_image (k := fun _ => b) h hφ] with w hw
  rw [hw, hφ.self_of_nhds]
  convert Iff.rfl using 2
  apply Complex.ext
  · simp
  · simp only [Complex.sub_im]
    ring

end

/-- **Different heights.** A set with vertices and nondegenerate extrema becomes a drawing after a
small vertical motion. -/
theorem exists_isDrawing_of_nondegenerate [Finite ι] (hS : IsClosed S) (hr : ∀ z ∈ S, |z.re| < r)
    (hA : ∀ z : ℂ, z.im ≤ s → (z ∈ S ↔ z.re ∈ A)) (hB : ∀ z : ℂ, t ≤ z.im → (z ∈ S ↔ z.re ∈ B))
    (hinj : v.Injective) (hv : ∀ i, IsVertexAt (2 * (X i).2) S (v i))
    (h : ∀ z ∈ S, (∃ i, v i = z) ∨ IsRegularAt S z ∨ IsMinAt S z ∨ IsMaxAt S z) :
    ∃ (w : List (Slice ι)) (φ : ℂ ≃ₜ ℂ), IsVerticalMotion s t r φ ∧
      (∀ i, ∀ᶠ z in 𝓝 (v i), φ z = z + (φ (v i) - v i)) ∧
      IsDrawing X (fun i => φ (v i)) s t r A w B (φ '' S) ∧ (discs w).Nodup ∧ ∀ i, i ∈ discs w := by
  set E : Set ℂ := {z ∈ S | ¬IsRegularAt S z} ∪ range v with hE
  have hES : ∀ z ∈ E, z ∈ S ∧ ((∃ i, v i = z) ∨ IsMinAt S z ∨ IsMaxAt S z) := by
    rintro z (hz | ⟨i, rfl⟩)
    · exact ⟨hz.1, (h z hz.1).imp_right fun h => h.resolve_left hz.2⟩
    · exact ⟨(hv i).self_of_nhds.2 (Or.inl (sub_self _)), .inl ⟨i, rfl⟩⟩
  have hbox : ∀ z ∈ E, |z.re| < r ∧ s < z.im ∧ z.im < t := fun z hz => by
    obtain ⟨hzS, hz⟩ := hES z hz
    obtain ⟨g, hg⟩ : ∃ g, IsEvent X v S g z := by
      rcases hz with ⟨i, rfl⟩ | hz | hz
      · exact ⟨.disc (leftCount S (v i)) i, hzS, rfl, rfl, hv i⟩
      · exact ⟨.min (leftCount S z), hzS, rfl, hz⟩
      · exact ⟨.max (leftCount S z), hzS, rfl, hz⟩
    exact ⟨hr z hzS, hg.lt_im hA, hg.im_lt hB⟩
  -- there are finitely many events
  have hloc : ∀ z, {w | w ∈ S ∧ ¬IsRegularAt S w → w = z} ∈ 𝓝 z := fun z => by
    by_cases hzS : z ∈ S
    · have key : (∀ᶠ w in 𝓝 z, w ∈ S → w = z ∨ IsRegularAt S w) →
          ∀ᶠ w in 𝓝 z, w ∈ S ∧ ¬IsRegularAt S w → w = z :=
        fun h => h.mono fun w hw hw' => (hw hw'.1).resolve_right hw'.2
      rcases h z hzS with ⟨i, rfl⟩ | hz | ⟨g, hg, -, h2, h3⟩ | ⟨g, hg, -, h2, h3⟩
      · exact key (hv i).eventually_isRegularAt
      · exact key (hz.eventually.mono fun w hw _ => .inr hw)
      · exact key (eventually_isRegularAt_of_graph hg hzS h3 h2.ne')
      · exact key (eventually_isRegularAt_of_graph hg hzS h3 h2.ne)
    · exact Filter.mem_of_superset (hS.isOpen_compl.mem_nhds hzS) fun w hw hw' => absurd hw'.1 hw
  have hEfin : E.Finite := by
    refine .union ?_ (finite_range v)
    obtain ⟨T, -, hT⟩ := (isCompact_Icc.reProdIm isCompact_Icc :
      IsCompact (Icc (-r) r ×ℂ Icc s t)).elim_nhds_subcover _ fun z _ => hloc z
    refine T.finite_toSet.subset fun w hw => ?_
    obtain ⟨h1, h2, h3⟩ := hbox w (.inl hw)
    obtain ⟨z, hz, hwz⟩ := mem_iUnion₂.1 (hT (⟨abs_le.1 h1.le, h2.le, h3.le⟩ :
      w ∈ Icc (-r) r ×ℂ Icc s t))
    rwa [hwz hw]
  -- a small vertical motion which is a translation near every event
  obtain ⟨a, ha⟩ := countable_iff_exists_injOn.1 hEfin.countable
  obtain ⟨f, C, hf, hC, hCO, hfC, hfE⟩ :=
    exists_locally_constant hEfin (isOpen_box s t r) hbox fun z => a z
  set W : Set ℂ := ⋃ c, {z | ∀ᶠ w in 𝓝 z, f w = c} with hW
  have hCW : ∀ z ∉ C, z ∈ W := fun z hz => mem_iUnion.2
    ⟨0, Filter.mem_of_superset (hC.isClosed.isOpen_compl.mem_nhds hz) hfC⟩
  have hL : IsCompact (C \ W) := hC.diff (isOpen_iUnion fun c => isOpen_setOfPred_eventually_nhds)
  have hLr : ∀ z ∈ C \ W, z ∈ S → IsRegularAt S z := fun z hz hzS => by_contra fun h =>
    hz.2 (mem_iUnion.2 ⟨_, hfE z (.inl ⟨hzS, h⟩)⟩)
  obtain ⟨τ, hτZ, ⟨φ, hφ, hφτ⟩, hτL⟩ := exists_notMem_of_eventually
    (((hEfin.prod hEfin).image fun q =>
      (q.2.im - q.1.im) / (a q.1 - a q.2 : ℝ)).measure_zero volume)
    ((eventually_exists_isOrientedDiffeo hf (HasCompactSupport.intro hC hfC)).and
      (eventually_isRegularAt_image hL hS hLr hf))
  have hφC : ∀ z ∉ C, φ z = z := fun z hz => by rw [hφτ, hfC z hz, mul_zero, add_zero]
  have hφW : ∀ {z c}, (∀ᶠ w in 𝓝 z, f w = c) → ∀ᶠ w in 𝓝 z, φ w = ⟨w.re, w.im + τ * c⟩ :=
    fun h => h.mono fun w hw => by rw [hφτ, hw]
  have hφV : IsVerticalMotion s t r φ := ⟨hφ, fun z => by rw [hφτ], C, hC, hCO, hφC⟩
  suffices h : ∃ w, IsDrawing X (fun i => φ (v i)) s t r A w B (φ '' S) ∧ (discs w).Nodup ∧
      ∀ i, i ∈ discs w by
    obtain ⟨w, hw⟩ := h
    refine ⟨w, φ, hφV, fun i => ?_, hw⟩
    have h1 := hφW (hfE (v i) (.inr ⟨i, rfl⟩))
    filter_upwards [h1] with z hz
    rw [hz, h1.self_of_nhds]
    apply Complex.ext <;> simp
  refine exists_isDrawing_of_finite (hEfin.image φ) ?_ (φ.isClosed_image.2 hS) ?_
    (fun z hz => (hφV.mem_image_iff fun h => h.2.1.not_ge hz).trans (hA z hz))
    (fun z hz => (hφV.mem_image_iff fun h => h.2.2.not_ge hz).trans (hB z hz)) ?_
    (fun i => mem_image_of_mem φ (.inr ⟨i, rfl⟩)) ?_
  · rintro - ⟨p, hp, rfl⟩ - ⟨q, hq, rfl⟩ hpq
    by_contra hne
    have h1 : (a p - a q : ℝ) ≠ 0 := sub_ne_zero.2 fun h =>
      hne (congrArg φ (ha hp hq (Nat.cast_injective h)))
    refine hτZ ⟨(p, q), ⟨hp, hq⟩, ?_⟩
    rw [hφτ, hφτ, (hfE p hp).self_of_nhds, (hfE q hq).self_of_nhds] at hpq
    simp only at hpq ⊢
    rw [div_eq_iff h1]
    linarith
  · rintro - ⟨z, hz, rfl⟩
    rw [hφτ]
    exact hr z hz
  · rintro - ⟨z, hz, rfl⟩
    by_cases hzr : IsRegularAt S z
    · refine .inr ?_
      by_cases hzW : z ∈ W
      · obtain ⟨c, hc⟩ := mem_iUnion.1 hzW
        exact hzr.image (hφW hc)
      · exact hτL z ⟨by_contra fun h => hzW (hCW z h), hzW⟩ hz φ hφτ
    · exact .inl (mem_image_of_mem φ (.inl ⟨hz, hzr⟩))
  · rintro - ⟨z, hz, rfl⟩
    obtain ⟨hzS, h1⟩ := hES z hz
    have h2 := hφW (hfE z hz)
    have hzS' := mem_image_of_mem φ hzS
    by_cases hzv : ∃ i, v i = z
    · obtain ⟨i, rfl⟩ := hzv
      exact ⟨.disc (leftCount (φ '' S) (φ (v i))) i, ⟨hzS', rfl, rfl, (hv i).image h2⟩,
        fun j hj => by rw [hinj (φ.injective hj)]; rfl⟩
    · have h3 : ∀ g : Slice ι, ∀ i, φ (v i) = φ z → g.name? = some i := fun g i hi =>
        absurd ⟨i, φ.injective hi⟩ hzv
      rcases h1.resolve_left hzv with h1 | h1
      · exact ⟨.min (leftCount (φ '' S) (φ z)), ⟨hzS', rfl, h1.image h2⟩, h3 _⟩
      · exact ⟨.max (leftCount (φ '' S) (φ z)), ⟨hzS', rfl, h1.image h2⟩, h3 _⟩

/-- **General position.** A vertical motion carries a set which consists of rays near vertices and
is a smooth curve near all other points onto a drawing. -/
theorem exists_isDrawing_image [Finite ι] (hS : IsClosed S) (hr : ∀ z ∈ S, |z.re| < r)
    (hA : ∀ z : ℂ, z.im ≤ s → (z ∈ S ↔ z.re ∈ A)) (hB : ∀ z : ℂ, t ≤ z.im → (z ∈ S ↔ z.re ∈ B))
    (hinj : v.Injective) (hv : ∀ i, IsVertexAt (2 * (X i).2) S (v i))
    (h : ∀ z ∈ S, (∃ i, v i = z) ∨ IsCurveAt S z) :
    ∃ (w : List (Slice ι)) (φ : ℂ ≃ₜ ℂ), IsVerticalMotion s t r φ ∧
      (∀ i, ∀ᶠ z in 𝓝 (v i), φ z = z + (φ (v i) - v i)) ∧
      IsDrawing X (fun i => φ (v i)) s t r A w B (φ '' S) ∧ (discs w).Nodup ∧ ∀ i, i ∈ discs w := by
  obtain ⟨φ, hφ, hφv, hreg⟩ := exists_shear hS hr hA hB hv h
  obtain ⟨w, ψ, hψ, hψv, h1, h2⟩ := exists_isDrawing_of_nondegenerate (X := X) (s := s) (t := t)
    (φ.isClosed_image.2 hS) (by rintro - ⟨z, hz, rfl⟩; rw [hφ.re_apply]; exact hr z hz)
    (fun z hz => (hφ.mem_image_iff fun h => h.2.1.not_ge hz).trans (hA z hz))
    (fun z hz => (hφ.mem_image_iff fun h => h.2.2.not_ge hz).trans (hB z hz)) hinj (fun i => by
      have h1 := (hv i).image (b := 0) ((hφv i).mono fun z hz => by rw [hz, add_zero])
      rwa [(hφv i).self_of_nhds] at h1) hreg
  have hv' : ∀ i, φ (v i) = v i := fun i => (hφv i).self_of_nhds
  refine ⟨w, φ.trans ψ, hφ.trans hψ, fun i => ?_, ?_, h2⟩
  · filter_upwards [hφv i, hψv i] with z hz hz'
    rw [Homeomorph.trans_apply, Homeomorph.trans_apply, hz, hv', hz']
  · rw [show φ.trans ψ '' S = ψ '' (φ '' S) from image_comp ψ φ S]
    simpa only [Homeomorph.trans_apply, hv'] using h1

/-- A diffeomorphism with support in the box carries a sketch onto a drawing. -/
theorem IsSketch.exists_isDrawing [Finite ι] {n : ℕ} (h : IsSketch X v n S) :
    ∃ w v' S', IsCarried (-1 / 2) (1 / 2) (1 / 2) univ v S v' S' ∧
      IsDrawing X v' (-1 / 2) (1 / 2) (1 / 2) ∅ w (ends n) S' ∧ (discs w).Nodup ∧
        ∀ i, i ∈ discs w := by
  obtain ⟨w, φ, hφ, hφv, h1⟩ := exists_isDrawing_image (X := X) (A := ∅) h.isClosed h.abs_re_lt
    (fun z hz => iff_of_false (h.below z hz) (notMem_empty _)) h.above h.injective h.vertex h.curve
  exact ⟨w, _, _, ⟨φ, hφ.isOrientedDiffeo, fun z => hφ.mem_of_ne, rfl, fun i _ => hφv i⟩, h1⟩

end GeneralPosition

end FurtherNotions.PlanarIsotopy
