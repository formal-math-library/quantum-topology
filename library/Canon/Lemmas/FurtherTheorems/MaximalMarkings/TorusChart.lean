/-
A torus cut along a curve is an annulus.
-/
import Canon.Lemmas.BordismPresentation.GenusZero.ChartOrientation
import Canon.Lemmas.FurtherTheorems.MaximalMarkings.Basic
import Canon.Lemmas.Surface.BoundaryCount
import Canon.Lemmas.Surface.ClosedType
import Canon.Lemmas.Surface.DiscTheorem
import Canon.Lemmas.Surface.TorusType
import Canon.Lemmas.Topology.SphereMappingClass.Circle

/-!
# Maximal markings of a torus

A torus has a maximal marking with one cut, whose only piece is an annulus.

## Main results

* `FurtherTheorems.MaximalMarkings.exists_isMaximal_torus`
-/

open scoped Manifold ContDiff ComplexConjugate
open Metric Set Surface.Planar FurtherTheory BordismPresentation
open Surface hiding Marking MarkingClass

noncomputable section

namespace FurtherTheorems.MaximalMarkings

/-- The annulus onto the torus, its ends glued. -/
def torusMap (z : ℂ) : Circle × Circle :=
  (Circle.exp z.arg, Circle.exp (4 * Real.pi / 3 * (‖z‖ - 1 / 2)))

/-- The points of the annulus. -/
theorem mem_openHoledDisc_zero {z : ℂ} : z ∈ openHoledDisc 2 {0} ↔ 1 / 2 < ‖z‖ ∧ ‖z‖ < 2 := by
  simp [openHoledDisc, and_comm]

/-- The annulus is glued along its ends only. -/
theorem torusMap_injOn {s : Set ℂ} (h0 : 0 ∉ s) (hs : ∀ z ∈ s, ∀ w ∈ s, |‖z‖ - ‖w‖| < 3 / 2) :
    InjOn torusMap s := by
  intro z hz w hw h
  have hz0 : z ≠ 0 := fun e => h0 (e ▸ hz)
  have hw0 : w ≠ 0 := fun e => h0 (e ▸ hw)
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h2
  have hmn : ‖z‖ - ‖w‖ = m * (3 / 2) := by
    have := Real.pi_pos
    field_simp at hm
    linarith
  have hlt := hs z hz w hw
  rw [hmn, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)] at hlt
  have hm0 : m = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast (by linarith : |(m : ℝ)| < 1))
  have hn : ‖z‖ = ‖w‖ := by simpa [hm0, sub_eq_zero] using hmn
  have h1' := congrArg (fun u : Circle => (u : ℂ)) h1
  simp only [torusMap, Circle.coe_exp_arg hz0, Circle.coe_exp_arg hw0, hn] at h1'
  exact (div_left_inj' (by simpa using hw0)).1 h1'

/-- The annulus is glued continuously. -/
theorem continuousOn_torusMap : ContinuousOn torusMap {0}ᶜ := fun _ hz =>
  ((Circle.continuousAt_exp_arg hz).prodMk (by fun_prop)).continuousWithinAt

/-- The annulus with a mirror. -/
theorem torusMap_conj {z : ℂ} (hz : z ≠ 0) :
    torusMap (conj z) = ((torusMap z).1⁻¹, (torusMap z).2) := by
  refine Prod.ext (Circle.ext ?_) ?_
  · simp only [torusMap, Circle.coe_inv_eq_conj, Circle.coe_exp_arg hz,
      Circle.coe_exp_arg ((map_ne_zero _).2 hz)]
    simp
  · simp [torusMap]

/-- The gluing of the annulus in polar coordinates. -/
theorem torusMap_mul {r : ℝ} (hr : 0 < r) (u : Circle) :
    torusMap (r * u) = (u, Circle.exp (4 * Real.pi / 3 * (r - 1 / 2))) :=
  Prod.ext (Circle.exp_arg_ofReal_mul_coe hr u) (by simp [torusMap, u.norm_coe, abs_of_pos hr])

/-- The ends of the annulus are glued to one curve. -/
theorem torusMap_image_sphere {r : ℝ} (hr : r = 1 / 2 ∨ r = 2) :
    torusMap '' sphere 0 r = range fun u : Circle => (u, (1 : Circle)) := by
  have h1 : Circle.exp (4 * Real.pi / 3 * (r - 1 / 2)) = 1 := by
    rcases hr with rfl | rfl
    · simp
    · exact Circle.exp_eq_one.2 ⟨1, by push_cast; ring⟩
  have hr0 : 0 < r := by rcases hr with rfl | rfl <;> norm_num
  refine subset_antisymm ?_ ?_
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨_, Prod.ext rfl (by rw [torusMap, mem_sphere_zero_iff_norm.1 hz, h1])⟩
  · rintro _ ⟨u, rfl⟩
    exact ⟨r * u, by simp [u.norm_coe, hr0.le], (torusMap_mul hr0 u).trans (by rw [h1])⟩

/-- The annulus covers what is left of the torus. -/
theorem torusMap_image_open :
    torusMap '' openHoledDisc 2 {0} = (range fun u : Circle => (u, (1 : Circle)))ᶜ := by
  have hpi := Real.pi_pos
  refine subset_antisymm ?_ ?_
  · rintro _ ⟨z, hz, rfl⟩ ⟨u, hu⟩
    obtain ⟨h1, h2⟩ := mem_openHoledDisc_zero.1 hz
    obtain ⟨m, hm⟩ := Circle.exp_eq_one.1 (congrArg Prod.snd hu).symm
    have hmn : ‖z‖ - 1 / 2 = m * (3 / 2) := by
      field_simp at hm
      linarith
    have h3 : (0 : ℝ) < m := by linarith
    have h4 : (m : ℝ) < 1 := by linarith
    norm_cast at h3 h4
    omega
  · rintro ⟨u, v⟩ hv
    obtain ⟨θ, hθ, rfl⟩ : ∃ θ ∈ Ioo 0 (2 * Real.pi), Circle.exp θ = v := by
      have hv1 : (v : ℂ).arg ≠ 0 := fun h => hv ⟨u, Prod.ext rfl (by
        rw [← Circle.exp_arg v, h, Circle.exp_zero])⟩
      rcases hv1.lt_or_gt with h | h
      · exact ⟨(v : ℂ).arg + 2 * Real.pi, ⟨by linarith [Complex.neg_pi_lt_arg v], by linarith⟩, by
          rw [Circle.exp_add, Circle.exp_two_pi, mul_one, Circle.exp_arg]⟩
      · exact ⟨_, ⟨h, by linarith [Complex.arg_le_pi v]⟩, Circle.exp_arg v⟩
    have h1 : 0 < 3 * θ / (4 * Real.pi) := by have := hθ.1; positivity
    have h2 : 3 * θ / (4 * Real.pi) < 3 / 2 := by
      rw [div_lt_iff₀ (by positivity)]
      linarith [hθ.2]
    refine ⟨(1 / 2 + 3 * θ / (4 * Real.pi) : ℝ) * u, mem_openHoledDisc_zero.2 ?_,
      (torusMap_mul (by linarith) u).trans ?_⟩
    · rw [norm_mul, u.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      exact ⟨by linarith, by linarith⟩
    · congr 2
      field_simp
      ring

/-- The annulus is connected. -/
theorem isPreconnected_annulus : IsPreconnected (openHoledDisc 2 {0}) := by
  convert (isPreconnected_univ.prod isPreconnected_Ioo).image
    (fun p : Circle × ℝ => (p.2 : ℂ) * p.1) (by fun_prop) (s := univ ×ˢ Ioo (1 / 2) 2)
  ext z
  rw [mem_openHoledDisc_zero]
  constructor
  · exact fun h => ⟨(Circle.exp z.arg, ‖z‖), ⟨mem_univ _, h⟩,
      Complex.norm_mul_exp_arg_mul_I z⟩
  · rintro ⟨⟨u, r⟩, ⟨-, h1, h2⟩, rfl⟩
    have h1 : 1 / 2 < r := h1
    rw [norm_mul, u.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    exact ⟨h1, h2⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- A torus has coordinates in which the annulus is glued to it preserving orientation. -/
theorem exists_torusCoordinates (X : ESurface I S) (hS : IsOfType S 1 0 0) :
    ∃ e : Circle × Circle ≃ₜ S,
      ∀ z ∈ openHoledDisc 2 {0}, PreservesOrientationAt X.orientation (e ∘ torusMap) z := by
  have : FiniteDimensional ℝ E := .of_finrank_eq_succ X.finrank_eq_two
  obtain ⟨e⟩ := nonempty_homeomorph_of_isOfType isOfType_torus hS
  have h0 : openHoledDisc 2 {0} ⊆ {0}ᶜ := fun z hz (h : z = 0) => by
    have := (mem_openHoledDisc_zero.1 hz).1
    simp [h] at this
    linarith
  have hi : InjOn torusMap (openHoledDisc 2 {0}) := torusMap_injOn (fun h => h0 h rfl)
    fun z hz w hw => by
      obtain ⟨h1, h2⟩ := mem_openHoledDisc_zero.1 hz
      obtain ⟨h3, h4⟩ := mem_openHoledDisc_zero.1 hw
      exact abs_lt.2 ⟨by linarith, by linarith⟩
  have hz₀ : (1 : ℂ) ∈ openHoledDisc 2 {0} := mem_openHoledDisc_zero.2 (by norm_num)
  have key : ∀ f : Circle × Circle ≃ₜ S, PreservesOrientationAt X.orientation (f ∘ torusMap) 1 →
      ∀ z ∈ openHoledDisc 2 {0}, PreservesOrientationAt X.orientation (f ∘ torusMap) z :=
    fun f hf z hz => preservesOrientationAt_of_isPreconnected X.finrank_eq_two
      (isOpen_openHoledDisc _ _) (f.continuous.comp_continuousOn (continuousOn_torusMap.mono h0))
      (f.injective.comp_injOn hi) isPreconnected_annulus Subset.rfl hz₀ hf hz
  rcases preservesOrientationAt_or_conj X.finrank_eq_two X.orientation (isOpen_openHoledDisc _ _)
    (e.continuous.comp_continuousOn (continuousOn_torusMap.mono h0)) (e.injective.comp_injOn hi)
    hz₀ with h | h
  · exact ⟨e, key e h⟩
  · refine ⟨((Homeomorph.inv Circle).prodCongr (.refl Circle)).trans e, key _ ?_⟩
    rw [map_one] at h
    refine h.congr ?_
    filter_upwards [isOpen_compl_singleton.mem_nhds (one_ne_zero : (1 : ℂ) ≠ 0)] with z hz
    exact congrArg e (torusMap_conj hz)

/-- **A torus has a maximal marking.** -/
theorem exists_isMaximal_torus (X : ESurface I S) (hS : IsOfType S 1 0 0) :
    ∃ M : Marking X, IsMaximal M := by
  have := X.t2Space
  obtain ⟨e, he⟩ := exists_torusCoordinates X hS
  let u₀ : Circle := ⟨-Complex.I, mem_sphere_zero_iff_norm.2 (by simp)⟩
  set c : Set S := range fun u : Circle => e (u, 1) with hc
  have hb : I.boundary S = ∅ :=
    (boundary_eq_empty_iff I X.finrank_eq_two).2 fun x => hS.isPlanarAt_of_closed x
  have hcut : IsCutSystem I {c} {e (u₀, 1)} :=
    { finite := finite_singleton c
      isSimpleClosedCurve := by
        rintro _ rfl
        exact ⟨_, (Continuous.isClosedEmbedding (by fun_prop) fun u v h =>
          (Prod.ext_iff.1 (e.injective h)).1).isEmbedding, rfl⟩
      pairwise_disjoint := pairwise_singleton _ _
      disjoint_boundary := fun _ _ => hb ▸ disjoint_empty _
      points_subset := by simp [hc]
      existsUnique_point := by
        rintro _ rfl
        exact ⟨_, ⟨rfl, u₀, rfl⟩, fun p hp => hp.1⟩ }
  have hU : e ∘ torusMap '' openHoledDisc 2 {0} = (I.boundary S ∪ ⋃₀ {c})ᶜ := by
    rw [image_comp, torusMap_image_open, hb, empty_union, sUnion_singleton,
      image_compl_eq e.bijective, ← range_comp]
    rfl
  have h0 : holedDisc 2 {0} ⊆ {0}ᶜ := fun z hz h => hz.2 (by simp [show z = 0 from h])
  have h0' := (openHoledDisc_subset 2 {0}).trans h0
  have hec : ContinuousOn (e ∘ torusMap) {0}ᶜ :=
    e.continuous.comp_continuousOn continuousOn_torusMap
  have hpre : IsPreconnected (I.boundary S ∪ ⋃₀ {c})ᶜ :=
    hU ▸ isPreconnected_annulus.image _ (hec.mono h0')
  have hone : e (torusMap 1) ∈ (I.boundary S ∪ ⋃₀ {c})ᶜ :=
    hU ▸ mem_image_of_mem _ (mem_openHoledDisc_zero.2 (by norm_num))
  have hcomp : ∀ x ∈ (I.boundary S ∪ ⋃₀ {c})ᶜ,
      e ∘ torusMap '' openHoledDisc 2 {0} = connectedComponentIn (I.boundary S ∪ ⋃₀ {c})ᶜ x :=
    fun x hx => hU.trans (hpre.connectedComponentIn hx).symm
  have hcirc : ∀ C ∈ circles 2 {0}, ∃ r : ℝ, (r = 1 / 2 ∨ r = 2) ∧ C = sphere 0 r := by
    rintro _ (rfl | ⟨w, hw, rfl⟩)
    · exact ⟨2, .inr rfl, rfl⟩
    · exact ⟨1 / 2, .inl rfl, by rw [Finset.mem_coe, Finset.mem_singleton] at hw; rw [hw]⟩
  have hchart : IsPieceChart X {c} ({e (u₀, 1)} ∪ X.markedPoints) 2 {0} (e ∘ torusMap) := by
    refine ⟨hec.mono h0, e.injective.comp_injOn (torusMap_injOn (fun h => h0' h rfl)
      fun z hz w hw => ?_), ⟨_, hone, hcomp _ hone⟩, he, fun C hC => ?_, ?_⟩
    · obtain ⟨h1, h2⟩ := mem_openHoledDisc_zero.1 hz
      obtain ⟨h3, h4⟩ := mem_openHoledDisc_zero.1 hw
      exact abs_lt.2 ⟨by linarith, by linarith⟩
    · obtain ⟨r, hr, rfl⟩ := hcirc C hC
      refine ⟨e.injective.comp_injOn (torusMap_injOn ?_ fun z hz w hw => ?_), .inl ?_⟩
      · rcases hr with rfl | rfl <;> simp
      · rw [mem_sphere_zero_iff_norm.1 hz, mem_sphere_zero_iff_norm.1 hw]
        norm_num
      · rw [image_comp, torusMap_image_sphere hr, ← range_comp]
        rfl
    · refine fun v hv => .inl (congrArg e ?_)
      rcases hv with rfl | ⟨w, hw, rfl⟩
      · rw [neg_mul, ← mul_neg]
        exact (torusMap_mul two_pos u₀).trans
          (Prod.ext rfl (Circle.exp_eq_one.2 ⟨1, by push_cast; ring⟩))
      · rw [Finset.mem_coe, Finset.mem_singleton] at hw
        exact (congrArg torusMap (by rw [hw]; simp [u₀]; ring)).trans
          ((torusMap_mul one_half_pos u₀).trans (Prod.ext rfl (by simp)))
  obtain ⟨M, hM, -⟩ := exists_marking hcut (fun _ => (fun s => e ∘ torusMap '' s) ''
    (segment ℝ (-Complex.I) '' vertices 2 {0})) (fun _ => (fun s => e ∘ torusMap '' s) ''
      {segment ℝ (-Complex.I) (-(2 : ℝ) * Complex.I)}) fun U hU => by
        obtain ⟨x, hx, rfl⟩ := hU
        exact .inl ⟨2, {0}, _, _, _, by simp, ⟨by norm_num, by simp, -Complex.I, by simp,
          by norm_num, rfl, rfl⟩, hchart, hcomp x hx, rfl, rfl⟩
  exact ⟨M, hM⟩

end FurtherTheorems.MaximalMarkings
