/-
The sections of the tangent bundle of a toric threefold, along a fixed map, that the torus fixes.
-/
import Canon.Lemmas.Analysis.Complex.HomogeneousFunction
import Canon.Lemmas.GromovWitten.FixedMaps.Rotation
import Canon.Lemmas.GromovWitten.ToricMaps.GenericWeights
import Canon.Lemmas.GromovWitten.ToricSpace.FixedPoints
import Canon.Lemmas.GromovWitten.ToricSpace.MapDifferential
import Canon.Lemmas.Vertex.MovingPoints

/-!
# The part of weight zero of the automorphisms and sections

Let `f` be a map from a nodal curve `C` to the toric threefold `X` of a triangulation that the torus
fixes.  Some components of `C` are spheres that cover the invariant curves of sides, and the others
are contracted to fixed points.  The differential of `f` sends the infinitesimal automorphisms of
`C` to sections of `f^*TX`.  On the parts that the torus fixes it is bijective, as both consist of
the turnings of the covers.

## Main results

* `GromovWitten.ToricTriangulation.eq_zero_of_mem_ker`
* `GromovWitten.ToricTriangulation.bijOn_mapDifferential`
-/

open Filter Function Set RiemannSurface Canon.Models.RiemannSphereOnePoint
open GromovWitten.FixedMaps
open scoped Manifold OnePoint Topology

noncomputable section

namespace GromovWitten.ToricTriangulation

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

variable {X : ToricTriangulation} {Y κ ι : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]
  {node : κ → Y × Y} {f : Y → X.ComplexPoints} {v : Fin X.numTriangles → Fin 3 → Y → ℂ}

/-- A section that is zero at a point in one frame is zero there in all frames. -/
theorem apply_eq_zero_of_frame (hv : v ∈ tangentSections node f) {σ : Fin X.numTriangles} {y : Y}
    (hσ : f y ∈ (chart σ).source) (h : ∀ i, v σ i y = 0) (τ : Fin X.numTriangles) (i : Fin 3) :
    v τ i y = 0 := by
  by_cases hτ : f y ∈ (chart τ).source
  · have h1 := congrFun (hv.2.1 σ τ y hσ hτ) i
    rwa [show (v σ · y) = 0 from funext h, map_zero] at h1
  · exact (hv.1 τ i y).2 hτ

/-- The zeros of a section form a closed set. -/
theorem isClosed_zeros (hv : v ∈ tangentSections node f) : IsClosed {y | ∀ σ i, v σ i y = 0} := by
  refine isClosed_of_closure_subset fun y hy => ?_
  obtain ⟨σ, hσ⟩ := exists_mem_piece (f y)
  rw [← chart_source] at hσ
  exact apply_eq_zero_of_frame hv hσ fun i => tendsto_nhds_unique_of_frequently_eq
    ((hv.1 σ i y).1 hσ).continuousAt.tendsto tendsto_const_nhds
    ((mem_closure_iff_frequently.1 hy).mono fun x hx => hx σ i)

/-- The sphere without `0` and `∞` is dense. -/
theorem dense_image_coe : Dense ((↑) '' ({0}ᶜ : Set ℂ) : Set (OnePoint ℂ)) :=
  OnePoint.denseRange_coe.dense_image OnePoint.continuous_coe (dense_compl_singleton 0)

variable {S : Set Y} {u : Fin 3 → ℂ} {ξ : atlas ℂ Y → ℂ → ℂ} {j : ι → OnePoint ℂ → Y}
  {e : ι → X.InteriorSide} {d : ι → ℕ}

omit [TopologicalSpace Y] [ChartedSpace ℂ Y] in
/-- A cover of an invariant curve lies in the chart of its first triangle, apart from one point. -/
theorem mem_source_cover (hj : ∀ k z, f (j k z) = (e k).line (z.map (· ^ d k))) (k : ι) (z : ℂ) :
    f (j k z) ∈ (chart (e k).source.1).source := by
  rw [hj, chart_source, ← range_chartMap]
  exact mem_range_self _

variable [RiemannSurface Y] (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin 3 → ℂ) f) (hS : branches node ⊆ S)

/-- The image under the differential of `f` of a field `(a + b z + c z²) ∂/∂z` on a cover. -/
theorem mapDifferential_cover (hj : ∀ k z, f (j k z) = (e k).line (z.map (· ^ d k))) {k : ι}
    (hjk : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (j k)) (ho : Topology.IsOpenEmbedding (j k))
    (v : vectorFieldsVanishing S) {a b c : ℂ}
    (hv : tensorMap (-1) (ho.toOpenPartialHomeomorph (j k)).symm v.1 = sphereField a b c) (z : ℂ) :
    (mapDifferential hf hS v : Fin X.numTriangles → Fin 3 → Y → ℂ) (e k).source.1
      ((e k).source.2 + 2) (j k z) = (a + b * z + c * z ^ 2) * (d k * z ^ (d k - 1)) := by
  have h1 := mem_source_cover hj k z
  have h2 : (fun w : ℂ => ((fun y => chart (e k).source.1 (f y) ((e k).source.2 + 2)) ∘ j k) w) =
      fun w => w ^ d k := funext fun w => by
    rw [Function.comp_apply, hj]
    exact (congrFun (chart_chartMap _ _) _).trans (Pi.single_eq_same _ _)
  refine (indicator_of_mem (s := f ⁻¹' (chart (e k).source.1).source) h1 _).trans
    ((fieldDerivative_tensorMap hjk ho v.2.1 (mdifferentiableAt_chart_comp hf h1 _)).symm.trans ?_)
  rw [hv, fieldDerivative_coe, sphereField_zero, h2, deriv_pow_field]

variable (hξ : IsTorusField node f u ξ)
  (hr : IsRotation S j (fun k => X.torusWeight u (e k).source.1 (e k).source.2 / d k) ξ)
  (hu : X.IsGeneric u) (hd : ∀ k, d k ≠ 0)
  (hj : ∀ k z, f (j k z) = (e k).line (z.map (· ^ d k)))
include hr hu hd hj

/-- A section that the torus fixes is zero if its component along the invariant curve is zero at the
point `1` of every cover. -/
theorem eq_zero_of_mem_ker {v : tangentSections node f}
    (hv : v ∈ LinearMap.ker (tangentSectionAction hf hξ))
    (h1 : ∀ k, (v : Fin X.numTriangles → Fin 3 → Y → ℂ) (e k).source.1 ((e k).source.2 + 2)
      (j k (1 : ℂ)) = 0) : v = 0 := by
  have hk {σ : Fin X.numTriangles} (i : Fin 3) {y : Y} (hy : f y ∈ (chart σ).source) :
      fieldDerivative ξ (v.1 σ i) y = X.torusWeight u σ (i + 1) * v.1 σ i y := by
    have h := tangentSectionAction_apply hf hξ v i hy
    rw [LinearMap.mem_ker.1 hv] at h
    exact (sub_eq_zero.1 h.symm).symm
  suffices h : ∀ y σ i, v.1 σ i y = 0 from Subtype.ext (funext₂ fun σ i => funext fun y => h y σ i)
  intro y
  by_cases hy : ∃ k, y ∈ range (j k)
  · obtain ⟨k, z, rfl⟩ := hy
    refine (((isClosed_zeros v.2).preimage (hr.mdifferentiable k).continuous).closure_subset_iff.2
      ?_) (dense_image_coe z)
    rintro _ ⟨z, hz, rfl⟩
    -- the coefficients in the chart of the first triangle are homogeneous functions
    have hs (z : ℂ) := mem_source_cover hj k z
    have h4 := hu.torusWeight_ne_zero (e k).source.1 (e k).source.2
    have h5 : (d k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (hd k)
    refine apply_eq_zero_of_frame v.2 (hs z) fun i => ?_
    set V : ℂ → ℂ := fun z => v.1 (e k).source.1 i (j k z)
    have hV (z : ℂ) (_ : z ≠ 0) : DifferentiableAt ℂ V z :=
      mdifferentiableAt_iff_differentiableAt.1 <| ((v.2.1 (e k).source.1 i (j k z)).1 (hs z)).comp z
        ((hr.mdifferentiable k _).comp z (CFT.mdifferentiable_coe_onePoint z))
    have h2 (z : ℂ) (_ : z ≠ 0) : z * deriv V z = d k * X.torusWeight u (e k).source.1 (i + 1) /
        X.torusWeight u (e k).source.1 (e k).source.2 * V z := by
      have h3 := fieldDerivative_tensorMap (hr.mdifferentiable k) (hr.isOpenEmbedding k) hr.mem.1
        ((v.2.1 (e k).source.1 i (j k z)).1 (hs z))
      rw [hk i (hs z), hr.tensorMap_eq, fieldDerivative_coe, sphereField_zero] at h3
      change _ * deriv V z = _ * V z at h3
      field_simp at h3 ⊢
      linear_combination h3
    have hcases (i k : Fin 3) : i = k + 2 ∧ i + 1 = k ∨ i + 1 ≠ k := by decide +revert
    obtain ⟨rfl, hi⟩ | hi := hcases i (e k).source.2
    · refine (Complex.eq_mul_zpow_of_mul_deriv (m := d k) hV (fun z hz => (h2 z hz).trans ?_)
        hz).trans (mul_eq_zero_of_left (h1 k) _)
      rw [hi, mul_div_cancel_right₀ _ h4, Int.cast_natCast]
    · refine Complex.eq_zero_of_mul_deriv hV h2 (fun m hm =>
        hu.ne_ratCast_mul (e k).source.1 hi (m / d k) ?_) hz
      push_cast
      field_simp at hm ⊢
      linear_combination hm
  · obtain ⟨σ, hσ⟩ := exists_mem_piece (f y)
    rw [← chart_source] at hσ
    refine apply_eq_zero_of_frame v.2 hσ fun i => ?_
    have h2 : fieldDerivative ξ (v.1 σ i) y = 0 := mul_eq_zero_of_left (hr.eq_zero _ _ fun k hk =>
      hy ⟨k, by rwa [(chartAt ℂ y).left_inv (mem_chart_source ℂ y)] at hk⟩) _
    exact (mul_eq_zero.1 ((hk i hσ).symm.trans h2)).resolve_left (hu.torusWeight_ne_zero _ _)

/-- **The differential of `f` is bijective on the parts that the torus fixes**, for generic
parameters, if no infinitesimal automorphism of the curve is zero on the covers. -/
theorem bijOn_mapDifferential [Finite ι] (hst : ∀ v ∈ vectorFieldsVanishing S, ∀ (E : atlas ℂ Y) z,
      (∀ k, E.1.symm z ∉ range (j k)) → v E z = 0) :
    BijOn (mapDifferential hf hS) (LinearMap.ker (fieldAction ⟨ξ, hr.mem⟩))
      (LinearMap.ker (tangentSectionAction hf hξ)) := by
  have hm {v : vectorFieldsVanishing S} (hv : v ∈ LinearMap.ker (fieldAction ⟨ξ, hr.mem⟩)) :
      mapDifferential hf hS v ∈ LinearMap.ker (tangentSectionAction hf hξ) := by
    rw [LinearMap.mem_ker, tangentSectionAction_mapDifferential hf hξ hS hr.mem,
      LinearMap.mem_ker.1 hv, map_zero]
  refine ⟨fun v hv => hm hv, Injective.injOn ?_, fun v hv => ?_⟩
  · refine (injective_iff_map_eq_zero _).2 fun v hv => Subtype.ext (funext₂ fun E z => ?_)
    by_cases hz : ∃ k, E.1.symm z ∈ range (j k)
    · obtain ⟨k, hk⟩ := hz
      obtain ⟨a, b, c, h1⟩ := exists_cover_field (hr.mdifferentiable k) (hr.isOpenEmbedding k) v.2.1
      have h2 (z : ℂ) (hz : z ≠ 0) : a + b * z + c * z ^ 2 = 0 := by
        have h3 := mapDifferential_cover hf hS hj (hr.mdifferentiable k) _ v h1 z
        rw [hv] at h3
        exact (mul_eq_zero.1 h3.symm).resolve_right (mul_ne_zero (Nat.cast_ne_zero.2 (hd k))
          (pow_ne_zero _ hz))
      have h3 := h2 1 one_ne_zero
      have h4 := h2 (-1) (neg_ne_zero.2 one_ne_zero)
      have h5 := h2 2 two_ne_zero
      have h6 : sphereField 0 0 0 = (0 : ℂ) • sphereField 0 0 0 := by
        rw [smul_sphereField, mul_zero]
      rw [show a = 0 by linear_combination h3 + h4 / 3 - h5 / 3,
        show b = 0 by linear_combination (h3 - h4) / 2,
        show c = 0 by linear_combination -h3 / 2 + h4 / 6 + h5 / 3, h6] at h1
      refine (hr.tensorMap_tensorMap v.2.1 hk).symm.trans ?_
      rw [h1, tensorMap_smul, zero_smul]
      rfl
    · exact hst v.1 v.2 E z fun k hk => hz ⟨k, hk⟩
  · obtain ⟨η, hη⟩ := exists_isRotation hr.mdifferentiable hr.isOpenEmbedding hr.disjoint
      hr.preimage_subset fun k => (v : Fin X.numTriangles → Fin 3 → Y → ℂ) (e k).source.1
        ((e k).source.2 + 2) (j k (1 : ℂ)) / d k
    have h1 : ⟨η, hη.mem⟩ ∈ LinearMap.ker (fieldAction ⟨ξ, hr.mem⟩) := hr.fieldAction_eq_zero
      fun s => (hr.endValue_eq (v := ⟨η, hη.mem⟩) (hη.tensorMap_eq s.1) s.2).trans (by simp)
    refine ⟨⟨η, hη.mem⟩, h1, sub_eq_zero.1 (eq_zero_of_mem_ker hf hξ hr hu hd hj
      (sub_mem (hm h1) hv) fun k => sub_eq_zero.2 ?_)⟩
    refine (mapDifferential_cover hf hS hj (hη.mdifferentiable k) (hη.isOpenEmbedding k)
      ⟨η, hη.mem⟩ (hη.tensorMap_eq k) 1).trans ?_
    have h2 : (d k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (hd k)
    field_simp
    ring

end GromovWitten.ToricTriangulation
