/-
The infinitesimal automorphisms of a curve that a torus moves.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.Assembly
import Canon.Lemmas.GromovWitten.FixedMaps.CoverTensors

/-!
# Moving infinitesimal automorphisms

A torus acts on the domain of a fixed stable map by a vector field `ξ`.  It turns the covers and is
zero on the contracted curves.  Here we determine the infinitesimal automorphisms that it moves:
they are given by their values at the ends of covers that are neither nodes nor marked points.

## Main definitions

* `GromovWitten.FixedMaps.IsRotation`: the field `ξ` turns some spheres and is zero elsewhere.
* `GromovWitten.FixedMaps.IsRotation.endValue`: the value of a vector field at an end of a sphere.
* `GromovWitten.FixedMaps.IsRotation.movingEquiv`: the infinitesimal automorphisms that `ξ` moves.

## Main result

* `GromovWitten.FixedMaps.IsRotation.endValue_fieldAction`: the weights at the ends.
-/

open Filter Function Set Topology RiemannSurface Canon.Models.RiemannSphereOnePoint OnePoint
open StableMappingClass.Recon (curveDeriv curveDeriv_comp)
open scoped Manifold

noncomputable section

namespace GromovWitten.FixedMaps

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

/-- The value at `0` of a vector field on the sphere. -/
theorem fieldValue_sphereField_zero (a b c : ℂ) :
    fieldValue ((0 : ℂ) : OnePoint ℂ) (sphereField a b c) = a :=
  (sphereField_zero (Or.inl rfl) _).trans (by
    rw [show chartAt ℂ ((0 : ℂ) : OnePoint ℂ) ((0 : ℂ) : OnePoint ℂ) = 0 from chartZero_coe 0]
    ring)

/-- The value at `∞` of a vector field on the sphere. -/
theorem fieldValue_sphereField_infty (a b c : ℂ) :
    fieldValue (∞ : OnePoint ℂ) (sphereField a b c) = -c :=
  (sphereField_infty (Or.inr rfl) _).trans (by
    rw [show chartAt ℂ (∞ : OnePoint ℂ) (∞ : OnePoint ℂ) = 0 from by
      simp [chartAt, ChartedSpace.chartAt, chartInfty_apply]]; ring)

/-- The weight at `0` of a rotation of the sphere. -/
theorem zeroWeight_sphereField_zero (u : ℂ) :
    zeroWeight (sphereField 0 u 0) ((0 : ℂ) : OnePoint ℂ) = u := by
  have h : sphereField 0 u 0 ⟨chartZero, Or.inl rfl⟩ = fun z => u * z :=
    funext fun z => (sphereField_zero (Or.inl rfl) z).trans (by ring)
  refine (congrArg (deriv · _) h).trans ?_
  simp

/-- The weight at `∞` of a rotation of the sphere. -/
theorem zeroWeight_sphereField_infty (u : ℂ) :
    zeroWeight (sphereField 0 u 0) (∞ : OnePoint ℂ) = -u := by
  have h : sphereField 0 u 0 ⟨chartInfty, Or.inr rfl⟩ = fun z => -u * z :=
    funext fun z => (sphereField_infty (Or.inr rfl) z).trans (by ring)
  refine (congrArg (deriv · _) h).trans ?_
  simp

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] {S : Set X}
  {ι : Type*} {j : ι → OnePoint ℂ → X} {u : ι → ℂ} {ξ : atlas ℂ X → ℂ → ℂ}

/-- The spheres `j k` are disjoint components of `X`, on which the vector field `ξ` is
`u k z ∂/∂z`.  It is zero on the other components.  The points of `S` on the spheres are `0` and
`∞` at most, and `ξ` vanishes there. -/
structure IsRotation (S : Set X) (j : ι → OnePoint ℂ → X) (u : ι → ℂ) (ξ : atlas ℂ X → ℂ → ℂ) :
    Prop where
  mem : ξ ∈ vectorFieldsVanishing S
  mdifferentiable : ∀ k, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (j k)
  isOpenEmbedding : ∀ k, IsOpenEmbedding (j k)
  disjoint : ∀ k l, k ≠ l → Disjoint (range (j k)) (range (j l))
  preimage_subset : ∀ k, j k ⁻¹' S ⊆ {((0 : ℂ) : OnePoint ℂ), ∞}
  tensorMap_eq : ∀ k, tensorMap (-1) ((isOpenEmbedding k).toOpenPartialHomeomorph (j k)).symm ξ =
    sphereField 0 (u k) 0
  eq_zero : ∀ (e : atlas ℂ X) z, (∀ k, e.1.symm z ∉ range (j k)) → ξ e z = 0

namespace IsRotation

variable (h : IsRotation S j u ξ) {k : ι}
include h

/-- The sphere `j k` as a part of `X`. -/
abbrev sphere (k : ι) : OpenPartialHomeomorph (OnePoint ℂ) X :=
  (h.isOpenEmbedding k).toOpenPartialHomeomorph (j k)

/-- The inverse of the embedding of a sphere is holomorphic. -/
theorem mdifferentiableOn_symm (k : ι) :
    MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (h.sphere k).symm (h.sphere k).target :=
  mdifferentiableOn_cover_symm (h.mdifferentiable k) (h.isOpenEmbedding k)

/-- A vector field is determined on a sphere by its restriction. -/
theorem tensorMap_tensorMap {v : atlas ℂ X → ℂ → ℂ} (hv : v ∈ vectorFields X) {e : atlas ℂ X}
    {z : ℂ} (hz : e.1.symm z ∈ range (j k)) :
    tensorMap (-1) (h.sphere k) (tensorMap (-1) (h.sphere k).symm v) e z = v e z := by
  by_cases hze : z ∈ e.1.target
  · exact tensorMap_symm_tensorMap (E := (h.sphere k).symm) (h.mdifferentiableOn_symm k)
      ((h.mdifferentiable k).mdifferentiableOn (s := univ)) hze (by simpa using hz)
      (isTensorAt_of_mem_vectorFields hv _)
  · rw [tensorMap, indicator_of_notMem fun h' => hze h'.1, (hv e e).2.1 hze, Pi.zero_apply]

/-- The differential of the embedding of a sphere is injective. -/
theorem injective_curveDeriv (k : ι) (p : OnePoint ℂ) : Injective (curveDeriv (j k) p) := by
  have hp : p ∈ (h.sphere k).source := by simp
  have hD := (analyticAt_chartInverse (h.mdifferentiableOn_symm k) hp).2.1
  refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
  exact (mul_eq_zero.1 ((curveDeriv_eq_mul_inv (E := h.sphere k) (h.mdifferentiable k p)
    (h.mdifferentiableOn_symm k) hp w).symm.trans hw)).resolve_right (inv_ne_zero hD)

/-- The value of a vector field at a point of a sphere is the image of that of its restriction. -/
theorem curveDeriv_fieldValue {v : atlas ℂ X → ℂ → ℂ} (hv : v ∈ vectorFields X) (k : ι)
    (p : OnePoint ℂ) : curveDeriv (j k) p (fieldValue p (tensorMap (-1) (h.sphere k).symm v)) =
      fieldValue (j k p) v := by
  refine (fieldValue_tensorMap (E := h.sphere k) (h.mdifferentiable k p)
    (h.mdifferentiableOn_symm k) (by simp) _).symm.trans (h.tensorMap_tensorMap hv ?_)
  exact mem_of_eq_of_mem ((chartAt ℂ _).left_inv (mem_chart_source ℂ _)) (mem_range_self p)

/-- The weights of `ξ` at its zeros on a sphere. -/
theorem zeroWeight_apply {p : OnePoint ℂ} (hp : fieldValue p (sphereField 0 (u k) 0) = 0) :
    zeroWeight ξ (j k p) = zeroWeight (sphereField 0 (u k) 0) p := by
  have hps : p ∈ (h.sphere k).source := by simp
  rw [← zeroWeight_tensorMap (h.mdifferentiableOn_symm k) hps sphereField_mem hp]
  refine EventuallyEq.deriv_eq ?_
  have hc := (chartAt ℂ (j k p)).continuousAt_symm (mem_chart_target ℂ (j k p))
  filter_upwards [hc.preimage_mem_nhds ((h.isOpenEmbedding k).isOpen_range.mem_nhds (by
    rw [(chartAt ℂ _).left_inv (mem_chart_source ℂ _)]; exact mem_range_self p))] with z hz
  rw [← h.tensorMap_tensorMap (e := ⟨chartAt ℂ (j k p), chart_mem_atlas ℂ _⟩) h.mem.1 hz,
    h.tensorMap_eq]
  rfl

/-- The value of a vector field at an end of a sphere, in the coordinate of the sphere. -/
def endValue (s : ι × Bool) : vectorFieldsVanishing S →ₗ[ℂ] ℂ where
  toFun v := fieldValue (endPoint s.2) (tensorMap (-1) (h.sphere s.1).symm v.1)
  map_add' v w := congrArg (fieldValue (endPoint s.2)) (tensorMap_add v.1 w.1)
  map_smul' c v := congrArg (fieldValue (endPoint s.2)) (tensorMap_smul c v.1)

omit [RiemannSurface X] in
/-- The values at the ends of a field that is `(a + b z + c z²) ∂/∂z` on the sphere. -/
theorem endValue_eq {v : vectorFieldsVanishing S} {a b c : ℂ}
    (hv : tensorMap (-1) (h.sphere k).symm v.1 = sphereField a b c) (s : Bool) :
    h.endValue (k, s) v = if s then -c else a := by
  refine (congrArg (fieldValue (endPoint s)) hv).trans ?_
  cases s
  exacts [fieldValue_sphereField_zero a b c, fieldValue_sphereField_infty a b c]

/-- The torus acts on the value at an end with its weight on the tangent line. -/
theorem endValue_fieldAction (s : ι × Bool) (v : vectorFieldsVanishing S) :
    h.endValue s (fieldAction ⟨ξ, h.mem⟩ v) = (if s.2 then -u s.1 else u s.1) * h.endValue s v := by
  obtain ⟨a, b, c, h1⟩ := exists_cover_field (h.mdifferentiable s.1) (h.isOpenEmbedding s.1) v.2.1
  have h2 := tensorMap_lieDerivative_cover (h.mdifferentiable s.1) (h.isOpenEmbedding s.1) h.mem.1
    v.2.1 (h.tensorMap_eq s.1) h1
  refine (map_neg (h.endValue s) (lieField ⟨ξ, h.mem⟩ v)).trans ?_
  rw [h.endValue_eq (v := lieField ⟨ξ, h.mem⟩ v) h2, h.endValue_eq h1]
  split_ifs <;> ring

/-- The value at an end, as a tangent vector of the surface. -/
theorem curveDeriv_endValue (s : ι × Bool) (v : vectorFieldsVanishing S) :
    curveDeriv (j s.1) (endPoint s.2) (h.endValue s v) = fieldValue (j s.1 (endPoint s.2)) v.1 :=
  h.curveDeriv_fieldValue v.2.1 s.1 (endPoint s.2)

/-- The value of a vector field at a point of a sphere, in the coordinate of the sphere. -/
theorem inv_curveDeriv_mul {v : atlas ℂ X → ℂ → ℂ} (hv : v ∈ vectorFields X) (k : ι)
    (p : OnePoint ℂ) : (curveDeriv (j k) p 1)⁻¹ * fieldValue (j k p) v =
      fieldValue p (tensorMap (-1) (h.sphere k).symm v) := by
  have h1 : curveDeriv (j k) p 1 ≠ 0 := fun h0 =>
    one_ne_zero (h.injective_curveDeriv k p (h0.trans (map_zero _).symm))
  rw [inv_mul_eq_iff_eq_mul₀ h1, ← h.curveDeriv_fieldValue hv, mul_comm, ← smul_eq_mul,
    ← _root_.map_smul, smul_eq_mul, mul_one]

/-- A vector field that the torus moves is given on a sphere by its values at the ends. -/
theorem tensorMap_of_mem_range {v : vectorFieldsVanishing S}
    (hv : v ∈ LinearMap.range (fieldAction ⟨ξ, h.mem⟩)) (k : ι) :
    tensorMap (-1) (h.sphere k).symm v.1 =
      sphereField (h.endValue (k, false) v) 0 (-h.endValue (k, true) v) := by
  obtain ⟨w, rfl⟩ := hv
  obtain ⟨a, b, c, h1⟩ := exists_cover_field (h.mdifferentiable k) (h.isOpenEmbedding k) w.2.1
  have h2 := tensorMap_smul (k := -1) (E := (h.sphere k).symm) (-1) (lieDerivative (-1) ξ w.1)
  rw [tensorMap_lieDerivative_cover (h.mdifferentiable k) (h.isOpenEmbedding k) h.mem.1 w.2.1
    (h.tensorMap_eq k) h1, smul_sphereField] at h2
  have h3 : tensorMap (-1) (h.sphere k).symm (fieldAction ⟨ξ, h.mem⟩ w).1 =
      sphereField (u k * a) 0 (-(u k * c)) :=
    (congrArg _ (neg_one_smul ℂ _).symm).trans (h2.trans (by congr 1 <;> ring))
  rw [h3, h.endValue_eq h3, h.endValue_eq h3]
  simp

/-- The values at the ends are carried along by holomorphic maps. -/
theorem endValue_map {X' : Type*} [TopologicalSpace X'] [ChartedSpace ℂ X'] [RiemannSurface X']
    {S' : Set X'} {j' : ι → OnePoint ℂ → X'} {u' : ι → ℂ} {ξ' : atlas ℂ X' → ℂ → ℂ}
    (h' : IsRotation S' j' u' ξ') {H : X → X'} (hH : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) H)
    (hj : ∀ k p, H (j k p) = j' k p) {v : vectorFieldsVanishing S} {v' : vectorFieldsVanishing S'}
    (hv : ∀ x, fieldValue (H x) v'.1 = curveDeriv H x (fieldValue x v.1)) (s : ι × Bool) :
    h'.endValue s v' = h.endValue s v := by
  refine h'.injective_curveDeriv s.1 (endPoint s.2) ?_
  rw [h'.curveDeriv_endValue, ← hj, hv, ← h.curveDeriv_endValue, ← funext (hj s.1)]
  exact (DFunLike.congr_fun (curveDeriv_comp hH (h.mdifferentiable s.1) _) _).symm

/-- The value at a special end is zero. -/
theorem endValue_eq_zero {s : ι × Bool} (hs : j s.1 (endPoint s.2) ∈ S)
    (v : vectorFieldsVanishing S) : h.endValue s v = 0 :=
  h.injective_curveDeriv s.1 _ <|
    ((h.curveDeriv_endValue s v).trans (v.2.2 _ hs)).trans (map_zero _).symm

/-- The torus moves a vector field by zero if its values at all ends are zero. -/
theorem fieldAction_eq_zero [Finite ι] {v : vectorFieldsVanishing S}
    (hv : ∀ s, h.endValue s v = 0) : fieldAction ⟨ξ, h.mem⟩ v = 0 := by
  refine neg_eq_zero.2 (Subtype.ext (funext fun e => funext fun z => ?_))
  change lieDerivative (-1) ξ v e z = 0
  by_cases hz : ∃ k, e.1.symm z ∈ range (j k)
  · obtain ⟨k, hk⟩ := hz
    obtain ⟨a, b, c, h1⟩ := exists_cover_field (h.mdifferentiable k) (h.isOpenEmbedding k) v.2.1
    have h2 := tensorMap_lieDerivative_cover (h.mdifferentiable k) (h.isOpenEmbedding k) h.mem.1
      v.2.1 (h.tensorMap_eq k) h1
    have ha : a = 0 := (h.endValue_eq h1 false).symm.trans (hv _)
    have hc : c = 0 := neg_eq_zero.1 ((h.endValue_eq h1 true).symm.trans (hv _))
    have h3 : sphereField 0 0 0 = (0 : ℂ) • sphereField 0 0 0 := by rw [smul_sphereField, mul_zero]
    rw [ha, hc, mul_zero, mul_zero, h3] at h2
    refine (h.tensorMap_tensorMap (lieField ⟨ξ, h.mem⟩ v).2.1 hk).symm.trans ?_
    refine (congrFun (congrFun (congrArg (tensorMap (-1) (h.sphere k)) h2) e) z).trans ?_
    rw [tensorMap_smul, zero_smul]
    rfl
  · by_cases hze : z ∈ e.1.target
    · have hcl : IsClosed (⋃ k, range (j k)) := isClosed_iUnion_of_finite fun k =>
        (isCompact_range (h.mdifferentiable k).continuous).isClosed
      have h2 : ξ e =ᶠ[𝓝 z] fun _ => 0 := by
        filter_upwards [(e.1.continuousAt_symm hze).preimage_mem_nhds
          (hcl.isOpen_compl.mem_nhds fun h' => hz (mem_iUnion.1 h'))] with y hy
        exact h.eq_zero e y fun k hk => hy (mem_iUnion.2 ⟨k, hk⟩)
      rw [lieDerivative, h2.deriv_eq, h2.self_of_nhds]
      simp
    · exact ((lieField ⟨ξ, h.mem⟩ v).2.1 e e).2.1 hze

/-- A vector field can have any values at the ends that are not special. -/
theorem exists_endValue_eq [Finite ι] {c : ι × Bool → ℂ}
    (hc : ∀ s : ι × Bool, j s.1 (endPoint s.2) ∈ S → c s = 0) :
    ∃ v : vectorFieldsVanishing S, ∀ s, h.endValue s v = c s := by
  obtain ⟨v, hv, hvk, -⟩ := exists_tensorMap_eq h.mdifferentiable h.isOpenEmbedding h.disjoint
    (v := fun k => sphereField (c (k, false)) 0 (-c (k, true))) (S := S)
    (fun _ => sphereField_mem) fun k p hp => by
      rcases h.preimage_subset k hp with rfl | rfl
      · exact (fieldValue_sphereField_zero ..).trans (hc (k, false) hp)
      · exact (fieldValue_sphereField_infty ..).trans (by rw [neg_neg]; exact hc (k, true) hp)
  refine ⟨⟨v, hv⟩, fun ⟨k, s⟩ => (h.endValue_eq (v := ⟨v, hv⟩) (hvk k) s).trans ?_⟩
  cases s
  exacts [if_neg (by simp), (if_pos rfl).trans (neg_neg _)]

/-- **The moving infinitesimal automorphisms** are given by their values at the ends of spheres that
are not special. -/
def movingEquiv [Finite ι] (hu : ∀ k, u k ≠ 0) : LinearMap.range (fieldAction ⟨ξ, h.mem⟩) ≃ₗ[ℂ]
    ({s : ι × Bool // j s.1 (endPoint s.2) ∉ S} → ℂ) :=
  .ofBijective (LinearMap.pi fun s => h.endValue s.1 ∘ₗ Submodule.subtype _) <| by
    have hw (s : ι × Bool) : (if s.2 then -u s.1 else u s.1) ≠ 0 := by
      split_ifs
      exacts [neg_ne_zero.2 (hu _), hu _]
    refine ⟨(injective_iff_map_eq_zero _).2 ?_, fun y => ?_⟩
    · rintro ⟨_, v, rfl⟩ hv
      refine Subtype.ext (h.fieldAction_eq_zero fun s => ?_)
      refine (mul_eq_zero.1 ((h.endValue_fieldAction s v).symm.trans ?_)).resolve_left (hw s)
      by_cases hs : j s.1 (endPoint s.2) ∈ S
      exacts [h.endValue_eq_zero hs _, congrFun hv ⟨s, hs⟩]
    · classical
      obtain ⟨v, hv⟩ := h.exists_endValue_eq (c := fun s => if hs : j s.1 (endPoint s.2) ∈ S then 0
        else (if s.2 then -u s.1 else u s.1)⁻¹ * y ⟨s, hs⟩) fun s hs => dif_pos hs
      refine ⟨⟨_, v, rfl⟩, funext fun s => (h.endValue_fieldAction s.1 v).trans ?_⟩
      rw [hv, dif_neg s.2, mul_inv_cancel_left₀ (hw s.1)]

end IsRotation

end GromovWitten.FixedMaps
