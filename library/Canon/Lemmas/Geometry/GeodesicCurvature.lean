/-
First properties of the geodesic curvature of a co-oriented closed curve, and its values on round
circles in the plane and on the unit sphere.
-/
import Canon.Geometry.GeodesicCurvature
import Canon.Lemmas.Bordism.Higher.TangentSpace
import Canon.Lemmas.Geometry.SurfaceEquation
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Properties and values of the geodesic curvature

A surface embedded in Euclidean 3-space is a smooth submanifold of dimension two in the sense of
`HigherBord.IsSubmanifold`; its tangent directions at a point form a plane, the kernel of the
derivative of a local equation.  The plane `z = 0` and the unit sphere are embedded surfaces, the
whole space and a point are not.

The geodesic curvature of a co-oriented closed curve `C` in a surface `S` is the component along
the normal field of the acceleration of `C` in the space; it is a continuous function on the
curve, and the covariant derivative `∇_T T` is the geodesic curvature times the normal field.
The curve has exactly two co-orientations, a normal field and its negative.  A circle of radius
`r` in the plane has geodesic curvature `-1 / r` for the normal field that points away from its
centre, and the circle of radius `r` at height `h` on the unit sphere has geodesic curvature
`h / r` for the normal field that points to the north pole; in particular a great circle has
geodesic curvature `0`.
-/

open scoped InnerProductSpace ContDiff Topology

noncomputable section

namespace EuclideanSurface

/-! ### Embedded surfaces -/

section Surface

variable {S : Set (EuclideanSpace ℝ (Fin 3))} {p : EuclideanSpace ℝ (Fin 3)}

/-- An equation of a surface near a point is a local equation with values in `ℝ^1`. -/
theorem isLocalEquation_of_equation {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin 3))} (hf : ContDiff ℝ ∞ f) (hd : fderiv ℝ f p ≠ 0)
    (hU : IsOpen U) (hp : p ∈ U) (hS : S ∩ U = {x ∈ U | f x = 0}) :
    HigherBord.IsLocalEquation S p fun x (_ : Fin 1) => f x := by
  refine ⟨contDiff_pi.2 fun _ => hf, ?_, U, hU, hp, ?_⟩
  · have h1 : HasFDerivAt (fun x (_ : Fin 1) => f x)
        (ContinuousLinearMap.pi fun _ : Fin 1 => fderiv ℝ f p) p :=
      hasFDerivAt_pi.2 fun _ => (hf.differentiable (by simp) p).hasFDerivAt
    rw [h1.fderiv]
    intro y
    obtain ⟨v, hv⟩ := LinearMap.surjective_of_ne_zero
      (f := (fderiv ℝ f p : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ))
      (fun h => hd (ContinuousLinearMap.coe_injective h)) (y 0)
    refine ⟨v, funext fun i => ?_⟩
    rw [Subsingleton.elim i 0]
    exact hv
  · rw [hS]
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hx, h0⟩
      exact ⟨funext fun _ => h0, hx⟩
    · rintro ⟨h0, hx⟩
      exact ⟨hx, congrFun h0 0⟩

/-- A subset of the space which near each of its points is the zero set of a smooth function
with non-zero derivative is an embedded surface, one without boundary. -/
theorem isEmbeddedSurface_of_forall_equation
    (h : ∀ q ∈ S, ∃ (f : EuclideanSpace ℝ (Fin 3) → ℝ) (U : Set (EuclideanSpace ℝ (Fin 3))),
      ContDiff ℝ ∞ f ∧ fderiv ℝ f q ≠ 0 ∧ IsOpen U ∧ q ∈ U ∧ S ∩ U = {x ∈ U | f x = 0}) :
    IsEmbeddedSurface S := by
  intro q hq
  obtain ⟨f, U, hf, hd, hU, hqU, hS⟩ := h q hq
  refine ⟨f, fun _ => 1, U, hf, contDiff_const, hd, fun h1 => absurd h1 one_ne_zero, hU, hqU, ?_⟩
  rw [hS]
  ext x
  simp

/-- The smooth submanifolds of dimension two of the space are the subsets which near each of
their points are the zero set of a smooth function with non-zero derivative. -/
theorem isSubmanifold_iff_forall_equation :
    HigherBord.IsSubmanifold 2 S ↔
      ∀ q ∈ S, ∃ (f : EuclideanSpace ℝ (Fin 3) → ℝ) (U : Set (EuclideanSpace ℝ (Fin 3))),
        ContDiff ℝ ∞ f ∧ fderiv ℝ f q ≠ 0 ∧ IsOpen U ∧ q ∈ U ∧ S ∩ U = {x ∈ U | f x = 0} := by
  constructor
  · intro h q hq
    obtain ⟨c, F, hc, hF, hsurj, U, hU, hqU, hS⟩ := h q hq
    rw [finrank_euclideanSpace_fin] at hc
    obtain rfl : c = 1 := by omega
    refine ⟨fun x => F x 0, U, contDiff_pi.1 hF 0, ?_, hU, hqU, ?_⟩
    · have h1 : HasFDerivAt (fun x => F x 0)
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).comp
            (fderiv ℝ F q)) q :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).hasFDerivAt.comp q
          (hF.differentiable (by simp) q).hasFDerivAt
      rw [h1.fderiv]
      intro h0
      obtain ⟨v, hv⟩ := hsurj fun _ => 1
      have h2 := congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L v) h0
      simp [hv] at h2
    · rw [hS]
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · rintro ⟨h0, hx⟩
        exact ⟨hx, congrFun h0 0⟩
      · rintro ⟨hx, h0⟩
        refine ⟨funext fun i => ?_, hx⟩
        rw [Subsingleton.elim i 0]
        exact h0
  · intro h q hq
    obtain ⟨f, U, hf, hd, hU, hqU, hS⟩ := h q hq
    exact ⟨1, fun x _ => f x, by rw [finrank_euclideanSpace_fin],
      isLocalEquation_of_equation hf hd hU hqU hS⟩

/-- A smooth submanifold of dimension two of the space is an embedded surface, one without
boundary. -/
theorem isEmbeddedSurface_of_isSubmanifold (h : HigherBord.IsSubmanifold 2 S) :
    IsEmbeddedSurface S :=
  isEmbeddedSurface_of_forall_equation (isSubmanifold_iff_forall_equation.1 h)

/-- The tangent directions of an embedded surface at one of its points are the vectors killed by
the derivative of an equation of the surface near the point. -/
theorem tangentConeAt_eq_ker_of_equation {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin 3))} (hf : ContDiff ℝ ∞ f) (hd : fderiv ℝ f p ≠ 0)
    (hU : IsOpen U) (hp : p ∈ U) (hS : S ∩ U = {x ∈ U | f x = 0}) (hpS : p ∈ S) :
    tangentConeAt ℝ S p = {v | fderiv ℝ f p v = 0} := by
  have hF := isLocalEquation_of_equation hf hd hU hp hS
  rw [hF.tangentConeAt_eq hpS]
  have h1 : HasFDerivAt (fun x (_ : Fin 1) => f x)
      (ContinuousLinearMap.pi fun _ : Fin 1 => fderiv ℝ f p) p :=
    hasFDerivAt_pi.2 fun _ => (hf.differentiable (by simp) p).hasFDerivAt
  rw [h1.fderiv]
  ext v
  simp only [SetLike.mem_coe, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    Set.mem_ofPred_eq]
  constructor
  · intro h
    exact congrFun h 0
  · intro h
    exact funext fun _ => h

/-- The tangent plane of an embedded surface at one of its points is the kernel of the
derivative of an equation of the surface near the point. -/
theorem tangentSpace_eq_ker_of_equation {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin 3))} (hf : ContDiff ℝ ∞ f) (hd : fderiv ℝ f p ≠ 0)
    (hU : IsOpen U) (hp : p ∈ U) (hS : S ∩ U = {x ∈ U | f x = 0}) (hpS : p ∈ S) :
    tangentSpace S p = LinearMap.ker (fderiv ℝ f p : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ) := by
  have h : tangentConeAt ℝ S p =
      (LinearMap.ker (fderiv ℝ f p : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ) : Set _) := by
    rw [tangentConeAt_eq_ker_of_equation hf hd hU hp hS hpS]
    ext v
    simp
  rw [tangentSpace, h, Submodule.span_eq]

/-- The velocity at time `0` of a curve that passes through `p` at time `0` and stays in `S` for
small positive times is a tangent direction of `S` at `p`. -/
theorem mem_tangentConeAt_of_hasDerivAt_of_eventually {γ : ℝ → EuclideanSpace ℝ (Fin 3)}
    {v : EuclideanSpace ℝ (Fin 3)} (hγ : HasDerivAt γ v 0) (h0 : γ 0 = p)
    (hS : ∀ᶠ t in 𝓝[>] (0 : ℝ), γ t ∈ S) : v ∈ tangentConeAt ℝ S p := by
  refine mem_tangentConeAt_of_seq (𝓝[>] (0 : ℝ)) (fun u => u⁻¹) (fun u => γ u - p) ?_ ?_ ?_
  · have h1 : Filter.Tendsto (fun u : ℝ => γ u - p) (𝓝 0) (𝓝 (γ 0 - p)) :=
      hγ.continuousAt.tendsto.sub tendsto_const_nhds
    rw [h0, sub_self] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  · filter_upwards [hS] with u hu
    rwa [add_sub_cancel]
  · have h2 := hasDerivAt_iff_tendsto_slope_zero.1 hγ
    simp only [zero_add, h0] at h2
    exact h2.mono_left (nhdsWithin_mono _ fun u hu => ne_of_gt hu)

/-- A function of one real variable that vanishes at `0` and has positive derivative there is
positive at small positive times. -/
theorem eventually_pos_of_hasDerivAt {h : ℝ → ℝ} {c : ℝ} (hh : HasDerivAt h c 0) (h0 : h 0 = 0)
    (hc : 0 < c) : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < h t := by
  have h2 := hasDerivAt_iff_tendsto_slope_zero.1 hh
  simp only [zero_add, h0, sub_zero, smul_eq_mul] at h2
  have h3 : ∀ᶠ t in 𝓝[≠] (0 : ℝ), 0 < t⁻¹ * h t := h2.eventually (lt_mem_nhds hc)
  have h4 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t⁻¹ * h t :=
    h3.filter_mono (nhdsWithin_mono _ fun u hu => ne_of_gt hu)
  filter_upwards [h4, self_mem_nhdsWithin] with t ht htpos
  have ht0 : (0 : ℝ) < t := htpos
  have h5 : h t = t * (t⁻¹ * h t) := by field_simp
  rw [h5]
  exact mul_pos ht0 ht

/-- The tangent plane of a surface at one of its points, a point of its boundary or not, is the
kernel of the derivative of the function `f` when the surface is near the point the part
`0 ≤ g` of the zero set of `f`: at a boundary point the tangent directions pointing into the
surface span the plane. -/
theorem tangentSpace_eq_ker_of_boundary_equation {f g : EuclideanSpace ℝ (Fin 3) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin 3))} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hd : fderiv ℝ f p ≠ 0) (hb : g p = 0 → ∃ v, fderiv ℝ f p v = 0 ∧ fderiv ℝ g p v ≠ 0)
    (hU : IsOpen U) (hp : p ∈ U) (hS : S ∩ U = {x ∈ U | f x = 0 ∧ 0 ≤ g x}) (hpS : p ∈ S) :
    tangentSpace S p = LinearMap.ker (fderiv ℝ f p : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ) := by
  have hmem : ∀ x, x ∈ S ∧ x ∈ U ↔ x ∈ U ∧ f x = 0 ∧ 0 ≤ g x := fun x =>
    Set.ext_iff.1 hS x
  obtain ⟨-, hfp, hgp⟩ := (hmem p).1 ⟨hpS, hp⟩
  rcases hgp.lt_or_eq with hpos | hzero
  · have hU' : IsOpen (U ∩ g ⁻¹' Set.Ioi 0) := hU.inter (isOpen_Ioi.preimage hg.continuous)
    refine tangentSpace_eq_ker_of_equation hf hd hU' ⟨hp, hpos⟩ ?_ hpS
    ext x
    constructor
    · rintro ⟨hxS, hxU, hxg⟩
      exact ⟨⟨hxU, hxg⟩, ((hmem x).1 ⟨hxS, hxU⟩).2.1⟩
    · rintro ⟨⟨hxU, hxg⟩, hfx⟩
      exact ⟨((hmem x).2 ⟨hxU, hfx, le_of_lt hxg⟩).1, hxU, hxg⟩
  · obtain ⟨w, hw0, hw⟩ := hb hzero.symm
    have hZU : {x : EuclideanSpace ℝ (Fin 3) | f x = 0} ∩ Set.univ =
        {x ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 3))) | f x = 0} := by
      ext x
      simp
    have hpZ : p ∈ {x : EuclideanSpace ℝ (Fin 3) | f x = 0} := hfp
    apply le_antisymm
    · rw [tangentSpace, Submodule.span_le]
      intro v hv
      have h1 : v ∈ tangentConeAt ℝ (S ∩ U) p := by
        rwa [tangentConeAt_inter_nhds (hU.mem_nhds hp)]
      have h2 : v ∈ tangentConeAt ℝ {x : EuclideanSpace ℝ (Fin 3) | f x = 0} p :=
        tangentConeAt_mono (fun x hx => ((hmem x).1 hx).2.1) h1
      rw [tangentConeAt_eq_ker_of_equation hf hd isOpen_univ (Set.mem_univ p) hZU hpZ] at h2
      simpa using h2
    · have key : ∀ v, fderiv ℝ f p v = 0 → 0 < fderiv ℝ g p v → v ∈ tangentSpace S p := by
        intro v hv0 hvpos
        have hF := isLocalEquation_of_equation hf hd isOpen_univ (Set.mem_univ p) hZU
        have hv' : fderiv ℝ (fun x (_ : Fin 1) => f x) p v = 0 := by
          have h1 : HasFDerivAt (fun x (_ : Fin 1) => f x)
              (ContinuousLinearMap.pi fun _ : Fin 1 => fderiv ℝ f p) p :=
            hasFDerivAt_pi.2 fun _ => (hf.differentiable (by simp) p).hasFDerivAt
          rw [h1.fderiv]
          exact funext fun _ => hv0
        obtain ⟨γ, hγ, hγ0, hγZ⟩ := hF.exists_curve hpZ hv'
        have hgγ : HasDerivAt (fun t => g (γ t)) (fderiv ℝ g p v) 0 := by
          have h1 : HasFDerivAt g (fderiv ℝ g p) (γ 0) := by
            rw [hγ0]
            exact (hg.differentiable (by simp) p).hasFDerivAt
          exact h1.comp_hasDerivAt 0 hγ
        have hpos := eventually_pos_of_hasDerivAt hgγ (by rw [hγ0, ← hzero]) hvpos
        have hUγ : ∀ᶠ t in 𝓝[>] (0 : ℝ), γ t ∈ U :=
          (hγ.continuousAt.eventually (by rw [hγ0]; exact hU.mem_nhds hp)).filter_mono
            nhdsWithin_le_nhds
        have hZγ : ∀ᶠ t in 𝓝[>] (0 : ℝ), f (γ t) = 0 := hγZ.filter_mono nhdsWithin_le_nhds
        have hSγ : ∀ᶠ t in 𝓝[>] (0 : ℝ), γ t ∈ S := by
          filter_upwards [hpos, hUγ, hZγ] with t h1 h2 h3
          exact ((hmem (γ t)).2 ⟨h2, h3, h1.le⟩).1
        exact Submodule.subset_span (mem_tangentConeAt_of_hasDerivAt_of_eventually hγ hγ0 hSγ)
      intro v hv
      have hv0 : fderiv ℝ f p v = 0 := by simpa using hv
      obtain ⟨w', hw'0, hw'pos⟩ : ∃ w', fderiv ℝ f p w' = 0 ∧ 0 < fderiv ℝ g p w' := by
        rcases lt_or_gt_of_ne hw with h | h
        · exact ⟨-w, by simp [hw0], by simpa using h⟩
        · exact ⟨w, hw0, h⟩
      have hc : 0 < (|fderiv ℝ g p v| + 1) / fderiv ℝ g p w' := by positivity
      have h1 : v + ((|fderiv ℝ g p v| + 1) / fderiv ℝ g p w') • w' ∈ tangentSpace S p := by
        refine key _ (by simp [hv0, hw'0]) ?_
        have h3 : (|fderiv ℝ g p v| + 1) / fderiv ℝ g p w' * fderiv ℝ g p w' =
            |fderiv ℝ g p v| + 1 := div_mul_cancel₀ _ hw'pos.ne'
        have h4 := neg_abs_le (fderiv ℝ g p v)
        simp only [map_add, map_smul, smul_eq_mul, h3]
        linarith
      have h2 : ((|fderiv ℝ g p v| + 1) / fderiv ℝ g p w') • w' ∈ tangentSpace S p :=
        key _ (by simp [hw'0]) (by simpa using mul_pos hc hw'pos)
      have h5 : v = (v + ((|fderiv ℝ g p v| + 1) / fderiv ℝ g p w') • w') -
          ((|fderiv ℝ g p v| + 1) / fderiv ℝ g p w') • w' := by abel
      rw [h5]
      exact Submodule.sub_mem _ h1 h2

/-- The tangent plane of an embedded surface at one of its points, a point of its boundary or
not, is the kernel of a linear form that is not zero. -/
theorem IsEmbeddedSurface.exists_tangentSpace_eq_ker (h : IsEmbeddedSurface S) (hp : p ∈ S) :
    ∃ f : EuclideanSpace ℝ (Fin 3) → ℝ, fderiv ℝ f p ≠ 0 ∧
      tangentSpace S p = LinearMap.ker (fderiv ℝ f p : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ) := by
  obtain ⟨f, g, U, hf, hg, hd, hb, hU, hpU, hS⟩ := h p hp
  exact ⟨f, hd, tangentSpace_eq_ker_of_boundary_equation hf hg hd hb hU hpU hS hp⟩

/-- The tangent spaces of an embedded surface are planes, at the points of its boundary too. -/
theorem IsEmbeddedSurface.finrank_tangentSpace (h : IsEmbeddedSurface S) (hp : p ∈ S) :
    Module.finrank ℝ (tangentSpace S p) = 2 := by
  obtain ⟨f, hd, hT⟩ := h.exists_tangentSpace_eq_ker hp
  rw [hT]
  have hr := LinearMap.finrank_range_add_finrank_ker
    (fderiv ℝ f p : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ)
  have hs : LinearMap.range (fderiv ℝ f p : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ) = ⊤ :=
    LinearMap.range_eq_top.2 (LinearMap.surjective_of_ne_zero
      fun h0 => hd (ContinuousLinearMap.coe_injective h0))
  rw [hs, finrank_top, Module.finrank_self, finrank_euclideanSpace_fin] at hr
  omega

/-- The tangent directions of a smooth submanifold of dimension two of the space at one of its
points form the tangent plane: no linear combinations are needed. -/
theorem coe_tangentSpace_of_isSubmanifold (h : HigherBord.IsSubmanifold 2 S) (hp : p ∈ S) :
    (tangentSpace S p : Set (EuclideanSpace ℝ (Fin 3))) = tangentConeAt ℝ S p := by
  obtain ⟨f, U, hf, hd, hU, hpU, hS⟩ := isSubmanifold_iff_forall_equation.1 h p hp
  rw [tangentSpace_eq_ker_of_equation hf hd hU hpU hS hp,
    tangentConeAt_eq_ker_of_equation hf hd hU hpU hS hp]
  ext v
  simp

/-- The tangent plane of a smooth submanifold of dimension two of the space at one of its
points is its tangent space as a submanifold. -/
theorem tangentSpace_eq_of_isSubmanifold (h : HigherBord.IsSubmanifold 2 S) (hp : p ∈ S) :
    tangentSpace S p = HigherBord.tangentSpace S p := by
  obtain ⟨f, U, hf, hd, hU, hpU, hS⟩ := isSubmanifold_iff_forall_equation.1 h p hp
  have hF := isLocalEquation_of_equation hf hd hU hpU hS
  refine SetLike.coe_injective ?_
  rw [coe_tangentSpace_of_isSubmanifold h hp,
    HigherBord.coe_tangentSpace_eq_tangentConeAt hF hp]

/-- The plane `z = 0` is a surface embedded in the space. -/
theorem isEmbeddedSurface_plane : IsEmbeddedSurface plane :=
  exists_equation_plane

/-- The unit sphere is a surface embedded in the space. -/
theorem isEmbeddedSurface_sphere :
    IsEmbeddedSurface (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  exists_equation_sphere

/-- The closed unit disk of the plane `z = 0` is a surface embedded in the space, with the unit
circle for boundary. -/
theorem isEmbeddedSurface_disk :
    IsEmbeddedSurface {x : EuclideanSpace ℝ (Fin 3) | x 2 = 0 ∧ ‖x‖ ≤ 1} :=
  exists_equation_disk

/-- The whole space is not a surface: its tangent spaces are not planes. -/
theorem not_isEmbeddedSurface_univ :
    ¬ IsEmbeddedSurface (Set.univ : Set (EuclideanSpace ℝ (Fin 3))) := by
  intro h
  have h1 := h.finrank_tangentSpace (Set.mem_univ (0 : EuclideanSpace ℝ (Fin 3)))
  rw [tangentSpace, tangentConeAt_univ, Submodule.span_univ, finrank_top,
    finrank_euclideanSpace_fin] at h1
  omega

/-- A point is not a surface: it has no tangent directions. -/
theorem not_isEmbeddedSurface_singleton (q : EuclideanSpace ℝ (Fin 3)) :
    ¬ IsEmbeddedSurface {q} := by
  intro h
  have h1 := h.finrank_tangentSpace (Set.mem_singleton q)
  have h2 : tangentConeAt ℝ ({q} : Set (EuclideanSpace ℝ (Fin 3))) q ⊆ {0} := by
    intro v hv
    obtain ⟨c, d, hd0, hd, hcd⟩ := mem_tangentConeAt_iff_exists_seq.1 hv
    have h3 : ∀ᶠ n in Filter.atTop, c n • d n = 0 := by
      filter_upwards [hd] with n hn
      have : d n = 0 := by simpa using hn
      rw [this, smul_zero]
    exact tendsto_nhds_unique hcd (tendsto_nhds_of_eventually_eq h3)
  have h4 : tangentSpace {q} q = ⊥ := by
    rw [tangentSpace, Submodule.span_eq_bot]
    exact fun v hv => h2 hv
  rw [h4, finrank_bot] at h1
  omega

/-- The union of the planes `x = 0` and `z = 0` is not an embedded surface: at the origin its
tangent directions span the whole space. -/
theorem not_isEmbeddedSurface_two_planes :
    ¬ IsEmbeddedSurface {x : EuclideanSpace ℝ (Fin 3) | x 0 * x 2 = 0} := by
  intro h
  have h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ {x : EuclideanSpace ℝ (Fin 3) | x 0 * x 2 = 0} := by
    simp
  have h1 := h.finrank_tangentSpace h0
  have hmem : ∀ v : EuclideanSpace ℝ (Fin 3), v 0 * v 2 = 0 →
      v ∈ tangentSpace {x : EuclideanSpace ℝ (Fin 3) | x 0 * x 2 = 0} 0 := by
    intro v hv
    have hd : HasDerivAt (fun t : ℝ => t • v) v 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
    have h2 := mem_tangentConeAt_of_hasDerivAt
      (S := {x : EuclideanSpace ℝ (Fin 3) | x 0 * x 2 = 0}) hd fun u => by
        simp only [Set.mem_ofPred_eq, PiLp.smul_apply, smul_eq_mul]
        linear_combination u ^ 2 * hv
    rw [zero_smul] at h2
    exact Submodule.subset_span h2
  have htop : tangentSpace {x : EuclideanSpace ℝ (Fin 3) | x 0 * x 2 = 0} 0 = ⊤ := by
    refine eq_top_iff.2 fun v _ => ?_
    have hv : v = !₂[v 0, v 1, 0] + !₂[0, 0, v 2] := by
      ext i
      fin_cases i <;> simp
    rw [hv]
    exact Submodule.add_mem _ (hmem _ (by simp)) (hmem _ (by simp))
  rw [htop, finrank_top, finrank_euclideanSpace_fin] at h1
  omega

end Surface

namespace CoorientedCurve

variable {S : Set (EuclideanSpace ℝ (Fin 3))} (C : CoorientedCurve S)

/-- The parametrization of a curve is differentiable. -/
theorem differentiable : Differentiable ℝ C :=
  C.contDiff.differentiable (by simp)

/-- The velocity of a curve is the derivative of its parametrization. -/
theorem hasDerivAt (s : ℝ) : HasDerivAt C (deriv C s) s :=
  (C.differentiable s).hasDerivAt

/-- The velocity of a curve is smooth. -/
theorem contDiff_deriv : ContDiff ℝ ∞ (deriv C) :=
  (contDiff_infty_iff_deriv.1 C.contDiff).2

/-- The acceleration of a curve is the derivative of its velocity. -/
theorem hasDerivAt_deriv (s : ℝ) : HasDerivAt (deriv C) (deriv (deriv C) s) s :=
  (C.contDiff_deriv.differentiable (by simp) s).hasDerivAt

/-- The acceleration of a curve is continuous. -/
theorem continuous_deriv_deriv : Continuous (deriv (deriv C)) :=
  C.contDiff_deriv.continuous_deriv (by simp)

/-- The velocity of a curve in `S` lies in the tangent space of `S`. -/
theorem deriv_mem_tangentSpace (s : ℝ) : deriv C s ∈ tangentSpace S (C s) :=
  Submodule.subset_span (mem_tangentConeAt_of_hasDerivAt (C.hasDerivAt s) C.mem)

/-- The geodesic curvature is the component along the normal field of the acceleration of the
curve in Euclidean space. -/
theorem geodesicCurvature_eq_inner (s : ℝ) :
    C.geodesicCurvature s = ⟪deriv (deriv C) s, C.normal s⟫_ℝ := by
  have h := Submodule.starProjection_inner_eq_zero (deriv (deriv C) s) (C.normal s)
    (C.normal_mem s)
  rw [inner_sub_left, sub_eq_zero] at h
  exact h.symm

/-- The geodesic curvature is a continuous function of the arc-length parameter. -/
theorem continuous_geodesicCurvature : Continuous C.geodesicCurvature := by
  have h : C.geodesicCurvature = fun s => ⟪deriv (deriv C) s, C.normal s⟫_ℝ :=
    funext C.geodesicCurvature_eq_inner
  rw [h]
  exact C.continuous_deriv_deriv.inner C.continuous_normal

/-- The velocity of a closed curve is periodic. -/
theorem periodic_deriv : Function.Periodic (deriv C) C.length := fun s => by
  have h : (fun x => C (x + C.length)) = C := funext C.periodic
  rw [← deriv_comp_add_const, h]

/-- The acceleration of a closed curve is periodic. -/
theorem periodic_deriv_deriv : Function.Periodic (deriv (deriv C)) C.length := fun s => by
  have h : (fun x => deriv C (x + C.length)) = deriv C := funext C.periodic_deriv
  rw [← deriv_comp_add_const, h]

/-- The geodesic curvature of a closed curve is periodic. -/
theorem periodic_geodesicCurvature : Function.Periodic C.geodesicCurvature C.length := fun s => by
  rw [geodesicCurvature_eq_inner, geodesicCurvature_eq_inner, C.periodic_deriv_deriv s,
    C.periodic_normal s]

/-- The geodesic curvature is a function on the curve: it takes the same value at two parameters
of one point. -/
theorem geodesicCurvature_eq_of_apply_eq {s s' : ℝ} (h : C s = C s') :
    C.geodesicCurvature s = C.geodesicCurvature s' := by
  have hp := C.length_pos
  have e : toIcoMod hp 0 s = toIcoMod hp 0 s' := by
    refine C.injOn (toIcoMod_mem_Ico' hp s) (toIcoMod_mem_Ico' hp s') ?_
    rw [← self_sub_toIcoDiv_zsmul, ← self_sub_toIcoDiv_zsmul, C.periodic.sub_zsmul_eq,
      C.periodic.sub_zsmul_eq, h]
  rw [← C.periodic_geodesicCurvature.sub_zsmul_eq (toIcoDiv hp 0 s),
    ← C.periodic_geodesicCurvature.sub_zsmul_eq (x := s') (toIcoDiv hp 0 s'),
    self_sub_toIcoDiv_zsmul, self_sub_toIcoDiv_zsmul, e]

/-- The acceleration of a curve of unit speed is perpendicular to its velocity. -/
theorem inner_deriv_deriv_deriv (s : ℝ) : ⟪deriv (deriv C) s, deriv C s⟫_ℝ = 0 := by
  have h1 := (C.hasDerivAt_deriv s).inner ℝ (C.hasDerivAt_deriv s)
  have h2 : (fun t => ⟪deriv C t, deriv C t⟫_ℝ) = fun _ => (1 : ℝ) := funext fun t => by
    rw [real_inner_self_eq_norm_sq, C.norm_deriv, one_pow]
  rw [h2] at h1
  have h3 := h1.unique (hasDerivAt_const s (1 : ℝ))
  rw [real_inner_comm (deriv (deriv C) s) (deriv C s)] at h3
  linarith

/-- The tangent spaces of the surface at the points of a curve are planes. -/
theorem finrank_tangentSpace (s : ℝ) : Module.finrank ℝ (tangentSpace S (C s)) = 2 :=
  C.isEmbeddedSurface.finrank_tangentSpace (C.mem s)

/-- The covariant derivative `∇_T T` of a curve is the geodesic curvature times the normal
field: it has no component along the curve. -/
theorem acceleration_eq_smul_normal (s : ℝ) :
    C.acceleration s = C.geodesicCurvature s • C.normal s := by
  have h := C.finrank_tangentSpace s
  have hT : deriv C s ∈ tangentSpace S (C s) := C.deriv_mem_tangentSpace s
  have hN : C.normal s ∈ tangentSpace S (C s) := C.normal_mem s
  have ha : C.acceleration s ∈ tangentSpace S (C s) :=
    Submodule.starProjection_apply_mem _ _
  have haT : ⟪C.acceleration s, deriv C s⟫_ℝ = 0 := by
    have h1 := Submodule.starProjection_inner_eq_zero (deriv (deriv C) s) (deriv C s) hT
    rw [inner_sub_left, sub_eq_zero, C.inner_deriv_deriv_deriv] at h1
    exact h1.symm
  have hon : Orthonormal ℝ ![deriv C s, C.normal s] := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j
    · simp [C.norm_deriv]
    · simpa using C.inner_deriv_normal s
    · simpa [real_inner_comm] using C.inner_deriv_normal s
    · simp [C.norm_normal]
  have hspan : Submodule.span ℝ (Set.range ![deriv C s, C.normal s]) = tangentSpace S (C s) := by
    refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 ?_) ?_
    · rintro x ⟨i, rfl⟩
      fin_cases i
      · exact hT
      · exact hN
    · rw [finrank_span_eq_card hon.linearIndependent, h, Fintype.card_fin]
  have ha' : C.acceleration s ∈ Submodule.span ℝ {deriv C s, C.normal s} := by
    have h2 : Set.range ![deriv C s, C.normal s] = {deriv C s, C.normal s} := by
      simp [Matrix.range_cons, Set.pair_comm]
    rw [← h2, hspan]
    exact ha
  obtain ⟨x, y, hxy⟩ := Submodule.mem_span_pair.1 ha'
  have hx : x = 0 := by
    rw [← hxy, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, C.norm_deriv, real_inner_comm, C.inner_deriv_normal] at haT
    linarith
  have hy : C.geodesicCurvature s = y := by
    rw [geodesicCurvature, ← hxy, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, C.norm_normal, C.inner_deriv_normal]
    ring
  rw [hy, ← hxy, hx, zero_smul, zero_add]

/-- At each point of a curve, two co-orientations of the curve agree up to sign. -/
theorem normal_eq_or_eq_neg_at {C C' : CoorientedCurve S} (h : (C' : ℝ → _) = C) (s : ℝ) :
    C'.normal s = C.normal s ∨ C'.normal s = -C.normal s := by
  have hfin := C.finrank_tangentSpace s
  have hT : deriv C s ∈ tangentSpace S (C s) := C.deriv_mem_tangentSpace s
  have hN : C.normal s ∈ tangentSpace S (C s) := C.normal_mem s
  have hN' : C'.normal s ∈ tangentSpace S (C s) := by
    have h1 := C'.normal_mem s
    rw [h] at h1
    exact h1
  have hTN' : ⟪deriv C s, C'.normal s⟫_ℝ = 0 := by
    have h1 := C'.inner_deriv_normal s
    rw [h] at h1
    exact h1
  have hon : Orthonormal ℝ ![deriv C s, C.normal s] := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j
    · simp [C.norm_deriv]
    · simpa using C.inner_deriv_normal s
    · simpa [real_inner_comm] using C.inner_deriv_normal s
    · simp [C.norm_normal]
  have hspan : Submodule.span ℝ (Set.range ![deriv C s, C.normal s]) = tangentSpace S (C s) := by
    refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 ?_) ?_
    · rintro x ⟨i, rfl⟩
      fin_cases i
      · exact hT
      · exact hN
    · rw [finrank_span_eq_card hon.linearIndependent, hfin, Fintype.card_fin]
  have hmem : C'.normal s ∈ Submodule.span ℝ {deriv C s, C.normal s} := by
    have h2 : Set.range ![deriv C s, C.normal s] = {deriv C s, C.normal s} := by
      simp [Matrix.range_cons, Set.pair_comm]
    rw [← h2, hspan]
    exact hN'
  obtain ⟨x, y, hxy⟩ := Submodule.mem_span_pair.1 hmem
  have hx : x = 0 := by
    rw [← hxy, inner_add_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, C.norm_deriv, C.inner_deriv_normal] at hTN'
    linarith
  rw [hx, zero_smul, zero_add] at hxy
  have hy : |y| = 1 := by
    have h1 := C'.norm_normal s
    rw [← hxy, norm_smul, C.norm_normal, mul_one, Real.norm_eq_abs] at h1
    exact h1
  rcases eq_or_eq_neg_of_abs_eq hy with h1 | h1
  · left
    rw [← hxy, h1, one_smul]
  · right
    rw [← hxy, h1, neg_one_smul]

/-- A closed curve in a surface has only two co-orientations: two co-orientations of one curve
are equal or opposite. -/
theorem normal_eq_or_eq_neg {C C' : CoorientedCurve S} (h : (C' : ℝ → _) = C) :
    (∀ s, C'.normal s = C.normal s) ∨ ∀ s, C'.normal s = -C.normal s := by
  have hcont : Continuous fun s => ⟪C'.normal s, C.normal s⟫_ℝ :=
    C'.continuous_normal.inner C.continuous_normal
  have hval : ∀ s, (C'.normal s = C.normal s ∧ ⟪C'.normal s, C.normal s⟫_ℝ = 1) ∨
      (C'.normal s = -C.normal s ∧ ⟪C'.normal s, C.normal s⟫_ℝ = -1) := by
    intro s
    rcases normal_eq_or_eq_neg_at h s with h1 | h1
    · left
      exact ⟨h1, by rw [h1, real_inner_self_eq_norm_sq, C.norm_normal, one_pow]⟩
    · right
      exact ⟨h1, by rw [h1, inner_neg_left, real_inner_self_eq_norm_sq, C.norm_normal, one_pow]⟩
  by_contra hcon
  rw [not_or, not_forall, not_forall] at hcon
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hcon
  have ha' : ⟪C'.normal a, C.normal a⟫_ℝ = -1 := by
    rcases hval a with h1 | h1
    · exact absurd h1.1 ha
    · exact h1.2
  have hb' : ⟪C'.normal b, C.normal b⟫_ℝ = 1 := by
    rcases hval b with h1 | h1
    · exact h1.2
    · exact absurd h1.1 hb
  obtain ⟨c, hc⟩ := mem_range_of_exists_le_of_exists_ge (c := (0 : ℝ)) hcont
    ⟨a, by rw [ha']; norm_num⟩ ⟨b, by rw [hb']; norm_num⟩
  have hc' : ⟪C'.normal c, C.normal c⟫_ℝ = 0 := hc
  rcases hval c with h1 | h1
  · rw [h1.2] at hc'
    norm_num at hc'
  · rw [h1.2] at hc'
    norm_num at hc'

/-- The opposite normal field is a co-orientation of the same curve. -/
theorem exists_normal_eq_neg :
    ∃ C' : CoorientedCurve S, (C' : ℝ → _) = C ∧ ∀ s, C'.normal s = -C.normal s :=
  ⟨{  toFun := C
      normal := fun s => -C.normal s
      length := C.length
      isEmbeddedSurface := C.isEmbeddedSurface
      length_pos := C.length_pos
      contDiff := C.contDiff
      mem := C.mem
      norm_deriv := C.norm_deriv
      periodic := C.periodic
      injOn := C.injOn
      continuous_normal := C.continuous_normal.neg
      periodic_normal := fun s => by
        show -C.normal (s + C.length) = -C.normal s
        rw [C.periodic_normal s]
      norm_normal := fun s => by rw [norm_neg, C.norm_normal]
      normal_mem := fun s => Submodule.neg_mem _ (C.normal_mem s)
      inner_deriv_normal := fun s => by
        rw [inner_neg_right, neg_eq_zero]
        exact C.inner_deriv_normal s }, rfl, fun _ => rfl⟩

/-- The covariant derivative `∇_T T` in terms of the parametrization of the curve. -/
theorem acceleration_of_eq {f : ℝ → EuclideanSpace ℝ (Fin 3)} (hC : (C : ℝ → _) = f) (s : ℝ) :
    C.acceleration s =
      (Submodule.span ℝ (tangentConeAt ℝ S (f s))).starProjection (deriv (deriv f) s) := by
  subst hC
  rfl

/-- The other co-orientation of a curve changes the sign of the geodesic curvature. -/
theorem geodesicCurvature_eq_neg {C C' : CoorientedCurve S} (h : (C' : ℝ → _) = C)
    (hn : ∀ s, C'.normal s = -C.normal s) (s : ℝ) :
    C'.geodesicCurvature s = -C.geodesicCurvature s := by
  rw [geodesicCurvature_eq_inner, geodesicCurvature_eq_inner, h, hn, inner_neg_right]

/-- Another starting point of the arc-length parametrization shifts the parameter of the geodesic
curvature. -/
theorem geodesicCurvature_of_eq_comp_add {C C' : CoorientedCurve S} {a : ℝ}
    (h : ∀ s, C' s = C (s + a)) (hn : ∀ s, C'.normal s = C.normal (s + a)) (s : ℝ) :
    C'.geodesicCurvature s = C.geodesicCurvature (s + a) := by
  have h1 : (C' : ℝ → _) = fun s => C (s + a) := funext h
  have h2 : deriv C' = fun s => deriv C (s + a) := by
    rw [h1]
    exact funext fun s => deriv_comp_add_const C a s
  have h3 : deriv (deriv C') s = deriv (deriv C) (s + a) := by
    rw [h2]
    exact deriv_comp_add_const (deriv C) a s
  rw [geodesicCurvature_eq_inner, geodesicCurvature_eq_inner, h3, hn]

/-- The arc-length parametrization in the other direction gives the same geodesic curvature at
each point of the curve. -/
theorem geodesicCurvature_of_eq_comp_neg {C C' : CoorientedCurve S} (h : ∀ s, C' s = C (-s))
    (hn : ∀ s, C'.normal s = C.normal (-s)) (s : ℝ) :
    C'.geodesicCurvature s = C.geodesicCurvature (-s) := by
  have h1 : (C' : ℝ → _) = fun s => C (-s) := funext h
  have h2 : deriv C' = fun s => -deriv C (-s) := by
    rw [h1]
    exact funext fun s => deriv_comp_neg C s
  have h3 : deriv (deriv C') s = deriv (deriv C) (-s) := by
    rw [h2, deriv.fun_neg, deriv_comp_neg, neg_neg]
  rw [geodesicCurvature_eq_inner, geodesicCurvature_eq_inner, h3, hn]

/-- A closed curve is a compact set. -/
theorem isCompact_range : IsCompact (Set.range C) := by
  have h := C.periodic.image_Icc C.length_pos 0
  rw [zero_add] at h
  rw [← h]
  exact isCompact_Icc.image C.contDiff.continuous

/-- The parameter of the curve is arc length: the length of one period of the parametrization is
the length of the curve. -/
theorem integral_norm_deriv : ∫ s in (0 : ℝ)..C.length, ‖deriv C s‖ = C.length := by
  simp [C.norm_deriv]

/-- The velocity of a curve on a round sphere about the origin is perpendicular to its position
vector. -/
theorem inner_apply_deriv_of_norm_eq {r : ℝ} (h : ∀ s, ‖C s‖ = r) (s : ℝ) :
    ⟪C s, deriv C s⟫_ℝ = 0 := by
  have h1 := (C.hasDerivAt s).inner ℝ (C.hasDerivAt s)
  have h2 : (fun t => ⟪C t, C t⟫_ℝ) = fun _ => r ^ 2 := funext fun t => by
    rw [real_inner_self_eq_norm_sq, h]
  rw [h2] at h1
  have h3 := h1.unique (hasDerivAt_const s (r ^ 2))
  rw [real_inner_comm (C s) (deriv C s)] at h3
  linarith

/-- The acceleration of a curve of unit speed on a round sphere about the origin has component
`-1` along its position vector. -/
theorem inner_apply_deriv_deriv_of_norm_eq {r : ℝ} (h : ∀ s, ‖C s‖ = r) (s : ℝ) :
    ⟪C s, deriv (deriv C) s⟫_ℝ = -1 := by
  have h1 := (C.hasDerivAt s).inner ℝ (C.hasDerivAt_deriv s)
  have h2 : (fun t => ⟪C t, deriv C t⟫_ℝ) = fun _ => (0 : ℝ) :=
    funext (C.inner_apply_deriv_of_norm_eq h)
  rw [h2] at h1
  have h3 := h1.unique (hasDerivAt_const s (0 : ℝ))
  rw [real_inner_self_eq_norm_sq, C.norm_deriv] at h3
  linarith

/-- A curve at constant distance from the origin whose normal field is `c` times the position
vector has geodesic curvature `-c`. -/
theorem geodesicCurvature_of_normal_eq_smul {r c : ℝ} (h : ∀ s, ‖C s‖ = r)
    (hn : ∀ s, C.normal s = c • C s) (s : ℝ) : C.geodesicCurvature s = -c := by
  rw [C.geodesicCurvature_eq_inner, hn, real_inner_smul_right, real_inner_comm,
    C.inner_apply_deriv_deriv_of_norm_eq h]
  ring

end CoorientedCurve

/-- The tangent space of the plane `z = 0` at one of its points consists of the vectors with
vanishing third coordinate. -/
theorem mem_tangentSpace_plane_iff {p v : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ plane) :
    v ∈ tangentSpace plane p ↔ v 2 = 0 :=
  mem_span_tangentConeAt_plane_iff hp

/-- The tangent space of the plane `z = 0` at one of its points is a plane. -/
theorem finrank_tangentSpace_plane {p : EuclideanSpace ℝ (Fin 3)} (hp : p ∈ plane) :
    Module.finrank ℝ (tangentSpace plane p) = 2 :=
  finrank_span_tangentConeAt_plane hp

/-- The tangent space of the unit sphere at one of its points `p` consists of the vectors
perpendicular to `p`. -/
theorem mem_tangentSpace_sphere_iff {p v : EuclideanSpace ℝ (Fin 3)} (hp : ‖p‖ = 1) :
    v ∈ tangentSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) p ↔ ⟪p, v⟫_ℝ = 0 :=
  mem_span_tangentConeAt_sphere_iff hp

/-- The tangent space of the unit sphere at one of its points is a plane. -/
theorem finrank_tangentSpace_sphere {p : EuclideanSpace ℝ (Fin 3)} (hp : ‖p‖ = 1) :
    Module.finrank ℝ (tangentSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) p) = 2 :=
  finrank_span_tangentConeAt_sphere hp

/-- A co-oriented closed curve whose arc-length parametrization is that of the circle of radius
`r` has length `2 π r`: it goes once around the circle. -/
theorem CoorientedCurve.length_eq_of_eq_circle {S : Set (EuclideanSpace ℝ (Fin 3))} {r h : ℝ}
    (hr : 0 < r) (C : CoorientedCurve S) (hC : (C : ℝ → _) = circle r h) :
    C.length = 2 * Real.pi * r := by
  have hpi := Real.pi_pos
  have hL := C.length_pos
  have h0 : circle r h C.length = circle r h 0 := by
    have h1 := C.periodic 0
    rw [zero_add, hC] at h1
    exact h1
  obtain ⟨k, hk⟩ := (circle_eq_circle_zero_iff hr h C.length).1 h0
  have hP : 0 < 2 * Real.pi * r := by positivity
  have hk1 : 1 ≤ k := by
    by_contra hcon
    have h2 : (k : ℝ) ≤ 0 := by exact_mod_cast (by omega : k ≤ 0)
    nlinarith
  have hk2 : k ≤ 1 := by
    by_contra hcon
    have h2 : (2 : ℝ) ≤ k := by exact_mod_cast (by omega : 2 ≤ k)
    have h3 : 2 * Real.pi * r < C.length := by nlinarith
    have h4 : C (2 * Real.pi * r) = C 0 := by
      rw [hC]
      exact (circle_eq_circle_zero_iff hr h _).2 ⟨1, by rw [Int.cast_one, one_mul]⟩
    have h5 := C.injOn ⟨hP.le, h3⟩ ⟨le_refl 0, hL⟩ h4
    exact hP.ne' h5
  have hk' : k = 1 := le_antisymm hk2 hk1
  rw [hk, hk', Int.cast_one, one_mul]

/-- The geodesic curvature of a curve in the plane `z = 0`, co-oriented by the quarter turn of
its velocity to the left, is its signed curvature `x' y'' - y' x''`. -/
theorem geodesicCurvature_plane (C : CoorientedCurve plane)
    (hn : ∀ s, C.normal s = !₂[-(deriv C s) 1, (deriv C s) 0, 0]) (s : ℝ) :
    C.geodesicCurvature s =
      (deriv C s) 0 * (deriv (deriv C) s) 1 - (deriv C s) 1 * (deriv (deriv C) s) 0 := by
  rw [C.geodesicCurvature_eq_inner, hn]
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]
  simp
  ring

/-- The circle of radius `r` in the plane `z = 0`, with the normal field that points away from
its centre, is a co-oriented closed curve of length `2 π r`. -/
theorem exists_coorientedCurve_plane_circle {r : ℝ} (hr : 0 < r) :
    ∃ C : CoorientedCurve plane,
      C.length = 2 * Real.pi * r ∧ (C : ℝ → _) = circle r 0 ∧ C.normal = radialNormal r :=
  ⟨{  toFun := circle r 0
      normal := radialNormal r
      length := 2 * Real.pi * r
      isEmbeddedSurface := isEmbeddedSurface_plane
      length_pos := by positivity
      contDiff := contDiff_circle r 0
      mem := circle_mem_plane r
      norm_deriv := fun s => by
        rw [deriv_circle hr.ne']
        exact norm_circleVelocity r s
      periodic := periodic_circle hr.ne' 0
      injOn := injOn_circle hr 0
      continuous_normal := continuous_radialNormal r
      periodic_normal := periodic_radialNormal hr.ne'
      norm_normal := norm_radialNormal r
      normal_mem := fun s => Submodule.subset_span
        (mem_tangentConeAt_plane (circle_mem_plane r s) (by simp [radialNormal]))
      inner_deriv_normal := fun s => by
        rw [deriv_circle hr.ne']
        exact inner_circleVelocity_radialNormal r s }, rfl, rfl, rfl⟩

/-- The circle of radius `r` at height `h` on the unit sphere, with the normal field that points
to the north pole, is a co-oriented closed curve of length `2 π r`. -/
theorem exists_coorientedCurve_sphere_circle {r h : ℝ} (hr : 0 < r) (hrh : r ^ 2 + h ^ 2 = 1) :
    ∃ C : CoorientedCurve (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      C.length = 2 * Real.pi * r ∧ (C : ℝ → _) = circle r h ∧ C.normal = northNormal r h :=
  ⟨{  toFun := circle r h
      normal := northNormal r h
      length := 2 * Real.pi * r
      isEmbeddedSurface := isEmbeddedSurface_sphere
      length_pos := by positivity
      contDiff := contDiff_circle r h
      mem := circle_mem_sphere hrh
      norm_deriv := fun s => by
        rw [deriv_circle hr.ne']
        exact norm_circleVelocity r s
      periodic := periodic_circle hr.ne' h
      injOn := injOn_circle hr h
      continuous_normal := continuous_northNormal r h
      periodic_normal := periodic_northNormal hr.ne' h
      norm_normal := norm_northNormal hrh
      normal_mem := fun s => Submodule.subset_span (mem_tangentConeAt_sphere
        (by rw [norm_circle, hrh, Real.sqrt_one]) (norm_northNormal hrh s)
        (inner_circle_northNormal r h s))
      inner_deriv_normal := fun s => by
        rw [deriv_circle hr.ne']
        exact inner_circleVelocity_northNormal r h s }, rfl, rfl, rfl⟩

/-- The covariant derivative `∇_T T` of the circle of radius `r` at height `h` on the unit sphere
is `h / r` times the unit normal that points to the north pole. -/
theorem acceleration_sphere_circle {r h : ℝ} (hr : r ≠ 0) (hrh : r ^ 2 + h ^ 2 = 1)
    (C : CoorientedCurve (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (hC : (C : ℝ → _) = circle r h) (s : ℝ) :
    C.acceleration s = (h / r) • northNormal r h s := by
  rw [C.acceleration_of_eq hC, deriv_deriv_circle hr]
  exact starProjection_sphere_circleAcceleration hr hrh s

/-- The geodesic curvature of the circle of radius `r` at height `h` on the unit sphere, for the
normal field that points to the north pole, is `h / r`. -/
theorem geodesicCurvature_sphere_circle {r h : ℝ} (hr : r ≠ 0) (hrh : r ^ 2 + h ^ 2 = 1)
    (C : CoorientedCurve (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (hC : (C : ℝ → _) = circle r h) (hn : C.normal = northNormal r h) (s : ℝ) :
    C.geodesicCurvature s = h / r := by
  rw [CoorientedCurve.geodesicCurvature, acceleration_sphere_circle hr hrh C hC, hn,
    real_inner_smul_left, real_inner_self_eq_norm_sq, norm_northNormal hrh, one_pow, mul_one]

/-- A great circle of the unit sphere is a geodesic: its covariant derivative `∇_T T`
vanishes. -/
theorem acceleration_sphere_greatCircle
    (C : CoorientedCurve (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (hC : (C : ℝ → _) = circle 1 0) (s : ℝ) : C.acceleration s = 0 := by
  rw [acceleration_sphere_circle one_ne_zero (by norm_num) C hC, zero_div, zero_smul]

/-- The geodesic curvature of a great circle of the unit sphere vanishes, for both
co-orientations. -/
theorem geodesicCurvature_sphere_greatCircle
    (C : CoorientedCurve (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (hC : (C : ℝ → _) = circle 1 0) (s : ℝ) : C.geodesicCurvature s = 0 := by
  rw [CoorientedCurve.geodesicCurvature, acceleration_sphere_greatCircle C hC, inner_zero_left]

/-! ### The closed disk, a surface with boundary -/

/-- The tangent space of the closed unit disk of the plane `z = 0` at one of its points, a point
of the boundary circle or not, consists of the vectors with vanishing third coordinate. -/
theorem mem_tangentSpace_disk_iff {p v : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ {x : EuclideanSpace ℝ (Fin 3) | x 2 = 0 ∧ ‖x‖ ≤ 1}) :
    v ∈ tangentSpace {x : EuclideanSpace ℝ (Fin 3) | x 2 = 0 ∧ ‖x‖ ≤ 1} p ↔ v 2 = 0 := by
  rw [tangentSpace_eq_ker_of_boundary_equation contDiff_apply_two contDiff_one_sub_norm_sq
    (fderiv_apply_two_ne_zero p) (exists_fderiv_one_sub_norm_sq_ne_zero hp) isOpen_univ
    (Set.mem_univ p) disk_inter_univ hp, LinearMap.mem_ker, fderiv_apply_two]
  simp

/-- The closed unit disk of the plane `z = 0` is not a submanifold of the space: at a point of
its boundary circle a curve in a submanifold could leave the disk. -/
theorem not_isSubmanifold_disk :
    ¬ HigherBord.IsSubmanifold 2 {x : EuclideanSpace ℝ (Fin 3) | x 2 = 0 ∧ ‖x‖ ≤ 1} := by
  intro h
  have hnorm : ‖(!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  have he : (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)) ∈
      {x : EuclideanSpace ℝ (Fin 3) | x 2 = 0 ∧ ‖x‖ ≤ 1} := ⟨by simp, hnorm.le⟩
  obtain ⟨f, U, hf, hd, hU, heU, hS⟩ := isSubmanifold_iff_forall_equation.1 h _ he
  have hcone := tangentConeAt_eq_ker_of_equation hf hd hU heU hS he
  have hseg : segment ℝ (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3))
      (!₂[1, 0, 0] + -!₂[1, 0, 0]) ⊆ {x : EuclideanSpace ℝ (Fin 3) | x 2 = 0 ∧ ‖x‖ ≤ 1} := by
    rintro x ⟨a, b, ha, hb, hab, rfl⟩
    refine ⟨by simp, ?_⟩
    rw [add_neg_cancel, smul_zero, add_zero, norm_smul, hnorm, mul_one, Real.norm_eq_abs,
      abs_of_nonneg ha]
    linarith
  have h1 : -(!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)) ∈
      tangentConeAt ℝ {x : EuclideanSpace ℝ (Fin 3) | x 2 = 0 ∧ ‖x‖ ≤ 1} !₂[1, 0, 0] := by
    simpa using mem_tangentConeAt_of_segment_subset hseg
  rw [hcone] at h1
  have h2 : fderiv ℝ f !₂[1, 0, 0] !₂[1, 0, 0] = 0 := by simpa using h1
  have hF := isLocalEquation_of_equation hf hd hU heU hS
  have hv' : fderiv ℝ (fun x (_ : Fin 1) => f x) !₂[1, 0, 0] !₂[1, 0, 0] = 0 := by
    have h3 : HasFDerivAt (fun x (_ : Fin 1) => f x)
        (ContinuousLinearMap.pi fun _ : Fin 1 => fderiv ℝ f !₂[1, 0, 0]) !₂[1, 0, 0] :=
      hasFDerivAt_pi.2 fun _ => (hf.differentiable (by simp) _).hasFDerivAt
    rw [h3.fderiv]
    exact funext fun _ => h2
  obtain ⟨γ, hγ, hγ0, hγD⟩ := hF.exists_curve he hv'
  have hh : HasDerivAt (fun t => ‖γ t‖ ^ 2 - 1) (2 * ⟪γ 0, !₂[1, 0, 0]⟫_ℝ) 0 :=
    hγ.norm_sq.sub_const 1
  have hpos := eventually_pos_of_hasDerivAt hh (by rw [hγ0, hnorm]; norm_num)
    (by rw [hγ0, real_inner_self_eq_norm_sq, hnorm]; norm_num)
  have hD : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖γ t‖ ≤ 1 :=
    (hγD.mono fun t ht => ht.2).filter_mono nhdsWithin_le_nhds
  obtain ⟨t, ht1, ht2⟩ := (hpos.and hD).exists
  have h0 : 0 ≤ ‖γ t‖ := norm_nonneg _
  nlinarith

/-- The boundary circle of the closed unit disk of the plane `z = 0`, with the normal that
points into the disk, is a co-oriented closed curve of the disk, of length `2 π`. -/
theorem exists_coorientedCurve_disk_boundary :
    ∃ C : CoorientedCurve {x : EuclideanSpace ℝ (Fin 3) | x 2 = 0 ∧ ‖x‖ ≤ 1},
      C.length = 2 * Real.pi * 1 ∧ (C : ℝ → _) = circle 1 0 ∧
        C.normal = fun s => -radialNormal 1 s :=
  ⟨{  toFun := circle 1 0
      normal := fun s => -radialNormal 1 s
      length := 2 * Real.pi * 1
      isEmbeddedSurface := isEmbeddedSurface_disk
      length_pos := by positivity
      contDiff := contDiff_circle 1 0
      mem := fun s => ⟨circle_mem_plane 1 s, by rw [norm_circle]; norm_num⟩
      norm_deriv := fun s => by
        rw [deriv_circle one_ne_zero]
        exact norm_circleVelocity 1 s
      periodic := periodic_circle one_ne_zero 0
      injOn := injOn_circle one_pos 0
      continuous_normal := (continuous_radialNormal 1).neg
      periodic_normal := fun s => congrArg Neg.neg (periodic_radialNormal one_ne_zero s)
      norm_normal := fun s => by rw [norm_neg, norm_radialNormal]
      normal_mem := fun s =>
        (mem_tangentSpace_disk_iff ⟨circle_mem_plane 1 s, by rw [norm_circle]; norm_num⟩).2
          (by simp [radialNormal])
      inner_deriv_normal := fun s => by
        rw [deriv_circle one_ne_zero, inner_neg_right, inner_circleVelocity_radialNormal,
          neg_zero] }, rfl, rfl, rfl⟩

end EuclideanSurface
