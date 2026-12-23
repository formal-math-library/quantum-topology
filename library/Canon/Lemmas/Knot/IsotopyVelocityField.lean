/-
The velocity field of a smooth family of links of a manifold: a smooth vector field on the product
of the line of parameters and the manifold which is tangent to the tracks of the family.
-/
import Canon.Lemmas.Knot.Isotopy
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# The velocity field of a smooth family of links

Let `F` be a smooth family of links of a manifold `M` without boundary, with parameter `u : ℝ`,
which stays in an open set `U`.  The points `(u, F u i t)` of `ℝ × M` move, as `u` grows, with the
velocity `(1, ∂F/∂u)`.  This file extends that velocity to a smooth vector field on all of
`ℝ × M` whose first component is `1` and whose second component vanishes off `U`.  For compact
`M` the flow of such a field carries `F 0` to `F 1`
(`Knot.Link.exists_homeomorph_of_velocity_field`), which gives isotopy extension.

## Main definitions

* `IsotopyExtension.chartPush`: the vector field on a manifold which a chart carries to a map of
  the model vector space, and `IsotopyExtension.chartCore`, the part of the chart domain where
  it is used.
* `IsotopyExtension.velocity`: the velocity of a point of a family of links, in the parameter of
  the family.
* `IsotopyExtension.velocityConstraint`: the tangent vectors of `ℝ × M` at a point which a
  velocity field of the family may take there; a convex set.

## Main results

* `IsotopyExtension.exists_local_velocity`: in a normed space, the velocity of a moving immersed
  curve extends to a smooth map near each of its points (inverse function theorem in the two
  parameters).
* `IsotopyExtension.exists_local_section`: near every point of `ℝ × M` there is a smooth field
  satisfying the velocity constraint.
* `IsotopyExtension.exists_velocity_section`: the global field, by a partition of unity.
-/

open Set Function Topology
open scoped ContDiff Manifold

namespace IsotopyExtension

/-! ### The velocity of a moving curve in a normed space -/

section VectorSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- On an open set where `C` is smooth and the first component of `C p` is the first component
of `p`, the derivative of `C` keeps first components. -/
theorem fderiv_apply_fst_of_fst_eq {C : ℝ × ℝ → ℝ × E} {P : Set (ℝ × ℝ)} (hP : IsOpen P)
    (hC : ContDiffOn ℝ ∞ C P) (hfst : ∀ p ∈ P, (C p).1 = p.1) {p : ℝ × ℝ} (hp : p ∈ P)
    (v : ℝ × ℝ) : (fderiv ℝ C p v).1 = v.1 := by
  have hd : DifferentiableAt ℝ C p :=
    (hC.contDiffAt (hP.mem_nhds hp)).differentiableAt (by simp)
  have h1 : HasFDerivAt (fun q => (C q).1)
      ((ContinuousLinearMap.fst ℝ ℝ E).comp (fderiv ℝ C p)) p :=
    (ContinuousLinearMap.fst ℝ ℝ E).hasFDerivAt.comp p hd.hasFDerivAt
  have h2 : HasFDerivAt (fun q : ℝ × ℝ => (C q).1) (ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
    refine (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.congr_of_eventuallyEq ?_
    filter_upwards [hP.mem_nhds hp] with q hq using hfst q hq
  have h3 := h1.unique h2
  have h4 := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L v) h3
  simpa using h4

/-- **Local velocity field of a moving curve.**  Let `C (u, t) = (u, c u t)` be a smooth family
of curves in a normed space, read as a map into `ℝ × E` on an open set `P` of parameters, whose
velocity in `t` does not vanish at `p₀`.  Then near `p₀` the velocity in `u` of the family
extends to a smooth map `W` on an open set `O` of `ℝ × E`: `W (C p) = ∂C/∂u (p)`, and the first
component of `W` is `1`. -/
theorem exists_local_velocity {C : ℝ × ℝ → ℝ × E} {P : Set (ℝ × ℝ)} (hP : IsOpen P)
    (hC : ContDiffOn ℝ ∞ C P) (hfst : ∀ p ∈ P, (C p).1 = p.1) {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ P)
    (hne : fderiv ℝ C p₀ (0, 1) ≠ 0) :
    ∃ P' : Set (ℝ × ℝ), IsOpen P' ∧ p₀ ∈ P' ∧ P' ⊆ P ∧ ∃ O : Set (ℝ × E), IsOpen O ∧
      ∃ W : ℝ × E → ℝ × E, ContDiffOn ℝ ∞ W O ∧ (∀ z ∈ O, (W z).1 = 1) ∧
        ∀ p ∈ P', C p ∈ O ∧ W (C p) = fderiv ℝ C p (1, 0) := by
  -- a functional which does not vanish on the velocity in `t`
  have hb : (fderiv ℝ C p₀ (0, 1)).2 ≠ 0 := by
    intro h0
    apply hne
    refine Prod.ext ?_ h0
    simpa using fderiv_apply_fst_of_fst_eq hP hC hfst hp₀ (0, 1)
  obtain ⟨ℓ, -, hℓ⟩ := exists_dual_vector ℝ _ (norm_ne_zero_iff.mpr hb)
  have hℓb : ℓ (fderiv ℝ C p₀ (0, 1)).2 ≠ 0 := by
    rw [hℓ]
    exact_mod_cast (norm_pos_iff.2 hb).ne'
  -- the map `(u, t) ↦ (u, ℓ (c u t))` and its derivative
  set κ : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, ℓ (C p).2) with hκ
  have hCat : ∀ p ∈ P, ContDiffAt ℝ ∞ C p := fun p hp => hC.contDiffAt (hP.mem_nhds hp)
  have hκat : ∀ p ∈ P, ContDiffAt ℝ ∞ κ p := fun p hp =>
    contDiffAt_fst.prodMk (ℓ.contDiff.contDiffAt.comp p (contDiffAt_snd.comp p (hCat p hp)))
  -- the derivative of `κ` at a point where the functional sees the velocity, as an equivalence
  have hequiv : ∀ p ∈ P, ℓ (fderiv ℝ C p (0, 1)).2 ≠ 0 →
      ∃ f' : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ), HasFDerivAt κ (f' : ℝ × ℝ →L[ℝ] ℝ × ℝ) p := by
    intro p hp hβ
    set D := fderiv ℝ C p with hD
    set α := ℓ (D (1, 0)).2 with hα
    set β := ℓ (D (0, 1)).2 with hβ'
    have hd : HasFDerivAt C D p := ((hCat p hp).differentiableAt (by simp)).hasFDerivAt
    let f₁ : ℝ × ℝ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (ℓ.comp ((ContinuousLinearMap.snd ℝ ℝ E).comp D))
    have hf₁ : HasFDerivAt κ f₁ p :=
      hasFDerivAt_fst.prodMk (ℓ.hasFDerivAt.comp p (hasFDerivAt_snd.comp p hd))
    have hval : ∀ x y : ℝ, f₁ (x, y) = (x, α * x + β * y) := by
      intro x y
      have hxy : ((x, y) : ℝ × ℝ) = x • ((1, 0) : ℝ × ℝ) + y • ((0, 1) : ℝ × ℝ) := by
        ext <;> simp
      have h1 : D (x, y) = x • D (1, 0) + y • D (0, 1) := by
        rw [hxy, map_add, map_smul, map_smul]
      simp only [f₁, ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.coe_snd']
      rw [h1]
      simp only [Prod.snd_add, Prod.smul_snd, map_add, map_smul, smul_eq_mul]
      refine Prod.ext rfl ?_
      show x * ℓ (D (1, 0)).2 + y * ℓ (D (0, 1)).2 = α * x + β * y
      rw [hα, hβ']
      ring
    let f₂ : ℝ × ℝ →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (β⁻¹ • ContinuousLinearMap.snd ℝ ℝ ℝ - (β⁻¹ * α) • ContinuousLinearMap.fst ℝ ℝ ℝ)
    have hval₂ : ∀ x z : ℝ, f₂ (x, z) = (x, β⁻¹ * z - β⁻¹ * α * x) := by
      intro x z
      simp [f₂]
    refine ⟨ContinuousLinearEquiv.equivOfInverse f₁ f₂ ?_ ?_, hf₁⟩
    · rintro ⟨x, y⟩
      rw [hval, hval₂]
      refine Prod.ext rfl ?_
      simp only
      field_simp
      ring
    · rintro ⟨x, z⟩
      rw [hval₂, hval]
      refine Prod.ext rfl ?_
      simp only
      field_simp
      ring
  obtain ⟨f₀, hf₀⟩ := hequiv p₀ hp₀ hℓb
  set κ' := (hκat p₀ hp₀).toOpenPartialHomeomorph κ hf₀ (by simp) with hκ'
  have hκcoe : (κ' : ℝ × ℝ → ℝ × ℝ) = κ := rfl
  have hp₀s : p₀ ∈ κ'.source := (hκat p₀ hp₀).mem_toOpenPartialHomeomorph_source hf₀ (by simp)
  -- the good parameters
  have hcontD : ContinuousOn (fun p => ℓ (fderiv ℝ C p (0, 1)).2) P := by
    have h1 : ContinuousOn (fderiv ℝ C) P := hC.continuousOn_fderiv_of_isOpen hP (by simp)
    have h2 : ContinuousOn (fun p => fderiv ℝ C p (0, 1)) P :=
      h1.clm_apply continuousOn_const
    exact ℓ.continuous.comp_continuousOn (continuous_snd.comp_continuousOn h2)
  set P₁ : Set (ℝ × ℝ) := κ'.source ∩ (P ∩ (fun p => ℓ (fderiv ℝ C p (0, 1)).2) ⁻¹' {0}ᶜ)
    with hP₁
  have hP₁o : IsOpen P₁ :=
    κ'.open_source.inter (hcontD.isOpen_inter_preimage hP isOpen_compl_singleton)
  have hp₀P₁ : p₀ ∈ P₁ := ⟨hp₀s, hp₀, hℓb⟩
  set Q : Set (ℝ × ℝ) := κ'.target ∩ κ'.symm ⁻¹' P₁ with hQ
  have hQo : IsOpen Q := κ'.isOpen_inter_preimage_symm hP₁o
  have hQmem : ∀ p ∈ P₁, κ p ∈ Q := by
    intro p hp
    refine ⟨κ'.map_source hp.1, ?_⟩
    show κ'.symm (κ' p) ∈ P₁
    rw [κ'.left_inv hp.1]
    exact hp
  have hsymm : ContDiffOn ℝ ∞ κ'.symm Q := by
    intro q hq
    have hp : κ'.symm q ∈ P₁ := hq.2
    obtain ⟨f', hf'⟩ := hequiv _ hp.2.1 hp.2.2
    exact (κ'.contDiffAt_symm hq.1 hf' (hκat _ hp.2.1)).contDiffWithinAt
  set O : Set (ℝ × E) := (fun z : ℝ × E => (z.1, ℓ z.2)) ⁻¹' Q with hO
  have hOo : IsOpen O :=
    hQo.preimage (continuous_fst.prodMk (ℓ.continuous.comp continuous_snd))
  refine ⟨P₁, hP₁o, hp₀P₁, fun p hp => hp.2.1, O, hOo,
    fun z => fderiv ℝ C (κ'.symm (z.1, ℓ z.2)) (1, 0), ?_, ?_, ?_⟩
  · have h1 : ContDiffOn ℝ ∞ (fun z : ℝ × E => κ'.symm (z.1, ℓ z.2)) O :=
      hsymm.comp (contDiff_fst.prodMk (ℓ.contDiff.comp contDiff_snd)).contDiffOn fun z hz => hz
    have h2 : ContDiffOn ℝ ∞ (fderiv ℝ C) P := hC.fderiv_of_isOpen hP (by simp)
    have h3 : ContDiffOn ℝ ∞ (fun z : ℝ × E => fderiv ℝ C (κ'.symm (z.1, ℓ z.2))) O :=
      h2.comp h1 fun z hz => (show κ'.symm (z.1, ℓ z.2) ∈ P₁ from hz.2).2.1
    exact h3.clm_apply contDiffOn_const
  · intro z hz
    have hp : κ'.symm (z.1, ℓ z.2) ∈ P₁ := hz.2
    simpa using fderiv_apply_fst_of_fst_eq hP hC hfst hp.2.1 (1, 0)
  · intro p hp
    have h1 : ((C p).1, ℓ (C p).2) = κ p := by
      rw [hfst p hp.2.1]
    refine ⟨?_, ?_⟩
    · show ((C p).1, ℓ (C p).2) ∈ Q
      rw [h1]
      exact hQmem p hp
    · show fderiv ℝ C (κ'.symm ((C p).1, ℓ (C p).2)) (1, 0) = fderiv ℝ C p (1, 0)
      rw [h1]
      have : κ'.symm (κ p) = p := κ'.left_inv hp.1
      rw [this]

end VectorSpace

/-! ### Fields read in a chart -/

section Push

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ F H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold J ∞ N]

/-- The vector field on a manifold which the chart at `y₀` carries to the map `W` of the model
vector space: at `y` it is the image of `W (φ y)` under the differential of the inverse of the
chart `φ` at `φ y`.  It is meant for the points of the chart domain. -/
noncomputable def chartPush (J : ModelWithCorners ℝ F H) (y₀ : N) (W : F → F) (y : N) :
    TangentSpace J y :=
  mfderiv 𝓘(ℝ, F) J (extChartAt J y₀).symm (extChartAt J y₀ y) (W (extChartAt J y₀ y))

/-- The part of the chart domain at `y₀` which the chart sends to interior points of its
target. -/
def chartCore (J : ModelWithCorners ℝ F H) (y₀ : N) : Set N :=
  (extChartAt J y₀).source ∩ extChartAt J y₀ ⁻¹' interior (extChartAt J y₀).target

omit [IsManifold J ∞ N] in
/-- The core of a chart is open. -/
theorem isOpen_chartCore (y₀ : N) : IsOpen (chartCore J y₀) :=
  (continuousOn_extChartAt y₀).isOpen_inter_preimage (isOpen_extChartAt_source y₀) isOpen_interior

omit [IsManifold J ∞ N] in
/-- An interior point of a manifold is in the core of its own chart. -/
theorem mem_chartCore_self {y₀ : N} (h : J.IsInteriorPoint y₀) : y₀ ∈ chartCore J y₀ := by
  refine ⟨mem_extChartAt_source y₀, mem_interior_iff_mem_nhds.2 ?_⟩
  have h1 := extChartAt_target_mem_nhdsWithin (I := J) y₀
  have h2 := range_mem_nhds_isInteriorPoint h
  rwa [nhdsWithin_eq_nhds.2 h2] at h1

/-- The inverse of the chart is differentiable at the image of a point of the core. -/
theorem mdifferentiableAt_extChartAt_symm {y₀ y : N} (hy : y ∈ chartCore J y₀) :
    MDifferentiableAt 𝓘(ℝ, F) J (extChartAt J y₀).symm (extChartAt J y₀ y) := by
  have h1 : ContMDiffWithinAt 𝓘(ℝ, F) J ∞ (extChartAt J y₀).symm (extChartAt J y₀).target
      (extChartAt J y₀ y) := contMDiffOn_extChartAt_symm y₀ _ ((extChartAt J y₀).map_source hy.1)
  have h2 : ContMDiffAt 𝓘(ℝ, F) J ∞ (extChartAt J y₀).symm (extChartAt J y₀ y) :=
    h1.contMDiffAt (mem_interior_iff_mem_nhds.1 hy.2)
  exact h2.mdifferentiableAt (by simp)

/-- **Velocity of a curve, read in a chart.**  If a curve `β` in a manifold, continuous at `u`,
passes at time `u` through the core of the chart at `y₀`, and its image under the chart has
derivative `d` at `u`, then the velocity of `β` at `u` is the image of `d` under the differential
of the inverse chart. -/
theorem hasMFDerivAt_of_hasDerivAt_extChartAt {y₀ : N} {β : ℝ → N} {u : ℝ} {d : F}
    (hβ : ContinuousAt β u) (hu : β u ∈ chartCore J y₀)
    (hd : HasDerivAt (fun u' => extChartAt J y₀ (β u')) d u) :
    HasMFDerivAt 𝓘(ℝ, ℝ) J β u
      ((1 : ℝ →L[ℝ] ℝ).smulRight
        (mfderiv 𝓘(ℝ, F) J (extChartAt J y₀).symm (extChartAt J y₀ (β u)) d :
          TangentSpace J (β u))) := by
  set φ := extChartAt J y₀ with hφ
  have hev : β =ᶠ[𝓝 u] fun u' => φ.symm (φ (β u')) := by
    filter_upwards [hβ ((isOpen_extChartAt_source y₀).mem_nhds hu.1)] with u' hu'
    exact (φ.left_inv hu').symm
  have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, F) (fun u' => φ (β u')) u
      ((1 : ℝ →L[ℝ] ℝ).smulRight d) := hd.hasFDerivAt.hasMFDerivAt
  have h2 : HasMFDerivAt 𝓘(ℝ, F) J φ.symm (φ (β u)) (mfderiv 𝓘(ℝ, F) J φ.symm (φ (β u))) :=
    (mdifferentiableAt_extChartAt_symm hu).hasMFDerivAt
  have h3 := h2.comp u h1
  have h4 : HasMFDerivAt 𝓘(ℝ, ℝ) J (fun u' => φ.symm (φ (β u'))) u
      ((1 : ℝ →L[ℝ] ℝ).smulRight
        (mfderiv 𝓘(ℝ, F) J φ.symm (φ (β u)) d : TangentSpace J (φ.symm (φ (β u))))) := by
    refine h3.congr_mfderiv (ContinuousLinearMap.ext fun r => ?_)
    exact (mfderiv 𝓘(ℝ, F) J φ.symm (φ (β u))).map_smul ((1 : ℝ →L[ℝ] ℝ) r) d
  have h5 : φ.symm (φ (β u)) = β u := φ.left_inv hu.1
  have h6 := h4.congr_of_eventuallyEq hev
  rw [h5] at h6
  exact h6

/-- The field which a chart carries to a smooth map `W` is smooth, on the part of the chart
domain which the chart sends to interior points of its target where `W` is smooth. -/
theorem contMDiffOn_chartPush (y₀ : N) {O : Set F} {W : F → F}
    (hW : ContDiffOn ℝ ∞ W O) :
    ContMDiffOn J J.tangent ∞
      (fun y => (⟨y, chartPush J y₀ W y⟩ : TangentBundle J N))
      ((extChartAt J y₀).source ∩
        extChartAt J y₀ ⁻¹' (O ∩ interior (extChartAt J y₀).target)) := by
  set φ := extChartAt J y₀ with hφ
  have hT₀ : IsOpen (interior φ.target) := isOpen_interior
  have hT : ContMDiffOn 𝓘(ℝ, F).tangent J.tangent ∞
      (tangentMapWithin 𝓘(ℝ, F) J φ.symm (interior φ.target))
      (Bundle.TotalSpace.proj ⁻¹' interior φ.target) :=
    ((contMDiffOn_extChartAt_symm (n := ∞) y₀).mono interior_subset).contMDiffOn_tangentMapWithin
      (m := ∞) (by simp) hT₀.uniqueMDiffOn
  have hstd : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, F).tangent ∞
      (fun z => (⟨z, W z⟩ : TangentBundle 𝓘(ℝ, F) F)) O := fun z hz =>
    contMDiffWithinAt_vectorSpace_iff_contDiffWithinAt.2 (hW z hz)
  have hφs : ContMDiffOn J 𝓘(ℝ, F) ∞ φ φ.source := by
    rw [hφ, extChartAt_source]
    exact contMDiffOn_extChartAt
  have hcomp : ContMDiffOn J J.tangent ∞
      (fun y => tangentMapWithin 𝓘(ℝ, F) J φ.symm (interior φ.target)
        (⟨φ y, W (φ y)⟩ : TangentBundle 𝓘(ℝ, F) F))
      (φ.source ∩ φ ⁻¹' (O ∩ interior φ.target)) :=
    hT.comp (hstd.comp (hφs.mono inter_subset_left) fun y hy => hy.2.1) fun y hy => hy.2.2
  refine hcomp.congr fun y hy => ?_
  have h1 : φ.symm (φ y) = y := φ.left_inv hy.1
  have h2 : mfderivWithin 𝓘(ℝ, F) J φ.symm (interior φ.target) (φ y) =
      mfderiv 𝓘(ℝ, F) J φ.symm (φ y) := mfderivWithin_of_isOpen hT₀ hy.2.2
  have h3 : ∀ (y' : N) (v : F), y' = y →
      (⟨y, v⟩ : TangentBundle J N) = ⟨y', v⟩ := by
    rintro y' v rfl
    rfl
  rw [tangentMapWithin, h2]
  exact h3 _ _ h1

end Push

/-! ### Charts of the product with the line -/

section Product

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [IsManifold I ∞ M] in
/-- The chart of `ℝ × M` at `y₀` keeps the first coordinate. -/
theorem extChartAt_prod_real_apply (y₀ y : ℝ × M) :
    extChartAt (𝓘(ℝ, ℝ).prod I) y₀ y = (y.1, extChartAt I y₀.2 y.2) := by
  rw [extChartAt_prod]
  rfl

omit [IsManifold I ∞ M] in
/-- The inverse of the chart of `ℝ × M` at `y₀` keeps the first coordinate. -/
theorem extChartAt_prod_real_symm_apply (y₀ : ℝ × M) (z : ℝ × E) :
    (extChartAt (𝓘(ℝ, ℝ).prod I) y₀).symm z = (z.1, (extChartAt I y₀.2).symm z.2) := by
  rw [extChartAt_prod]
  rfl

/-- At a point of the core of the chart, the first component of the field which the chart of
`ℝ × M` carries to `W` is the first component of `W`. -/
theorem chartPush_fst {y₀ y : ℝ × M} (hy : y ∈ chartCore (𝓘(ℝ, ℝ).prod I) y₀)
    (W : ℝ × E → ℝ × E) :
    (chartPush (𝓘(ℝ, ℝ).prod I) y₀ W y : ℝ × E).1 =
      (W (extChartAt (𝓘(ℝ, ℝ).prod I) y₀ y)).1 := by
  set φ := extChartAt (𝓘(ℝ, ℝ).prod I) y₀ with hφ
  have h1 : HasMFDerivAt 𝓘(ℝ, ℝ × E) (𝓘(ℝ, ℝ).prod I) φ.symm (φ y)
      (mfderiv 𝓘(ℝ, ℝ × E) (𝓘(ℝ, ℝ).prod I) φ.symm (φ y)) :=
    (mdifferentiableAt_extChartAt_symm hy).hasMFDerivAt
  have h2 := (hasMFDerivAt_fst (I := 𝓘(ℝ, ℝ)) (I' := I) (φ.symm (φ y))).comp (φ y) h1
  have h3 : (Prod.fst ∘ φ.symm : ℝ × E → ℝ) = Prod.fst := by
    funext z
    simp only [Function.comp_apply, hφ, extChartAt_prod_real_symm_apply]
  rw [h3] at h2
  have h4 : HasMFDerivAt 𝓘(ℝ, ℝ × E) 𝓘(ℝ, ℝ) (Prod.fst : ℝ × E → ℝ) (φ y)
      (ContinuousLinearMap.fst ℝ ℝ E) :=
    (ContinuousLinearMap.fst ℝ ℝ E).hasFDerivAt.hasMFDerivAt
  have h5 := hasMFDerivAt_unique h2 h4
  have h6 := congrArg (fun L : ℝ × E →L[ℝ] ℝ => L (W (φ y))) h5
  exact h6

/-- At a point of the core of the chart, the field which the chart of `ℝ × M` carries to the
constant `(1, 0)` is `(1, 0)`: the velocity of the curves `u ↦ (u, m)`. -/
theorem chartPush_const {y₀ y : ℝ × M} (hy : y ∈ chartCore (𝓘(ℝ, ℝ).prod I) y₀) :
    (chartPush (𝓘(ℝ, ℝ).prod I) y₀ (fun _ => ((1 : ℝ), (0 : E))) y : ℝ × E) = (1, 0) := by
  have hd : HasDerivAt (fun u' : ℝ => extChartAt (𝓘(ℝ, ℝ).prod I) y₀ (u', y.2))
      ((1 : ℝ), (0 : E)) y.1 := by
    have h : (fun u' : ℝ => extChartAt (𝓘(ℝ, ℝ).prod I) y₀ (u', y.2)) =
        fun u' : ℝ => (u', extChartAt I y₀.2 y.2) := by
      funext u'
      rw [extChartAt_prod_real_apply]
    rw [h]
    exact (hasDerivAt_id y.1).prodMk (hasDerivAt_const y.1 _)
  have hβ : ContinuousAt (fun u' : ℝ => ((u', y.2) : ℝ × M)) y.1 :=
    (continuous_id.prodMk continuous_const).continuousAt
  have h1 := hasMFDerivAt_of_hasDerivAt_extChartAt (J := 𝓘(ℝ, ℝ).prod I) (y₀ := y₀)
    (β := fun u' : ℝ => ((u', y.2) : ℝ × M)) hβ hy hd
  have h2 : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod I) (fun u' : ℝ => ((u', y.2) : ℝ × M)) y.1
      ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] E)) :=
    (hasMFDerivAt_id y.1).prodMk (hasMFDerivAt_const y.2 y.1)
  have h3 := hasMFDerivAt_unique h1 h2
  have h4 := congrArg (fun L : ℝ →L[ℝ] ℝ × E => L 1) h3
  have h5 : ((1 : ℝ →L[ℝ] ℝ).smulRight
      (chartPush (𝓘(ℝ, ℝ).prod I) y₀ (fun _ => ((1 : ℝ), (0 : E))) y : ℝ × E)) (1 : ℝ) =
      ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] E)) 1 := h4
  simpa using h5

end Product

/-! ### The velocity field of a family of links -/

section Family

open Knot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ}

/-- The velocity, in the parameter of the family, of the point of parameter `t` on the `i`-th
component of a family of links, read in the model vector space. -/
noncomputable def velocity (F : ℝ → Link I M n) (i : Fin n) (t u : ℝ) : E :=
  mfderiv 𝓘(ℝ, ℝ) I (fun u' => F u' i t) u (1 : ℝ)

omit [IsManifold I ∞ M] in
/-- In a smooth family of links, the point of parameter `t` on the `i`-th component moves
smoothly. -/
theorem contMDiff_family_apply {F : ℝ → Link I M n} (hF : Link.IsSmoothFamily F) (i : Fin n)
    (t : ℝ) : ContMDiff 𝓘(ℝ, ℝ) I ∞ fun u' => F u' i t :=
  (hF i).comp (contMDiff_id.prodMk contMDiff_const)

omit [IsManifold I ∞ M] in
/-- In a smooth family of links the curve `u ↦ (u, F u i t)` of `ℝ × M` has the velocity
`(1, ∂F/∂u)`. -/
theorem hasMFDerivAt_trace {F : ℝ → Link I M n} (hF : Link.IsSmoothFamily F) (i : Fin n)
    (t u : ℝ) :
    HasMFDerivAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod I) (fun u' : ℝ => ((u', F u' i t) : ℝ × M)) u
      ((ContinuousLinearMap.id ℝ ℝ).prod (mfderiv 𝓘(ℝ, ℝ) I (fun u' => F u' i t) u)) :=
  (hasMFDerivAt_id u).prodMk
    ((contMDiff_family_apply hF i t).mdifferentiableAt (by simp)).hasMFDerivAt

/-- At a point of a moving curve which lies in the core of the chart, the field which the chart
of `ℝ × M` carries to `W` is the velocity of the curve, if `W` is the velocity of the curve read
in the chart. -/
theorem chartPush_trace {F : ℝ → Link I M n} (hF : Link.IsSmoothFamily F) {y₀ : ℝ × M}
    {i : Fin n} {t u : ℝ} (hu : (u, F u i t) ∈ chartCore (𝓘(ℝ, ℝ).prod I) y₀)
    {W : ℝ × E → ℝ × E} {d : ℝ × E}
    (hd : HasDerivAt (fun u' => extChartAt (𝓘(ℝ, ℝ).prod I) y₀ (u', F u' i t)) d u)
    (hW : W (extChartAt (𝓘(ℝ, ℝ).prod I) y₀ (u, F u i t)) = d) :
    (chartPush (𝓘(ℝ, ℝ).prod I) y₀ W (u, F u i t) : ℝ × E) = (1, velocity F i t u) := by
  have hβ : ContinuousAt (fun u' : ℝ => ((u', F u' i t) : ℝ × M)) u :=
    (continuous_id.prodMk (contMDiff_family_apply hF i t).continuous).continuousAt
  have h1 := hasMFDerivAt_of_hasDerivAt_extChartAt (J := 𝓘(ℝ, ℝ).prod I) (y₀ := y₀)
    (β := fun u' : ℝ => ((u', F u' i t) : ℝ × M)) hβ hu hd
  have h3 := hasMFDerivAt_unique h1 (hasMFDerivAt_trace hF i t u)
  have h4 := congrArg (fun L : ℝ →L[ℝ] ℝ × E => L 1) h3
  have h5 : ((1 : ℝ →L[ℝ] ℝ).smulRight
      (mfderiv 𝓘(ℝ, ℝ × E) (𝓘(ℝ, ℝ).prod I) (extChartAt (𝓘(ℝ, ℝ).prod I) y₀).symm
        (extChartAt (𝓘(ℝ, ℝ).prod I) y₀ (u, F u i t)) d : ℝ × E)) (1 : ℝ) =
      ((ContinuousLinearMap.id ℝ ℝ).prod
        (mfderiv 𝓘(ℝ, ℝ) I (fun u' => F u' i t) u : ℝ →L[ℝ] E)) 1 := h4
  have h6 : (chartPush (𝓘(ℝ, ℝ).prod I) y₀ W (u, F u i t) : ℝ × E) =
      (mfderiv 𝓘(ℝ, ℝ × E) (𝓘(ℝ, ℝ).prod I) (extChartAt (𝓘(ℝ, ℝ).prod I) y₀).symm
        (extChartAt (𝓘(ℝ, ℝ).prod I) y₀ (u, F u i t)) d : ℝ × E) := by
    unfold chartPush
    rw [hW]
  have key : ∀ (v : ℝ × E) (A : ℝ →L[ℝ] ℝ × E),
      ((1 : ℝ →L[ℝ] ℝ).smulRight v) 1 = A 1 → v = A 1 := by
    intro v A h
    simpa using h
  rw [h6, key _ _ h5]
  rfl

omit [IsManifold I ∞ M] in
/-- A component of a link takes the same value at a parameter and at its representative in a
given interval of length `2π`. -/
theorem apply_toIcoMod (L : Link I M n) (i : Fin n) (a t : ℝ) :
    L i (toIcoMod Real.two_pi_pos a t) = L i t := by
  rw [← self_sub_toIcoDiv_zsmul]
  exact (L.periodic i).sub_zsmul_eq _

omit [IsManifold I ∞ M] in
/-- The velocity of the family at a parameter and at its representative in a given interval of
length `2π` are the same. -/
theorem velocity_toIcoMod (F : ℝ → Link I M n) (i : Fin n) (a t u : ℝ) :
    velocity F i (toIcoMod Real.two_pi_pos a t) u = velocity F i t u := by
  have h : (fun u' => F u' i (toIcoMod Real.two_pi_pos a t)) = fun u' => F u' i t :=
    funext fun u' => apply_toIcoMod (F u') i a t
  have key : ∀ f g : ℝ → M, f = g →
      (mfderiv 𝓘(ℝ, ℝ) I f u (1 : ℝ) : E) = (mfderiv 𝓘(ℝ, ℝ) I g u (1 : ℝ) : E) := by
    rintro f g rfl
    rfl
  exact key _ _ h

/-- The constraint on a tangent vector `w` of `ℝ × M` at `y = (u, m)`: its first component is
`1`; if `m` is the point of parameter `t` on the `i`-th component of `F u`, its second component
is the velocity of that point; and its second component vanishes if `m` is not in `U`. -/
def velocityConstraint (F : ℝ → Link I M n) (U : Set M) (y : ℝ × M) :
    Set (TangentSpace (𝓘(ℝ, ℝ).prod I) y) :=
  {w | (w : ℝ × E).1 = 1 ∧ (∀ i t, y.2 = F y.1 i t → (w : ℝ × E).2 = velocity F i t y.1) ∧
    (y.2 ∉ U → (w : ℝ × E).2 = 0)}

omit [IsManifold I ∞ M] in
/-- The velocity constraint at a point is a convex set of tangent vectors. -/
theorem convex_velocityConstraint (F : ℝ → Link I M n) (U : Set M) (y : ℝ × M) :
    Convex ℝ (velocityConstraint F U y) := by
  rintro w₁ ⟨h₁, h₁', h₁''⟩ w₂ ⟨h₂, h₂', h₂''⟩ a b ha hb hab
  refine ⟨?_, fun i t hit => ?_, fun hy => ?_⟩
  · show a * (w₁ : ℝ × E).1 + b * (w₂ : ℝ × E).1 = 1
    rw [h₁, h₂, mul_one, mul_one, hab]
  · show a • (w₁ : ℝ × E).2 + b • (w₂ : ℝ × E).2 = _
    rw [h₁' i t hit, h₂' i t hit, ← add_smul, hab, one_smul]
  · show a • (w₁ : ℝ × E).2 + b • (w₂ : ℝ × E).2 = 0
    rw [h₁'' hy, h₂'' hy, smul_zero, smul_zero, add_zero]

omit [IsManifold I ∞ M] in
/-- For a smooth family of links, the map `(u, t) ↦ (u, F u i t)` into `ℝ × M` is continuous. -/
theorem continuous_trace {F : ℝ → Link I M n} (hF : Link.IsSmoothFamily F) (i : Fin n) :
    Continuous fun p : ℝ × ℝ => ((p.1, F p.1 i p.2) : ℝ × M) :=
  continuous_fst.prodMk (hF i).continuous

/-- **Local velocity fields.**  Let `M` be a Hausdorff manifold without boundary.  Near every
point of `ℝ × M` there is a smooth vector field which satisfies the velocity constraint of a
smooth family of links of `M` that stays in the open set `U`. -/
theorem exists_local_section [T2Space M] [BoundarylessManifold I M] {F : ℝ → Link I M n}
    (hF : Link.IsSmoothFamily F) {U : Set M} (hU : IsOpen U) (hFU : ∀ u i t, F u i t ∈ U)
    (y₀ : ℝ × M) :
    ∃ 𝒲 ∈ 𝓝 y₀, ∃ s : (y : ℝ × M) → TangentSpace (𝓘(ℝ, ℝ).prod I) y,
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I).tangent ∞
        (fun y => (⟨y, s y⟩ : TangentBundle (𝓘(ℝ, ℝ).prod I) (ℝ × M))) 𝒲 ∧
      ∀ y ∈ 𝒲, s y ∈ velocityConstraint F U y := by
  classical
  have hint : (𝓘(ℝ, ℝ).prod I).IsInteriorPoint y₀ := BoundarylessManifold.isInteriorPoint
  have hcore : y₀ ∈ chartCore (𝓘(ℝ, ℝ).prod I) y₀ := mem_chartCore_self hint
  have hcoreo : IsOpen (chartCore (𝓘(ℝ, ℝ).prod I) y₀) := isOpen_chartCore y₀
  have hband : IsOpen {y : ℝ × M | |y.1 - y₀.1| < 1} :=
    isOpen_lt (continuous_abs.comp (continuous_fst.sub continuous_const)) continuous_const
  have hy₀band : y₀ ∈ {y : ℝ × M | |y.1 - y₀.1| < 1} := by simp
  by_cases hTr : ∃ i t, y₀.2 = F y₀.1 i t
  · -- a point of a moving curve
    obtain ⟨i₀, t₀, h0⟩ := hTr
    set u₀ := y₀.1 with hu₀
    have hy₀ : ((u₀, F u₀ i₀ t₀) : ℝ × M) = y₀ := Prod.ext rfl h0.symm
    set P : Set (ℝ × ℝ) :=
      (fun p : ℝ × ℝ => ((p.1, F p.1 i₀ p.2) : ℝ × M)) ⁻¹' chartCore (𝓘(ℝ, ℝ).prod I) y₀
      with hP
    have hPo : IsOpen P := hcoreo.preimage (continuous_trace hF i₀)
    have hp₀ : (u₀, t₀) ∈ P := by
      show ((u₀, F u₀ i₀ t₀) : ℝ × M) ∈ chartCore (𝓘(ℝ, ℝ).prod I) y₀
      rw [hy₀]
      exact hcore
    set C : ℝ × ℝ → ℝ × E :=
      fun p => extChartAt (𝓘(ℝ, ℝ).prod I) y₀ (p.1, F p.1 i₀ p.2) with hCdef
    have hC : ContDiffOn ℝ ∞ C P := by
      have h1 : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ × E) ∞ (extChartAt (𝓘(ℝ, ℝ).prod I) y₀)
          (chartAt (ModelProd ℝ H) y₀).source := contMDiffOn_extChartAt
      have h2 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod I) ∞
          (fun p : ℝ × ℝ => ((p.1, F p.1 i₀ p.2) : ℝ × M)) := contMDiff_fst.prodMk (hF i₀)
      have h3 : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × E) ∞ C P :=
        h1.comp h2.contMDiffOn fun p hp => by
          have := hp.1
          rwa [extChartAt_source] at this
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h3
      exact contMDiffOn_iff_contDiffOn.1 h3
    have hfst : ∀ p ∈ P, (C p).1 = p.1 := fun p _ => by
      simp only [hCdef, extChartAt_prod_real_apply]
    have hCd : ∀ p ∈ P, HasFDerivAt C (fderiv ℝ C p) p := fun p hp =>
      ((hC.contDiffAt (hPo.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
    have hne : fderiv ℝ C (u₀, t₀) (0, 1) ≠ 0 := by
      intro h0'
      have hd : HasDerivAt (fun t => extChartAt (𝓘(ℝ, ℝ).prod I) y₀ (u₀, F u₀ i₀ t))
          (fderiv ℝ C (u₀, t₀) (0, 1)) t₀ :=
        (hCd _ hp₀).comp_hasDerivAt t₀ ((hasDerivAt_const t₀ u₀).prodMk (hasDerivAt_id t₀))
      rw [h0'] at hd
      have hβ : ContinuousAt (fun t : ℝ => ((u₀, F u₀ i₀ t) : ℝ × M)) t₀ :=
        (continuous_const.prodMk ((F u₀).contMDiff i₀).continuous).continuousAt
      have h1 := hasMFDerivAt_of_hasDerivAt_extChartAt (J := 𝓘(ℝ, ℝ).prod I) (y₀ := y₀)
        (β := fun t : ℝ => ((u₀, F u₀ i₀ t) : ℝ × M)) hβ hp₀ hd
      have h2 : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod I)
          (fun t : ℝ => ((u₀, F u₀ i₀ t) : ℝ × M)) t₀
          ((0 : ℝ →L[ℝ] ℝ).prod (mfderiv 𝓘(ℝ, ℝ) I (F u₀ i₀) t₀)) :=
        (hasMFDerivAt_const u₀ t₀).prodMk
          (((F u₀).contMDiff i₀).mdifferentiableAt (by simp)).hasMFDerivAt
      have h3 := hasMFDerivAt_unique h2 h1
      apply (F u₀).mfderiv_ne_zero i₀ t₀
      have h4 : ∀ r : ℝ, ((0 : ℝ →L[ℝ] ℝ).prod
          (mfderiv 𝓘(ℝ, ℝ) I (F u₀ i₀) t₀ : ℝ →L[ℝ] E)) r = (0 : ℝ × E) := by
        intro r
        have h5 := congrArg (fun L : ℝ →L[ℝ] ℝ × E => L r) h3
        have h6 : ∀ (A : ℝ × E →L[ℝ] ℝ × E), ((1 : ℝ →L[ℝ] ℝ).smulRight (A 0)) r = 0 := by
          intro A
          simp
        exact h5.trans (h6 _)
      refine ContinuousLinearMap.ext fun r => ?_
      exact congrArg Prod.snd (h4 r)
    obtain ⟨P', hP'o, hp₀P', hP'P, O, hOo, W, hW, hW1, hWC⟩ :=
      exists_local_velocity hPo hC hfst hp₀ hne
    -- the parameters whose points have to be kept away
    set box : Set (ℝ × ℝ) := Icc (u₀ - 1) (u₀ + 1) ×ˢ Icc (t₀ - Real.pi) (t₀ + Real.pi) with hbox
    have hboxc : IsCompact box := isCompact_Icc.prod isCompact_Icc
    set B : Fin n → Set (ℝ × ℝ) := fun i => if i = i₀ then box \ P' else box with hB
    have hBc : ∀ i, IsCompact (B i) := fun i => by
      by_cases hi : i = i₀
      · simp only [hB, if_pos hi]
        exact hboxc.diff hP'o
      · simp only [hB, if_neg hi]
        exact hboxc
    set K₀ : Set (ℝ × M) := ⋃ i, (fun p : ℝ × ℝ => ((p.1, F p.1 i p.2) : ℝ × M)) '' B i with hK₀
    have hK₀c : IsCompact K₀ := isCompact_iUnion fun i => (hBc i).image (continuous_trace hF i)
    have hy₀K : y₀ ∉ K₀ := by
      intro h
      obtain ⟨i, hi⟩ := mem_iUnion.1 h
      obtain ⟨p, hpB, hp⟩ := hi
      have hu : p.1 = u₀ := congrArg Prod.fst hp
      have hm : F p.1 i p.2 = y₀.2 := congrArg Prod.snd hp
      rw [hu, h0] at hm
      obtain ⟨rfl, k, hk⟩ := (F u₀).injective hm
      simp only [hB, if_true] at hpB
      have hpbox := hpB.1
      have ht1 : t₀ - Real.pi ≤ p.2 := hpbox.2.1
      have ht2 : p.2 ≤ t₀ + Real.pi := hpbox.2.2
      have hpi := Real.pi_pos
      have hk0 : k = 0 := by
        by_contra hne'
        rcases lt_or_gt_of_ne hne' with hlt | hgt
        · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
          nlinarith
        · have : (1 : ℝ) ≤ k := by exact_mod_cast Int.add_one_le_of_lt hgt
          nlinarith
      rw [hk0] at hk
      have hp2 : p.2 = t₀ := by simpa [sub_eq_zero] using hk
      exact hpB.2 (by rw [show p = (u₀, t₀) from Prod.ext hu hp2]; exact hp₀P')
    have hUo : IsOpen {y : ℝ × M | y.2 ∈ U} := hU.preimage continuous_snd
    have hOpre : IsOpen (chartCore (𝓘(ℝ, ℝ).prod I) y₀ ∩
        extChartAt (𝓘(ℝ, ℝ).prod I) y₀ ⁻¹' O) := by
      have h1 := (continuousOn_extChartAt (I := 𝓘(ℝ, ℝ).prod I) y₀).isOpen_inter_preimage
        (isOpen_extChartAt_source y₀)
        (hOo.inter (isOpen_interior (s := (extChartAt (𝓘(ℝ, ℝ).prod I) y₀).target)))
      convert h1 using 1
      ext y
      simp only [chartCore, mem_inter_iff, mem_preimage]
      tauto
    refine ⟨((chartCore (𝓘(ℝ, ℝ).prod I) y₀ ∩ extChartAt (𝓘(ℝ, ℝ).prod I) y₀ ⁻¹' O) ∩ K₀ᶜ) ∩
        ({y : ℝ × M | |y.1 - y₀.1| < 1} ∩ {y : ℝ × M | y.2 ∈ U}),
      ?_, chartPush (𝓘(ℝ, ℝ).prod I) y₀ W, ?_, ?_⟩
    · refine (((hOpre.inter hK₀c.isClosed.isOpen_compl).inter (hband.inter hUo)).mem_nhds ?_)
      refine ⟨⟨⟨hcore, ?_⟩, hy₀K⟩, hy₀band, ?_⟩
      · show extChartAt (𝓘(ℝ, ℝ).prod I) y₀ y₀ ∈ O
        have := (hWC _ hp₀P').1
        simp only [hCdef] at this
        rwa [hy₀] at this
      · show y₀.2 ∈ U
        rw [h0]
        exact hFU _ _ _
    · refine (contMDiffOn_chartPush y₀ hW).mono ?_
      rintro y ⟨⟨⟨hyc, hyO⟩, -⟩, -⟩
      exact ⟨hyc.1, hyO, hyc.2⟩
    · rintro y ⟨⟨⟨hyc, hyO⟩, hyK⟩, hyu, hyU⟩
      refine ⟨?_, fun i t hit => ?_, fun hy => absurd hyU hy⟩
      · rw [chartPush_fst hyc]
        exact hW1 _ hyO
      · set t' := toIcoMod Real.two_pi_pos (t₀ - Real.pi) t with ht'
        have ht'mem := toIcoMod_mem_Ico Real.two_pi_pos (t₀ - Real.pi) t
        have hyt' : ((y.1, F y.1 i t') : ℝ × M) = y :=
          Prod.ext rfl (by rw [ht', apply_toIcoMod]; exact hit.symm)
        have hpbox : (y.1, t') ∈ box := by
          have h1 : |y.1 - u₀| < 1 := hyu
          rw [abs_lt] at h1
          refine ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, ⟨ht'mem.1, ?_⟩⟩
          have := ht'mem.2
          linarith
        have hnotB : (y.1, t') ∉ B i := fun hB' =>
          hyK (mem_iUnion.2 ⟨i, (y.1, t'), hB', hyt'⟩)
        have hi : i = i₀ := by
          by_contra hi
          apply hnotB
          simp only [hB, if_neg hi]
          exact hpbox
        subst hi
        have hpP' : (y.1, t') ∈ P' := by
          by_contra hp
          apply hnotB
          simp only [hB, if_true]
          exact ⟨hpbox, hp⟩
        obtain ⟨-, hWp⟩ := hWC _ hpP'
        have hpP : (y.1, t') ∈ P := hP'P hpP'
        have hd0 : HasDerivAt (C ∘ fun u' : ℝ => (id u', t')) (fderiv ℝ C (y.1, t') (1, 0)) y.1 :=
          (hCd (y.1, t') hpP).comp_hasDerivAt y.1
            ((hasDerivAt_id y.1).prodMk (hasDerivAt_const y.1 t'))
        have hd : HasDerivAt (fun u' => extChartAt (𝓘(ℝ, ℝ).prod I) y₀ (u', F u' i t'))
            (fderiv ℝ C (y.1, t') (1, 0)) y.1 := hd0
        have h1 := chartPush_trace hF (y₀ := y₀) (i := i) (t := t') (u := y.1) (W := W)
          hpP hd hWp
        rw [hyt'] at h1
        rw [h1]
        exact velocity_toIcoMod F i (t₀ - Real.pi) t y.1
  · -- a point off the moving curves
    set K₀ : Set (ℝ × M) := ⋃ i, (fun p : ℝ × ℝ => ((p.1, F p.1 i p.2) : ℝ × M)) ''
      (Icc (y₀.1 - 1) (y₀.1 + 1) ×ˢ Icc (0 : ℝ) (2 * Real.pi)) with hK₀
    have hK₀c : IsCompact K₀ :=
      isCompact_iUnion fun i => (isCompact_Icc.prod isCompact_Icc).image (continuous_trace hF i)
    have hy₀K : y₀ ∉ K₀ := by
      intro h
      obtain ⟨i, hi⟩ := mem_iUnion.1 h
      obtain ⟨p, -, hp⟩ := hi
      exact hTr ⟨i, p.2, by rw [← hp]⟩
    refine ⟨(chartCore (𝓘(ℝ, ℝ).prod I) y₀ ∩ K₀ᶜ) ∩ {y : ℝ × M | |y.1 - y₀.1| < 1}, ?_,
      chartPush (𝓘(ℝ, ℝ).prod I) y₀ (fun _ => ((1 : ℝ), (0 : E))), ?_, ?_⟩
    · exact ((hcoreo.inter hK₀c.isClosed.isOpen_compl).inter hband).mem_nhds
        ⟨⟨hcore, hy₀K⟩, hy₀band⟩
    · refine (contMDiffOn_chartPush y₀ (O := univ) contDiffOn_const).mono ?_
      rintro y ⟨⟨hyc, -⟩, -⟩
      exact ⟨hyc.1, mem_univ _, hyc.2⟩
    · rintro y ⟨⟨hyc, hyK⟩, hyu⟩
      refine ⟨?_, fun i t hit => ?_, fun _ => ?_⟩
      · rw [chartPush_fst hyc]
      · exfalso
        apply hyK
        have ht'mem := toIcoMod_mem_Ico Real.two_pi_pos 0 t
        have h1 : |y.1 - y₀.1| < 1 := hyu
        rw [abs_lt] at h1
        refine mem_iUnion.2 ⟨i, (y.1, toIcoMod Real.two_pi_pos 0 t), ⟨⟨by linarith [h1.1],
          by linarith [h1.2]⟩, ⟨ht'mem.1, ?_⟩⟩, Prod.ext rfl ?_⟩
        · have := ht'mem.2
          simp only [zero_add] at this
          exact this.le
        · show F y.1 i (toIcoMod Real.two_pi_pos 0 t) = y.2
          rw [apply_toIcoMod]
          exact hit.symm
      · rw [chartPush_const hyc]

/-- **Velocity field of a smooth family of links.**  For a smooth family of links of a
finite-dimensional σ-compact Hausdorff manifold without boundary which stays in an open set `U`,
there is a smooth vector field on `ℝ × M` whose first component is `1`, whose second component at
the point `(u, F u i t)` is the velocity of that point of the family, and whose second component
vanishes off `U`. -/
theorem exists_velocity_section [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M]
    [FiniteDimensional ℝ E] {F : ℝ → Link I M n} (hF : Link.IsSmoothFamily F) {U : Set M}
    (hU : IsOpen U) (hFU : ∀ u i t, F u i t ∈ U) :
    ∃ s : (y : ℝ × M) → TangentSpace (𝓘(ℝ, ℝ).prod I) y,
      ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I).tangent ∞
        (fun y => (⟨y, s y⟩ : TangentBundle (𝓘(ℝ, ℝ).prod I) (ℝ × M))) ∧
      (∀ y, (s y : ℝ × E).1 = 1) ∧
      (∀ u i t, (s (u, F u i t) : ℝ × E).2 =
        mfderiv 𝓘(ℝ, ℝ) I (fun u' => F u' i t) u (1 : ℝ)) ∧
      ∀ u x, x ∉ U → (s (u, x) : ℝ × E).2 = 0 := by
  obtain ⟨s, hs⟩ := exists_contMDiffSection_forall_mem_convex_of_local (𝓘(ℝ, ℝ).prod I)
    (n := ⊤) (TangentSpace (𝓘(ℝ, ℝ).prod I) (M := ℝ × M)) (velocityConstraint F U)
    (convex_velocityConstraint F U) (exists_local_section hF hU hFU)
  refine ⟨fun y => s y, s.contMDiff, fun y => (hs y).1, fun u i t => ?_, fun u x hx => ?_⟩
  · exact (hs (u, F u i t)).2.1 i t rfl
  · exact (hs (u, x)).2.2 hx

end Family

end IsotopyExtension
