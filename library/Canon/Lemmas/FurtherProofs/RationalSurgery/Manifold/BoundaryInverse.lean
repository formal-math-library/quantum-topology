/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Manifold.CollaredDomain
import Canon.Lemmas.Manifold.DiffeomorphComp
import Canon.Lemmas.Manifold.HalfLine
import Canon.Lemmas.Manifold.HalfSpaceCurve
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.FurtherProofs.RationalSurgery.Manifold.BoundaryLevelSet
import Canon.Lemmas.FurtherProofs.RationalSurgery.Manifold.HalfSpaceLocalInverse

/-!
# The inverse function theorem at a boundary point

A smooth map between manifolds with boundary of the same dimension whose differential at a
boundary point is bijective has a smooth local inverse on the image of a neighbourhood of the
point (`Manifold.HalfSpace.exists_contMDiffOn_leftInverse`), but this image need not be a
neighbourhood of the image point: `(s, t) ↦ (s, t + s ^ 2)` maps the upper half-plane onto the
region above a parabola.  It is one as soon as the map sends the boundary points near the point
to boundary points, and then the map is a local diffeomorphism at the point.

In charts the map is defined on a half-space `{u | 0 ≤ ℓ u}`.  It agrees there with a map `ψ` of
the whole space which is strictly differentiable at the point and affine along a vector `e₀`
outside the half-space (`Manifold.HalfSpace.exists_hasStrictFDerivAt_eqOn`).  The derivative
carries `e₀` to a vector pointing strictly into the target half-space, so `ψ` maps the points
outside the source half-space to points outside the target half-space; and `ψ` is open near
the point.

## Main results

* `Manifold.HalfSpace.nhdsWithin_le_map_of_boundary`: the statement in a half-space.
* `Manifold.HalfSpace.nhds_le_map_of_isBoundaryPoint`: such a map is open at the boundary point.
* `Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv_of_boundary`: the inverse function theorem
  at a boundary point.
* `Manifold.isLocalDiffeomorphAt_halfLine_prod_of_bijective_mfderiv`: the same for a map of a
  product `[0, ∞) × P` with a curve `P` into a surface with boundary.
-/

open scoped Topology ContDiff Manifold
open Filter Set

namespace FurtherProofs.RationalSurgery.Manifold

open _root_.Manifold

namespace HalfSpace

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- **Openness at a boundary point of a half-space.**  Let `φ` be continuously differentiable
within the closed half-space `{u | 0 ≤ ℓ u}` at a point `u₀` of its boundary hyperplane, with
invertible derivative `A` there, and let `φ` map, near `u₀`, the half-space into a closed
half-space `{q | 0 ≤ ℓ' q}` of the target and the boundary hyperplane into the boundary
hyperplane.  Then `φ` maps the neighbourhoods of `u₀` in the half-space onto neighbourhoods of
`φ u₀` in the target half-space. -/
theorem nhdsWithin_le_map_of_boundary [CompleteSpace E] (ℓ : E →L[ℝ] ℝ) (ℓ' : F →L[ℝ] ℝ)
    {e₀ : E} (he₀ : ℓ e₀ = 1) {φ : E → F} {u₀ : E} (hu₀ : ℓ u₀ = 0)
    (hφ : ContDiffWithinAt ℝ 1 φ {u | 0 ≤ ℓ u} u₀) (A : E ≃L[ℝ] F)
    (hA : HasFDerivWithinAt φ (A : E →L[ℝ] F) {u | 0 ≤ ℓ u} u₀)
    (hmaps : ∀ᶠ u in 𝓝[{u | 0 ≤ ℓ u}] u₀, 0 ≤ ℓ' (φ u))
    (hbd : ∀ᶠ u in 𝓝[{u | 0 ≤ ℓ u}] u₀, ℓ u = 0 → ℓ' (φ u) = 0) (hℓ' : ℓ' ≠ 0) :
    𝓝[{q | 0 ≤ ℓ' q}] (φ u₀) ≤ map φ (𝓝[{u | 0 ≤ ℓ u}] u₀) := by
  set s : Set E := {u | 0 ≤ ℓ u} with hs
  have hu₀s : u₀ ∈ s := hu₀.ge
  have hq₀ : ℓ' (φ u₀) = 0 := hbd.self_of_nhdsWithin hu₀s hu₀
  -- the derivative carries the source half-space into the target half-space
  have hmin : IsLocalMinOn (fun u => ℓ' (φ u)) s u₀ := by
    filter_upwards [hmaps] with u hu
    rw [hq₀]
    exact hu
  have hder : HasFDerivWithinAt (fun u => ℓ' (φ u)) (ℓ'.comp (A : E →L[ℝ] F)) s u₀ :=
    ℓ'.hasFDerivAt.comp_hasFDerivWithinAt u₀ hA
  have hnonneg : ∀ w, 0 ≤ ℓ w → 0 ≤ ℓ' (A w) := by
    intro w hw
    have hcone : w ∈ posTangentConeAt s u₀ := by
      refine mem_posTangentConeAt_of_segment_subset ?_
      refine (convex_halfSpace_ge ℓ.toLinearMap.isLinear 0).segment_subset hu₀s ?_
      change 0 ≤ ℓ (u₀ + w)
      rw [map_add, hu₀, zero_add]
      exact hw
    exact hmin.hasFDerivWithinAt_nonneg hder hcone
  have hker : ∀ w, ℓ w = 0 → ℓ' (A w) = 0 := by
    intro w hw
    have h1 := hnonneg w hw.ge
    have h2 := hnonneg (-w) (by rw [map_neg, hw, neg_zero])
    rw [map_neg, map_neg] at h2
    linarith
  have hdecomp : ∀ w, ℓ' (A w) = ℓ w * ℓ' (A e₀) := by
    intro w
    have h1 := hker (w - ℓ w • e₀)
      (by rw [map_sub, map_smul, he₀, smul_eq_mul, mul_one, sub_self])
    rw [map_sub, map_sub, map_smul, map_smul, smul_eq_mul] at h1
    linarith
  have ha : 0 < ℓ' (A e₀) := by
    refine lt_of_le_of_ne (hnonneg e₀ (by rw [he₀]; exact zero_le_one)) fun h0 => hℓ' ?_
    ext q
    have h1 := hdecomp (A.symm q)
    rw [A.apply_symm_apply, ← h0, mul_zero] at h1
    simpa using h1
  -- the extension to the whole space, a local homeomorphism
  obtain ⟨ψ, hψ, hψφ, hψaff⟩ := exists_hasStrictFDerivAt_eqOn ℓ he₀ hu₀.ge hφ hA
  set Θ := hψ.toOpenPartialHomeomorph ψ with hΘ
  have hΘcoe : ⇑Θ = ψ := hψ.toOpenPartialHomeomorph_coe
  intro N hN
  rw [mem_map] at hN
  obtain ⟨G, hG, hGsub⟩ : ∃ G ∈ 𝓝 u₀, ∀ u ∈ G, 0 ≤ ℓ u →
      φ u ∈ N ∧ (ℓ u = 0 → ℓ' (φ u) = 0) := by
    have h : ∀ᶠ u in 𝓝[s] u₀, φ u ∈ N ∧ (ℓ u = 0 → ℓ' (φ u) = 0) := by
      filter_upwards [hN, hbd] with u h1 h2
      exact ⟨h1, h2⟩
    obtain ⟨G, hG, hGs⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 h
    exact ⟨G, hG, fun u hu hu0 => hGs ⟨hu, hu0⟩⟩
  -- the projection to the boundary hyperplane along `e₀`
  have hπc : Continuous fun u : E => u - ℓ u • e₀ := by fun_prop
  have hπu₀ : u₀ - ℓ u₀ • e₀ = u₀ := by rw [hu₀, zero_smul, sub_zero]
  obtain ⟨O, hOsub, hOo, hu₀O⟩ := mem_nhds_iff.1 (inter_mem
    (inter_mem (Θ.open_source.mem_nhds hψ.mem_toOpenPartialHomeomorph_source) hG)
    (hπc.continuousAt.preimage_mem_nhds (by rw [hπu₀]; exact hG)))
  refine mem_nhdsWithin.2 ⟨ψ '' O, ?_, ⟨u₀, hu₀O, hψφ u₀ hu₀.ge⟩, ?_⟩
  · rw [← hΘcoe]
    exact Θ.isOpen_image_of_subset_source hOo fun u hu => (hOsub hu).1.1
  · rintro _ ⟨⟨u, hu, rfl⟩, hq⟩
    obtain ⟨⟨-, huG⟩, hπG⟩ := hOsub hu
    by_cases hℓu : 0 ≤ ℓ u
    · rw [hψφ u hℓu]
      exact (hGsub u huG hℓu).1
    · exfalso
      have hv : ℓ (u - ℓ u • e₀) = 0 := by
        rw [map_sub, map_smul, he₀, smul_eq_mul, mul_one, sub_self]
      have h1 := hψaff (u - ℓ u • e₀) hv (-ℓ u) (by linarith [not_le.1 hℓu])
      have h2 : u - ℓ u • e₀ - (-ℓ u) • e₀ = u := by
        rw [neg_smul, sub_neg_eq_add, sub_add_cancel]
      rw [h2] at h1
      have h3 := (hGsub _ hπG hv.ge).2 hv
      have h4 : ℓ' (ψ u) = ℓ u * ℓ' (A e₀) := by
        rw [h1, map_sub, map_smul, h3, smul_eq_mul, ContinuousLinearEquiv.coe_coe]
        ring
      have h5 : 0 ≤ ℓ' (ψ u) := hq
      rw [h4] at h5
      linarith [mul_neg_of_neg_of_pos (not_le.1 hℓu) ha]

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace n) N]
  [IsManifold (𝓡∂ n) ∞ N]

/-- **Openness at a boundary point.**  A map between manifolds with boundary of the same
dimension which is continuously differentiable at a boundary point `x`, with bijective
differential there, and which maps the boundary points near `x` to boundary points, maps the
neighbourhoods of `x` onto neighbourhoods of the image point. -/
theorem nhds_le_map_of_isBoundaryPoint {f : M → N} {x : M}
    (hf : ContMDiffAt (𝓡∂ n) (𝓡∂ n) 1 f x)
    (hbij : Function.Bijective (mfderiv (𝓡∂ n) (𝓡∂ n) f x))
    (hx : (𝓡∂ n).IsBoundaryPoint x)
    (hbd : ∀ᶠ y in 𝓝 x, y ∈ (𝓡∂ n).boundary M → f y ∈ (𝓡∂ n).boundary N) :
    𝓝 (f x) ≤ map f (𝓝 x) := by
  set ℓ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin n) with hℓ
  set e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single (0 : Fin n) (1 : ℝ) with he₀
  have hℓe₀ : ℓ e₀ = 1 := by simp [hℓ, he₀]
  have hℓne : ℓ ≠ 0 := fun h => by
    rw [h] at hℓe₀
    exact zero_ne_one hℓe₀
  have hrange : Set.range (𝓡∂ n) = {u | 0 ≤ ℓ u} := range_modelWithCornersEuclideanHalfSpace n
  set e := extChartAt (𝓡∂ n) x with he
  set κ := extChartAt (𝓡∂ n) (f x) with hκ
  set φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    writtenInExtChartAt (𝓡∂ n) (𝓡∂ n) x f with hφ
  set u₀ : EuclideanSpace ℝ (Fin n) := e x with hu₀
  have hφapp : ∀ u, φ u = κ (f (e.symm u)) := fun u => rfl
  have hesymm : e.symm u₀ = x := extChartAt_to_inv x
  have hφu₀ : φ u₀ = κ (f x) := by rw [hφapp, hesymm]
  have hd : HasFDerivWithinAt φ (mfderiv (𝓡∂ n) (𝓡∂ n) f x) {u | 0 ≤ ℓ u} u₀ := by
    rw [← hrange]
    exact (hf.mdifferentiableAt (by simp)).hasMFDerivAt.2
  have hc : ContDiffWithinAt ℝ 1 φ {u | 0 ≤ ℓ u} u₀ := by
    rw [← hrange]
    exact (contMDiffAt_iff.1 hf).2
  obtain ⟨A, hA⟩ : ∃ A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n),
      (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) =
        mfderiv (𝓡∂ n) (𝓡∂ n) f x :=
    ⟨ContinuousLinearEquiv.ofBijective (mfderiv (𝓡∂ n) (𝓡∂ n) f x)
      (LinearMap.ker_eq_bot.2 hbij.1) (LinearMap.range_eq_top.2 hbij.2), by ext v; rfl⟩
  rw [← hA] at hd
  have hmaps : ∀ᶠ u in 𝓝[{u | 0 ≤ ℓ u}] u₀, 0 ≤ ℓ (φ u) := by
    refine Filter.Eventually.of_forall fun u => ?_
    have h : φ u ∈ Set.range (𝓡∂ n) := Set.mem_range_self _
    rw [hrange] at h
    exact h
  have hu₀0 : ℓ u₀ = 0 :=
    (isBoundaryPoint_iff_extChartAt_apply_zero (mem_chart_source _ x)).1 hx
  -- the points near `x` at which the hypotheses can be read in the charts
  have hgood : ∀ᶠ y in 𝓝 x, (y ∈ (𝓡∂ n).boundary M → f y ∈ (𝓡∂ n).boundary N) ∧
      f y ∈ (chartAt (EuclideanHalfSpace n) (f x)).source := by
    filter_upwards [hbd, hf.continuousAt.preimage_mem_nhds
      ((chartAt (EuclideanHalfSpace n) (f x)).open_source.mem_nhds (mem_chart_source _ (f x)))]
      with y h1 h2
    exact ⟨h1, h2⟩
  have hsymm : ∀ {G : Set M}, G ∈ 𝓝 x → e.symm ⁻¹' G ∈ 𝓝 u₀ := by
    intro G hG
    refine (continuousAt_extChartAt_symm x).preimage_mem_nhds ?_
    rw [extChartAt_to_inv]
    exact hG
  have htarget : (𝓡∂ n).symm ⁻¹' (chartAt (EuclideanHalfSpace n) x).target ∈ 𝓝 u₀ := by
    refine ((chartAt (EuclideanHalfSpace n) x).open_target.preimage
      (𝓡∂ n).continuous_symm).mem_nhds ?_
    have h := mem_extChartAt_target (I := 𝓡∂ n) x
    rw [extChartAt_target] at h
    exact h.1
  have hmem : ∀ u, u ∈ (𝓡∂ n).symm ⁻¹' (chartAt (EuclideanHalfSpace n) x).target → 0 ≤ ℓ u →
      u ∈ e.target := by
    intro u hu hu0
    rw [he, extChartAt_target]
    exact ⟨hu, by rw [hrange]; exact hu0⟩
  -- boundary points go to boundary points, in the charts
  have hbd' : ∀ᶠ u in 𝓝[{u | 0 ≤ ℓ u}] u₀, ℓ u = 0 → ℓ (φ u) = 0 := by
    have h1 : ∀ᶠ u in 𝓝[{u | 0 ≤ ℓ u}] u₀,
        u ∈ e.symm ⁻¹' {y | (y ∈ (𝓡∂ n).boundary M → f y ∈ (𝓡∂ n).boundary N) ∧
          f y ∈ (chartAt (EuclideanHalfSpace n) (f x)).source} ∩
          (𝓡∂ n).symm ⁻¹' (chartAt (EuclideanHalfSpace n) x).target :=
      mem_nhdsWithin_of_mem_nhds (inter_mem (hsymm hgood) htarget)
    filter_upwards [h1, self_mem_nhdsWithin] with u hu hu0 hu1
    obtain ⟨⟨hub, hus⟩, hut⟩ := hu
    have hut' : u ∈ e.target := hmem u hut hu0
    have hzs : e.symm u ∈ (chartAt (EuclideanHalfSpace n) x).source := by
      have h := e.map_target hut'
      rwa [he, extChartAt_source] at h
    have hzb : (𝓡∂ n).IsBoundaryPoint (e.symm u) := by
      rw [isBoundaryPoint_iff_extChartAt_apply_zero hzs]
      change e (e.symm u) 0 = 0
      rw [e.right_inv hut']
      exact hu1
    exact (isBoundaryPoint_iff_extChartAt_apply_zero hus).1 (hub hzb)
  have hopen := nhdsWithin_le_map_of_boundary ℓ ℓ hℓe₀ hu₀0 hc A hd hmaps hbd' hℓne
  intro U hU
  rw [mem_map] at hU
  -- the part of `U`, read in the chart, which is mapped into the chart at `f x`
  have hN₁ : e.symm ⁻¹' (f ⁻¹' U ∩ f ⁻¹' κ.source) ∩ e.target ∈ 𝓝[{u | 0 ≤ ℓ u}] u₀ := by
    refine inter_mem (mem_nhdsWithin_of_mem_nhds (hsymm (inter_mem hU
      (hf.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds (f x)))))) ?_
    rw [← hrange]
    exact extChartAt_target_mem_nhdsWithin x
  have h2 : φ '' (e.symm ⁻¹' (f ⁻¹' U ∩ f ⁻¹' κ.source) ∩ e.target) ∈
      𝓝[Set.range (𝓡∂ n)] (κ (f x)) := by
    rw [hrange, ← hφu₀]
    exact hopen (image_mem_map hN₁)
  have h3 : κ.symm '' (φ '' (e.symm ⁻¹' (f ⁻¹' U ∩ f ⁻¹' κ.source) ∩ e.target)) ∈ 𝓝 (f x) := by
    rw [← map_extChartAt_symm_nhdsWithin_range (I := 𝓡∂ n) (f x)]
    exact image_mem_map h2
  refine mem_of_superset h3 ?_
  rintro _ ⟨_, ⟨u, ⟨⟨huU, hus⟩, -⟩, rfl⟩, rfl⟩
  rw [hφapp, κ.left_inv hus]
  exact huU

end HalfSpace

section Boundary

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace n) N]
  [IsManifold (𝓡∂ n) ∞ N]

/-- **The inverse function theorem at a boundary point.**  A smooth map between manifolds with
boundary of the same dimension whose differential at the point `x` is bijective and which maps
the boundary points near `x` to boundary points is a local diffeomorphism at `x`. -/
theorem isLocalDiffeomorphAt_of_bijective_mfderiv_of_boundary {f : M → N}
    (hf : ContMDiff (𝓡∂ n) (𝓡∂ n) ∞ f) {x : M}
    (hx : Function.Bijective (mfderiv (𝓡∂ n) (𝓡∂ n) f x))
    (hbd : ∀ᶠ y in 𝓝 x, y ∈ (𝓡∂ n).boundary M → f y ∈ (𝓡∂ n).boundary N) :
    IsLocalDiffeomorphAt (𝓡∂ n) (𝓡∂ n) ∞ f x := by
  -- the hypotheses hold at all points near `x`
  have hU₀ : {w | Function.Bijective (mfderiv (𝓡∂ n) (𝓡∂ n) f w) ∧
      ∀ᶠ y in 𝓝 w, y ∈ (𝓡∂ n).boundary M → f y ∈ (𝓡∂ n).boundary N} ∈ 𝓝 x := by
    filter_upwards [eventually_bijective_mfderiv ((hf x).of_le (by simp)) hx,
      eventually_eventually_nhds.2 hbd] with w h1 h2
    exact ⟨h1, h2⟩
  obtain ⟨U, g, hUo, hxU, hUU₀, hleft, hg⟩ := HalfSpace.exists_contMDiffOn_leftInverse hf hx hU₀
  -- the map is open at the points near `x`
  have hopen : ∀ w ∈ U, 𝓝 (f w) ≤ map f (𝓝 w) := by
    intro w hw
    obtain ⟨hbw, hbdw⟩ := hUU₀ hw
    by_cases hwb : (𝓡∂ n).IsBoundaryPoint w
    · exact HalfSpace.nhds_le_map_of_isBoundaryPoint ((hf w).of_le (by simp)) hbw hwb hbdw
    · have hwi : (𝓡∂ n).IsInteriorPoint w :=
        ((𝓡∂ n).isInteriorPoint_iff_not_isBoundaryPoint w).2 hwb
      obtain ⟨Φ, hwΦ, hΦ⟩ := isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp) hwi
        (Eventually.of_forall fun y => hf y) hbw
      have h1 : map f (𝓝 w) = map Φ (𝓝 w) :=
        Filter.map_congr (eventuallyEq_of_mem (Φ.open_source.mem_nhds hwΦ) hΦ)
      rw [h1, hΦ hwΦ]
      exact (Φ.toOpenPartialHomeomorph.map_nhds_eq hwΦ).ge
  refine ⟨{ toFun := f
            invFun := g
            source := U
            target := f '' U
            map_source' := fun w hw => mem_image_of_mem f hw
            map_target' := ?_
            left_inv' := hleft
            right_inv' := ?_
            open_source := hUo
            open_target := ?_
            contMDiffOn_toFun := hf.contMDiffOn
            contMDiffOn_invFun := hg }, hxU, fun _ _ => rfl⟩
  · rintro _ ⟨w, hw, rfl⟩
    rw [hleft w hw]
    exact hw
  · rintro _ ⟨w, hw, rfl⟩
    rw [hleft w hw]
  · refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨w, hw, rfl⟩
    exact hopen w hw (image_mem_map (hUo.mem_nhds hw))

end Boundary

/-- **The inverse function theorem on the bottom of a half-open cylinder.**  A smooth map
`c : [0, ∞) × P → N` from the product of the half line with a curve without boundary to a
surface with boundary, which maps the bottom `{0} × P` near `(0, b)` into the boundary and has
bijective differential at `(0, b)`, is a local diffeomorphism at `(0, b)`. -/
theorem isLocalDiffeomorphAt_halfLine_prod_of_bijective_mfderiv
    {P : Type*} [TopologicalSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) P]
    [IsManifold (𝓡 1) ∞ P] {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanHalfSpace 2) N] [IsManifold (𝓡∂ 2) ∞ N]
    {c : EuclideanHalfSpace 1 × P → N} (hc : ContMDiff ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ c) (b : P)
    (hb : Function.Bijective (mfderiv ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) c (halfLineMk 0, b)))
    (hbd : ∀ᶠ b' in 𝓝 b, c (halfLineMk 0, b') ∈ (𝓡∂ 2).boundary N) :
    IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 1)) (𝓡∂ 2) ∞ c (halfLineMk 0, b) := by
  -- the cylinder, charted over the half-plane
  set D := ProdOverHalfSpace.diffeomorph 1 (EuclideanHalfSpace 1 × P) ∞ with hD
  have hcomp : (c ∘ D.symm) ∘ D = c := by
    funext p
    simp
  have hsm : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ (c ∘ D.symm) := hc.comp D.symm.contMDiff
  have h1 : IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡∂ 2) ∞ (c ∘ D.symm) (D (halfLineMk 0, b)) := by
    refine isLocalDiffeomorphAt_of_bijective_mfderiv_of_boundary hsm ?_ ?_
    · refine bijective_mfderiv_of_comp_isLocalDiffeomorphAt (D.isLocalDiffeomorph _)
        (by simp : (∞ : WithTop ℕ∞) ≠ 0) ((hsm _).mdifferentiableAt (by simp)) ?_
      rw [hcomp]
      exact hb
    · have hcont : ContinuousAt (fun y => (D.symm y).2) (D (halfLineMk 0, b)) :=
        (continuous_snd.comp D.symm.continuous).continuousAt
      have h2 : ∀ᶠ y in 𝓝 (D (halfLineMk 0, b)),
          c (halfLineMk 0, (D.symm y).2) ∈ (𝓡∂ 2).boundary N := by
        have h : ∀ᶠ b' in 𝓝 (D.symm (D (halfLineMk 0, b))).2,
            c (halfLineMk 0, b') ∈ (𝓡∂ 2).boundary N := by
          rw [Diffeomorph.symm_apply_apply]
          exact hbd
        exact hcont.eventually h
      filter_upwards [h2] with y hy hyb
      have h3 : D.symm y ∈ ((𝓡∂ 1).prod (𝓡 1)).boundary (EuclideanHalfSpace 1 × P) := by
        rw [← D.symm.image_boundary (by simp)]
        exact mem_image_of_mem _ hyb
      rw [ModelWithCorners.boundary_of_boundaryless_right] at h3
      have h4 : (D.symm y).1 = halfLineMk 0 := by
        refine halfLine_ext ?_
        rw [halfLineCoord_mk, max_self]
        exact (mem_boundary_euclideanHalfSpace_iff _).1 h3.1
      have h5 : D.symm y = (halfLineMk 0, (D.symm y).2) := Prod.ext h4 rfl
      change c (D.symm y) ∈ (𝓡∂ 2).boundary N
      rw [h5]
      exact hy
  have h2 := D.isLocalDiffeomorphAt_comp_diffeomorph_iff.2 h1
  rwa [hcomp] at h2

end FurtherProofs.RationalSurgery.Manifold
