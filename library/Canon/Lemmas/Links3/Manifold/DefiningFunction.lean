import Canon.Published3.Manifold.DefiningFunction
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Implicit
import Mathlib.Analysis.Calculus.TangentCone.Seq
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-!
# Local defining functions in a normed space

For a subset `S` of a complete normed space, a local defining function is a smooth function in the
sense of calculus whose derivative is surjective along `S`.  The tangent cone of `S` at a point of
the domain is the kernel of this derivative, so a point of `S` is a critical point of the
restriction of `g` to `S` exactly when the derivative of `g` vanishes on that kernel.

## Main statements

* `Published3.tangentConeAt_eq_ker`: the tangent cone of a regular level set.
* `Published3.LocalDefiningFunction.isCriticalPointOn_iff`: critical points through a local defining
  function.
* `Published3.LocalDefiningFunction.isCriticalPointOn_iff_exists_smul`: for a hypersurface, the
  derivative of `g` is a multiple of that of the defining function.
* `Published3.LocalDefiningFunction.isCriticalPointOn_snd_iff`: critical points of the height.
* `Published3.LocalDefiningFunction.unitSphere`: the function `‖x‖² - 1`, which defines the unit
  sphere.
-/

open scoped Manifold ContDiff Topology

open Filter Set

namespace Published3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : Type*} [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- Implicit function theorem: the tangent cone at `x` of a set that near `x` is the zero set of a
function with surjective strict derivative at `x` is the kernel of this derivative. -/
theorem tangentConeAt_eq_ker [CompleteSpace E] [FiniteDimensional ℝ F] {S : Set E} {x : E}
    {f : E → F} {f' : E →L[ℝ] F} (hf : HasStrictFDerivAt f f' x) (hf' : Function.Surjective f')
    (hx : x ∈ S) (hS : ∀ᶠ y in 𝓝 x, y ∈ S ↔ f y = 0) :
    tangentConeAt ℝ S x = {v | f' v = 0} := by
  have hx0 : f x = 0 := hS.self_of_nhds.1 hx
  apply Subset.antisymm
  · intro v hv
    have h0 : HasFDerivWithinAt f (0 : E →L[ℝ] F) S x := by
      refine (hasFDerivWithinAt_const (0 : F) x S).congr_of_eventuallyEq ?_ hx0
      filter_upwards [hS.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with y hy hyS
      exact hy.1 hyS
    exact (hf.hasFDerivAt.hasFDerivWithinAt.unique_on h0 hv)
  · intro v hv
    have hrange : f'.range = ⊤ := LinearMap.range_eq_top.mpr hf'
    let v' : f'.ker := ⟨v, hv⟩
    let φ : f'.ker → E := hf.implicitFunction f f' hrange (f x)
    have hφ : HasStrictFDerivAt φ f'.ker.subtypeL 0 := hf.to_implicitFunction hrange
    have hφ0 : φ 0 = x := hf.implicitFunction_apply_image hrange
    have hlin : HasDerivAt (fun t : ℝ => t • v') v' 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const v'
    have hγ : HasDerivAt (fun t : ℝ => φ (t • v')) v 0 := by
      have h0 : HasFDerivAt φ f'.ker.subtypeL ((0 : ℝ) • v') := by
        rw [zero_smul]
        exact hφ.hasFDerivAt
      exact h0.comp_hasDerivAt 0 hlin
    have hcont : Tendsto (fun t : ℝ => φ (t • v')) (𝓝 0) (𝓝 x) := by
      have := hγ.continuousAt.tendsto
      simpa [hφ0] using this
    have htend : Tendsto (fun t : ℝ => (f x, t • v')) (𝓝 0) (𝓝 (f x, 0)) := by
      have : Continuous fun t : ℝ => (f x, t • v') := by fun_prop
      simpa using this.tendsto 0
    have hmem : ∀ᶠ t in 𝓝 (0 : ℝ), φ (t • v') ∈ S := by
      filter_upwards [htend.eventually (hf.map_implicitFunction_eq hrange), hcont.eventually hS]
        with t ht htS
      exact htS.2 (ht.trans hx0)
    refine mem_tangentConeAt_of_seq (𝓝[≠] (0 : ℝ)) (fun t => t⁻¹) (fun t => φ (t • v') - x) ?_ ?_ ?_
    · simpa using (hcont.mono_left nhdsWithin_le_nhds).sub_const x
    · filter_upwards [hmem.filter_mono nhdsWithin_le_nhds] with t ht
      simpa using ht
    · simpa [hφ0] using hasDerivAt_iff_tendsto_slope_zero.mp hγ

namespace LocalDefiningFunction

variable [FiniteDimensional ℝ F] {S : Set E}

/-- A smooth function on an open subset `U` of a normed space whose zeros in `U` are the points of
`S` and whose derivative is surjective at these points is a local defining function of `S`. -/
def ofContDiffOn (U : Set E) (hU : IsOpen U) (f : E → F) (hf : ContDiffOn ℝ ∞ f U)
    (hS : ∀ x ∈ U, x ∈ S ↔ f x = 0) (hs : ∀ x ∈ U, f x = 0 → Function.Surjective (fderiv ℝ f x)) :
    LocalDefiningFunction 𝓘(ℝ, E) F S where
  domain := U
  isOpen_domain := hU
  toFun := f
  contMDiffOn := hf.contMDiffOn
  mem_iff := hS
  isRegularValueOn x hx h0 := by
    rw [mfderiv_eq_fderiv, mdifferentiableAt_iff_differentiableAt]
    exact ⟨(hf.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp), hs x hx h0⟩

variable (f : LocalDefiningFunction 𝓘(ℝ, E) F S) {x : E}

/-- A local defining function in a normed space is smooth on its domain. -/
theorem contDiffOn : ContDiffOn ℝ ∞ f.toFun f.domain := f.contMDiffOn.contDiffOn

/-- A local defining function in a normed space has a strict derivative in its domain. -/
theorem hasStrictFDerivAt (hx : x ∈ f.domain) :
    HasStrictFDerivAt f.toFun (fderiv ℝ f.toFun x) x :=
  (f.contDiffOn.contDiffAt (f.isOpen_domain.mem_nhds hx)).hasStrictFDerivAt (by simp)

/-- The derivative of a local defining function of `S` is surjective at the points of `S`. -/
theorem surjective_fderiv (hx : x ∈ f.domain) (hxS : x ∈ S) :
    Function.Surjective (fderiv ℝ f.toFun x) := by
  have := (f.isRegularValueOn x hx ((f.mem_iff x hx).1 hxS)).2
  rwa [mfderiv_eq_fderiv] at this

/-- The tangent cone of `S` at a point of the domain of a local defining function is the kernel of
its derivative. -/
theorem tangentConeAt_eq [CompleteSpace E] (hx : x ∈ f.domain) (hxS : x ∈ S) :
    tangentConeAt ℝ S x = {v | fderiv ℝ f.toFun x v = 0} :=
  tangentConeAt_eq_ker (f.hasStrictFDerivAt hx) (f.surjective_fderiv hx hxS) hxS
    (by filter_upwards [f.isOpen_domain.mem_nhds hx] with y hy using f.mem_iff y hy)

/-- A point of `S` is a critical point of the restriction of `g` to `S` exactly when the derivative
of `g` vanishes on the kernel of the derivative of a local defining function of `S`. -/
theorem isCriticalPointOn_iff [CompleteSpace E] (hx : x ∈ f.domain) (hxS : x ∈ S) {g : E → ℝ}
    (hg : DifferentiableAt ℝ g x) :
    IsCriticalPointOn g S x ↔ ∀ v, fderiv ℝ f.toFun x v = 0 → fderiv ℝ g x v = 0 := by
  rw [IsCriticalPointOn, f.tangentConeAt_eq hx hxS]
  exact ⟨fun h => h.2.2, fun h => ⟨hxS, hg, h⟩⟩

end LocalDefiningFunction

/-- Lagrange multipliers: a point of a hypersurface `S` with the real local defining function `f` is
a critical point of the restriction of `g` to `S` exactly when the derivative of `g` is a multiple
of the derivative of `f`. -/
theorem LocalDefiningFunction.isCriticalPointOn_iff_exists_smul [CompleteSpace E] {S : Set E}
    (f : LocalDefiningFunction 𝓘(ℝ, E) ℝ S) {x : E} (hx : x ∈ f.domain) (hxS : x ∈ S) {g : E → ℝ}
    (hg : DifferentiableAt ℝ g x) :
    IsCriticalPointOn g S x ↔ ∃ c : ℝ, fderiv ℝ g x = c • fderiv ℝ f.toFun x := by
  rw [f.isCriticalPointOn_iff hx hxS hg]
  constructor
  · intro h
    obtain ⟨u, hu⟩ := f.surjective_fderiv hx hxS 1
    refine ⟨fderiv ℝ g x u, ContinuousLinearMap.ext fun v => ?_⟩
    have h1 : fderiv ℝ f.toFun x (v - fderiv ℝ f.toFun x v • u) = 0 := by
      rw [map_sub, map_smul, hu, smul_eq_mul, mul_one, sub_self]
    have h2 := h _ h1
    rw [map_sub, map_smul, sub_eq_zero] at h2
    rw [h2, smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]
  · rintro ⟨c, hc⟩ v hv
    rw [hc, smul_apply, hv, smul_zero]

/-- A point of a surface in `E × ℝ`, for instance in `ℂ × ℝ`, is a critical point of the height on
the surface exactly when the derivative of a local defining function of the surface vanishes on all
horizontal vectors. -/
theorem LocalDefiningFunction.isCriticalPointOn_snd_iff [CompleteSpace E] {S : Set (E × ℝ)}
    (f : LocalDefiningFunction 𝓘(ℝ, E × ℝ) ℝ S) {x : E × ℝ} (hx : x ∈ f.domain) (hxS : x ∈ S) :
    IsCriticalPointOn Prod.snd S x ↔ ∀ v : E, fderiv ℝ f.toFun x (v, 0) = 0 := by
  rw [f.isCriticalPointOn_iff_exists_smul hx hxS differentiableAt_snd, fderiv_snd]
  have hsplit : ∀ p : E × ℝ, fderiv ℝ f.toFun x p =
      fderiv ℝ f.toFun x (p.1, 0) + p.2 * fderiv ℝ f.toFun x (0, 1) := fun p => by
    rw [← smul_eq_mul, ← map_smul, ← map_add]
    simp
  constructor
  · rintro ⟨c, hc⟩ v
    have h1 : (1 : ℝ) = c * fderiv ℝ f.toFun x (0, 1) := congrArg (fun L => L (0, 1)) hc
    have h2 : (0 : ℝ) = c * fderiv ℝ f.toFun x (v, 0) := congrArg (fun L => L (v, 0)) hc
    exact (mul_eq_zero.1 h2.symm).resolve_left fun h0 => by simp [h0] at h1
  · intro h
    obtain ⟨p, hp⟩ := f.surjective_fderiv hx hxS 1
    have h1 : fderiv ℝ f.toFun x (0, 1) ≠ 0 := fun h0 => by
      rw [hsplit, h, h0] at hp
      simp at hp
    refine ⟨(fderiv ℝ f.toFun x (0, 1))⁻¹, ContinuousLinearMap.ext fun p => ?_⟩
    rw [smul_apply, hsplit p, h, zero_add, smul_eq_mul, mul_comm p.2, inv_mul_cancel_left₀ h1]
    rfl

/-- The derivative of `‖x‖² - 1`. -/
theorem fderiv_norm_sq_sub_one {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x v : E) :
    fderiv ℝ (fun y : E => ‖y‖ ^ 2 - 1) x v = 2 * inner ℝ x v := by
  rw [fderiv_sub_const, fderiv_norm_sq_apply]
  simp

/-- The function `‖x‖² - 1`, on the whole space, as a local defining function of the unit
sphere. -/
noncomputable def LocalDefiningFunction.unitSphere (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] : LocalDefiningFunction 𝓘(ℝ, E) ℝ (Metric.sphere (0 : E) 1) :=
  .ofContDiffOn univ isOpen_univ (fun x => ‖x‖ ^ 2 - 1)
    ((contDiff_norm_sq ℝ).sub contDiff_const).contDiffOn
    (fun x _ => by
      rw [mem_sphere_zero_iff_norm, sub_eq_zero,
        pow_eq_one_iff_of_nonneg (norm_nonneg x) two_ne_zero])
    (fun x _ hx c => by
      refine ⟨(c / 2) • x, ?_⟩
      rw [fderiv_norm_sq_sub_one, inner_smul_right, real_inner_self_eq_norm_sq, sub_eq_zero.1 hx]
      ring)

end Published3
