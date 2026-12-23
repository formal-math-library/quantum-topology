/-
Surfaces in space of any finite class that no smooth chart flattens.
-/
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# Surfaces of finite class

The functions `t ^ k |t|` and `t ^ k √t` are `k` times continuously differentiable, but they agree
with no smooth function near `0`, the second one not even for `t ≥ 0`.  So the surfaces
`y₀ = y₁ ^ k |y₁|` and `y₀ = y₁ ^ k √y₁`, `y₁ ≥ 0`, of `ℝ³` are flattened by charts of class `C ^ k`
and, for `k ≥ 1`, by no smooth chart.

## Main results

* `Knot.FiniteClass.not_flattens_abs`: no smooth chart flattens the first surface.
* `Knot.FiniteClass.not_flattens_sqrt`: nor the second, at its edge.
* `Knot.FiniteClass.shear_mem_maximalAtlas`: a chart of class `C ^ k` that flattens such a surface.
-/

open Filter Set Topology
open scoped Manifold ContDiff

noncomputable section

namespace Knot.FiniteClass

/-! ### Functions of one variable -/

section Line

variable {h : ℝ → ℝ} {c : ℝ} (hh : Continuous h) (h0 : h 0 = 0)
  (hd : ∀ t, t ≠ 0 → HasDerivAt h (c * h t / t) t)

include hh h0 hd

theorem hasDerivAt_pow_succ_mul (k : ℕ) (t : ℝ) :
    HasDerivAt (fun t => t ^ (k + 1) * h t) ((k + 1 + c) * (t ^ k * h t)) t := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [h0, mul_zero, mul_zero, hasDerivAt_iff_isLittleO_nhds_zero]
    have h1 : (fun t => t ^ k * h t) =o[𝓝 0] fun _ : ℝ => (1 : ℝ) := by
      rw [Asymptotics.isLittleO_one_iff]
      simpa [h0] using ((continuous_pow k).fun_mul hh).tendsto 0
    refine ((Asymptotics.isBigO_refl (fun t : ℝ => t) (𝓝 0)).mul_isLittleO h1).congr
      (fun t => ?_) fun t => ?_
    · simp [pow_succ]
      ring
    · simp
  · refine ((hasDerivAt_pow (k + 1) t).mul (hd t ht)).congr_deriv ?_
    field_simp
    push_cast
    ring

/-- The product with `t ^ k` is `k` times continuously differentiable. -/
theorem contDiff_pow_mul (k : ℕ) : ContDiff ℝ k fun t => t ^ k * h t := by
  induction k with
  | zero => simpa using hh
  | succ k ih =>
    have h1 := hasDerivAt_pow_succ_mul hh h0 hd k
    rw [Nat.cast_add_one]
    refine contDiff_succ_iff_deriv.2 ⟨fun t => (h1 t).differentiableAt, by simp, ?_⟩
    rw [show deriv (fun t => t ^ (k + 1) * h t) = fun t => (k + 1 + c) * (t ^ k * h t) from
      funext fun t => (h1 t).deriv]
    exact contDiff_const.mul ih

/-- If the product with `t ^ k` agrees on an open set near `0` with a smooth function, then so does
a multiple of the function itself. -/
theorem exists_contDiffAt {S : Set ℝ} (hS : IsOpen S) (hc : 0 ≤ c) {k : ℕ} {g : ℝ → ℝ} {a : ℝ}
    (ha : a ≠ 0) (hg : ContDiffAt ℝ ∞ g 0) (hgh : ∀ᶠ t in 𝓝[S] 0, g t = a * (t ^ k * h t)) :
    ∃ (g : ℝ → ℝ) (a : ℝ), a ≠ 0 ∧ ContDiffAt ℝ ∞ g 0 ∧ ∀ᶠ t in 𝓝[S] 0, g t = a * h t := by
  induction k generalizing g a with
  | zero => exact ⟨g, a, ha, hg, by simpa using hgh⟩
  | succ k ih =>
    refine ih (g := deriv g) (a := a * (k + 1 + c)) (mul_ne_zero ha (by positivity))
      ((hg.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const) ?_
    filter_upwards [eventually_eventually_nhdsWithin.2 hgh, self_mem_nhdsWithin] with t ht htS
    rw [hS.nhdsWithin_eq htS] at ht
    rw [EventuallyEq.deriv_eq ht, mul_assoc]
    exact ((hasDerivAt_pow_succ_mul hh h0 hd k t).const_mul a).deriv

end Line

theorem hasDerivAt_abs' {t : ℝ} (ht : t ≠ 0) : HasDerivAt (fun t : ℝ => |t|) (1 * |t| / t) t := by
  refine (hasDerivAt_abs ht).congr_deriv ?_
  rcases lt_or_gt_of_ne ht with h | h
  · rw [sign_neg h, abs_of_neg h]
    simp [ht]
  · rw [sign_pos h, abs_of_pos h]
    simp [ht]

theorem hasDerivAt_sqrt' {t : ℝ} (ht : t ≠ 0) : HasDerivAt (fun t : ℝ => √t) (1 / 2 * √t / t) t := by
  refine (Real.hasDerivAt_sqrt ht).congr_deriv ?_
  rcases lt_or_gt_of_ne ht with h | h
  · simp [Real.sqrt_eq_zero_of_nonpos h.le]
  · have h1 := Real.sq_sqrt h.le
    have h2 := (Real.sqrt_pos.2 h).ne'
    field_simp
    exact h1.symm

/-- No smooth function agrees with `t ^ k |t|` near `0`. -/
theorem not_eventually_eq_abs (k : ℕ) {g : ℝ → ℝ} (hg : ContDiffAt ℝ ∞ g 0) :
    ¬ ∀ᶠ t in 𝓝 0, g t = t ^ k * |t| := fun h => by
  obtain ⟨g, a, ha, hg, h⟩ := exists_contDiffAt continuous_abs abs_zero (fun t => hasDerivAt_abs')
    (S := {0}ᶜ) isOpen_compl_singleton zero_le_one one_ne_zero hg
    ((h.filter_mono nhdsWithin_le_nhds).mono fun t ht => ht.trans (one_mul _).symm)
  have h1 : g =ᶠ[𝓝 0] fun t => a * |t| := (hg.continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
    (by fun_prop)).1 h
  have h2 := ((hg.differentiableAt (by simp)).congr_of_eventuallyEq h1.symm).const_mul a⁻¹
  exact not_differentiableAt_abs_zero (h2.congr_of_eventuallyEq (.of_forall fun t =>
    (inv_mul_cancel_left₀ ha _).symm))

/-- No smooth function agrees with `t ^ k √t` for small `t > 0`. -/
theorem not_eventually_eq_sqrt (k : ℕ) {g : ℝ → ℝ} (hg : ContDiffAt ℝ ∞ g 0) :
    ¬ ∀ᶠ t in 𝓝[>] 0, g t = t ^ k * √t := fun h => by
  obtain ⟨g, a, ha, hg, h⟩ := exists_contDiffAt Real.continuous_sqrt Real.sqrt_zero
    (fun t => hasDerivAt_sqrt') (S := Ioi 0) isOpen_Ioi (by norm_num) one_ne_zero hg
    (h.mono fun t ht => ht.trans (one_mul _).symm)
  have h1 : g 0 = 0 := by
    refine tendsto_nhds_unique (hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (Tendsto.congr' (h.mono fun t ht => ht.symm) ?_)
    simpa using ((Real.continuous_sqrt.tendsto 0).const_mul a).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
  have h2 := ((hg.differentiableAt (by simp)).hasDerivAt.fun_pow 2).hasDerivWithinAt (s := Ioi 0)
  have h3 : HasDerivWithinAt (fun t => g t ^ 2) (a ^ 2 * 1) (Ioi 0) 0 := by
    refine ((hasDerivWithinAt_id 0 _).const_mul (a ^ 2)).congr_of_eventuallyEq ?_ (by simp [h1])
    filter_upwards [h, self_mem_nhdsWithin] with t ht ht0
    rw [ht, mul_pow, Real.sq_sqrt (le_of_lt ht0)]
    rfl
  have h4 := (uniqueDiffWithinAt_Ioi 0).eq_deriv _ h2 h3
  rw [h1] at h4
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_zero, zero_mul, mul_one] at h4
  exact pow_ne_zero 2 ha h4.symm

/-! ### Surfaces -/

/-- If a smooth chart at the origin flattens the graph of `f` over a set `T` of the second
coordinate, then `f` agrees on `T` near `0` with a smooth function. -/
theorem exists_contDiffAt_of_flattening
    {φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))) (h0 : 0 ∈ φ.source)
    {f : ℝ → ℝ} {T : Set ℝ} (hT : UniqueDiffWithinAt ℝ T 0) (h0T : 0 ∈ T) (hf0 : f 0 = 0)
    (hf : HasDerivWithinAt f 0 T 0)
    (hF : ∀ y ∈ φ.source, y 1 ∈ T → y 0 = f (y 1) → φ y 0 = 0) :
    ∃ g : ℝ → ℝ, ContDiffAt ℝ ∞ g 0 ∧ ∀ᶠ t in 𝓝[T] 0, g t = f t := by
  obtain ⟨hs, ht⟩ := (IsManifold.mem_maximalAtlas_iff_contMDiffOn φ).1 hφ
  set e : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun i => EuclideanSpace.single i 1
  set ψ : EuclideanSpace ℝ (Fin 3) → ℝ := fun y => φ y 0
  have hsrc := φ.open_source.mem_nhds h0
  have hψ : ContDiffAt ℝ ∞ ψ 0 :=
    ((EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp_contDiffOn
      (contMDiffOn_iff_contDiffOn.1 hs)).contDiffAt hsrc
  have hd : HasFDerivAt ψ (fderiv ℝ ψ 0) 0 := (hψ.differentiableAt (by simp)).hasFDerivAt
  have hψ0 : ψ 0 = 0 := hF 0 h0 h0T hf0.symm
  -- the first coordinate of the chart has a derivative other than zero
  have hne : fderiv ℝ ψ 0 ≠ 0 := by
    have hφ' : φ.MDifferentiable (𝓡 3) (𝓡 3) :=
      ⟨hs.mdifferentiableOn (by simp), ht.mdifferentiableOn (by simp)⟩
    obtain ⟨v, hv⟩ := hφ'.mfderiv_surjective h0 (e 0)
    have h1 := (hφ'.mdifferentiableAt h0).differentiableAt.hasFDerivAt
    have h2 := ((EuclideanSpace.proj (0 : Fin 3) :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp 0 h1).unique hd
    intro h
    rw [h] at h2
    rw [mfderiv_eq_fderiv] at hv
    have h3 : e 0 0 = 0 := (congrArg (fun y : EuclideanSpace ℝ (Fin 3) => y 0) hv).symm.trans
      (congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L v) h2)
    simp [e] at h3
  -- it vanishes along the second and the third axis
  have h1 : fderiv ℝ ψ 0 (e 1) = 0 := by
    have hc : HasDerivWithinAt (fun t => f t • e 0 + t • e 1) (e 1) T 0 :=
      ((hf.smul_const (e 0)).add ((hasDerivWithinAt_id 0 T).smul_const (e 1))).congr_deriv (by simp)
    have hc0 : f 0 • e 0 + (0 : ℝ) • e 1 = 0 := by simp [hf0]
    refine hT.eq_deriv _ (hd.comp_hasDerivWithinAt_of_eq (0 : ℝ) hc hc0.symm) ?_
    refine (hasDerivWithinAt_const (0 : ℝ) T (0 : ℝ)).congr_of_eventuallyEq ?_ (by simp [hf0, hψ0])
    filter_upwards [hc.continuousWithinAt.preimage_mem_nhdsWithin (by rwa [hc0]),
      self_mem_nhdsWithin] with t ht htT
    exact hF _ ht (by simpa [e] using htT) (by simp [e])
  have h2 : fderiv ℝ ψ 0 (e 2) = 0 := by
    have hc := (hasDerivAt_id (0 : ℝ)).smul_const (e 2)
    have hc0 : id (0 : ℝ) • e 2 = 0 := by simp
    have h3 := (hd.comp_hasDerivAt_of_eq (0 : ℝ) hc hc0.symm).unique
      ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_)
    · simpa using h3
    · filter_upwards [hc.continuousAt.preimage_mem_nhds (by rwa [hc0])] with s hs
      exact hF _ hs (by simpa [e] using h0T) (by simp [e, hf0])
  have h3 : fderiv ℝ ψ 0 (e 0) ≠ 0 := fun h3 => hne <| by
    ext v
    have hv : v = ∑ i, v i • e i := by
      ext i
      fin_cases i <;> simp [Fin.sum_univ_three, e]
    rw [hv, map_sum]
    simp [Fin.sum_univ_three, h1, h2, h3]
  -- so the equation can be solved for the first coordinate
  let A : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (e 0) + (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (e 1)
  have hA : ContDiffAt ℝ ∞ (ψ ∘ A) 0 := ContDiffAt.comp 0 (by rwa [map_zero]) A.contDiff.contDiffAt
  have hA' : fderiv ℝ (ψ ∘ A) 0 = (fderiv ℝ ψ 0).comp A :=
    (HasFDerivAt.comp 0 (by rwa [map_zero]) A.hasFDerivAt).fderiv
  have hi : (fderiv ℝ (ψ ∘ A) 0 ∘L .inr ℝ ℝ ℝ).IsInvertible :=
    ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ h3), by
      rw [hA']
      ext
      simp [A]⟩
  refine ⟨hA.implicitFunction (by simp) hi, hA.contDiffAt_implicitFunction (by simp) hi, ?_⟩
  have h4 := hA.eventually_apply_eq_iff_implicitFunction (by simp) hi
  have h5 : Tendsto (fun t => (t, f t)) (𝓝[T] 0) (𝓝 0) := by
    have h := hf.continuousWithinAt.tendsto
    rw [hf0] at h
    exact (tendsto_id.mono_right nhdsWithin_le_nhds).prodMk_nhds h
  have h6 : ∀ᶠ p in 𝓝 (0 : ℝ × ℝ), A p ∈ φ.source :=
    A.continuous.continuousAt.preimage_mem_nhds (by rwa [map_zero])
  filter_upwards [h5.eventually (h4.and h6), self_mem_nhdsWithin] with t ht htT
  refine ht.1.1 ?_
  have h7 : (ψ ∘ A) 0 = 0 := by simp [hψ0]
  rw [h7]
  exact hF _ ht.2 (by simpa [A, e] using htT) (by simp [A, e])

/-- **No smooth chart at the origin flattens the surface** `y₀ = y₁ ^ (k + 1) |y₁|`. -/
theorem not_flattens_abs (k : ℕ)
    {φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))) (h0 : 0 ∈ φ.source) :
    ¬ ∀ y ∈ φ.source, y 0 = y 1 ^ (k + 1) * |y 1| → φ y 0 = 0 := fun h => by
  have h1 := hasDerivAt_pow_succ_mul continuous_abs abs_zero (fun t => hasDerivAt_abs') k 0
  obtain ⟨g, hg, hgf⟩ := exists_contDiffAt_of_flattening hφ h0 uniqueDiffWithinAt_univ (mem_univ 0)
    (by simp) (h1.hasDerivWithinAt.congr_deriv (by simp)) fun y hy _ => h y hy
  rw [nhdsWithin_univ] at hgf
  exact not_eventually_eq_abs (k + 1) hg hgf

/-- **No smooth chart at the origin flattens the surface** `y₀ = y₁ ^ (k + 1) √y₁`, `y₁ ≥ 0`, which
has its edge there. -/
theorem not_flattens_sqrt (k : ℕ)
    {φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))) (h0 : 0 ∈ φ.source) :
    ¬ ∀ y ∈ φ.source, y 0 = y 1 ^ (k + 1) * √(y 1) → 0 ≤ y 1 → φ y 0 = 0 := fun h => by
  have h1 := hasDerivAt_pow_succ_mul Real.continuous_sqrt Real.sqrt_zero
    (fun t => hasDerivAt_sqrt') k 0
  obtain ⟨g, hg, hgf⟩ := exists_contDiffAt_of_flattening hφ h0 (uniqueDiffWithinAt_Ici 0)
    (mem_Ici.2 le_rfl) (by simp) (h1.hasDerivWithinAt.congr_deriv (by simp))
    fun y hy hy1 hy0 => h y hy hy0 hy1
  exact not_eventually_eq_sqrt (k + 1) hg (hgf.filter_mono (nhdsWithin_mono _ Ioi_subset_Ici_self))

/-- The shear `y ↦ (y₀ - f y₁, y₁, y₂)` of space. -/
def shear {f : ℝ → ℝ} (hf : Continuous f) :
    EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3) where
  toFun y := !₂[y 0 - f (y 1), y 1, y 2]
  invFun y := !₂[y 0 + f (y 1), y 1, y 2]
  left_inv y := by ext i; fin_cases i <;> simp
  right_inv y := by ext i; fin_cases i <;> simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem shear_image {f : ℝ → ℝ} (hf : Continuous f) {F G : Set (EuclideanSpace ℝ (Fin 3))}
    (h : ∀ y : EuclideanSpace ℝ (Fin 3), !₂[y 0 - f (y 1), y 1, y 2] ∈ G ↔ y ∈ F) :
    (shear hf).toOpenPartialHomeomorph '' ((shear hf).toOpenPartialHomeomorph.source ∩ F) =
      (shear hf).toOpenPartialHomeomorph.target ∩ G := by
  change shear hf '' (univ ∩ F) = univ ∩ G
  rw [univ_inter, univ_inter, ← (shear hf).image_preimage G]
  exact congrArg _ (Set.ext fun y => (h y).symm)

/-- **The graph of a function of class `C ^ n` is flattened by a chart of this class.** -/
theorem shear_mem_maximalAtlas {f : ℝ → ℝ} {n : ℕ∞ω} (hf : ContDiff ℝ n f) :
    (shear hf.continuous).toOpenPartialHomeomorph ∈
      IsManifold.maximalAtlas (𝓡 3) n (EuclideanSpace ℝ (Fin 3)) := by
  have h1 : ContDiff ℝ n (shear hf.continuous) := contDiff_euclidean.2 fun i => by
    fin_cases i <;> simp [shear] <;> fun_prop
  have h2 : ContDiff ℝ n (shear hf.continuous).symm := contDiff_euclidean.2 fun i => by
    fin_cases i <;> simp [shear] <;> fun_prop
  rw [IsManifold.mem_maximalAtlas_iff_contMDiffOn]
  exact ⟨h1.contMDiff.contMDiffOn, h2.contMDiff.contMDiffOn⟩

end Knot.FiniteClass
