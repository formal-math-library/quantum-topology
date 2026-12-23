/-
The time-one map of a time-dependent vector field that follows a smooth family of links in a
compact manifold carries the first link of the family to the last.
-/
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Manifold.SmoothFlow
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

/-!
# From a velocity field of a family of links to a homeomorphism

Let `F u` be a smooth family of links in a compact manifold `M` without boundary, and let `s` be
a smooth vector field on `ℝ × M` of the form `s (u, x) = (1, w u x)`, where the time-dependent
field `w` on `M` is the velocity of the family on the moving link, `w u (F u i t) = ∂F/∂u`, and
vanishes outside a set `U`.  Then the time-one map of `w` (the map `x ↦ y` for which the integral
curve of `s` through `(0, x)` passes through `(1, y)`) is a homeomorphism of `M` which carries
`F 0` to `F 1`, respecting the parametrizations, and fixes the points outside `U`.

## Method

The field `s` does not have compact support, so it is multiplied by `χ u`, where `χ` is a smooth
function on the line which is `1` on `[-1, 2]` and vanishes outside `[-2, 3]`.  The product has a
smooth flow `Θ` on `ℝ × M`, defined for all times (`Manifold.exists_contMDiff_flow`).  The first
coordinate `g` of an orbit solves `g' = χ ∘ g`, so it moves at unit speed as long as this keeps
it inside `(-1, 2)` (uniqueness of solutions, `IsotopyFlow.eq_add_of_hasDerivAt_cutoff`).  Hence
`Θ 1` maps `{0} × M` into `{1} × M`, `Θ (-1)` maps `{1} × M` into `{0} × M`, and
`x ↦ (Θ 1 (0, x)).2` is a homeomorphism of `M` with inverse `x ↦ (Θ (-1) (1, x)).2`.  A curve
`u ↦ (u, γ u)` which is tangent to `s` is an integral curve of the product field for
`u ∈ (-1, 2)`, hence an orbit of `Θ`; this applies to `u ↦ (u, F u i t)` and, for `x ∉ U`, to
`u ↦ (u, x)`.

## Main result

* `Knot.Link.exists_homeomorph_of_velocity_field`: the time-one map.
-/

open scoped Manifold ContDiff
open Set

namespace IsotopyFlow

/-- A smooth function on the line which is `1` on `[-1, 2]` and `0` outside `[-2, 3]`. -/
theorem exists_contDiff_cutoff :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ (∀ u ∈ Icc (-1 : ℝ) 2, χ u = 1) ∧
      ∀ u, u ∉ Icc (-2 : ℝ) 3 → χ u = 0 := by
  refine ⟨fun u => Real.smoothTransition (u + 2) * Real.smoothTransition (3 - u), ?_, ?_, ?_⟩
  · exact (Real.smoothTransition.contDiff.comp (contDiff_id.add contDiff_const)).mul
      (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))
  · intro u hu
    simp only
    rw [Real.smoothTransition.one_of_one_le (by linarith [hu.1]),
      Real.smoothTransition.one_of_one_le (by linarith [hu.2]), mul_one]
  · intro u hu
    simp only
    rw [mem_Icc, not_and_or, not_le, not_le] at hu
    rcases hu with h | h
    · rw [Real.smoothTransition.zero_of_nonpos (x := u + 2) (by linarith), zero_mul]
    · rw [Real.smoothTransition.zero_of_nonpos (x := 3 - u) (by linarith), mul_zero]

/-- Let `χ` be a smooth function on the line which is `1` on `[-1, 2]` and `0` outside
`[-2, 3]`.  A solution `g` of `g' = χ ∘ g` moves at unit speed as long as this keeps it inside
`(-1, 2)`: if `g 0` and `g 0 + t` are in `(-1, 2)` then `g t = g 0 + t`. -/
theorem eq_add_of_hasDerivAt_cutoff {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχ1 : ∀ u ∈ Icc (-1 : ℝ) 2, χ u = 1) (hχ0 : ∀ u, u ∉ Icc (-2 : ℝ) 3 → χ u = 0)
    {g : ℝ → ℝ} (hg : ∀ t, HasDerivAt g (χ (g t)) t) {t : ℝ} (h0 : g 0 ∈ Ioo (-1 : ℝ) 2)
    (ht : g 0 + t ∈ Ioo (-1 : ℝ) 2) : g t = g 0 + t := by
  have hsupp : HasCompactSupport χ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-2 : ℝ)) (b := 3))
      fun u hu => by
        by_contra h
        exact hu (hχ0 u h)
  obtain ⟨K, hK⟩ := hχ.lipschitzWith_of_hasCompactSupport hsupp (by simp)
  have key := ODE_solution_unique_of_mem_Ioo (v := fun _ => χ) (s := fun _ => univ) (K := K)
    (f := g) (g := fun t => g 0 + t) (a := -1 - g 0) (b := 2 - g 0) (t₀ := 0)
    (fun _ _ => hK.lipschitzOnWith) ⟨by linarith [h0.1], by linarith [h0.2]⟩
    (fun t _ => ⟨hg t, mem_univ _⟩)
    (fun t ht => ⟨by
      have h1 : χ (g 0 + t) = 1 := hχ1 _ ⟨by linarith [ht.1], by linarith [ht.2]⟩
      simp only [h1]
      simpa using (hasDerivAt_id t).const_add (g 0), mem_univ _⟩)
    (by simp)
  exact key ⟨by linarith [ht.1], by linarith [ht.2]⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The first coordinate of an integral curve of a vector field on `ℝ × M` has the first
component of the field as its derivative. -/
theorem hasDerivAt_fst_of_isMIntegralCurve {V : (y : ℝ × M) → TangentSpace (𝓘(ℝ, ℝ).prod I) y}
    {γ : ℝ → ℝ × M} (hγ : IsMIntegralCurve γ V) (t : ℝ) :
    HasDerivAt (fun t => (γ t).1) (V (γ t) : ℝ × E).1 t := by
  have h := (hasMFDerivAt_fst (I := 𝓘(ℝ, ℝ)) (I' := I) (γ t)).comp t (hγ t)
  have key : ∀ v : ℝ × E,
      ((ContinuousLinearMap.fst ℝ ℝ E).comp ((1 : ℝ →L[ℝ] ℝ).smulRight v)) 1 = v.1 := by
    intro v
    simp
  have h2 : HasFDerivAt (Prod.fst ∘ γ)
      ((ContinuousLinearMap.fst ℝ ℝ E).comp ((1 : ℝ →L[ℝ] ℝ).smulRight (V (γ t) : ℝ × E))) t :=
    hasMFDerivAt_iff_hasFDerivAt.1 h
  exact h2.hasDerivAt.congr_deriv (key (V (γ t)))

/-- A continuous linear map from the line to `ℝ × E` whose first component is the identity is
`c ↦ c • w`, where `w` is its value at `1`. -/
theorem id_prod_eq_smulRight {D : ℝ →L[ℝ] E} {w : ℝ × E} (h1 : w.1 = 1) (h2 : w.2 = D 1) :
    (ContinuousLinearMap.id ℝ ℝ).prod D = (1 : ℝ →L[ℝ] ℝ).smulRight w := by
  refine ContinuousLinearMap.ext_ring ?_
  simp [Prod.ext_iff, h1, h2]

end IsotopyFlow

namespace Knot.Link

open IsotopyFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ}

/-- **The time-one map of a velocity field of a family of links.**  Let `F` be a smooth family
of links in a compact Hausdorff manifold `M` without boundary and `s` a smooth vector field on
`ℝ × M` whose component along the line is `1` everywhere, whose component along `M` at
`(u, F u i t)` is the velocity of `u ↦ F u i t`, and whose component along `M` vanishes at
`(u, x)` for `x` outside a set `U`.  Then there is a homeomorphism `ψ` of `M` which carries `F 0`
to `F 1`, respecting the parametrizations, and fixes every point outside `U`. -/
theorem exists_homeomorph_of_velocity_field [CompactSpace M] [T2Space M] [BoundarylessManifold I M]
    [IsManifold I ∞ M] [FiniteDimensional ℝ E]
    {F : ℝ → Link I M n} (hF : IsSmoothFamily F) {U : Set M}
    (s : (y : ℝ × M) → TangentSpace (𝓘(ℝ, ℝ).prod I) y)
    (hs : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I).tangent ∞
      (fun y => (⟨y, s y⟩ : TangentBundle (𝓘(ℝ, ℝ).prod I) (ℝ × M))))
    (h1 : ∀ y, (s y : ℝ × E).1 = 1)
    (h2 : ∀ u i t, (s (u, F u i t) : ℝ × E).2 =
      mfderiv 𝓘(ℝ, ℝ) I (fun u' => F u' i t) u (1 : ℝ))
    (h3 : ∀ u x, x ∉ U → (s (u, x) : ℝ × E).2 = 0) :
    ∃ ψ : M ≃ₜ M, (∀ i t, ψ (F 0 i t) = F 1 i t) ∧ ∀ x ∉ U, ψ x = x := by
  obtain ⟨χ, hχ, hχ1, hχ0⟩ := exists_contDiff_cutoff
  -- the field cut off in time, with support in the compact set `[-2, 3] × M`
  let V : (y : ℝ × M) → TangentSpace (𝓘(ℝ, ℝ).prod I) y := fun y => χ y.1 • s y
  have hV : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I).tangent ∞
      (fun y => (⟨y, V y⟩ : TangentBundle (𝓘(ℝ, ℝ).prod I) (ℝ × M))) :=
    ContMDiff.smul_section (hχ.contMDiff.comp contMDiff_fst) hs
  have hVfst : ∀ y : ℝ × M, (V y : ℝ × E).1 = χ y.1 := by
    intro y
    change χ y.1 * (s y : ℝ × E).1 = χ y.1
    rw [h1, mul_one]
  have hVeq : ∀ y : ℝ × M, y.1 ∈ Icc (-1 : ℝ) 2 → V y = s y := by
    intro y hy
    change χ y.1 • s y = s y
    rw [hχ1 _ hy, one_smul]
  obtain ⟨Θ, hΘ, hΘ0, hΘint, hΘadd, -, -, hΘuniq⟩ :=
    Manifold.exists_contMDiff_flow hV (K := Icc (-2 : ℝ) 3 ×ˢ (univ : Set M))
      (isCompact_Icc.prod isCompact_univ)
      (fun y _ => BoundarylessManifold.isInteriorPoint (I := 𝓘(ℝ, ℝ).prod I))
      (fun y hy => by
        have : y.1 ∉ Icc (-2 : ℝ) 3 := fun h => hy ⟨h, mem_univ _⟩
        change χ y.1 • s y = 0
        rw [hχ0 _ this, zero_smul])
  -- the first coordinate of an orbit moves at unit speed inside `(-1, 2)`
  have hfst : ∀ (y : ℝ × M) (t : ℝ), y.1 ∈ Ioo (-1 : ℝ) 2 → y.1 + t ∈ Ioo (-1 : ℝ) 2 →
      (Θ t y).1 = y.1 + t := by
    intro y t hy ht
    have hg : ∀ t, HasDerivAt (fun t => (Θ t y).1) (χ (Θ t y).1) t := fun t => by
      have := hasDerivAt_fst_of_isMIntegralCurve (hΘint y) t
      rwa [hVfst] at this
    have := eq_add_of_hasDerivAt_cutoff hχ hχ1 hχ0 hg (t := t) (by simpa [hΘ0] using hy)
      (by simpa [hΘ0] using ht)
    simpa [hΘ0] using this
  have hcont : Continuous fun p : ℝ × ℝ × M => Θ p.1 p.2 := hΘ.continuous
  have h01 : ∀ m : M, Θ 1 (0, m) = (1, (Θ 1 (0, m)).2) := fun m =>
    Prod.ext (by simpa using hfst (0, m) 1 (by norm_num) (by norm_num)) rfl
  have h10 : ∀ m : M, Θ (-1) (1, m) = (0, (Θ (-1) (1, m)).2) := fun m =>
    Prod.ext (by simpa using hfst (1, m) (-1) (by norm_num) (by norm_num)) rfl
  -- the time-one map
  let ψ : M ≃ₜ M :=
    { toFun := fun m => (Θ 1 (0, m)).2
      invFun := fun m => (Θ (-1) (1, m)).2
      left_inv := fun m => by
        change (Θ (-1) (1, (Θ 1 (0, m)).2)).2 = m
        rw [← h01, ← hΘadd, neg_add_cancel, hΘ0]
      right_inv := fun m => by
        change (Θ 1 (0, (Θ (-1) (1, m)).2)).2 = m
        rw [← h10, ← hΘadd, add_neg_cancel, hΘ0]
      continuous_toFun := continuous_snd.comp
        (hcont.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id)))
      continuous_invFun := continuous_snd.comp
        (hcont.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))) }
  -- a curve `u ↦ (u, γ u)` tangent to `s` is an orbit of the flow
  have horbit : ∀ γ : ℝ → M, (∀ u, HasMFDerivAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod I) (fun u => (u, γ u)) u
      ((1 : ℝ →L[ℝ] ℝ).smulRight (s (u, γ u)))) → ψ (γ 0) = γ 1 := by
    intro γ hγ
    have hint : IsMIntegralCurveOn (fun u => (u, γ u)) V (Ioo (-1 : ℝ) 2) := by
      intro u hu
      have := (hγ u).hasMFDerivWithinAt (s := Ioo (-1 : ℝ) 2)
      rwa [← hVeq (u, γ u) ⟨hu.1.le, hu.2.le⟩] at this
    have := hΘuniq _ (-1) 2 (by norm_num) hint 1 (by norm_num)
    exact (congrArg Prod.snd this).symm
  refine ⟨ψ, fun i t => ?_, fun x hx => ?_⟩
  · refine horbit (fun u => F u i t) fun u => ?_
    have hd : MDifferentiableAt 𝓘(ℝ, ℝ) I (fun u' => F u' i t) u :=
      ((hF i).comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiableAt (by simp)
    have e : (ContinuousLinearMap.id ℝ ℝ).prod
        (mfderiv 𝓘(ℝ, ℝ) I (fun u' => F u' i t) u : ℝ →L[ℝ] E) =
        (1 : ℝ →L[ℝ] ℝ).smulRight (s (u, F u i t) : ℝ × E) :=
      id_prod_eq_smulRight (E := E) (h1 _) (h2 u i t)
    have := (hasMFDerivAt_id u).prodMk hd.hasMFDerivAt
    exact e ▸ this
  · refine horbit (fun _ => x) fun u => ?_
    have e : (ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] E) =
        (1 : ℝ →L[ℝ] ℝ).smulRight (s (u, x) : ℝ × E) :=
      id_prod_eq_smulRight (E := E) (h1 _) (h3 u x hx)
    have := (hasMFDerivAt_id u).prodMk (hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) (I' := I) x u)
    exact e ▸ this

end Knot.Link
