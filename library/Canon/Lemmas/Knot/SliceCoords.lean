/-
Coordinates of `ℝ⁴` adapted to an immersed surface and to a curve on the unit sphere, and the
disc swept by a strip.
-/
import Canon.Lemmas.Knot.Concordance
import Canon.Lemmas.Knot.CurveFamily
import Canon.Lemmas.Manifold.SphereCone
import Canon.Lemmas.Surface.DiscType
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Coordinates of `ℝ⁴` adapted to a surface and to a curve on the sphere

A smooth surface in the closed unit ball of `ℝ⁴` that meets the unit sphere along a curve has
charts of two kinds: at an interior point the surface is flattened by moving it along two normal
vectors, and at a point of the curve one moves the curve along two normal vectors tangent to the
sphere and uses the distance to the sphere as the remaining coordinate.  This file constructs the
two parametrisations of `ℝ⁴` behind these charts, and proves that their derivatives at the base
point are linear equivalences, so that the inverse function theorem turns them into charts.

## Main results

* `Knot.exists_ne_zero_forall_inner_eq_zero`: fewer vectors than the dimension have a nonzero
  common orthogonal vector.
* `Knot.exists_orthogonal_pair`: two vectors of `ℝ⁴` have two nonzero common orthogonal vectors,
  orthogonal to each other.
* `Knot.exists_normalCoords`: the parametrisation `y ↦ G (y 1, y 0) + y 2 • n₁ + y 3 • n₂` of a
  neighbourhood of a point of a surface immersed by `G`.
* `Knot.exists_radialCoords`: the parametrisation
  `y ↦ (1 - y 0 / 2) • (k (y 1) + y 2 • n₁ + y 3 • n₂) / ‖k (y 1) + y 2 • n₁ + y 3 • n₂‖` of a
  neighbourhood of a point of a curve `k` on the unit sphere, with `‖Γ y‖ = |1 - y 0 / 2|`.
* `Knot.isOfType_image_strip`: the image of the strip `0 ≤ u ≤ 2` under a periodic map of the
  plane that is injective modulo the period for `u < 2` and parametrises a flat disc in polar
  coordinates for `u ≥ 1` is a closed disc.
-/

open scoped ContDiff InnerProductSpace Topology

namespace Knot

/-- In a finite-dimensional real inner product space, a family of fewer vectors than the
dimension has a nonzero common orthogonal vector. -/
theorem exists_ne_zero_forall_inner_eq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (s : Finset E)
    (hs : s.card < Module.finrank ℝ E) : ∃ n : E, n ≠ 0 ∧ ∀ w ∈ s, ⟪w, n⟫_ℝ = 0 := by
  have hK : Submodule.span ℝ (s : Set E) ≠ ⊤ := by
    intro h
    have h1 : Module.finrank ℝ (Submodule.span ℝ (s : Set E)) ≤ s.card :=
      finrank_span_finset_le_card (R := ℝ) s
    rw [h, finrank_top] at h1
    omega
  have hK' : (Submodule.span ℝ (s : Set E))ᗮ ≠ ⊥ := by
    rwa [Ne, Submodule.orthogonal_eq_bot_iff]
  obtain ⟨n, hn, hn0⟩ := (Submodule.ne_bot_iff _).1 hK'
  exact ⟨n, hn0, fun w hw => (Submodule.mem_orthogonal _ _).1 hn w (Submodule.subset_span hw)⟩

/-- Two vectors of `ℝ⁴` have two nonzero common orthogonal vectors that are orthogonal to each
other. -/
theorem exists_orthogonal_pair (w₁ w₂ : EuclideanSpace ℝ (Fin 4)) :
    ∃ n₁ n₂ : EuclideanSpace ℝ (Fin 4), n₁ ≠ 0 ∧ n₂ ≠ 0 ∧ ⟪w₁, n₁⟫_ℝ = 0 ∧ ⟪w₂, n₁⟫_ℝ = 0 ∧
      ⟪w₁, n₂⟫_ℝ = 0 ∧ ⟪w₂, n₂⟫_ℝ = 0 ∧ ⟪n₁, n₂⟫_ℝ = 0 := by
  classical
  obtain ⟨n₁, hn₁, h₁⟩ := exists_ne_zero_forall_inner_eq_zero ({w₁, w₂} : Finset _)
    (lt_of_le_of_lt Finset.card_le_two (by simp))
  obtain ⟨n₂, hn₂, h₂⟩ := exists_ne_zero_forall_inner_eq_zero ({w₁, w₂, n₁} : Finset _)
    (lt_of_le_of_lt Finset.card_le_three (by simp))
  exact ⟨n₁, n₂, hn₁, hn₂, h₁ w₁ (by simp), h₁ w₂ (by simp), h₂ w₁ (by simp), h₂ w₂ (by simp),
    h₂ n₁ (by simp)⟩


/-- **Normal coordinates at a point of an immersed surface in `ℝ⁴`.**  Let `G` be a smooth map
of the plane to `ℝ⁴` whose derivative at `a` is injective.  Then some smooth map `Γ` of `ℝ⁴`
to itself restricts to `y ↦ G (y 1, y 0)` on the plane `y 2 = y 3 = 0`, and its derivative at
the point `(a.2, a.1, 0, 0)` is a linear equivalence: `Γ` moves the surface along two normal
vectors. -/
theorem exists_normalCoords {G : ℝ × ℝ → EuclideanSpace ℝ (Fin 4)} (hG : ContDiff ℝ ∞ G)
    (a : ℝ × ℝ) (hinj : Function.Injective (fderiv ℝ G a)) :
    ∃ (Γ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
      (A : EuclideanSpace ℝ (Fin 4) ≃L[ℝ] EuclideanSpace ℝ (Fin 4)),
      ContDiff ℝ ∞ Γ ∧
      HasFDerivAt Γ (A : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))
        !₂[a.2, a.1, 0, 0] ∧
      ∀ y : EuclideanSpace ℝ (Fin 4), y 2 = 0 → y 3 = 0 → Γ y = G (y 1, y 0) := by
  obtain ⟨n₁, n₂, hn₁, hn₂, h11, h21, h12, h22, hnn⟩ :=
    exists_orthogonal_pair (fderiv ℝ G a (1, 0)) (fderiv ℝ G a (0, 1))
  let P : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ × ℝ :=
    (EuclideanSpace.proj (1 : Fin 4)).prod (EuclideanSpace.proj (0 : Fin 4))
  let L₁ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    (EuclideanSpace.proj (2 : Fin 4)).smulRight n₁
  let L₂ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    (EuclideanSpace.proj (3 : Fin 4)).smulRight n₂
  let B : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    (fderiv ℝ G a).comp P + L₁ + L₂
  have hB : ∀ u, B u = fderiv ℝ G a (u 1, u 0) + u 2 • n₁ + u 3 • n₂ := fun u => rfl
  have horth : ∀ p : ℝ × ℝ, ⟪fderiv ℝ G a p, n₁⟫_ℝ = 0 ∧ ⟪fderiv ℝ G a p, n₂⟫_ℝ = 0 := by
    intro p
    have hp : p = p.1 • ((1 : ℝ), (0 : ℝ)) + p.2 • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [hp, map_add, map_smul, map_smul]
    simp [inner_add_left, inner_smul_left, h11, h21, h12, h22]
  have hBinj : Function.Injective B := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    rw [hB] at hu
    have e2 : u 2 = 0 := by
      have h := congrArg (fun z => ⟪z, n₁⟫_ℝ) hu
      simp only [inner_add_left, inner_smul_left, (horth _).1, inner_zero_left,
        real_inner_comm n₁ n₂, hnn, mul_zero, add_zero, zero_add] at h
      simpa [hn₁] using h
    have e3 : u 3 = 0 := by
      have h := congrArg (fun z => ⟪z, n₂⟫_ℝ) hu
      simp only [inner_add_left, inner_smul_left, (horth _).2, inner_zero_left,
        hnn, mul_zero, add_zero, zero_add] at h
      simpa [hn₂] using h
    rw [e2, e3, zero_smul, zero_smul, add_zero, add_zero] at hu
    have h0 := hinj (hu.trans (map_zero _).symm)
    rw [Prod.mk_eq_zero] at h0
    ext i
    fin_cases i
    · exact h0.2
    · exact h0.1
    · exact e2
    · exact e3
  let A : EuclideanSpace ℝ (Fin 4) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    (LinearEquiv.ofInjectiveEndo (B : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4))
      hBinj).toContinuousLinearEquiv
  have hA : (A : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) = B :=
    ContinuousLinearMap.ext fun u => rfl
  refine ⟨fun y => G (y 1, y 0) + y 2 • n₁ + y 3 • n₂, A, ?_, ?_, ?_⟩
  · have hP : ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 4) => (y 1, y 0) := P.contDiff
    have h2 : ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 4) => y 2 • n₁ := L₁.contDiff
    have h3 : ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 4) => y 3 • n₂ := L₂.contDiff
    exact ((hG.comp hP).add h2).add h3
  · rw [hA]
    have hP : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) => (y 1, y 0)) P
        !₂[a.2, a.1, 0, 0] := P.hasFDerivAt
    have hGa : HasFDerivAt G (fderiv ℝ G a)
        ((fun y : EuclideanSpace ℝ (Fin 4) => (y 1, y 0)) !₂[a.2, a.1, 0, 0]) := by
      have : (fun y : EuclideanSpace ℝ (Fin 4) => (y 1, y 0)) !₂[a.2, a.1, 0, 0] = a := by
        simp
      rw [this]
      exact (hG.differentiable (by simp) a).hasFDerivAt
    have h2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) => y 2 • n₁) L₁
        !₂[a.2, a.1, 0, 0] := L₁.hasFDerivAt
    have h3 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) => y 3 • n₂) L₂
        !₂[a.2, a.1, 0, 0] := L₂.hasFDerivAt
    exact ((HasFDerivAt.comp (g := G) (f := fun y : EuclideanSpace ℝ (Fin 4) => (y 1, y 0))
      !₂[a.2, a.1, 0, 0] hGa hP).add h2).add h3
  · intro y h2 h3
    simp [h2, h3]

/-- **Radial coordinates at a point of a curve on the unit sphere of `ℝ⁴`.**  Let `k` be a smooth
curve on the unit sphere with `k' t₀ ≠ 0`.  Then there are a map `Γ` of `ℝ⁴` to itself, smooth
on an open neighbourhood `V` of the point `(0, t₀, 0, 0)`, with `‖Γ y‖ = |1 - y 0 / 2|` on `V`,
that restricts to `y ↦ (1 - y 0 / 2) • k (y 1)` on the plane `y 2 = y 3 = 0`, and whose
derivative at `(0, t₀, 0, 0)` is a linear equivalence: `Γ` moves the curve along two normal
vectors on the sphere and rescales by the radial coordinate `1 - y 0 / 2`. -/
theorem exists_radialCoords {k : ℝ → EuclideanSpace ℝ (Fin 4)} (hk : ContDiff ℝ ∞ k)
    (hk1 : ∀ t, ‖k t‖ = 1) (t₀ : ℝ) (hd : deriv k t₀ ≠ 0) :
    ∃ (Γ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
      (V : Set (EuclideanSpace ℝ (Fin 4)))
      (A : EuclideanSpace ℝ (Fin 4) ≃L[ℝ] EuclideanSpace ℝ (Fin 4)),
      IsOpen V ∧ !₂[0, t₀, 0, 0] ∈ V ∧ ContDiffOn ℝ ∞ Γ V ∧
      HasFDerivAt Γ (A : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4))
        !₂[0, t₀, 0, 0] ∧
      (∀ y ∈ V, ‖Γ y‖ = |1 - y 0 / 2|) ∧
      ∀ y ∈ V, y 2 = 0 → y 3 = 0 → Γ y = (1 - y 0 / 2) • k (y 1) := by
  obtain ⟨n₁, n₂, hn₁, hn₂, h11, h21, h12, h22, hnn⟩ :=
    exists_orthogonal_pair (k t₀) (deriv k t₀)
  have hkd : HasDerivAt k (deriv k t₀) t₀ := (hk.differentiable (by simp) t₀).hasDerivAt
  -- the velocity of a curve on the sphere is tangent to the sphere
  have hkk : ⟪k t₀, deriv k t₀⟫_ℝ = 0 := by
    have h1 : HasDerivAt (fun t => ‖k t‖ ^ 2) (2 * ⟪k t₀, deriv k t₀⟫_ℝ) t₀ := hkd.norm_sq
    have h2 : (fun t => ‖k t‖ ^ 2) = fun _ => (1 : ℝ) := by
      funext t
      simp [hk1]
    rw [h2] at h1
    have h3 := h1.unique (hasDerivAt_const t₀ (1 : ℝ))
    linarith
  let y₀ : EuclideanSpace ℝ (Fin 4) := !₂[0, t₀, 0, 0]
  let p₀ : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 4)
  let p₁ : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 4)
  let L₁ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    (EuclideanSpace.proj (2 : Fin 4)).smulRight n₁
  let L₂ : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    (EuclideanSpace.proj (3 : Fin 4)).smulRight n₂
  -- the curve, moved along the two normal vectors
  let v : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) := fun y =>
    k (y 1) + y 2 • n₁ + y 3 • n₂
  let v' : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    p₁.smulRight (deriv k t₀) + L₁ + L₂
  have hv' : ∀ u, v' u = u 1 • deriv k t₀ + u 2 • n₁ + u 3 • n₂ := fun u => rfl
  have hv0 : v y₀ = k t₀ := by simp [v, y₀]
  have hvc : ContDiff ℝ ∞ v := by
    have h1 : ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 4) => k (y 1) := hk.comp p₁.contDiff
    have h2 : ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 4) => y 2 • n₁ := L₁.contDiff
    have h3 : ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 4) => y 3 • n₂ := L₂.contDiff
    exact (h1.add h2).add h3
  have hv : HasFDerivAt v v' y₀ := by
    have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) => k (y 1))
        (p₁.smulRight (deriv k t₀)) y₀ := by
      have hp : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) => y 1) p₁ y₀ := p₁.hasFDerivAt
      have hk' : HasDerivAt k (deriv k t₀) ((fun y : EuclideanSpace ℝ (Fin 4) => y 1) y₀) := by
        have : (fun y : EuclideanSpace ℝ (Fin 4) => y 1) y₀ = t₀ := by simp [y₀]
        rw [this]
        exact hkd
      have h := HasFDerivAt.comp (g := k) (f := fun y : EuclideanSpace ℝ (Fin 4) => y 1) y₀
        hk'.hasFDerivAt hp
      refine h.congr_fderiv ?_
      ext u
      simp
    have h2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) => y 2 • n₁) L₁ y₀ :=
      L₁.hasFDerivAt
    have h3 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) => y 3 • n₂) L₂ y₀ :=
      L₂.hasFDerivAt
    exact (h1.add h2).add h3
  -- the norm of `v` is stationary at the base point
  have hin : ∀ u, ⟪k t₀, v' u⟫_ℝ = 0 := by
    intro u
    rw [hv']
    simp [inner_add_right, inner_smul_right, hkk, h11, h12]
  have hρ : HasFDerivAt (fun y => ‖v y‖⁻¹) (0 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ) y₀ := by
    have h1 : HasFDerivAt (fun y => ‖v y‖ ^ 2) (2 • (innerSL ℝ (v y₀)).comp v') y₀ := hv.norm_sq
    have h0 : 2 • (innerSL ℝ (v y₀)).comp v' = (0 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ) := by
      ext u
      simp [hv0, hin u]
    rw [h0] at h1
    obtain ⟨g', hg⟩ : ∃ g', HasDerivAt (fun s : ℝ => (√s)⁻¹) g' ((fun y => ‖v y‖ ^ 2) y₀) := by
      have h2 : (fun y => ‖v y‖ ^ 2) y₀ = 1 := by simp [hv0, hk1]
      rw [h2]
      exact ⟨_, (Real.hasDerivAt_sqrt one_ne_zero).inv (by simp)⟩
    have h3 := hg.comp_hasFDerivAt y₀ h1
    rw [smul_zero] at h3
    refine h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y => ?_)
    show ‖v y‖⁻¹ = (√(‖v y‖ ^ 2))⁻¹
    rw [Real.sqrt_sq (norm_nonneg _)]
  have hN : HasFDerivAt (fun y => ‖v y‖⁻¹ • v y) v' y₀ := by
    refine (hρ.fun_smul hv).congr_fderiv ?_
    simp [hv0, hk1]
  have hc : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) => 1 - y 0 / 2)
      (-((1 / 2 : ℝ) • p₀)) y₀ := by
    have hp : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) => y 0) p₀ y₀ := p₀.hasFDerivAt
    refine ((hp.fun_const_smul (1 / 2 : ℝ)).const_sub 1).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y => ?_)
    show 1 - y 0 / 2 = 1 - (1 / 2 : ℝ) • y 0
    rw [smul_eq_mul]
    ring
  let B : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    v' + (-((1 / 2 : ℝ) • p₀)).smulRight (k t₀)
  have hB : ∀ u, B u = u 1 • deriv k t₀ + u 2 • n₁ + u 3 • n₂ + (-(1 / 2 * u 0)) • k t₀ :=
    fun u => rfl
  have hΓ : HasFDerivAt (fun y => (1 - y 0 / 2) • ‖v y‖⁻¹ • v y) B y₀ := by
    refine (hc.fun_smul hN).congr_fderiv ?_
    simp [B, hv0, hk1, y₀]
  have hkn : ⟪k t₀, k t₀⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, hk1]
    norm_num
  have hBinj : Function.Injective B := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    rw [hB] at hu
    have e2 : u 2 = 0 := by
      have h := congrArg (fun z => ⟪z, n₁⟫_ℝ) hu
      simp only [inner_add_left, inner_smul_left, h11, h21, inner_zero_left,
        real_inner_comm n₁ n₂, hnn, mul_zero, add_zero, zero_add] at h
      simpa [hn₁] using h
    have e3 : u 3 = 0 := by
      have h := congrArg (fun z => ⟪z, n₂⟫_ℝ) hu
      simp only [inner_add_left, inner_smul_left, h12, h22, inner_zero_left,
        hnn, mul_zero, add_zero, zero_add] at h
      simpa [hn₂] using h
    have e0 : u 0 = 0 := by
      have h := congrArg (fun z => ⟪k t₀, z⟫_ℝ) hu
      simp only [inner_add_right, inner_smul_right, hkk, h11, h12, hkn, inner_zero_right,
        mul_zero, add_zero, zero_add, mul_one] at h
      linarith
    have e1 : u 1 = 0 := by
      rw [e2, e3, e0] at hu
      simpa [hd] using hu
    ext i
    fin_cases i
    · exact e0
    · exact e1
    · exact e2
    · exact e3
  let A : EuclideanSpace ℝ (Fin 4) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    (LinearEquiv.ofInjectiveEndo (B : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4))
      hBinj).toContinuousLinearEquiv
  have hA : (A : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) = B :=
    ContinuousLinearMap.ext fun u => rfl
  refine ⟨fun y => (1 - y 0 / 2) • ‖v y‖⁻¹ • v y, {y | v y ≠ 0}, A,
    isOpen_ne.preimage hvc.continuous, ?_, ?_, hA ▸ hΓ, ?_, ?_⟩
  · show v y₀ ≠ 0
    rw [hv0, ← norm_ne_zero_iff, hk1]
    exact one_ne_zero
  · have h1 : ContDiffOn ℝ ∞ (fun y => ‖v y‖⁻¹ • v y) {y | v y ≠ 0} :=
      Manifold.SphereCone.contDiffOn_norm_inv_smul.comp hvc.contDiffOn fun y hy => hy
    have h2 : ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 4) => 1 - y 0 / 2 :=
      contDiff_const.sub (p₀.contDiff.div_const 2)
    exact h2.contDiffOn.smul h1
  · intro y hy
    have hy' : ‖v y‖ ≠ 0 := norm_ne_zero_iff.2 hy
    rw [norm_smul, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hy', mul_one, Real.norm_eq_abs]
  · intro y _ h2 h3
    have hvy : v y = k (y 1) := by simp [v, h2, h3]
    show (1 - y 0 / 2) • ‖v y‖⁻¹ • v y = (1 - y 0 / 2) • k (y 1)
    rw [hvy, hk1, inv_one, one_smul]

/-! ### The disc swept by a strip -/

/-- **A capped annulus is a disc.**  Let `G` be a smooth map of the plane to `ℝ⁴`, of period `2π`
in its first variable, that is injective modulo the period and nowhere zero on the strip
`0 ≤ u < 2`, and that for `u ≥ 1` is the polar parametrisation
`(t, u) ↦ (1 - u / 2) • (cos t, sin t, 0, 0)` of a flat disc.  Then the image of the strip
`0 ≤ u ≤ 2` is a closed disc: a surface of genus zero with one boundary circle and no punctures.
The homeomorphism from the closed unit disc of `ℂ` is `z ↦ G (arg z, 2 * (1 - ‖z‖))`. -/
theorem isOfType_image_strip {G : ℝ × ℝ → EuclideanSpace ℝ (Fin 4)} (hG : ContDiff ℝ ∞ G)
    (hper : ∀ t u, G (t + 2 * Real.pi, u) = G (t, u))
    (hinj : ∀ s t u v, 0 ≤ u → u < 2 → 0 ≤ v → v < 2 → G (s, u) = G (t, v) →
      u = v ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi))
    (hne : ∀ t u, 0 ≤ u → u < 2 → G (t, u) ≠ 0)
    (hflat : ∀ t u, 1 ≤ u → G (t, u) = (1 - u / 2) • !₂[Real.cos t, Real.sin t, 0, 0]) :
    Surface.IsOfType ↥(G '' (Set.univ ×ˢ Set.Icc (0 : ℝ) 2)) 0 1 0 := by
  -- the parametrisation of the image by the closed unit disc, in polar coordinates
  let g : ℂ → EuclideanSpace ℝ (Fin 4) := fun z => G (Complex.arg z, 2 * (1 - ‖z‖))
  have hgsmall : ∀ z : ℂ, ‖z‖ ≤ 1 / 2 → g z = !₂[z.re, z.im, 0, 0] := by
    intro z hz
    show G (Complex.arg z, 2 * (1 - ‖z‖)) = _
    rw [hflat _ _ (by linarith)]
    have h1 : 1 - 2 * (1 - ‖z‖) / 2 = ‖z‖ := by ring
    rw [h1]
    ext i
    fin_cases i <;> simp [Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg]
  have hg0 : g 0 = 0 := by
    rw [hgsmall 0 (by simp)]
    ext i
    fin_cases i <;> simp
  have hd : Continuous (Annulus.descent G) :=
    (Annulus.contMDiff_descent (Link.contMDiff_prod_iff_contDiff.2 hG) hper).continuous
  have hgc : Continuous g := by
    rw [continuous_iff_continuousAt]
    intro z
    by_cases hz : z = 0
    · subst hz
      have hev : (fun z : ℂ => (!₂[z.re, z.im, 0, 0] : EuclideanSpace ℝ (Fin 4))) =ᶠ[𝓝 0] g := by
        filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)] with z hz
        exact (hgsmall z (mem_ball_zero_iff.1 hz).le).symm
      refine ContinuousAt.congr ?_ hev
      have : Continuous fun z : ℂ => (!₂[z.re, z.im, 0, 0] : EuclideanSpace ℝ (Fin 4)) := by
        fun_prop
      exact this.continuousAt
    · -- away from the origin the parametrisation factors through the cylinder
      let c : {w : ℂ // w ≠ 0} → Circle × ℝ := fun w =>
        (⟨(w : ℂ) / ‖(w : ℂ)‖, by
          rw [Submonoid.unitSphere, Submonoid.mem_mk, Subsemigroup.mem_mk, mem_sphere_zero_iff_norm,
            norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 w.2)]⟩,
          2 * (1 - ‖(w : ℂ)‖))
      have hc : Continuous c := by
        refine Continuous.prodMk (Continuous.subtype_mk ?_ _) (by fun_prop)
        exact continuous_subtype_val.div
          (Complex.continuous_ofReal.comp (continuous_norm.comp continuous_subtype_val))
          fun w => Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 w.2)
      have hgc' : Set.domRestrict {w : ℂ | w ≠ 0} g = Annulus.descent G ∘ c := by
        funext w
        show G (Complex.arg (w : ℂ), _) = G (Complex.arg ((w : ℂ) / ‖(w : ℂ)‖), _)
        rw [div_eq_mul_inv, ← Complex.ofReal_inv,
          Complex.arg_mul_real (inv_pos.2 (norm_pos_iff.2 w.2))]
      have hon : ContinuousOn g {w : ℂ | w ≠ 0} := by
        rw [continuousOn_iff_continuous_domRestrict, hgc']
        exact hd.comp hc
      exact hon.continuousAt (isOpen_ne.mem_nhds hz)
  -- injectivity on the closed disc
  have hrange : ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ 1 → 0 ≤ 2 * (1 - ‖z‖) ∧ 2 * (1 - ‖z‖) < 2 := by
    intro z hz hz1
    have := norm_pos_iff.2 hz
    constructor <;> linarith
  have hginj : ∀ z w : ℂ, ‖z‖ ≤ 1 → ‖w‖ ≤ 1 → g z = g w → z = w := by
    intro z w hz hw h
    by_cases hz0 : z = 0
    · subst hz0
      by_contra hw0
      have hw0' : w ≠ 0 := fun h' => hw0 h'.symm
      rw [hg0] at h
      exact hne _ _ (hrange w hw0' hw).1 (hrange w hw0' hw).2 h.symm
    · by_cases hw0 : w = 0
      · subst hw0
        rw [hg0] at h
        exact absurd h (hne _ _ (hrange z hz0 hz).1 (hrange z hz0 hz).2)
      · obtain ⟨huv, k, hk⟩ := hinj _ _ _ _ (hrange z hz0 hz).1 (hrange z hz0 hz).2
          (hrange w hw0 hw).1 (hrange w hw0 hw).2 h
        refine Complex.ext_norm_arg (by linarith) ?_
        have h1 := Complex.neg_pi_lt_arg z
        have h2 := Complex.arg_le_pi z
        have h3 := Complex.neg_pi_lt_arg w
        have h4 := Complex.arg_le_pi w
        have hk0 : k = 0 := by
          have hpi := Real.pi_pos
          have hlt : (-1 : ℝ) < k := by
            by_contra hcon
            push Not at hcon
            nlinarith
          have hgt : (k : ℝ) < 1 := by
            by_contra hcon
            push Not at hcon
            nlinarith
          have hlt' : (-1 : ℤ) < k := by exact_mod_cast hlt
          have hgt' : k < (1 : ℤ) := by exact_mod_cast hgt
          omega
        rw [hk0] at hk
        simp at hk
        linarith
  -- the image of the closed disc is the image of the strip
  have himg : g '' Metric.closedBall (0 : ℂ) 1 = G '' (Set.univ ×ˢ Set.Icc (0 : ℝ) 2) := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      have hz1 : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.1 hz
      have hz0 := norm_nonneg z
      exact ⟨(Complex.arg z, 2 * (1 - ‖z‖)), ⟨trivial, by constructor <;> linarith⟩, rfl⟩
    · rintro ⟨⟨t, u⟩, ⟨-, hu0, hu2⟩, rfl⟩
      replace hu0 : 0 ≤ u := hu0
      replace hu2 : u ≤ 2 := hu2
      rcases eq_or_lt_of_le hu2 with h2 | h2
      · refine ⟨0, by simp, ?_⟩
        rw [hg0, h2, hflat t 2 (by norm_num)]
        simp
      · have hr : 0 < 1 - u / 2 := by linarith
        refine ⟨((1 - u / 2 : ℝ) : ℂ) * (Circle.exp t : ℂ), ?_, ?_⟩
        · rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le,
            Circle.norm_coe]
          linarith
        · show G (Complex.arg _, 2 * (1 - ‖((1 - u / 2 : ℝ) : ℂ) * (Circle.exp t : ℂ)‖)) = G (t, u)
          rw [Complex.arg_real_mul _ hr, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le,
            Circle.norm_coe, mul_one]
          have hu : 2 * (1 - (1 - u / 2)) = u := by ring
          rw [hu]
          exact Annulus.descent_exp hper t u
  -- a continuous bijection from a compact space is a homeomorphism
  have hcpt : CompactSpace (Metric.closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
  let f : Metric.closedBall (0 : ℂ) 1 → EuclideanSpace ℝ (Fin 4) := fun z => g z
  have hfc : Continuous f := hgc.comp continuous_subtype_val
  have hfi : Function.Injective f := fun z w h =>
    Subtype.ext (hginj z w (mem_closedBall_zero_iff.1 z.2) (mem_closedBall_zero_iff.1 w.2) h)
  have hfr : Set.range f = G '' (Set.univ ×ˢ Set.Icc (0 : ℝ) 2) := by
    rw [← himg]
    ext y
    simp [f]
  exact Surface.isOfType_closedBall_complex.of_homeomorph
    ((hfc.isClosedEmbedding hfi).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hfr))

end Knot
