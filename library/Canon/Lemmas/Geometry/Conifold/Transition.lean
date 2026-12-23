/-
The conifold transition as a diffeomorphism of ends, and the periods of its discrepancy.
-/
import Canon.Lemmas.Geometry.Conifold.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Properties of the conifold transition

The unit cotangent bundle of the three-sphere is trivialised by quaternion multiplication, the
transition is a diffeomorphism `T^*S³ ∖ S³ → X ∖ P`, and for a Kähler form `η` the discrepancy
`Ψ^*η - ω₀` is closed with period the area of `P` on every fibre sphere: the images of the fibre
spheres are homotopic to `P` inside `X`, where `η` is closed.

## Main results

* `ConifoldTransition.conifoldMap_conifoldInverse`: the inverse is two-sided.
* `ConifoldTransition.sphereIntegral_eq_of_closed`: the integral of a closed form over a sphere
  does not change in a homotopy.
* `ConifoldTransition.sphereIntegral_extDeriv`: an exact form integrates to zero over a sphere.
* `ConifoldTransition.transition_properties`: the properties of the transition together.
* `ConifoldTransition.sphereIntegral_rotated_fibre`: the period of a closed form does not depend on
  the fibre.
-/

open scoped RealInnerProductSpace ContDiff Matrix Topology
open Real Filter MeasureTheory

noncomputable section

namespace ConifoldTransition

/-! ### The trivialisation of the unit cotangent bundle -/

/-- The unit cotangent bundle of `S³` is diffeomorphic to `S² × S³`, by `(q, p) ↦ (p q̄, q)` in
quaternions. -/
theorem exists_unitCotangent_trivialisation :
    ∃ (h : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) →
          EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 4))
      (h' : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 4) →
          EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)),
      ContDiff ℝ ∞ h ∧ ContDiff ℝ ∞ h' ∧
      Set.MapsTo h {x | x ∈ cotangentSphere ∧ ‖x.2‖ = 1}
        (Metric.sphere 0 1 ×ˢ Metric.sphere 0 1) ∧
      Set.MapsTo h' (Metric.sphere 0 1 ×ˢ Metric.sphere 0 1)
        {x | x ∈ cotangentSphere ∧ ‖x.2‖ = 1} ∧
      Set.InvOn h' h {x | x ∈ cotangentSphere ∧ ‖x.2‖ = 1}
        (Metric.sphere 0 1 ×ˢ Metric.sphere 0 1) := by
  let h : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) →
      EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 4) := fun x =>
    (!₂[x.2 1 * x.1 0 - x.2 0 * x.1 1 - x.2 2 * x.1 3 + x.2 3 * x.1 2,
      x.2 2 * x.1 0 - x.2 0 * x.1 2 - x.2 3 * x.1 1 + x.2 1 * x.1 3,
      x.2 3 * x.1 0 - x.2 0 * x.1 3 - x.2 1 * x.1 2 + x.2 2 * x.1 1], x.1)
  let h' : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 4) →
      EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) := fun y =>
    (y.2, !₂[-(y.1 0 * y.2 1 + y.1 1 * y.2 2 + y.1 2 * y.2 3),
      y.1 0 * y.2 0 + y.1 1 * y.2 3 - y.1 2 * y.2 2,
      -(y.1 0 * y.2 3) + y.1 1 * y.2 0 + y.1 2 * y.2 1,
      y.1 0 * y.2 2 - y.1 1 * y.2 1 + y.1 2 * y.2 0])
  have hU : ∀ x, x ∈ cotangentSphere ∧ ‖x.2‖ = 1 →
      x.1 0 ^ 2 + x.1 1 ^ 2 + x.1 2 ^ 2 + x.1 3 ^ 2 = 1 ∧
      x.2 0 ^ 2 + x.2 1 ^ 2 + x.2 2 ^ 2 + x.2 3 ^ 2 = 1 ∧
      x.1 0 * x.2 0 + x.1 1 * x.2 1 + x.1 2 * x.2 2 + x.1 3 * x.2 3 = 0 := fun x hx => by
    have h1 := EuclideanSpace.real_norm_sq_eq x.1
    have h2 := EuclideanSpace.real_norm_sq_eq x.2
    have h3 := hx.1.2
    rw [hx.1.1, Fin.sum_univ_four, one_pow] at h1
    rw [hx.2, Fin.sum_univ_four, one_pow] at h2
    simp [PiLp.inner_apply, Fin.sum_univ_four] at h3
    exact ⟨h1.symm, h2.symm, by linarith⟩
  have hS : ∀ y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ×ˢ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      y.1 0 ^ 2 + y.1 1 ^ 2 + y.1 2 ^ 2 = 1 ∧
      y.2 0 ^ 2 + y.2 1 ^ 2 + y.2 2 ^ 2 + y.2 3 ^ 2 = 1 := fun y hy => by
    have h1 := EuclideanSpace.real_norm_sq_eq y.1
    have h2 := EuclideanSpace.real_norm_sq_eq y.2
    rw [mem_sphere_zero_iff_norm.1 hy.1, Fin.sum_univ_three, one_pow] at h1
    rw [mem_sphere_zero_iff_norm.1 hy.2, Fin.sum_univ_four, one_pow] at h2
    exact ⟨h1.symm, h2.symm⟩
  refine ⟨h, h', ?_, ?_, fun x hx => ?_, fun y hy => ?_, fun x hx => ?_, fun y hy => ?_⟩
  · refine ContDiff.prodMk ((contDiff_piLp 2).2 fun i => ?_) contDiff_fst
    fin_cases i <;> simp <;> fun_prop
  · refine contDiff_snd.prodMk ((contDiff_piLp 2).2 fun i => ?_)
    fin_cases i <;> simp <;> fun_prop
  · obtain ⟨h1, h2, h3⟩ := hU x hx
    refine ⟨mem_sphere_zero_iff_norm.2 ((pow_eq_one_iff_of_nonneg (norm_nonneg _)
      two_ne_zero).1 ?_), mem_sphere_zero_iff_norm.2 hx.1.1⟩
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    simp [h]
    linear_combination (x.2 0 ^ 2 + x.2 1 ^ 2 + x.2 2 ^ 2 + x.2 3 ^ 2) * h1 + h2 -
      (x.1 0 * x.2 0 + x.1 1 * x.2 1 + x.1 2 * x.2 2 + x.1 3 * x.2 3) * h3
  · obtain ⟨h1, h2⟩ := hS y hy
    refine ⟨⟨mem_sphere_zero_iff_norm.1 hy.2, ?_⟩, (pow_eq_one_iff_of_nonneg (norm_nonneg _)
      two_ne_zero).1 ?_⟩
    · simp [h', PiLp.inner_apply, Fin.sum_univ_four]
      ring
    · rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]
      simp [h']
      linear_combination (y.2 0 ^ 2 + y.2 1 ^ 2 + y.2 2 ^ 2 + y.2 3 ^ 2) * h1 + h2
  · obtain ⟨h1, h2, h3⟩ := hU x hx
    refine Prod.ext rfl ?_
    ext k
    fin_cases k <;> simp [h, h']
    · linear_combination x.2 0 * h1 - x.1 0 * h3
    · linear_combination x.2 1 * h1 - x.1 1 * h3
    · linear_combination x.2 2 * h1 - x.1 2 * h3
    · linear_combination x.2 3 * h1 - x.1 3 * h3
  · obtain ⟨h1, h2⟩ := hS y hy
    refine Prod.ext ?_ rfl
    ext k
    fin_cases k <;> simp [h, h']
    · linear_combination y.1 0 * h2
    · linear_combination y.1 1 * h2
    · linear_combination y.1 2 * h2

/-! ### The transition is a diffeomorphism -/

/-- The determinant vanishes on the resolved conifold. -/
theorem det_eq_zero {n : Fin 3 → ℝ} {W : Fin 2 → Fin 2 → ℂ} (h : (n, W) ∈ resolvedConifold) :
    W 0 0 * W 1 1 - W 0 1 * W 1 0 = 0 := by
  obtain ⟨-, h⟩ := (mem_resolvedConifold_iff n W).1 h
  obtain ⟨a, b⟩ := h 0
  obtain ⟨a', b'⟩ := h 1
  have h1 : (1 - n 2 : ℂ) * (W 0 0 * W 1 1 - W 0 1 * W 1 0) = 0 := by
    linear_combination (-W 1 1) * a + W 1 0 * a'
  have h2 : (1 + n 2 : ℂ) * (W 0 0 * W 1 1 - W 0 1 * W 1 0) = 0 := by
    linear_combination W 0 1 * b - W 0 0 * b'
  linear_combination h1 / 2 + h2 / 2

/-- The inverse lands in `T^*S³ ∖ S³` and the transition takes it back. -/
theorem conifoldMap_conifoldInverse {x : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)}
    (hx : x ∈ resolvedConifold \ zeroSection) :
    conifoldInverse x ∈ cotangentSphere ∧ (conifoldInverse x).2 ≠ 0 ∧
      conifoldMap (conifoldInverse x) = x := by
  obtain ⟨n, W⟩ := x
  have hW : W ≠ 0 := fun h => hx.2 ⟨hx.1, h⟩
  obtain ⟨z, hz⟩ : ∃ z, z = quadricPoint W := ⟨_, rfl⟩
  have hzW : quadricMatrix z = W := hz ▸ quadricMatrix_quadricPoint W
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = √((∑ i, ∑ j, Complex.normSq (W i j)) / 4) := ⟨_, rfl⟩
  have hsq : z 0 * z 0 + z 1 * z 1 + z 2 * z 2 + z 3 * z 3 = 0 := by
    have h := det_eq_zero hx.1
    rw [← hzW] at h
    simp [quadricMatrix] at h
    linear_combination h + (z 1 * z 1 + z 3 * z 3) * Complex.I_mul_I
  have hre := congrArg Complex.re hsq
  have him := congrArg Complex.im hsq
  simp at hre him
  have hT : ∑ i, ∑ j, Complex.normSq (W i j) =
      4 * ((z 0).re ^ 2 + (z 1).re ^ 2 + (z 2).re ^ 2 + (z 3).re ^ 2) := by
    rw [← hzW]
    simp [quadricMatrix, Fin.sum_univ_two, Complex.normSq_apply]
    linear_combination (-2) * hre
  have hpos : 0 < ∑ i, ∑ j, Complex.normSq (W i j) := by
    refine (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      Complex.normSq_nonneg _).lt_of_ne fun e => hW <| funext fun i => funext fun j =>
      Complex.normSq_eq_zero.1 <|
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ => Complex.normSq_nonneg _).1
          ((Finset.sum_eq_zero_iff_of_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
            Complex.normSq_nonneg _).1 e.symm i (Finset.mem_univ i)) j (Finset.mem_univ j)
  have hρ0 : 0 < ρ := hρ ▸ sqrt_pos.2 (div_pos hpos four_pos)
  have hρ2 : ρ ^ 2 = (z 0).re ^ 2 + (z 1).re ^ 2 + (z 2).re ^ 2 + (z 3).re ^ 2 := by
    rw [hρ, sq_sqrt (div_pos hpos four_pos).le, hT]
    ring
  have hq : ∀ k, (conifoldInverse (n, W)).1 k = (z k).re / ρ := fun k => by
    simp [conifoldInverse, hρ, hz]
  have hp : ∀ k, (conifoldInverse (n, W)).2 k = -((z k).im * ρ) := fun k => by
    simp [conifoldInverse, hρ, hz]
  have hn : ‖(conifoldInverse (n, W)).2‖ = ρ ^ 2 := by
    rw [← pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four, hp, hp, hp, hp]
    linear_combination -ρ ^ 2 * hre - ρ ^ 2 * hρ2
  have hmem : conifoldInverse (n, W) ∈ cotangentSphere := by
    refine ⟨(pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 ?_, ?_⟩
    · rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four, hq, hq, hq, hq]
      field_simp
      linarith
    · simp [PiLp.inner_apply, Fin.sum_univ_four, hq, hp]
      field_simp
      linarith
  have hcone : conePoint (conifoldInverse (n, W)) = z := by
    funext k
    have hs : √‖(conifoldInverse (n, W)).2‖ = ρ := by rw [hn, sqrt_sq hρ0.le]
    apply Complex.ext <;> simp [conePoint, hs, hq, hp] <;> field_simp
  refine ⟨hmem, fun e => ?_, ?_⟩
  · rw [e, norm_zero] at hn
    exact (pow_pos hρ0 2).ne hn
  · rw [conifoldMap_eq hmem fun e => by rw [e, norm_zero] at hn; exact (pow_pos hρ0 2).ne hn]
    simp only [coneLift, hcone, hzW, columnLine_eq hx.1 hW]

/-! ### Integrals over the coordinate rectangle -/

/-- The iterated integrals of a continuous function agree. -/
theorem intervalIntegral_swap_of_continuous {F : ℝ → ℝ → ℝ} (hF : Continuous F.uncurry)
    (a b c d : ℝ) : (∫ x in a..b, ∫ y in c..d, F x y) = ∫ y in c..d, ∫ x in a..b, F x y :=
  intervalIntegral_intervalIntegral_swap
    ((hF.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (Set.prod_mono Set.uIoc_subset_uIcc Set.uIoc_subset_uIcc))

/-- A curl integrates to zero over the rectangle if the first function vanishes at both polar
angles and the second has equal values at both azimuths. -/
theorem integral_curl_eq_zero {A B : ℝ × ℝ → ℝ} (hA : ContDiff ℝ 1 A) (hB : ContDiff ℝ 1 B)
    (h0 : ∀ φ, A (0, φ) = 0) (hπ : ∀ φ, A (π, φ) = 0)
    (hper : ∀ θ, B (θ, 2 * π) = B (θ, 0)) :
    (∫ θ in (0 : ℝ)..π, ∫ φ in (0 : ℝ)..(2 * π),
      (fderiv ℝ A (θ, φ) (1, 0) - fderiv ℝ B (θ, φ) (0, 1))) = 0 := by
  have cA : Continuous fun p => fderiv ℝ A p (1, 0) :=
    (hA.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have cB : Continuous fun p => fderiv ℝ B p (0, 1) :=
    (hB.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hin : ∀ θ : ℝ, (∫ φ in (0 : ℝ)..(2 * π), fderiv ℝ B (θ, φ) (0, 1)) = 0 := fun θ => by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun φ => B (θ, φ))
      (fun φ _ => (hB.differentiable one_ne_zero (θ, φ)).hasFDerivAt.comp_hasDerivAt φ
        ((hasDerivAt_const φ θ).prodMk (hasDerivAt_id φ)))
      ((cB.comp (Continuous.prodMk_right θ)).intervalIntegrable _ _), hper, sub_self]
  have hout : ∀ φ : ℝ, (∫ θ in (0 : ℝ)..π, fderiv ℝ A (θ, φ) (1, 0)) = 0 := fun φ => by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun θ => A (θ, φ))
      (fun θ _ => (hA.differentiable one_ne_zero (θ, φ)).hasFDerivAt.comp_hasDerivAt θ
        ((hasDerivAt_id θ).prodMk (hasDerivAt_const θ φ)))
      ((cA.comp (Continuous.prodMk_left φ)).intervalIntegrable _ _), h0, hπ, sub_self]
  have hsub : ∀ θ : ℝ, (∫ φ in (0 : ℝ)..(2 * π),
      (fderiv ℝ A (θ, φ) (1, 0) - fderiv ℝ B (θ, φ) (0, 1))) =
      ∫ φ in (0 : ℝ)..(2 * π), fderiv ℝ A (θ, φ) (1, 0) := fun θ => by
    rw [intervalIntegral.integral_sub, hin, sub_zero]
    exacts [(cA.comp (Continuous.prodMk_right θ)).intervalIntegrable _ _,
      (cB.comp (Continuous.prodMk_right θ)).intervalIntegrable _ _]
  simp only [hsub]
  rw [intervalIntegral_swap_of_continuous (F := fun θ φ => fderiv ℝ A (θ, φ) (1, 0)) cA]
  simp [hout]

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Smooth maps are twice differentiable, as pulling back forms asks. -/
theorem minSmoothness_two_le : minSmoothness ℝ 2 ≤ ∞ := by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact WithTop.coe_le_coe.mpr le_top

/-- A two-form on two moving vectors varies smoothly. -/
theorem contDiff_twoForm_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {n : WithTop ℕ∞}
    {η : X → V [⋀^Fin 2]→L[ℝ] ℝ} (hη : ContDiff ℝ n η) {a b : X → V} (ha : ContDiff ℝ n a)
    (hb : ContDiff ℝ n b) : ContDiff ℝ n fun x => η x ![a x, b x] := by
  let L := (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := V) (F := ℝ)
    (0 : Fin 1)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let C : (V [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] V →L[ℝ] V [⋀^Fin 1]→L[ℝ] ℝ :=
    ContinuousAlternatingMap.curryLeftLI.toContinuousLinearMap
  convert (L.contDiff.comp ((C.contDiff.comp hη).clm_apply ha)).clm_apply hb using 1
  funext x
  simp [L, C, ContinuousAlternatingMap.ofSubsingletonLIE]
  exact congrArg (η x) (funext fun i => by fin_cases i <;> rfl)

/-- A one-form on a moving vector varies smoothly. -/
theorem contDiff_oneForm_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {n : WithTop ℕ∞}
    {l : X → V [⋀^Fin 1]→L[ℝ] ℝ} (hl : ContDiff ℝ n l) {a : X → V} (ha : ContDiff ℝ n a) :
    ContDiff ℝ n fun x => l x ![a x] := by
  let L := (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := V) (F := ℝ)
    (0 : Fin 1)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  convert (L.contDiff.comp hl).clm_apply ha using 1
  funext x
  simp [L, ContinuousAlternatingMap.ofSubsingletonLIE]
  exact congrArg (l x) (funext fun i => by fin_cases i; rfl)

/-- The exterior derivative of a one-form on two vectors. -/
theorem extDeriv_one_apply {ξ : V → V [⋀^Fin 1]→L[ℝ] ℝ} {x : V} (h : DifferentiableAt ℝ ξ x)
    (u v : V) : extDeriv ξ x ![u, v] =
      fderiv ℝ (fun y => ξ y ![v]) x u - fderiv ℝ (fun y => ξ y ![u]) x v := by
  rw [extDeriv_apply h, Fin.sum_univ_two,
    show Fin.removeNth 0 ![u, v] = ![v] from funext fun i => by fin_cases i; rfl,
    show Fin.removeNth 1 ![u, v] = ![u] from funext fun i => by fin_cases i; rfl]
  simp [sub_eq_add_neg]

/-- The exterior derivative of a two-form on three vectors. -/
theorem extDeriv_two_apply {ξ : V → V [⋀^Fin 2]→L[ℝ] ℝ} {x : V} (h : DifferentiableAt ℝ ξ x)
    (u v w : V) : extDeriv ξ x ![u, v, w] =
      fderiv ℝ (fun y => ξ y ![v, w]) x u - fderiv ℝ (fun y => ξ y ![u, w]) x v +
        fderiv ℝ (fun y => ξ y ![u, v]) x w := by
  rw [extDeriv_apply h, Fin.sum_univ_three,
    show Fin.removeNth 0 ![u, v, w] = ![v, w] from funext fun i => by fin_cases i <;> rfl,
    show Fin.removeNth 1 ![u, v, w] = ![u, w] from funext fun i => by fin_cases i <;> rfl,
    show Fin.removeNth 2 ![u, v, w] = ![u, v] from funext fun i => by fin_cases i <;> rfl]
  simp [sub_eq_add_neg]

/-- The partial derivatives of a parametrised surface. -/
theorem deriv_partial {G : ℝ × ℝ → V} (hG : Differentiable ℝ G) (θ φ : ℝ) :
    deriv (fun t => G (t, φ)) θ = fderiv ℝ G (θ, φ) (1, 0) ∧
      deriv (fun t => G (θ, t)) φ = fderiv ℝ G (θ, φ) (0, 1) :=
  ⟨((hG (θ, φ)).hasFDerivAt.comp_hasDerivAt θ
      ((hasDerivAt_id θ).prodMk (hasDerivAt_const θ φ))).deriv,
    ((hG (θ, φ)).hasFDerivAt.comp_hasDerivAt φ
      ((hasDerivAt_const φ θ).prodMk (hasDerivAt_id φ))).deriv⟩

/-- The integral of an exact form over a parametrised sphere vanishes. -/
theorem sphereIntegral_extDeriv {l : V → V [⋀^Fin 1]→L[ℝ] ℝ} {O : Set V} (hO : IsOpen O)
    (hl : ContDiffOn ℝ ∞ l O) {G : ℝ × ℝ → V} (hG : ContDiff ℝ ∞ G) (hGO : ∀ p, G p ∈ O)
    (hpole : ∀ φ, fderiv ℝ G (0, φ) (0, 1) = 0 ∧ fderiv ℝ G (π, φ) (0, 1) = 0)
    (hper : ∀ θ, G (θ, 2 * π) = G (θ, 0)) :
    sphereIntegral (extDeriv l) (fun θ φ => G (θ, φ)) = 0 := by
  obtain ⟨ξ, hξ⟩ : ∃ ξ : ℝ × ℝ → (ℝ × ℝ) [⋀^Fin 1]→L[ℝ] ℝ,
      ξ = fun p => (l (G p)).compContinuousLinearMap (fderiv ℝ G p) := ⟨_, rfl⟩
  have hξa : ∀ p u, ξ p ![u] = l (G p) ![fderiv ℝ G p u] := fun p u => by
    rw [hξ, ContinuousAlternatingMap.compContinuousLinearMap_apply]
    exact congrArg _ (funext fun i => by fin_cases i; rfl)
  have hdl : ∀ p, DifferentiableAt ℝ l (G p) := fun p =>
    (hl.contDiffAt (hO.mem_nhds (hGO p))).differentiableAt (by simp)
  have hdξ : ∀ p, DifferentiableAt ℝ ξ p := fun p => by
    rw [hξ]
    exact (DifferentiableAt.comp p (hdl p) (hG.differentiable (by simp) p)
      ).continuousAlternatingMapCompContinuousLinearMap
        ((hG.fderiv_right (m := 1) (WithTop.coe_le_coe.mpr le_top)).differentiable one_ne_zero p)
  have hA : ∀ u, ContDiff ℝ 1 fun p => ξ p ![u] := fun u => by
    simp only [hξa]
    exact contDiff_oneForm_apply
      ((hl.comp_contDiff hG hGO).of_le (by simp))
      ((hG.fderiv_right (m := 1) (WithTop.coe_le_coe.mpr le_top)).clm_apply contDiff_const)
  have key : ∀ θ φ, extDeriv l (G (θ, φ))
      ![deriv (fun t => G (t, φ)) θ, deriv (fun t => G (θ, t)) φ] =
      fderiv ℝ (fun p => ξ p ![(0, 1)]) (θ, φ) (1, 0) -
        fderiv ℝ (fun p => ξ p ![(1, 0)]) (θ, φ) (0, 1) := fun θ φ => by
    rw [← extDeriv_one_apply (hdξ _), hξ,
      extDeriv_pullback (hdl _) hG.contDiffAt minSmoothness_two_le,
      ContinuousAlternatingMap.compContinuousLinearMap_apply,
      (deriv_partial (hG.differentiable (by simp)) θ φ).1,
      (deriv_partial (hG.differentiable (by simp)) θ φ).2]
    exact congrArg _ (funext fun i => by fin_cases i <;> rfl)
  have hd : ∀ θ, fderiv ℝ G (θ, 2 * π) (1, 0) = fderiv ℝ G (θ, 0) (1, 0) := fun θ => by
    rw [← (deriv_partial (hG.differentiable (by simp)) θ _).1,
      ← (deriv_partial (hG.differentiable (by simp)) θ _).1]
    simp only [hper]
  simp only [sphereIntegral, key]
  exact integral_curl_eq_zero (hA _) (hA _)
    (fun φ => by rw [hξa, (hpole φ).1]; exact (l _).map_coord_zero 0 rfl)
    (fun φ => by rw [hξa, (hpole φ).2]; exact (l _).map_coord_zero 0 rfl)
    (fun θ => by rw [hξa, hξa, hd, hper])

/-- The integral of a form over the spheres of a family in an open set on which it is smooth, and
closed on the family, does not depend on the sphere. -/
theorem sphereIntegral_eq_of_closedOn {η : V → V [⋀^Fin 2]→L[ℝ] ℝ} {O : Set V} (hO : IsOpen O)
    (hη : ContDiffOn ℝ ∞ η O) {F : ℝ × ℝ × ℝ → V} (hF : ContDiff ℝ ∞ F) (hFO : ∀ x, F x ∈ O)
    (hcl : ∀ x u v w,
      extDeriv η (F x) ![fderiv ℝ F x u, fderiv ℝ F x v, fderiv ℝ F x w] = 0)
    (hpole : ∀ s φ, fderiv ℝ F (s, 0, φ) (0, 0, 1) = 0 ∧ fderiv ℝ F (s, π, φ) (0, 0, 1) = 0)
    (hper : ∀ s θ, F (s, θ, 2 * π) = F (s, θ, 0)) (s₀ s₁ : ℝ) :
    sphereIntegral η (fun θ φ => F (s₁, θ, φ)) = sphereIntegral η (fun θ φ => F (s₀, θ, φ)) := by
  obtain ⟨ξ, hξ⟩ : ∃ ξ, ξ = pullbackTwoForm F η := ⟨_, rfl⟩
  have hξa : ∀ x u v, ξ x ![u, v] = η (F x) ![fderiv ℝ F x u, fderiv ℝ F x v] := fun x u v => by
    rw [hξ, pullbackTwoForm_apply]
  have hdη : ∀ x, DifferentiableAt ℝ η (F x) := fun x =>
    (hη.contDiffAt (hO.mem_nhds (hFO x))).differentiableAt (by simp)
  have hdξ : ∀ x, DifferentiableAt ℝ ξ x := fun x => by
    rw [hξ]
    exact (DifferentiableAt.comp x (hdη x) (hF.differentiable (by simp) x)
      ).continuousAlternatingMapCompContinuousLinearMap
        ((hF.fderiv_right (m := 1) (WithTop.coe_le_coe.mpr le_top)).differentiable one_ne_zero x)
  have hc : ∀ u v, ContDiff ℝ 1 fun x => ξ x ![u, v] := fun u v => by
    simp only [hξa]
    exact contDiff_twoForm_apply ((hη.comp_contDiff hF hFO).of_le (by simp))
      ((hF.fderiv_right (m := 1) (WithTop.coe_le_coe.mpr le_top)).clm_apply contDiff_const)
      ((hF.fderiv_right (m := 1) (WithTop.coe_le_coe.mpr le_top)).clm_apply contDiff_const)
  obtain ⟨W, hW⟩ : ∃ W, W = fun x => ξ x ![(0, 1, 0), (0, 0, 1)] := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = fun x => ξ x ![(1, 0, 0), (0, 0, 1)] := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = fun x => ξ x ![(1, 0, 0), (0, 1, 0)] := ⟨_, rfl⟩
  have hWc : ContDiff ℝ 1 W := hW ▸ hc _ _
  have hAc : ContDiff ℝ 1 A := hA ▸ hc _ _
  have hBc : ContDiff ℝ 1 B := hB ▸ hc _ _
  have hd : ∀ s θ φ, HasDerivAt (fun t => F (t, θ, φ)) (fderiv ℝ F (s, θ, φ) (1, 0, 0)) s ∧
      HasDerivAt (fun t => F (s, t, φ)) (fderiv ℝ F (s, θ, φ) (0, 1, 0)) θ ∧
      HasDerivAt (fun t => F (s, θ, t)) (fderiv ℝ F (s, θ, φ) (0, 0, 1)) φ := fun s θ φ =>
    ⟨(hF.differentiable (by simp) (s, θ, φ)).hasFDerivAt.comp_hasDerivAt s
        ((hasDerivAt_id s).prodMk (hasDerivAt_const s (θ, φ))),
      (hF.differentiable (by simp) (s, θ, φ)).hasFDerivAt.comp_hasDerivAt θ
        ((hasDerivAt_const θ s).prodMk ((hasDerivAt_id θ).prodMk (hasDerivAt_const θ φ))),
      (hF.differentiable (by simp) (s, θ, φ)).hasFDerivAt.comp_hasDerivAt φ
        ((hasDerivAt_const φ s).prodMk ((hasDerivAt_const φ θ).prodMk (hasDerivAt_id φ)))⟩
  have hsphere : ∀ s, sphereIntegral η (fun θ φ => F (s, θ, φ)) =
      ∫ θ in (0 : ℝ)..π, ∫ φ in (0 : ℝ)..(2 * π), W (s, θ, φ) := fun s => by
    simp only [sphereIntegral, fun θ φ => (hd s θ φ).2.1.deriv, fun θ φ => (hd s θ φ).2.2.deriv,
      hW, hξa]
  have hcurl : ∀ x, fderiv ℝ W x (1, 0, 0) =
      fderiv ℝ A x (0, 1, 0) - fderiv ℝ B x (0, 0, 1) := fun x => by
    have h := extDeriv_two_apply (hdξ x) (1, 0, 0) (0, 1, 0) (0, 0, 1)
    have hpb : extDeriv ξ x = (extDeriv η (F x)).compContinuousLinearMap (fderiv ℝ F x) := by
      rw [hξ]
      exact extDeriv_pullback (hdη x) hF.contDiffAt minSmoothness_two_le
    rw [hpb, ContinuousAlternatingMap.compContinuousLinearMap_apply] at h
    rw [show (fderiv ℝ F x) ∘ ![((1 : ℝ), (0 : ℝ), (0 : ℝ)), (0, 1, 0), (0, 0, 1)] =
        ![fderiv ℝ F x (1, 0, 0), fderiv ℝ F x (0, 1, 0), fderiv ℝ F x (0, 0, 1)]
        from funext fun i => by fin_cases i <;> rfl, hcl] at h
    rw [hW, hA, hB]
    linarith
  have hslice : ∀ (s : ℝ) {g : ℝ × ℝ × ℝ → ℝ}, ContDiff ℝ 1 g → ∀ p u,
      fderiv ℝ (fun q : ℝ × ℝ => g (s, q)) p u = fderiv ℝ g (s, p) (0, u) := fun s g hg p u => by
    have h : HasFDerivAt (fun q : ℝ × ℝ => g (s, q))
        ((fderiv ℝ g (s, p)).comp (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ))) p :=
      (hg.differentiable one_ne_zero (s, p)).hasFDerivAt.comp p (hasFDerivAt_prodMk_right s p)
    rw [h.fderiv]
    simp
  have hzero : ∀ s, (∫ θ in (0 : ℝ)..π, ∫ φ in (0 : ℝ)..(2 * π),
      fderiv ℝ W (s, θ, φ) (1, 0, 0)) = 0 := fun s => by
    simp only [hcurl]
    have h := integral_curl_eq_zero (A := fun q => A (s, q)) (B := fun q => B (s, q))
      (hAc.comp (contDiff_prodMk_right s)) (hBc.comp (contDiff_prodMk_right s))
      (fun φ => by
        simp only [hA, hξa, (hpole s φ).1]
        exact (η _).map_coord_zero 1 rfl)
      (fun φ => by
        simp only [hA, hξa, (hpole s φ).2]
        exact (η _).map_coord_zero 1 rfl)
      (fun θ => by
        simp only [hB, hξa, ← (hd s θ (2 * π)).1.deriv, ← (hd s θ (2 * π)).2.1.deriv,
          ← (hd s θ 0).1.deriv, ← (hd s θ 0).2.1.deriv, hper])
    simpa only [hslice s hAc, hslice s hBc] using h
  obtain ⟨D, hD⟩ : ∃ D, D = fun x => fderiv ℝ W x (1, 0, 0) := ⟨_, rfl⟩
  have hDc : Continuous D := hD ▸ (hWc.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hFTC : ∀ θ φ, W (s₁, θ, φ) - W (s₀, θ, φ) = ∫ s in s₀..s₁, D (s, θ, φ) := fun θ φ => by
    have hc : Continuous fun s : ℝ => D (s, θ, φ) := hDc.comp (by fun_prop)
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => W (s, θ, φ))
      (fun s _ => hD ▸ (hWc.differentiable one_ne_zero (s, θ, φ)).hasFDerivAt.comp_hasDerivAt s
        ((hasDerivAt_id s).prodMk (hasDerivAt_const s (θ, φ))))
      (hc.intervalIntegrable _ _)).symm
  have hint : ∀ s, Continuous fun θ => ∫ φ in (0 : ℝ)..(2 * π), W (s, θ, φ) := fun s =>
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (show Continuous fun q : ℝ × ℝ => W (s, q) from
        hWc.continuous.comp (Continuous.prodMk_right s)) _ _
  have hDint : Continuous fun p : ℝ × ℝ => ∫ φ in (0 : ℝ)..(2 * π), D (p.2, p.1, φ) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (show Continuous fun q : (ℝ × ℝ) × ℝ => D (q.1.2, q.1.1, q.2) from
        hDc.comp (by fun_prop)) _ _
  rw [← sub_eq_zero, hsphere, hsphere, ← intervalIntegral.integral_sub
    ((hint _).intervalIntegrable _ _) ((hint _).intervalIntegrable _ _)]
  calc _ = ∫ θ in (0 : ℝ)..π, ∫ φ in (0 : ℝ)..(2 * π), ∫ s in s₀..s₁, D (s, θ, φ) := by
        refine intervalIntegral.integral_congr fun θ _ => ?_
        simp only [← hFTC]
        rw [intervalIntegral.integral_sub]
        · exact (hWc.continuous.comp (by fun_prop : Continuous fun φ : ℝ => (s₁, θ, φ))
            ).intervalIntegrable _ _
        · exact (hWc.continuous.comp (by fun_prop : Continuous fun φ : ℝ => (s₀, θ, φ))
            ).intervalIntegrable _ _
    _ = ∫ θ in (0 : ℝ)..π, ∫ s in s₀..s₁, ∫ φ in (0 : ℝ)..(2 * π), D (s, θ, φ) :=
        intervalIntegral.integral_congr fun θ _ =>
          intervalIntegral_swap_of_continuous (F := fun φ s => D (s, θ, φ))
            (hDc.comp (by fun_prop : Continuous fun p : ℝ × ℝ => (p.2, θ, p.1))) _ _ _ _
    _ = ∫ s in s₀..s₁, ∫ θ in (0 : ℝ)..π, ∫ φ in (0 : ℝ)..(2 * π), D (s, θ, φ) :=
        intervalIntegral_swap_of_continuous
          (F := fun θ s => ∫ φ in (0 : ℝ)..(2 * π), D (s, θ, φ)) hDint _ _ _ _
    _ = 0 := by simp [hD, hzero]

/-- The integral of a form over the spheres of a family on which it is closed does not depend on
the sphere. -/
theorem sphereIntegral_eq_of_closed {η : V → V [⋀^Fin 2]→L[ℝ] ℝ} (hη : ContDiff ℝ ∞ η)
    {F : ℝ × ℝ × ℝ → V} (hF : ContDiff ℝ ∞ F)
    (hcl : ∀ x u v w,
      extDeriv η (F x) ![fderiv ℝ F x u, fderiv ℝ F x v, fderiv ℝ F x w] = 0)
    (hpole : ∀ s φ, fderiv ℝ F (s, 0, φ) (0, 0, 1) = 0 ∧ fderiv ℝ F (s, π, φ) (0, 0, 1) = 0)
    (hper : ∀ s θ, F (s, θ, 2 * π) = F (s, θ, 0)) (s₀ s₁ : ℝ) :
    sphereIntegral η (fun θ φ => F (s₁, θ, φ)) = sphereIntegral η (fun θ φ => F (s₀, θ, φ)) :=
  sphereIntegral_eq_of_closedOn isOpen_univ hη.contDiffOn hF (fun _ => Set.mem_univ _) hcl hpole
    hper s₀ s₁

/-! ### The discrepancy -/

/-- The discrepancy of a Kähler form is closed on `T^*S³ ∖ S³`. -/
theorem extDeriv_conifoldDiscrepancy
    {η : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) →
      ((Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) [⋀^Fin 2]→L[ℝ] ℝ} (hη : IsKahlerForm η)
    {x : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)} (hx : x ∈ cotangentSphere)
    (hp : x.2 ≠ 0) : extDeriv (conifoldDiscrepancy η) x = 0 := by
  have hr := contDiffAt_cotangentRetraction (fst_ne_zero hx)
  have heq := cotangentRetraction_eq hx
  have hc : ContDiffAt ℝ ∞ conifoldMap (cotangentRetraction x) := by
    rw [heq]; exact contDiffAt_conifoldMap hx hp
  have hf : ContDiffAt ℝ ∞ (fun b => conifoldMap (cotangentRetraction b)) x := hc.comp x hr
  have hev : ∀ᶠ b in 𝓝 x, conifoldMap (cotangentRetraction b) ∈ resolvedConifold := by
    filter_upwards [continuousAt_fst.eventually_ne (fst_ne_zero hx),
      (continuousAt_snd.comp hr.continuousAt).eventually_ne
        (show (cotangentRetraction x).2 ≠ 0 by rwa [heq])] with b hb hb'
    exact (conifoldMap_mem (cotangentRetraction_mem hb) hb').1
  have hcan := canonicalForm_eq_const
  have hdiff : ∀ {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
      {f : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → W}
      (ξ : W → W [⋀^Fin 2]→L[ℝ] ℝ), DifferentiableAt ℝ ξ (f x) → ContDiffAt ℝ ∞ f x →
      DifferentiableAt ℝ (pullbackTwoForm f ξ) x := fun {W} _ _ {f} ξ hξ hf =>
    (DifferentiableAt.comp x hξ (hf.differentiableAt (by simp))
      ).continuousAlternatingMapCompContinuousLinearMap
        ((hf.fderiv_right (m := 1) (WithTop.coe_le_coe.mpr le_top)).differentiableAt one_ne_zero)
  have h1 : extDeriv (pullbackTwoForm (fun b => conifoldMap (cotangentRetraction b)) η) x = 0 := by
    refine ContinuousAlternatingMap.ext fun v => ?_
    rw [show pullbackTwoForm (fun b => conifoldMap (cotangentRetraction b)) η =
        fun y => (η (conifoldMap (cotangentRetraction y))).compContinuousLinearMap
          (fderiv ℝ (fun b => conifoldMap (cotangentRetraction b)) y) from rfl,
      extDeriv_pullback (hη.1.differentiable (by simp) _) hf minSmoothness_two_le,
      ContinuousAlternatingMap.compContinuousLinearMap_apply]
    have hT := fderiv_mem_resolvedConifoldTangent (hf.differentiableAt (by simp)) hev
    have := (hη.2 _ hev.self_of_nhds).1 _ (hT (v 0)) _ (hT (v 1)) _ (hT (v 2))
    exact Eq.trans (congrArg _ (funext fun i => by fin_cases i <;> rfl)) this
  have h2 : extDeriv (pullbackTwoForm cotangentRetraction canonicalForm) x = 0 := by
    have hd : DifferentiableAt ℝ canonicalForm (cotangentRetraction x) := by
      rw [hcan]; exact differentiableAt_const _
    rw [show pullbackTwoForm cotangentRetraction canonicalForm =
        fun y => (canonicalForm (cotangentRetraction y)).compContinuousLinearMap
          (fderiv ℝ cotangentRetraction y) from rfl,
      extDeriv_pullback hd hr minSmoothness_two_le, hcan]
    refine ContinuousAlternatingMap.ext fun v => ?_
    simp [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply]
  have hd1 := hdiff η (hη.1.differentiable (by simp) _) hf
  have hd2 := hdiff canonicalForm (by rw [hcan]; exact differentiableAt_const _) hr
  rw [show conifoldDiscrepancy η =
      pullbackTwoForm (fun b => conifoldMap (cotangentRetraction b)) η +
        (-1 : ℝ) • pullbackTwoForm cotangentRetraction canonicalForm from funext fun y => by
      refine ContinuousAlternatingMap.ext fun v => ?_
      simp [conifoldDiscrepancy, sub_eq_add_neg],
    extDeriv_add hd1 (hd2.const_smul (-1 : ℝ)), h1, extDeriv_smul, h2]
  simp

/-- The properties of the conifold transition of a Kähler form of area `a > 0`: a diffeomorphism
of ends that matches the flows, with closed discrepancy of period `a` that is exact on no end. -/
theorem transition_properties (a : ℝ) (ha : 0 < a)
    (η : (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ) →
      ((Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ)) [⋀^Fin 2]→L[ℝ] ℝ)
    (hη : IsKahlerForm η) (harea : zeroSectionArea η = a) :
    let E₀ : Set (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :=
      {x | x ∈ cotangentSphere ∧ x.2 ≠ 0}
    let U : Set (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :=
      {x | x ∈ cotangentSphere ∧ ‖x.2‖ = 1}
    let S : Set (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 4)) :=
      Metric.sphere 0 1 ×ˢ Metric.sphere 0 1
    (∃ (h : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) →
          EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 4))
        (h' : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 4) →
          EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)),
        ContDiff ℝ ∞ h ∧ ContDiff ℝ ∞ h' ∧ Set.MapsTo h U S ∧ Set.MapsTo h' S U ∧
          Set.InvOn h' h U S) ∧
      ContDiffOn ℝ ∞ conifoldMap E₀ ∧
      Set.BijOn conifoldMap E₀ (resolvedConifold \ zeroSection) ∧
      (∃ Φ, ContDiffOn ℝ ∞ Φ (resolvedConifold \ zeroSection) ∧
        Set.InvOn Φ conifoldMap E₀ (resolvedConifold \ zeroSection)) ∧
      (∀ s, ∀ x ∈ E₀, conifoldMap (liouvilleFlow s x) = conifoldFlow s (conifoldMap x)) ∧
      (∀ x ∈ E₀, extDeriv (conifoldDiscrepancy η) x = 0) ∧
      fibreSpherePeriod (conifoldDiscrepancy η) = a ∧
      ∀ R : ℝ, 0 ≤ R → ¬ ∃ l : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) →
          (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) [⋀^Fin 1]→L[ℝ] ℝ,
        ContDiffOn ℝ ∞ l {x | R < ‖x.2‖} ∧
          ∀ x ∈ cotangentSphere, R < ‖x.2‖ → ∀ u ∈ cotangentSphereTangent x,
            ∀ v ∈ cotangentSphereTangent x,
              extDeriv l x ![u, v] = (conifoldDiscrepancy η x + canonicalForm x) ![u, v] := by
  intro E₀ U S
  have hinv : Set.InvOn conifoldInverse conifoldMap E₀ (resolvedConifold \ zeroSection) :=
    ⟨fun x hx => conifoldInverse_conifoldMap hx.1 hx.2,
      fun y hy => (conifoldMap_conifoldInverse hy).2.2⟩
  -- the family of spheres `(n, s P(n))` from the zero section to the images of the fibre spheres
  obtain ⟨F, hF⟩ : ∃ F : ℝ × ℝ × ℝ → (Fin 3 → ℝ) × (Fin 2 → Fin 2 → ℂ), F = fun x =>
      (sphericalPoint x.2.1 x.2.2,
        fun i j => (x.1 : ℂ) * lineProjection (sphericalPoint x.2.1 x.2.2) i j) := ⟨_, rfl⟩
  have hunit : ∀ θ φ, sphericalPoint θ φ 0 * sphericalPoint θ φ 0 +
      sphericalPoint θ φ 1 * sphericalPoint θ φ 1 +
      sphericalPoint θ φ 2 * sphericalPoint θ φ 2 = 1 := fun θ φ => by
    simp [sphericalPoint]
    linear_combination sin θ ^ 2 * sin_sq_add_cos_sq φ + sin_sq_add_cos_sq θ
  have hFmem : ∀ x, F x ∈ resolvedConifold := fun x => by
    rw [hF, mem_resolvedConifold_iff]
    refine ⟨hunit _ _, fun j => ?_⟩
    have h : (sphericalPoint x.2.1 x.2.2 0 : ℂ) * sphericalPoint x.2.1 x.2.2 0 +
        sphericalPoint x.2.1 x.2.2 1 * sphericalPoint x.2.1 x.2.2 1 +
        sphericalPoint x.2.1 x.2.2 2 * sphericalPoint x.2.1 x.2.2 2 = 1 := by
      exact_mod_cast hunit _ _
    fin_cases j <;> simp [lineProjection] <;>
      constructor <;> first
        | ring1
        | linear_combination (x.1 : ℂ) / 2 * h -
            (x.1 : ℂ) / 2 * (sphericalPoint x.2.1 x.2.2 1 : ℂ) ^ 2 * Complex.I_mul_I
  have hn : ∀ i, ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ => sphericalPoint x.2.1 x.2.2 i := fun i => by
    fin_cases i <;> simp [sphericalPoint] <;> fun_prop
  have hFc : ContDiff ℝ ∞ F := by
    rw [hF]
    refine (contDiff_pi.2 hn).prodMk (contDiff_pi.2 fun i => contDiff_pi.2 fun j => ?_)
    have hs : ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ => (x.1 : ℂ) :=
      Complex.ofRealCLM.contDiff.comp contDiff_fst
    have hc : ∀ k, ContDiff ℝ ∞ fun x : ℝ × ℝ × ℝ => (sphericalPoint x.2.1 x.2.2 k : ℂ) :=
      fun k => Complex.ofRealCLM.contDiff.comp (hn k)
    refine hs.mul ?_
    fin_cases i <;> fin_cases j <;> simp [lineProjection]
    exacts [contDiff_const.mul (contDiff_const.add (hc 2)),
      contDiff_const.mul ((hc 0).sub ((hc 1).mul contDiff_const)),
      contDiff_const.mul ((hc 0).add ((hc 1).mul contDiff_const)),
      contDiff_const.mul (contDiff_const.sub (hc 2))]
  -- the fibre spheres
  obtain ⟨G, hG⟩ : ∃ G : ℝ → ℝ × ℝ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4),
      G = fun r q => (EuclideanSpace.single 0 1, r • !₂[0, sphericalPoint q.1 q.2 2,
        sphericalPoint q.1 q.2 1, sphericalPoint q.1 q.2 0]) := ⟨_, rfl⟩
  have hGc : ∀ r, ContDiff ℝ ∞ (G r) := fun r => by
    rw [hG]
    refine contDiff_const.prodMk (ContDiff.const_smul r ((contDiff_piLp 2).2 fun i => ?_))
    fin_cases i <;> simp [sphericalPoint] <;> fun_prop
  have hGnorm : ∀ r, 0 < r → ∀ q, ‖(G r q).2‖ = r := fun r hr q => by
    rw [← pow_left_inj₀ (norm_nonneg _) hr.le two_ne_zero, EuclideanSpace.real_norm_sq_eq, hG,
      Fin.sum_univ_four]
    simp
    linear_combination r ^ 2 * hunit q.1 q.2
  have hGmem : ∀ r q, G r q ∈ cotangentSphere := fun r q => by
    rw [hG]
    exact ⟨by simp, by simp [inner_smul_right, EuclideanSpace.inner_single_left]⟩
  have hGne : ∀ r, 0 < r → ∀ q, (G r q).2 ≠ 0 := fun r hr q => by
    rw [← norm_pos_iff, hGnorm r hr q]; exact hr
  have hmapG : ∀ r, 0 < r → ∀ θ φ, conifoldMap (G r (θ, φ)) = F (2 * √r, θ, φ) :=
      fun r hr θ φ => by
    have hW : quadricMatrix (conePoint (G r (θ, φ))) = (F (2 * √r, θ, φ)).2 := by
      obtain ⟨g, hg, rfl⟩ : ∃ g, 0 < g ∧ r = g ^ 2 :=
        ⟨√r, sqrt_pos.2 hr, (sq_sqrt hr.le).symm⟩
      have hgc : (g : ℂ) ≠ 0 := by exact_mod_cast hg.ne'
      funext i j
      fin_cases i <;> fin_cases j <;>
        simp [quadricMatrix, conePoint, hGnorm _ hr (θ, φ), sqrt_sq hg.le] <;>
        simp [hG, hF, lineProjection] <;> field_simp <;>
        ring_nf <;> simp [Complex.I_sq, sub_eq_add_neg]
    have hne : (F (2 * √r, θ, φ)).2 ≠ 0 := fun e =>
      (coneLift_mem (hGmem r (θ, φ)) (hGne r hr _)).2
        ⟨(coneLift_mem (hGmem r (θ, φ)) (hGne r hr _)).1, hW.trans e⟩
    rw [conifoldMap_eq (hGmem r (θ, φ)) (hGne r hr _)]
    exact Prod.ext ((congrArg columnLine hW).trans
      (columnLine_eq (hFmem (2 * √r, θ, φ)) hne)) hW
  have hGpole : ∀ r φ, fderiv ℝ (G r) (0, φ) (0, 1) = 0 ∧ fderiv ℝ (G r) (π, φ) (0, 1) = 0 :=
    fun r φ => by
    rw [← (deriv_partial ((hGc r).differentiable (by simp)) _ φ).2,
      ← (deriv_partial ((hGc r).differentiable (by simp)) _ φ).2, hG]
    simp [sphericalPoint]
  have hd : ∀ (g : ℝ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) (t : ℝ),
      DifferentiableAt ℝ g t → (∀ t, g t ∈ cotangentSphere) →
      (∀ t, (g t).1 = EuclideanSpace.single 0 1) →
      deriv g t ∈ cotangentSphereTangent (g t) ∧ (deriv g t).1 = 0 := fun g t hg hgm hg1 => by
    refine ⟨?_, ?_⟩
    · rw [← fderiv_apply_one_eq_deriv]
      exact fderiv_mem_cotangentSphereTangent hg (Filter.Eventually.of_forall hgm) 1
    · have h := ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 4))
        (EuclideanSpace ℝ (Fin 4))).hasFDerivAt.comp_hasDerivAt t hg.hasDerivAt).deriv
      simpa [Function.comp_def, hg1] using h.symm
  -- the period
  have hperiod : ∀ r : ℝ, 0 < r → sphereIntegral (conifoldDiscrepancy η)
      (fun θ φ => (EuclideanSpace.single 0 1, r • !₂[0, sphericalPoint θ φ 2,
        sphericalPoint θ φ 1, sphericalPoint θ φ 0])) = a := fun r hr => by
    have hcl : ∀ x u v w,
        extDeriv η (F x) ![fderiv ℝ F x u, fderiv ℝ F x v, fderiv ℝ F x w] = 0 := fun x u v w =>
      have hT := fderiv_mem_resolvedConifoldTangent (hFc.differentiable (by simp) x)
        (Filter.Eventually.of_forall hFmem)
      (hη.2 _ (hFmem x)).1 _ (hT u) _ (hT v) _ (hT w)
    have hpole : ∀ s φ,
        fderiv ℝ F (s, 0, φ) (0, 0, 1) = 0 ∧ fderiv ℝ F (s, π, φ) (0, 0, 1) = 0 := fun s φ => by
      have h : ∀ θ, fderiv ℝ F (s, θ, φ) (0, 0, 1) = deriv (fun t => F (s, θ, t)) φ := fun θ =>
        ((hFc.differentiable (by simp) (s, θ, φ)).hasFDerivAt.comp_hasDerivAt φ
          ((hasDerivAt_const φ s).prodMk
            ((hasDerivAt_const φ θ).prodMk (hasDerivAt_id φ)))).deriv.symm
      rw [h, h, hF]
      simp [sphericalPoint]
    have hper : ∀ s θ, F (s, θ, 2 * π) = F (s, θ, 0) := fun s θ => by simp [hF, sphericalPoint]
    have hstep := sphereIntegral_eq_of_closed hη.1 hFc hcl hpole hper 0 (2 * √r)
    have hzero : sphereIntegral η (fun θ φ => F (0, θ, φ)) = a := by
      rw [← harea, zeroSectionArea, hF]
      congr 1
      funext θ φ
      simp
      rfl
    rw [← hzero, ← hstep, sphereIntegral, sphereIntegral]
    refine intervalIntegral.integral_congr fun θ _ => intervalIntegral.integral_congr fun φ _ => ?_
    have hΨ := (contDiffAt_conifoldMap (hGmem r (θ, φ)) (hGne r hr (θ, φ))).differentiableAt
        (by simp)
    have hu : DifferentiableAt ℝ (fun t => G r (t, φ)) θ :=
      ((hGc r).differentiable (by simp) _).comp θ (by fun_prop)
    have hv : DifferentiableAt ℝ (fun t => G r (θ, t)) φ :=
      ((hGc r).differentiable (by simp) _).comp φ (by fun_prop)
    obtain ⟨u1, u2⟩ := hd _ θ hu (fun _ => hGmem r _) (fun _ => by simp [hG])
    obtain ⟨v1, v2⟩ := hd _ φ hv (fun _ => hGmem r _) (fun _ => by simp [hG])
    have u3 := (hΨ.hasFDerivAt.comp_hasDerivAt θ hu.hasDerivAt).deriv.symm
    have v3 := (hΨ.hasFDerivAt.comp_hasDerivAt φ hv.hasDerivAt).deriv.symm
    simp only [Function.comp_def] at u3 v3
    have h := conifoldDiscrepancy_tangent η (hGmem r (θ, φ)) (hGne r hr _) u1 v1
    rw [u3, v3, canonicalForm_apply, u2, v2, inner_zero_right, inner_zero_right, sub_self,
      sub_zero] at h
    simp only [hmapG r hr] at h
    simpa [hG] using h
  refine ⟨exists_unitCotangent_trivialisation,
    fun x hx => (contDiffAt_conifoldMap hx.1 hx.2).contDiffWithinAt, hinv.bijOn
      (fun x hx => conifoldMap_mem hx.1 hx.2)
      (fun y hy => ⟨(conifoldMap_conifoldInverse hy).1, (conifoldMap_conifoldInverse hy).2.1⟩),
    ⟨conifoldInverse, fun y hy => (contDiffAt_conifoldInverse fun e => hy.2
      ⟨hy.1, e⟩).contDiffWithinAt, hinv⟩, fun s x _ => conifoldMap_liouvilleFlow s x,
    fun x hx => extDeriv_conifoldDiscrepancy hη hx.1 hx.2, ?_, ?_⟩
  · simpa [fibreSpherePeriod] using hperiod 1 one_pos
  rintro R hR ⟨l, hl, hdl⟩
  have hr : 0 < R + 1 := by linarith
  have hRlt : ∀ q, R < ‖(G (R + 1) q).2‖ := fun q => by rw [hGnorm _ hr q]; linarith
  have h0 := sphereIntegral_extDeriv (isOpen_lt continuous_const (continuous_snd.norm)) hl
    (hGc (R + 1)) hRlt (hGpole (R + 1)) (fun θ => by simp [hG, sphericalPoint])
  have hlast := hperiod (R + 1) hr
  refine ha.ne (h0.symm.trans (Eq.trans ?_ hlast))
  rw [sphereIntegral, sphereIntegral]
  refine intervalIntegral.integral_congr fun θ _ => intervalIntegral.integral_congr fun φ _ => ?_
  obtain ⟨u1, u2⟩ := hd (fun t => G (R + 1) (t, φ)) θ
    (((hGc _).differentiable (by simp) _).comp θ (by fun_prop)) (fun _ => hGmem _ _)
    (fun _ => by simp [hG])
  obtain ⟨v1, v2⟩ := hd (fun t => G (R + 1) (θ, t)) φ
    (((hGc _).differentiable (by simp) _).comp φ (by fun_prop)) (fun _ => hGmem _ _)
    (fun _ => by simp [hG])
  have h := hdl _ (hGmem (R + 1) (θ, φ)) (hRlt _) _ u1 _ v1
  rw [ContinuousAlternatingMap.add_apply, canonicalForm_apply, u2, v2, inner_zero_right,
    inner_zero_right, sub_self, add_zero] at h
  simpa [hG] using h

/-! ### Periods of closed forms -/

/-- The integral of a closed form of `T^*S³ ∖ S³` over the covectors of length `r` at a point does
not depend on `r` and on the point: the sphere at `(1, 0, 0, 0)` may be moved by rotations. -/
theorem sphereIntegral_rotated_fibre
    {β : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) →
      (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) [⋀^Fin 2]→L[ℝ] ℝ}
    {O : Set (EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4))} (hO : IsOpen O)
    (hEO : ∀ a ∈ cotangentSphere, a.2 ≠ 0 → a ∈ O) (hβ : ContDiffOn ℝ ∞ β O)
    (hcl : ∀ a ∈ cotangentSphere, a.2 ≠ 0 → ∀ u ∈ cotangentSphereTangent a,
      ∀ v ∈ cotangentSphereTangent a, ∀ w ∈ cotangentSphereTangent a,
        extDeriv β a ![u, v, w] = 0)
    {A : ℝ → EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)} (hA : ContDiff ℝ ∞ A)
    (hA₀ : A 0 = ContinuousLinearMap.id ℝ _) (hiso : ∀ s x, ‖A s x‖ = ‖x‖) {r : ℝ} (hr : 0 < r) :
    sphereIntegral β (fun θ φ => (A 1 (EuclideanSpace.single 0 1),
      r • A 1 !₂[0, sphericalPoint θ φ 2, sphericalPoint θ φ 1, sphericalPoint θ φ 0])) =
      fibreSpherePeriod β := by
  obtain ⟨p, hp⟩ : ∃ p : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 4),
      p = fun x => !₂[0, sphericalPoint x.2.1 x.2.2 2, sphericalPoint x.2.1 x.2.2 1,
        sphericalPoint x.2.1 x.2.2 0] := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4),
      F = fun x => (A x.1 (EuclideanSpace.single 0 1), exp (x.1 * log r) • A x.1 (p x)) :=
    ⟨_, rfl⟩
  have hpc : ContDiff ℝ ∞ p := by
    rw [hp]
    refine (contDiff_piLp 2).2 fun i => ?_
    fin_cases i <;> simp [sphericalPoint] <;> fun_prop
  have hFc : ContDiff ℝ ∞ F := by
    rw [hF]
    exact ((hA.comp contDiff_fst).clm_apply contDiff_const).prodMk
      ((contDiff_exp.comp (contDiff_fst.mul contDiff_const)).smul
        ((hA.comp contDiff_fst).clm_apply hpc))
  have hinner : ∀ s x y, ⟪A s x, A s y⟫ = ⟪x, y⟫ := fun s =>
    (LinearMap.norm_map_iff_inner_map_map (A s)).1 (hiso s)
  have hpn : ∀ x, ‖p x‖ = 1 := fun x => by
    rw [← pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero, EuclideanSpace.real_norm_sq_eq,
      hp, Fin.sum_univ_four]
    simp [sphericalPoint]
    linear_combination (sin x.2.1) ^ 2 * sin_sq_add_cos_sq x.2.2 + sin_sq_add_cos_sq x.2.1
  have hFmem : ∀ x, F x ∈ cotangentSphere := fun x => by
    rw [hF]
    refine ⟨by rw [hiso]; simp, ?_⟩
    rw [inner_smul_right, hinner, hp]
    simp [EuclideanSpace.inner_single_left]
  have hFne : ∀ x, (F x).2 ≠ 0 := fun x => by
    rw [hF, ← norm_pos_iff, norm_smul, hiso, hpn, mul_one]
    exact norm_pos_iff.2 (exp_ne_zero _)
  have hT := fun x => fderiv_mem_cotangentSphereTangent (hFc.differentiable (by simp) x)
    (Filter.Eventually.of_forall hFmem)
  have h := sphereIntegral_eq_of_closedOn hO hβ hFc (fun x => hEO _ (hFmem x) (hFne x))
    (fun x u v w => hcl _ (hFmem x) (hFne x) _ (hT x u) _ (hT x v) _ (hT x w))
    (fun s φ => ?_) (fun s θ => by simp [hF, hp, sphericalPoint]) 0 1
  · simpa [hF, hp, hA₀, exp_log hr, fibreSpherePeriod] using h
  · have h : ∀ θ, fderiv ℝ F (s, θ, φ) (0, 0, 1) = deriv (fun t => F (s, θ, t)) φ := fun θ =>
      ((hFc.differentiable (by simp) (s, θ, φ)).hasFDerivAt.comp_hasDerivAt φ
        ((hasDerivAt_const φ s).prodMk
          ((hasDerivAt_const φ θ).prodMk (hasDerivAt_id φ)))).deriv.symm
    rw [h, h, hF]
    simp [hp, sphericalPoint]

end ConifoldTransition
