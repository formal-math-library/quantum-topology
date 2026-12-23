/-
The formal transpose of the linearised operator on test sections of the dual bundle.
-/
import Canon.Gauge.NahmPole.KernelElement
import Canon.Lemmas.StatementNotions.NahmPole.Transpose

/-!
# Test sections of the dual bundle

A test section of the dual of the bundle of values is a combination, with test functions as
coefficients, of constant covectors.  So the weak equation against test sections is the weak
equation componentwise against test functions.

## Main results

* `FurtherTheory.TransposePairing.transpose_sum`: the formal transpose on such a combination.
* `FurtherTheory.TransposePairing.integrableOn_pairing`: the pairing with `ψ` is integrable.
* `FurtherTheory.TransposePairing.integral_pairing`: integration by parts, `∫ Lᵗ η u = ∫ η (L u)`.
* `FurtherTheory.TransposePairing.integral_smul_transpose`: a weak solution against test sections
  is one against test functions.
-/

open Set MeasureTheory
open scoped Manifold ContDiff Bundle

set_option maxSynthPendingDepth 3

noncomputable section

universe w

namespace FurtherTheory.TransposePairing

open KapustinWitten

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}
  {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G} {o : Manifold.Orientation (𝓡∂ 4) W}
  (g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : W => TangentSpace (𝓡∂ 4) x))
  (F : Fields P) (𝒰 : Atlas P o) (lam : ℝ) (c : Fin 𝒰.size)

/-- On a combination of constant covectors with coefficients `η k` the formal transpose is the
combination of the weak expressions against the functions `η k`. -/
theorem transpose_sum {ι : Type*} [Fintype ι] (C : ι → Target 𝔸 →L[ℝ] ℝ) {η : ι → Coord → ℝ}
    (hη : ∀ k, ContDiff ℝ ∞ (η k)) {z : Coord} (hz : z ∈ 𝒰.region c)
    (p : (Fin 4 → 𝔸) × (Fin 4 → 𝔸)) :
    transposedLinearization g F (𝒰.chart c) (𝒰.triv c) (fun v => ∑ k, η k v • C k) z p =
      ∑ k, C k (η k z • linearization g F (𝒰.chart c) (𝒰.triv c) z ((p.1, 0), (p.2, 0)) -
        ∑ μ, fderiv ℝ (fun v => η k v • linearization g F (𝒰.chart c) (𝒰.triv c) v
          ((0, Pi.single μ p.1), (0, Pi.single μ p.2))) z (Pi.single μ 1)) := by
  simp only [transposedLinearization, map_sub, map_sum, Finset.sum_sub_distrib]
  congr 1
  · simp
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun μ _ => ?_
  have hd : ∀ k, DifferentiableAt ℝ (fun v => η k v • linearization g F (𝒰.chart c) (𝒰.triv c) v
      ((0, Pi.single μ p.1), (0, Pi.single μ p.2))) z := fun k => by
    simp only [WeakEquation.linearization_principal]
    exact ((hη k).contDiffAt.smul ((WeakEquation.contDiffOn_principal g F 𝒰 c μ p).contDiffAt
      ((𝒰.isOpen_region c).mem_nhds hz))).differentiableAt (by simp)
  have h := (HasFDerivAt.fun_sum (u := Finset.univ)
    fun k _ => (C k).hasFDerivAt.comp z (hd k).hasFDerivAt).fderiv
  simp only [Function.comp_apply, map_smul, smul_eq_mul] at h
  simp [h]

/-- The formal transpose on `χ ℓ`, for a constant covector `ℓ`. -/
theorem transpose_smul (ℓ : Target 𝔸 →L[ℝ] ℝ) {χ : Coord → ℝ} (hχ : ContDiff ℝ ∞ χ) {z : Coord}
    (hz : z ∈ 𝒰.region c) (p : (Fin 4 → 𝔸) × (Fin 4 → 𝔸)) :
    transposedLinearization g F (𝒰.chart c) (𝒰.triv c) (fun v => χ v • ℓ) z p =
      ℓ (χ z • linearization g F (𝒰.chart c) (𝒰.triv c) z ((p.1, 0), (p.2, 0)) -
        ∑ μ, fderiv ℝ (fun v => χ v • linearization g F (𝒰.chart c) (𝒰.triv c) v
          ((0, Pi.single μ p.1), (0, Pi.single μ p.2))) z (Pi.single μ 1)) := by
  simpa using transpose_sum g F 𝒰 c (fun _ : Unit => ℓ) (η := fun _ => χ) (fun _ => hχ) hz p

variable [FiniteDimensional ℝ 𝔸]

/-- A test section is a finite combination of constant covectors with test functions as
coefficients. -/
theorem exists_sum_smul {η : Coord → Target 𝔸 →L[ℝ] ℝ} (h1 : ContDiff ℝ ∞ η)
    (h2 : HasCompactSupport η) {U : Set Coord} (h3 : tsupport η ⊆ U) :
    ∃ (n : ℕ) (C : Fin n → Target 𝔸 →L[ℝ] ℝ) (θ : Fin n → Coord → ℝ),
      η = (fun v => ∑ k, θ k v • C k) ∧
        ∀ k, ContDiff ℝ ∞ (θ k) ∧ HasCompactSupport (θ k) ∧ tsupport (θ k) ⊆ U := by
  let b := Module.finBasis ℝ (Target 𝔸)
  refine ⟨_, fun k => LinearMap.toContinuousLinearMap (b.coord k), fun k v => η v (b k),
    funext fun v => ?_, fun k => ⟨h1.clm_apply contDiff_const, ?_, ?_⟩⟩
  · refine ContinuousLinearMap.ext fun q => ?_
    conv_lhs => rw [← b.sum_repr q]
    simp [map_sum, mul_comm, -Module.Basis.sum_repr]
  · exact h2.mono fun v hv hv' => hv (by simp [hv'])
  · have hs : Function.support (fun v => η v (b k)) ⊆ Function.support η := fun v hv hv' =>
      hv (by simp [hv'])
    exact (closure_mono hs).trans h3

/-- The pairing of `Lᵗ η` with a square integrable `y^{-λ} ψ` is integrable. -/
theorem integrableOn_pairing {ψ : Coord → (Fin 4 → 𝔸) × (Fin 4 → 𝔸)}
    (hψ : MemLp (fun z => z 3 ^ (-lam) • ψ z) 2 (volume.restrict (𝒰.region c)))
    {η : Coord → Target 𝔸 →L[ℝ] ℝ} (h1 : ContDiff ℝ ∞ η) (h2 : HasCompactSupport η)
    (h3 : tsupport η ⊆ 𝒰.region c) :
    IntegrableOn (fun z => transposedLinearization g F (𝒰.chart c) (𝒰.triv c) η z (ψ z))
      (𝒰.region c) := by
  obtain ⟨n, C, θ, rfl, hθ⟩ := exists_sum_smul h1 h2 h3
  refine IntegrableOn.congr_fun (integrable_finsetSum _ fun k _ => (C k).integrable_comp
    (WeakEquation.integrableOn_transpose g F 𝒰 lam c hψ (hθ k).1 (hθ k).2.1 (hθ k).2.2))
    (fun z hz => (transpose_sum g F 𝒰 c C (fun k => (hθ k).1) hz (ψ z)).symm)
    (𝒰.isOpen_region c).measurableSet

variable [CompleteSpace 𝔸]

/-- **Integration by parts**: the pairing of `Lᵗ η` with a continuously differentiable pair has
the integral of the pairing of `η` with the operator on its jets. -/
theorem integral_pairing {u : Coord → (Fin 4 → 𝔸) × (Fin 4 → 𝔸)}
    (hu : ContDiffOn ℝ 1 u (𝒰.region c)) {η : Coord → Target 𝔸 →L[ℝ] ℝ} (h1 : ContDiff ℝ ∞ η)
    (h2 : HasCompactSupport η) (h3 : tsupport η ⊆ 𝒰.region c) :
    ∫ z in 𝒰.region c, transposedLinearization g F (𝒰.chart c) (𝒰.triv c) η z (u z) =
      ∫ z in 𝒰.region c, η z (linearization g F (𝒰.chart c) (𝒰.triv c) z
        (jet (fun v => (u v).1) z, jet (fun v => (u v).2) z)) := by
  have hO := 𝒰.isOpen_region c
  obtain ⟨n, C, θ, rfl, hθ⟩ := exists_sum_smul h1 h2 h3
  have hc := WeakEquation.continuousOn_linearization_jet g F 𝒰 c hu
  have hK : IsCompact (⋃ k, tsupport (θ k)) := isCompact_iUnion fun k => (hθ k).2.1
  have hKs : (⋃ k, tsupport (θ k)) ⊆ 𝒰.region c := iUnion_subset fun k => (hθ k).2.2
  set B := fun z => linearization g F (𝒰.chart c) (𝒰.triv c) z
    (jet (fun v => (u v).1) z, jet (fun v => (u v).2) z)
  have hi : ∀ k, IntegrableOn (fun z => θ k z • B z) (𝒰.region c) := fun k =>
    (integrable_test_smul (hθ k).1.continuous (hθ k).2.1 (hθ k).2.2
      (hc.locallyIntegrableOn hO.measurableSet)).integrableOn
  have hψ : ∀ k, IntegrableOn (fun z => θ k z • linearization g F (𝒰.chart c) (𝒰.triv c) z
      (((u z).1, 0), ((u z).2, 0)) -
      ∑ μ, fderiv ℝ (fun v => θ k v • linearization g F (𝒰.chart c) (𝒰.triv c) v
        ((0, Pi.single μ (u z).1), (0, Pi.single μ (u z).2))) z (Pi.single μ 1))
      (𝒰.region c) := fun k => by
    classical
    let w := Set.indicator (⋃ k, tsupport (θ k)) u
    have hw : MemLp (fun z => z 3 ^ (-(0 : ℝ)) • w z) 2 (volume.restrict (𝒰.region c)) := by
      simp only [neg_zero, Real.rpow_zero, one_smul]
      refine MemLp.restrict _ ?_
      exact (memLp_indicator_iff_restrict hK.measurableSet).2
        (by
          have := isFiniteMeasure_restrict.2 (hK.measure_lt_top (μ := volume)).ne
          obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn (hu.continuousOn.mono hKs)
          exact MemLp.of_bound ((hu.continuousOn.mono hKs).aestronglyMeasurable hK.measurableSet) R
            ((ae_restrict_iff' hK.measurableSet).2 (ae_of_all _ hR)))
    refine (WeakEquation.integrableOn_transpose g F 𝒰 0 c hw (hθ k).1 (hθ k).2.1
      (hθ k).2.2).congr_fun (fun z hz => ?_) hO.measurableSet
    by_cases hzK : z ∈ ⋃ k, tsupport (θ k)
    · simp [w, hzK]
    · have h0 : z ∉ tsupport (θ k) := fun h => hzK (mem_iUnion.2 ⟨k, h⟩)
      have hd : ∀ μ q, fderiv ℝ (fun v => θ k v • linearization g F (𝒰.chart c) (𝒰.triv c) v
          ((0, Pi.single μ (q : (Fin 4 → 𝔸) × (Fin 4 → 𝔸)).1), (0, Pi.single μ q.2))) z = 0 :=
        fun μ q => fderiv_of_notMem_tsupport ℝ fun h => h0 (tsupport_smul_subset_left _ _ h)
      simp [hd, image_eq_zero_of_notMem_tsupport h0]
  calc
    _ = ∫ z in 𝒰.region c, ∑ k, C k (θ k z • linearization g F (𝒰.chart c) (𝒰.triv c) z
          (((u z).1, 0), ((u z).2, 0)) -
        ∑ μ, fderiv ℝ (fun v => θ k v • linearization g F (𝒰.chart c) (𝒰.triv c) v
          ((0, Pi.single μ (u z).1), (0, Pi.single μ (u z).2))) z (Pi.single μ 1)) :=
      setIntegral_congr_fun hO.measurableSet fun z hz =>
        transpose_sum g F 𝒰 c C (fun k => (hθ k).1) hz (u z)
    _ = ∑ k, C k (∫ z in 𝒰.region c, θ k z • B z) := by
      rw [integral_finsetSum _ fun k _ => (C k).integrable_comp (hψ k)]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [(C k).integral_comp_comm (hψ k)]
      exact congrArg (C k) (WeakEquation.integral_transpose g F 𝒰 c hu (hθ k).1 (hθ k).2.1
        (hθ k).2.2)
    _ = _ := by
      rw [← Finset.sum_congr rfl fun k _ => (C k).integral_comp_comm (hi k),
        ← integral_finsetSum _ fun k _ => (C k).integrable_comp (hi k)]
      simp [B]

/-- A weak solution against test sections is one against test functions, componentwise. -/
theorem integral_smul_transpose {ψ : Fin 𝒰.size → Coord → (Fin 4 → 𝔸) × (Fin 4 → 𝔸)}
    (hψ : IsKernelElement g F 𝒰 lam ψ) {χ : Coord → ℝ} (h1 : ContDiff ℝ ∞ χ)
    (h2 : HasCompactSupport χ) (h3 : tsupport χ ⊆ 𝒰.region c) :
    ∫ z in 𝒰.region c, (χ z • linearization g F (𝒰.chart c) (𝒰.triv c) z
        (((ψ c z).1, 0), ((ψ c z).2, 0)) -
      ∑ μ, fderiv ℝ (fun v => χ v • linearization g F (𝒰.chart c) (𝒰.triv c) v
        ((0, Pi.single μ (ψ c z).1), (0, Pi.single μ (ψ c z).2))) z (Pi.single μ 1)) = 0 := by
  refine SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ) fun ℓ => ?_
  have hs : Function.support (fun v => χ v • ℓ) ⊆ Function.support χ := fun v hv hv' =>
    hv (by simp [hv'])
  rw [← ℓ.integral_comp_comm
    (WeakEquation.integrableOn_transpose g F 𝒰 lam c (hψ.memLp c) h1 h2 h3)]
  refine Eq.trans (setIntegral_congr_fun (𝒰.isOpen_region c).measurableSet fun z hz =>
    (transpose_smul g F 𝒰 c ℓ h1 hz (ψ c z)).symm) ?_
  exact hψ.integral_eq_zero c _ (h1.smul contDiff_const) (h2.mono hs)
    ((closure_mono hs).trans h3)

end FurtherTheory.TransposePairing

end
