/-
The Bergman kernels of a compact Riemann surface.
-/
import Canon.Lemmas.FurtherTheory.LogCurve.Marking

/-!
# The Bergman kernels of a compact Riemann surface

## Main result

* `FurtherTheory.Marking.exists_isSymm_eq_add`: a Bergman kernel that is not normalised on the `A`
  cycles differs from the normalised one by a quadratic form in the holomorphic forms.
-/

noncomputable section

open Filter Set TopologicalRecursion RiemannSurface StableMappingClass.Moduli
open FurtherTheory.RiemannRelations
open scoped Topology Manifold ContDiff Real

namespace FurtherTheory.Marking

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [CompactSpace X]
  [ConnectedSpace X] {g : ℕ} {A B : Fin g → ℝ → X} {η : Fin g → X → ℂ}
  {τ : Matrix (Fin g) (Fin g) ℂ}
  {K K' : X → X → ℂ}

omit [CompactSpace X] in
/-- Holomorphic forms that agree off a point are equal. -/
theorem eq_of_forall_ne {f f' : X → ℂ} (hf : IsHolomorphicForm f) (hf' : IsHolomorphicForm f')
    (p : X) (h : ∀ q ≠ p, f q = f' q) : f = f' := by
  have h1 : ∃ q, q ≠ p := by
    by_contra! h0
    have h2 : ∀ᶠ z in 𝓝 (extChartAt 𝓘(ℂ) p p), z = extChartAt 𝓘(ℂ) p p := by
      filter_upwards [extChartAt_target_mem_nhds (I := 𝓘(ℂ)) p] with z hz
      rw [← (extChartAt 𝓘(ℂ) p).right_inv hz, h0 ((extChartAt 𝓘(ℂ) p).symm z)]
    obtain ⟨z, hz, hz'⟩ := ((h2.filter_mono nhdsWithin_le_nhds).and
      (eventually_mem_nhdsWithin (s := {extChartAt 𝓘(ℂ) p p}ᶜ))).exists
    exact hz' hz
  obtain ⟨q, hq⟩ := h1
  have h2 : f - f' = 0 := eq_zero_of_eventually_eq_zero (p := q)
    (fun r => ((hf r).sub (hf' r)).congr
      (Eventually.of_forall fun z => (sub_mul _ _ _).symm)) (by
      filter_upwards [isOpen_ne.mem_nhds hq] with r hr
      rw [Pi.sub_apply, h r hr, sub_self])
  exact sub_eq_zero.1 h2

/-- The periods of a combination of the normalised forms. -/
theorem integralAlong_sum_cycleA (hη : IsPeriodData A B η τ) (c : Fin g → ℂ) (k : Fin g) :
    integralAlong (∑ i, c i • η i) (A k) = c k := by
  rw [integralAlong_sum hη.holomorphic c (hη.isMarking.contMDiff k).1]
  simp [hη.periodA]

/-- A holomorphic form is the combination of the normalised forms with its periods. -/
theorem eq_sum_integralAlong (hη : IsPeriodData A B η τ) {f : X → ℂ} (hf : IsHolomorphicForm f) :
    f = ∑ i, integralAlong f (A i) • η i :=
  eq_of_integralAlong_eq (finrank_eq hη.isMarking) (isCanonicalLoopSystem hη.isMarking) hf
    (isHolomorphicForm_sum hη.holomorphic _) fun i =>
      (integralAlong_sum_cycleA hη (fun i => integralAlong f (A i)) i).symm

/-- The values of the normalised forms at the points other than `p` span the space. -/
theorem span_eq_top (hη : IsPeriodData A B η τ) (p : X) :
    Submodule.span ℂ ((fun q i => η i q) '' {p}ᶜ) = (⊤ : Submodule ℂ (Fin g → ℂ)) := by
  by_contra h
  obtain ⟨f, hf, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 h)
  set b : Fin g → ℂ := fun i => f fun j => if i = j then 1 else 0 with hb
  have h1 : ∀ v, f v = ∑ i, v i * b i := LinearMap.pi_apply_eq_sum_univ f
  have h2 : ∑ i, b i • η i = ∑ i, (0 : Fin g → ℂ) i • η i :=
    eq_of_forall_ne (isHolomorphicForm_sum hη.holomorphic _)
      (isHolomorphicForm_sum hη.holomorphic _) p fun q hq => by
        have h3 : f (fun i => η i q) = 0 := hle (Submodule.subset_span ⟨q, hq, rfl⟩)
        rw [h1] at h3
        simpa [mul_comm] using h3
  have h3 : b = 0 := funext fun k => by
    rw [← integralAlong_sum_cycleA hη b k, h2, integralAlong_sum_cycleA hη]
  exact hf (LinearMap.ext fun v => by simp [h1, h3])

/-- A Bergman kernel is the normalised one plus a quadratic form in the holomorphic forms. -/
theorem exists_isSymm_eq_add (hη : IsPeriodData A B η τ) (hK : IsNormalised hη.isMarking K)
    (hs : ∀ p q, K' p q = K' q p) (hd : ∀ p, HasDoublePole (K' p) p 1) :
    ∃ κ : Matrix (Fin g) (Fin g) ℂ, κ.IsSymm ∧ ∀ p q, p ≠ q →
      K' p q = K p q + 2 * π * Complex.I * ∑ j, ∑ k, η j p * κ j k * η k q := by
  choose f hf hfD using fun p => (hd p).exists_sub (hasDoublePole hK p)
  have hsymm : ∀ p q, p ≠ q → f p q = f q p := fun p q h => by
    rw [hfD p q h.symm, hfD q p h, hs, hK.symm]
  set c : Fin g → X → ℂ := fun k p => integralAlong (f p) (A k) with hc
  have hfc : ∀ p q, f p q = ∑ k, c k p * η k q := fun p q => by
    have h := congrFun (eq_sum_integralAlong hη (hf p)) q
    simpa using h
  have hhol : ∀ k, IsHolomorphicForm (c k) := fun k p => by
    obtain ⟨l, hl, h1⟩ := (Finsupp.mem_span_image_iff_linearCombination ℂ).1
      ((span_eq_top hη p).symm ▸ Submodule.mem_top (x := Pi.single k (1 : ℂ)))
    have h2 : ∀ i, ∑ q ∈ l.support, l q * η i q = (Pi.single k 1 : Fin g → ℂ) i := fun i => by
      rw [← h1, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply]
      rfl
    have h3 : ∀ r ∉ l.support, c k r = ∑ q ∈ l.support, l q * f q r := fun r hr => by
      have h4 : c k r = ∑ i, c i r * (Pi.single k 1 : Fin g → ℂ) i := by simp [Pi.single_apply]
      rw [h4]
      simp only [← h2, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q hq => ?_
      rw [hsymm q r fun h => hr (h ▸ hq), hfc, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
    have h4 : (l.support : Set X)ᶜ ∈ 𝓝 p :=
      l.support.finite_toSet.isClosed.isOpen_compl.mem_nhds fun h => hl h rfl
    have h5 := (continuousAt_extChartAt_symm (I := 𝓘(ℂ)) p).tendsto
    rw [extChartAt_to_inv] at h5
    refine (Finset.analyticAt_fun_sum l.support (f := fun q z => l q * chartCoeff (f q) p z)
      fun q _ => analyticAt_const.mul (hf q p)).congr ?_
    filter_upwards [h5 h4] with z hz
    rw [chartCoeff, h3 _ hz, Finset.sum_mul]
    exact Finset.sum_congr rfl fun q _ => (mul_assoc _ _ _).symm
  set κ : Matrix (Fin g) (Fin g) ℂ := fun j k => integralAlong (c k) (A j) with hκ
  have hcκ : ∀ k p, c k p = ∑ j, κ j k * η j p := fun k p => by
    have h := congrFun (eq_sum_integralAlong hη (hhol k)) p
    simpa using h
  have hκs : κ.IsSymm := by
    have h1 : ∀ j p, c j p = ∑ k, κ j k * η k p := fun j p => by
      have h2 : f p = ∑ k, η k p • c k := eq_of_forall_ne (hf p) (isHolomorphicForm_sum hhol _) p
        fun q hq => by
          rw [hsymm p q hq.symm, hfc]
          simp [mul_comm]
      rw [hc]
      simp only
      rw [h2, integralAlong_sum hhol _ (hη.isMarking.contMDiff j).1]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    refine Matrix.IsSymm.ext fun k j => ?_
    have h3 : ∑ i, κ j i • η i = ∑ i, κ i j • η i := funext fun p => by
      have h4 := (h1 j p).symm.trans (hcκ j p)
      simpa using h4
    have h4 := integralAlong_sum_cycleA hη (fun i => κ j i) k
    rw [h3, integralAlong_sum_cycleA hη fun i => κ i j] at h4
    exact h4.symm
  have h0 : (2 * π * Complex.I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  refine ⟨(2 * π * Complex.I)⁻¹ • κ, hκs.smul _, fun p q hpq => ?_⟩
  rw [← sub_eq_iff_eq_add', ← hfD p q hpq.symm, hfc, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hcκ, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.smul_apply, smul_eq_mul]
  field_simp

end FurtherTheory.Marking
