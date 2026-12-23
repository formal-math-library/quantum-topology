/-
The terms of the corrected series as combinations of products of integrals.
-/
import Canon.Jacobi.OneTermPart
import Canon.Lemmas.Jacobi.Invariance.InsertBlock
import Canon.Lemmas.Jacobi.Invariance.SeriesFlow
import Canon.Lemmas.Jacobi.Universality.Localisation

/-!
# The alternating sums of the terms of the corrected series

The term of degree `n` of the corrected series is a combination of products of a power `j` of the
Gauss integral with the integrals of the graphs of degree at most `n - j`.  So its alternating
sums tend to zero beyond `n` double points, and at `n` double points and modulo the one-term
relation only the chord diagrams of the series itself remain.

## Main definitions

* `Jacobi.Universality.correctedCurveSeries`

## Main results

* `Jacobi.Universality.tendsto_altSum_component`
* `Jacobi.Universality.tendsto_altSum_oneTermPart`

This file contains lemmas and auxiliary definitions only.
-/

open Filter MeasureTheory Set
open scoped Manifold Topology

noncomputable section

namespace Jacobi.Universality

open Invariance (loopFree mem_loopFree)

/-- The parts by degree of the diagrams on the circle. -/
abbrev circleDegree : ℕ → Submodule ℝ (ClosedSpace ℝ) :=
  TangleSpace.degreePart ℝ (fun _ : Unit => SiteKind.circle)

/-- A finite sum of functions that tend to zero tends to zero. -/
theorem tendsto_sum_zero {ι : Type*} {T : Finset ι} {f : ι → ℝ → ℝ} {l : Filter ℝ}
    (h : ∀ i ∈ T, Tendsto (f i) l (𝓝 0)) : Tendsto (fun r => ∑ i ∈ T, f i r) l (𝓝 0) := by
  simpa using tendsto_finsetSum T h

/-- The series of configuration space integrals of a closed curve. -/
def curveSeries (γ : ℝ → Space) : GradedCompletion circleDegree :=
  ⟨PowerSeries.mk (knotConfigurationTerm ℝ γ), fun n => by
    rw [PowerSeries.coeff_mk]
    exact knotConfigurationTerm_mem_degreePart ℝ γ n⟩

theorem component_curveSeries (γ : ℝ → Space) (q : ℕ) :
    GradedCompletion.component circleDegree q (curveSeries γ) = knotConfigurationTerm ℝ γ q := by
  exact PowerSeries.coeff_mk (R := ClosedSpace ℝ) q (knotConfigurationTerm ℝ γ)

/-- The corrected series of a closed curve. -/
def correctedCurveSeries (γ : ℝ → Space) : GradedCompletion circleDegree :=
  correctByAnomaly ℝ (Diagram.singleChord.knotConfigurationIntegral γ) (curveSeries γ)

/-- The coefficient of the `j`-th power of the Gauss integral times the integral of a graph. -/
def termCoeff {t s : ℕ} (φ : ClosedSpace ℝ →ₗ[ℝ] ℝ) (j q : ℕ) (D : Diagram (Fin t) (Fin s)) : ℝ :=
  (-1 / 2) ^ j / j.factorial * (Diagram.circleNamingCount t s : ℝ)⁻¹ *
    φ (D.closedClass ℝ * GradedCompletion.component circleDegree q (bottTaubesAnomaly ℝ ^ j))

/-- The terms of the series as sums over the named graphs. -/
theorem knotConfigurationTerm_eq_sum (γ : ℝ → Space) (q : ℕ) :
    knotConfigurationTerm ℝ γ q = ∑ s ∈ Finset.range (2 * q + 1),
      ∑ D ∈ loopFree (2 * q - s) s, ((Diagram.circleNamingCount (2 * q - s) s : ℝ)⁻¹ *
        D.knotConfigurationIntegral γ) • D.closedClass ℝ := by
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [finsum_mem_eq_sum_of_inter_support_eq _ (t := loopFree (2 * q - s) s)
    (by ext D; simp), Finset.smul_sum]
  exact Finset.sum_congr rfl fun D _ => by
    rw [smul_smul, Algebra.algebraMap_self, RingHom.id_apply]

/-- A linear form on the term of degree `n` as a combination of products of integrals. -/
theorem apply_component_correctedCurveSeries (φ : ClosedSpace ℝ →ₗ[ℝ] ℝ) (γ : ℝ → Space) (n : ℕ) :
    φ (GradedCompletion.component circleDegree n (correctedCurveSeries γ)) =
      ∑ j ∈ Finset.range (n + 1), ∑ p ∈ Finset.antidiagonal n,
        ∑ s ∈ Finset.range (2 * p.1 + 1), ∑ D ∈ loopFree (2 * p.1 - s) s,
          termCoeff φ j p.2 D * (Diagram.singleChord.knotConfigurationIntegral γ ^ j *
            D.knotConfigurationIntegral γ) := by
  have h0 : ∀ c : ℝ,
      GradedCompletion.component circleDegree 0 (c • bottTaubesAnomaly ℝ) = 0 := fun c => by
    rw [map_smul, Invariance.component_zero_bottTaubesAnomaly, smul_zero]
  simp only [correctedCurveSeries, correctByAnomaly, Algebra.algebraMap_self, RingHom.id_apply]
  rw [GradedCompletion.component_mul_exp (h0 _), map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show -Diagram.singleChord.knotConfigurationIntegral γ / 2 =
    Diagram.singleChord.knotConfigurationIntegral γ * (-1 / 2) by ring]
  simp only [smul_pow, mul_pow, mul_smul_comm, map_smul, smul_eq_mul]
  rw [GradedCompletion.component_mul, map_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [component_curveSeries, knotConfigurationTerm_eq_sum,
    Finset.sum_mul, map_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_mul, map_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun D _ => ?_
  rw [smul_mul_assoc, map_smul, smul_eq_mul, termCoeff]
  simp only [eq_ratCast, Rat.cast_inv, Rat.cast_natCast]
  ring

/-- The alternating sum commutes with a constant factor. -/
theorem altSum_const_mul {k : ℕ} (c : ℝ) (F : (Fin k → Bool) → ℝ) :
    altSum (fun σ => c * F σ) = c * altSum F := by
  simp only [altSum, Finset.mul_sum, mul_smul_comm]

/-- The powers of the anomaly have no terms of lower degree. -/
theorem component_pow_anomaly_eq_zero {j q : ℕ} (h : q < j) :
    GradedCompletion.component circleDegree q (bottTaubesAnomaly ℝ ^ j) = 0 := by
  simpa using Invariance.component_pow_mul_eq_zero
    Invariance.component_zero_bottTaubesAnomaly (1 : GradedCompletion circleDegree) h

/-- The lowest term of a positive power of the anomaly is the chord times that of the power
before. -/
theorem component_pow_anomaly_succ (j : ℕ) :
    GradedCompletion.component circleDegree (j + 1) (bottTaubesAnomaly ℝ ^ (j + 1)) =
      Diagram.singleChord.closedClass ℝ *
        GradedCompletion.component circleDegree j (bottTaubesAnomaly ℝ ^ j) := by
  rw [pow_succ', GradedCompletion.component_mul, Finset.sum_eq_single (1, j)]
  · congr 1
    rw [GradedCompletion.component_apply]
    exact (PowerSeries.coeff_mk _ _).trans (bottTaubesAnomalyTerm_one ℝ)
  · rintro ⟨a, b⟩ hp hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · rw [Invariance.component_zero_bottTaubesAnomaly, zero_mul]
    · have hb : b < j := by
        by_contra hb
        exact hne (Prod.ext (by omega) (by omega))
      rw [component_pow_anomaly_eq_zero hb, mul_zero]
  · intro h
    exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (add_comm 1 j)) h

/-- The classes of degree `m` times a chord have an isolated chord. -/
theorem chord_mul_eq_zero {m : ℕ} {φ : ClosedSpace ℝ →ₗ[ℝ] ℝ}
    (hφ : ∀ x : circleDegree (m + 1), ClosedSpace.FIQuotient.mk ℝ (m + 1) x = 0 → φ x = 0)
    {y : ClosedSpace ℝ} (hy : y ∈ circleDegree m) :
    φ (Diagram.singleChord.closedClass ℝ * y) = 0 := by
  have hl : Diagram.singleChord.IsLegLinked := fun v => v.elim0
  refine Submodule.span_induction (p := fun y _ =>
    φ (Diagram.singleChord.closedClass ℝ * y) = 0) ?_ (by simp) (fun a b _ _ ha hb => by
      simp [mul_add, ha, hb]) (fun c a _ ha => by
      rw [ClosedSpace.mul_def, map_smul, ← ClosedSpace.mul_def, map_smul, ha, smul_zero]) hy
  rintro _ ⟨E, hE, rfl⟩
  rw [Diagram.closedClass, dif_pos hl, ClosedSpace.of_mul_of]
  set F := TangleDiagram.unionAt () (Diagram.singleChord.toTangleDiagram hl) E
  have hF : F.degree = m + 1 := by
    change (Fintype.card (Fin 0 ⊕ E.V) + Fintype.card (Fin 2 ⊕ E.L)) / 2 = m + 1
    change (Fintype.card E.V + Fintype.card E.L) / 2 = m at hE
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    omega
  have hiso : F.HasIsolatedChord := by
    refine ⟨Sum.inl (0 : Fin 2), Sum.inl (1 : Fin 2), (E.legs ()).map Sum.inr, ?_, ?_⟩
    · rfl
    · simp only [F, TangleDiagram.unionAt, if_pos]
      exact List.IsRotated.refl _
  refine hφ ⟨TangleSpace.of ℝ _ F, Submodule.subset_span ⟨F, hF, rfl⟩⟩ ?_
  exact (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span ⟨F, hF, hiso, rfl⟩)

section Limits

variable {k m : ℕ} {η C r₀ : ℝ} {γ : ℝ → (Fin k → Bool) → ℝ → Space} {P : Finset ℝ}
  {a : Fin k → ℝ} {p : Fin k → Space}

/-- A product of integrals in the expansion does not count in the limit below the degree of the
double points, nor at it with a trivalent vertex. -/
theorem tendsto_altSum_term
    (hUB : ∀ {t s : ℕ} (D : Diagram (Fin t) (Fin s)), D.IsLoopFree → D.IsLegLinked →
      UniformBounds D)
    (hr₀ : 0 < r₀) (hP : P.card ≤ m) (hγ : ∀ r ∈ Ioo 0 r₀, ResolutionBounds (γ r) P a p r η C)
    (φ : ClosedSpace ℝ →ₗ[ℝ] ℝ) {t s : ℕ} {D : Diagram (Fin t) (Fin s)} (hD : D.IsLoopFree)
    {j q : ℕ} (hdeg : 2 * j + (t + s) < 2 * k ∨ 2 * j + (t + s) = 2 * k ∧ 0 < t) :
    Tendsto (fun r => termCoeff φ j q D * altSum fun σ =>
      Diagram.singleChord.knotConfigurationIntegral (γ r σ) ^ j *
        D.knotConfigurationIntegral (γ r σ)) (𝓝[>] 0) (𝓝 0) := by
  by_cases hl : D.IsLegLinked
  · simpa using (tendsto_altSum_mul hD (hUB D hD hl)
      (hUB _ Diagram.isLoopFree_singleChord fun v => v.elim0) hr₀ hP hγ hdeg).const_mul
        (termCoeff φ j q D)
  · simp [termCoeff, Diagram.closedClass, hl]

/-- **Beyond `n` double points the alternating sums of the term of degree `n` tend to zero.** -/
theorem tendsto_altSum_component {n : ℕ} (hn : n < k)
    (hUB : ∀ {t s : ℕ} (D : Diagram (Fin t) (Fin s)), D.IsLoopFree → D.IsLegLinked →
      UniformBounds D)
    (hr₀ : 0 < r₀) (hP : P.card ≤ m) (hγ : ∀ r ∈ Ioo 0 r₀, ResolutionBounds (γ r) P a p r η C)
    (φ : ClosedSpace ℝ →ₗ[ℝ] ℝ) :
    Tendsto (fun r => altSum fun σ =>
      φ (GradedCompletion.component circleDegree n (correctedCurveSeries (γ r σ))))
        (𝓝[>] 0) (𝓝 0) := by
  simp only [apply_component_correctedCurveSeries, altSum_sum, altSum_const_mul]
  refine tendsto_sum_zero fun j hj => ?_
  refine tendsto_sum_zero fun p hp => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
  refine tendsto_sum_zero fun s hs => ?_
  refine tendsto_sum_zero fun D hD => ?_
  rw [Finset.mem_range] at hs
  rcases lt_or_ge p.2 j with hq | hq
  · simp [termCoeff, component_pow_anomaly_eq_zero hq]
  · exact tendsto_altSum_term hUB hr₀ hP hγ φ (mem_loopFree.1 hD) (Or.inl (by omega))

/-- **At `n` double points, modulo the one-term relation, only the chord diagrams remain.** -/
theorem tendsto_altSum_component_top {n : ℕ} (hn : n = k)
    (hUB : ∀ {t s : ℕ} (D : Diagram (Fin t) (Fin s)), D.IsLoopFree → D.IsLegLinked →
      UniformBounds D)
    (hr₀ : 0 < r₀) (hP : P.card ≤ m) (hγ : ∀ r ∈ Ioo 0 r₀, ResolutionBounds (γ r) P a p r η C)
    (φ : ClosedSpace ℝ →ₗ[ℝ] ℝ)
    (hφ : ∀ x : circleDegree n, ClosedSpace.FIQuotient.mk ℝ n x = 0 → φ x = 0)
    {N : Diagram (Fin 0) (Fin (2 * n)) → ℝ}
    (hN : ∀ D : Diagram (Fin 0) (Fin (2 * n)), D.IsLoopFree → Tendsto (fun r => altSum fun σ =>
      D.knotConfigurationIntegral (γ r σ)) (𝓝[>] 0) (𝓝 (N D))) :
    Tendsto (fun r => altSum fun σ =>
      φ (GradedCompletion.component circleDegree n (correctedCurveSeries (γ r σ)))) (𝓝[>] 0)
      (𝓝 (∑ D ∈ loopFree 0 (2 * n),
        (Diagram.circleNamingCount 0 (2 * n) : ℝ)⁻¹ * N D * φ (D.closedClass ℝ))) := by
  simp only [apply_component_correctedCurveSeries, altSum_sum, altSum_const_mul]
  set L := ∑ D ∈ loopFree 0 (2 * n),
    (Diagram.circleNamingCount 0 (2 * n) : ℝ)⁻¹ * N D * φ (D.closedClass ℝ)
  have hmain : ∀ t, t = 0 → Tendsto (fun r => ∑ D ∈ loopFree t (2 * n), termCoeff φ 0 0 D *
      altSum fun σ => Diagram.singleChord.knotConfigurationIntegral (γ r σ) ^ 0 *
        D.knotConfigurationIntegral (γ r σ)) (𝓝[>] 0) (𝓝 L) := by
    intro t ht
    subst ht
    refine tendsto_finsetSum _ fun D hD => ?_
    have he : termCoeff φ 0 0 D =
        (Diagram.circleNamingCount 0 (2 * n) : ℝ)⁻¹ * φ (D.closedClass ℝ) := by
      simp [termCoeff]
    simp only [pow_zero, one_mul, he]
    convert (hN D (mem_loopFree.1 hD)).const_mul _ using 2
    ring
  have hsum : ∀ {ι : Type} (T : Finset ι) (i₀ : ι) (f : ι → ℝ → ℝ) (l : ℝ), i₀ ∈ T →
      Tendsto (f i₀) (𝓝[>] 0) (𝓝 l) →
      (∀ i ∈ T, i ≠ i₀ → Tendsto (f i) (𝓝[>] 0) (𝓝 0)) →
      Tendsto (fun r => ∑ i ∈ T, f i r) (𝓝[>] 0) (𝓝 l) := by
    intro ι T i₀ f l hi hl h
    classical
    have h' := tendsto_finsetSum T (f := f) (a := fun i => if i = i₀ then l else 0) fun i hi' => by
      by_cases e : i = i₀
      · simpa [e] using hl
      · simpa [e] using h i hi' e
    simpa [Finset.sum_ite_eq', hi] using h'
  refine hsum _ 0 _ _ (Finset.mem_range.2 (by omega)) (hsum _ (n, 0) _ _
    (Finset.HasAntidiagonal.mem_antidiagonal.2 rfl) (hsum _ (2 * n) _ _
      (Finset.mem_range.2 (by omega)) (hmain _ (Nat.sub_self _)) ?_) ?_) ?_
  · intro s hs hne
    rw [Finset.mem_range] at hs
    exact tendsto_sum_zero fun D hD => tendsto_altSum_term hUB hr₀ hP hγ φ
      (mem_loopFree.1 hD) (Or.inr ⟨by omega, by omega⟩)
  · intro p hp hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    refine tendsto_sum_zero fun s hs => ?_
    rw [Finset.mem_range] at hs
    have hlt : p.1 < n := by
      by_contra h
      exact hne (Prod.ext (by omega) (by omega))
    exact tendsto_sum_zero fun D hD => tendsto_altSum_term hUB hr₀ hP hγ φ
      (mem_loopFree.1 hD) (Or.inl (by omega))
  · intro j hj hne
    refine tendsto_sum_zero fun p hp => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    refine tendsto_sum_zero fun s hs => ?_
    rw [Finset.mem_range] at hs
    refine tendsto_sum_zero fun D hD => ?_
    rcases lt_trichotomy p.2 j with hq | hq | hq
    · simp [termCoeff, component_pow_anomaly_eq_zero hq]
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hne
      obtain ⟨l, rfl⟩ : ∃ l, n = l + 1 := ⟨n - 1, by omega⟩
      have hz : φ (D.closedClass ℝ *
          GradedCompletion.component circleDegree p.2 (bottTaubesAnomaly ℝ ^ (i + 1))) = 0 := by
        rw [hq, component_pow_anomaly_succ, mul_left_comm]
        refine chord_mul_eq_zero hφ ?_
        have hi : GradedCompletion.component circleDegree i (bottTaubesAnomaly ℝ ^ i) ∈
            circleDegree i := by
          rw [GradedCompletion.component_apply]
          exact (bottTaubesAnomaly ℝ ^ i).2 i
        convert SetLike.mul_mem_graded
          (D.closedClass_mem_degreePart ℝ (n := p.1) (by omega)) hi using 2
        omega
      simp only [termCoeff, hz, mul_zero, zero_mul]
      exact tendsto_const_nhds
    · exact tendsto_altSum_term hUB hr₀ hP hγ φ (mem_loopFree.1 hD) (Or.inl (by omega))

end Limits

/-- Every linear form on the quotient of degree `n` extends to one on all diagrams. -/
theorem exists_extend_oneTerm {n : ℕ} (ψ : Module.Dual ℝ (ClosedSpace.FIQuotient ℝ n)) :
    ∃ φ : ClosedSpace ℝ →ₗ[ℝ] ℝ, ∀ x : circleDegree n,
      φ x = ψ (ClosedSpace.FIQuotient.mk ℝ n x) := by
  obtain ⟨φ, hφ⟩ := (ψ.comp (ClosedSpace.FIQuotient.mk ℝ n)).exists_extend
  exact ⟨φ, fun x => LinearMap.congr_fun hφ x⟩

/-- The limit at `n` double points in the quotient by the one-term relation. -/
theorem tendsto_altSum_oneTermPart {k m : ℕ} {η C r₀ : ℝ}
    {γ : ℝ → (Fin k → Bool) → ℝ → Space} {P : Finset ℝ} {a : Fin k → ℝ} {p : Fin k → Space}
    (hUB : ∀ {t s : ℕ} (D : Diagram (Fin t) (Fin s)), D.IsLoopFree → D.IsLegLinked →
      UniformBounds D)
    (hr₀ : 0 < r₀) (hP : P.card ≤ m) (hγ : ∀ r ∈ Ioo 0 r₀, ResolutionBounds (γ r) P a p r η C)
    {N : Diagram (Fin 0) (Fin (2 * k)) → ℝ}
    (hN : ∀ D : Diagram (Fin 0) (Fin (2 * k)), D.IsLoopFree → Tendsto (fun r => altSum fun σ =>
      D.knotConfigurationIntegral (γ r σ)) (𝓝[>] 0) (𝓝 (N D)))
    (ψ : Module.Dual ℝ (ClosedSpace.FIQuotient ℝ k)) :
    Tendsto (fun r => altSum fun σ => ψ (oneTermPart ℝ k (correctedCurveSeries (γ r σ))))
      (𝓝[>] 0) (𝓝 (∑ D ∈ loopFree 0 (2 * k), (Diagram.circleNamingCount 0 (2 * k) : ℝ)⁻¹ * N D *
        ψ (ClosedSpace.FIQuotient.mk ℝ k
          ⟨D.closedClass ℝ, D.closedClass_mem_degreePart ℝ (by omega)⟩))) := by
  obtain ⟨φ, hφ⟩ := exists_extend_oneTerm ψ
  have h := tendsto_altSum_component_top rfl hUB hr₀ hP hγ φ
    (fun x hx => by rw [hφ, hx, map_zero]) hN
  refine (h.congr fun r => ?_).trans (le_of_eq (congrArg _ (Finset.sum_congr rfl fun D _ => ?_)))
  · refine congrArg altSum (funext fun σ => ?_)
    exact hφ ⟨_, (correctedCurveSeries (γ r σ)).2 k⟩
  · rw [← hφ]

end Jacobi.Universality
