/-
Families on closed four-manifolds whose solutions are compact.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Compactness.ClosedFamily
import Canon.Lemmas.FurtherProofs.InstantonKnot.Generic.FreeCoefficients

/-!
# Tame families on closed four-manifolds

The equations of a family on a closed four-manifold are tame at a parameter if the connections which
almost solve them have a common gap, and a charge below one on small sets.  Then solutions for
parameters which tend to this one have limits.  Families stay tame if further perturbations with
small coefficients are added.

## Main definition

* `FurtherProofs.InstantonKnot.Family.IsTameAt`

## Main results

* `FurtherProofs.InstantonKnot.Family.isTameAt_of_hasGap`,
  `FurtherProofs.InstantonKnot.Family.isTameAt_of_energy`: families with small terms.
* `FurtherProofs.InstantonKnot.Family.IsTameAt.isProperAt`: limits.
* `FurtherProofs.InstantonKnot.Family.IsTameAt.withCoefficients`: further perturbations.
* `FurtherProofs.InstantonKnot.Family.exists_isTameAt_and_surjective`: finitely many perturbations
  which make all solutions regular.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal Real
open Set Manifold MeasureTheory Filter Function
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.Family

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {P : Family F Λ} {l : Λ}

/-- Near the parameter `l` the connections which almost solve the equations have a common gap, and
their charge off small sets is so large that it stays below one on these sets. -/
structure IsTameAt (P : Family F Λ) (l : Λ) : Prop where
  exists_hasGap : ∃ C, ∃ b > 0, ∀ᶠ m in 𝓝 l, ∀ A, F.IsConnection A →
    (∀ x, ‖(P.problem fun _ _ => ()).equation (m, A) x‖ ≤ b) → F.HasGap A C
  exists_neg_le_charge : ∃ δ, ∫ x, F.chargeDensity 0 x ∂T.volume + δ < 2 * π ^ 2 ∧
    ∃ b > 0, ∃ U ∈ 𝓝 l, ∀ x, ∃ V ∈ 𝓝 x, ∀ m ∈ U, ∀ A, F.IsConnection A →
      (∀ x, ‖(P.problem fun _ _ => ()).equation (m, A) x‖ ≤ b) →
        ∀ Z ⊆ V, MeasurableSet Z → -δ ≤ ∫ y in Zᶜ, F.chargeDensity A y ∂T.volume

theorem IsTameAt.eventually (h : P.IsTameAt l) : ∀ᶠ m in 𝓝 l, P.IsTameAt m := by
  obtain ⟨⟨C, b, hb, hC⟩, δ, hδ, b', hb', U, hU, h⟩ := h
  filter_upwards [hC.eventually_nhds, eventually_mem_nhds_iff.2 hU] with m h1 h2
  exact ⟨⟨C, b, hb, h1⟩, δ, hδ, b', hb', U, h2, h⟩

variable [CompactSpace M]

variable (P l) in
/-- The volumes for the parameters near `l`. -/
private theorem eventually_volume_le [BoundarylessManifold I M] : ∀ᶠ m in 𝓝 l,
    (T.stretch (P.metric m)).volume.real univ ≤ 2 * (T.stretch (P.metric l)).volume.real univ := by
  filter_upwards [P.isSmoothFamily_metric.eventually_volume_le isCompact_univ l] with m hm
  have h := (hm univ subset_rfl .univ).1 univ
  rw [Measure.restrict_univ, Measure.restrict_univ, Measure.smul_apply, smul_eq_mul] at h
  simpa [Measure.real, ENNReal.toReal_mul] using ENNReal.toReal_mono (by finiteness) h

section Gap

variable [I.Boundaryless] {b : ℝ}
  (hb : ∀ᶠ m in 𝓝 l, ∀ A, F.IsConnection A → ∀ x, ‖P.term m A x‖ ≤ b)
  (h : ∫ x, F.chargeDensity 0 x ∂T.volume +
    b ^ 2 * (T.stretch (P.metric l)).volume.real univ < 2 * π ^ 2)
include hb h

/-- **Families with small terms are tame** if one gap serves for all connections which are almost
anti-self-dual. -/
theorem isTameAt_of_hasGap {ε : ℝ} (hε : b < ε) (hC : ∃ C, ∀ᶠ m in 𝓝 l, ∀ A, F.IsConnection A →
      (∀ x, ‖F.theory.equation (P.metric m) A x‖ ≤ ε) → F.HasGap A C) : P.IsTameAt l := by
  set q := ∫ x, F.chargeDensity 0 x ∂T.volume
  set v := (T.stretch (P.metric l)).volume.real univ
  obtain ⟨C, hC⟩ := hC
  have h1 : ContinuousAt (fun a : ℝ => q + a ^ 2 * v) b := by fun_prop
  obtain ⟨e, he, h2⟩ := Metric.eventually_nhds_iff.1 (h1.eventually_lt_const h)
  -- connections which almost solve the equations are almost anti-self-dual
  have h3 {m A} (hA : F.IsConnection A) (hm : ∀ A, F.IsConnection A → ∀ x, ‖P.term m A x‖ ≤ b) {a}
      (ha : ∀ x, ‖(P.problem fun _ _ => ()).equation (m, A) x‖ ≤ a) (x : M) :
      ‖F.theory.equation (P.metric m) A x‖ ≤ a + b := by
    rw [← add_sub_cancel_right (F.theory.equation _ _ _) (P.term m A x)]
    exact (norm_sub_le _ _).trans (add_le_add (ha x) (hm A hA x))
  refine ⟨⟨C, ε - b, sub_pos.2 hε, ?_⟩, (e / 2 + b) ^ 2 * v, h2 (by simp [abs_of_pos he, he]),
    e / 2, half_pos he, _, (P.eventually_volume_le l).and hb, fun x => ⟨univ, univ_mem,
      fun m hm A hA ha Z _ hZ => ?_⟩⟩
  · filter_upwards [hC, hb] with m h4 h5 A hA ha
    exact h4 A hA fun x => (h3 hA h5 ha x).trans_eq (sub_add_cancel _ _)
  · have h4 := QuaternionBundle.le_setIntegral_chargeDensity hA (h3 hA hm.2 ha) hZ.compl
    have h5 := (measureReal_mono (μ := (T.stretch (P.metric m)).volume) (subset_univ Zᶜ)).trans hm.1
    nlinarith [sq_nonneg (e / 2 + b)]

/-- **Families with small terms are tame** if one gap serves for all connections of small energy. -/
theorem isTameAt_of_energy [T2Space M] {e : ℝ} (he : 2 * (∫ x, F.chargeDensity 0 x ∂T.volume +
      b ^ 2 * (T.stretch (P.metric l)).volume.real univ) < e)
    (hC : ∃ C, ∀ᶠ m in 𝓝 l, ∀ A, F.IsConnection A →
      ∫ x, (F.stretch (P.metric m)).energyDensity ((P.metric m).components A) x
        ∂(T.stretch (P.metric m)).volume ≤ e → F.HasGap A C) : P.IsTameAt l := by
  set q := ∫ x, F.chargeDensity 0 x ∂T.volume
  set v := (T.stretch (P.metric l)).volume.real univ
  obtain ⟨C, hC⟩ := hC
  have h1 : ContinuousAt (fun a : ℝ => 2 * (q + a ^ 2 * v)) b := by fun_prop
  obtain ⟨ε, hε, h2⟩ := Metric.eventually_nhds_iff.1 (h1.eventually_lt_const he)
  refine isTameAt_of_hasGap hb h (lt_add_of_pos_right b (half_pos hε)) ⟨C, ?_⟩
  filter_upwards [hC, P.eventually_volume_le l] with m h3 h4 A hA hx
  refine h3 A hA ((QuaternionBundle.integral_energyDensity_stretch_le hA hx).trans ?_)
  have h5 : (b + ε / 2) ^ 2 * (T.stretch (P.metric m)).volume.real univ ≤
      (b + ε / 2) ^ 2 * (2 * v) := by gcongr
  linarith [h2 (y := b + ε / 2) (by simp [abs_of_pos hε, hε])]

end Gap

section Coefficients

variable {ι : Type} [Fintype ι] {R : ι → Perturbation F} {hR : ∀ i, P.IsSeparatedFrom (R i)}

/-- Small coefficients change the terms by little. -/
private theorem eventually_norm_sub_le {ε : ℝ} (hε : 0 < ε) : ∀ᶠ m in 𝓝 (l, (0 : ι → ℝ)), ∀ A,
    F.IsConnection A → ∀ x, ‖P.term m.1 A x - (P.withCoefficients hR).term m A x‖ ≤ ε := by
  have h1 : Tendsto (fun m : Λ × (ι → ℝ) => ∑ i, ‖m.2 i‖ * (R i).bound) (𝓝 (l, 0)) (𝓝 0) := by
    have : Continuous fun m : Λ × (ι → ℝ) => ∑ i, ‖m.2 i‖ * ((R i).bound : ℝ) := by fun_prop
    simpa using this.tendsto (l, 0)
  filter_upwards [h1.eventually_le_const hε] with m hm A hA x
  rw [withCoefficients_term, Pi.add_apply, sub_add_cancel_left, norm_neg, Finset.sum_apply]
  refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)).trans hm
  rw [Pi.smul_apply, norm_smul]
  gcongr
  have h2 := (R i).enorm_le x hA
  rwa [← ofReal_norm, ENNReal.ofReal_le_coe] at h2

/-- **Further perturbations with small coefficients.** -/
theorem IsTameAt.withCoefficients (h : P.IsTameAt l) : (P.withCoefficients hR).IsTameAt (l, 0) := by
  obtain ⟨⟨C, b, hb, hC⟩, δ, hδ, b', hb', U, hU, h⟩ := h
  have h1 {b : ℝ} (hb : 0 < b) : ∀ᶠ m in 𝓝 (l, (0 : ι → ℝ)), ∀ A, F.IsConnection A →
      (∀ x, ‖((P.withCoefficients hR).problem fun _ _ => ()).equation (m, A) x‖ ≤ b / 2) →
        ∀ x, ‖(P.problem fun _ _ => ()).equation (m.1, A) x‖ ≤ b := by
    filter_upwards [eventually_norm_sub_le (hR := hR) (half_pos hb)] with m h2 A hA hx x
    change ‖F.theory.equation (P.metric m.1) A x + P.term m.1 A x‖ ≤ b
    rw [← add_add_sub_cancel _ _ ((P.withCoefficients hR).term m A x), ← add_halves b]
    exact (norm_add_le _ _).trans (add_le_add (hx x) (h2 A hA x))
  refine ⟨⟨C, b / 2, half_pos hb, ?_⟩, δ, hδ, b' / 2, half_pos hb', _,
    inter_mem (continuous_fst.continuousAt.preimage_mem_nhds hU) (h1 hb'), fun x => (h x).imp
      fun V hV => ⟨hV.1, fun m hm A hA hx => hV.2 m.1 hm.1 A hA (hm.2 A hA hx)⟩⟩
  filter_upwards [continuous_fst.continuousAt.eventually hC, h1 hb] with m h2 h3 A hA hx
  exact h2 A hA (h3 A hA hx)

end Coefficients

variable [I.Boundaryless] [T2Space M] [FiniteDimensional ℝ Λ] [PreconnectedSpace M] [Nonempty M]

/-- **Solutions of tame families have limits.** -/
theorem IsTameAt.isProperAt (h : P.IsTameAt l) (hT : ∀ k, T.source k ≠ univ) : P.IsProperAt l := by
  intro z hz hl
  obtain ⟨⟨C, b, hb, hC⟩, δ, hδ, b', hb', U, hU, h⟩ := h
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hl.eventually (hC.and hU))
  have hl' : Tendsto (fun n => (z (n + N)).1) atTop (𝓝 l) := hl.comp (tendsto_add_atTop_nat N)
  have hA (n) : F.IsConnection (z n).2 := (hz n).isField.1
  have h0 (n) : (P.problem fun _ _ => ()).equation (z n) = 0 := (hz n).equation_eq_zero
  have h1 (n) := hN (n + N) (Nat.le_add_left N n)
  have h2 (n) {a : ℝ} (ha : 0 < a) (x : M) : ‖(P.problem fun _ _ => ()).equation (z n) x‖ ≤ a :=
    (norm_eq_zero.2 (congrFun (h0 n) x)).trans_le ha.le
  obtain ⟨φ, hφ, z₀, -, hB, hB0, hlim, hg⟩ := exists_subseq_isClose (z := fun n => z (n + N)) hT hδ
    hl'.isCompact_insert_range (fun n => mem_insert_of_mem _ ⟨n, rfl⟩) (fun n => hA _)
    (fun n => h0 _) (fun x => (h x).imp fun V hV => ⟨hV.1, fun n =>
      hV.2 _ (h1 n).2 _ (hA _) (h2 _ hb')⟩) (C := C) fun n => (h1 n).1 _ (hA _) (h2 _ hb)
  obtain rfl : z₀.1 = l := tendsto_nhds_unique hlim (hl'.comp hφ.tendsto_atTop)
  obtain ⟨K, hK⟩ := isCompact_univ.exists_bound_of_continuousOn hB.1.continuous_norm.continuousOn
  exact ⟨fun n => φ n + N, fun m n h => Nat.add_lt_add_right (hφ h) N, z₀.2,
    ⟨⟨hB, K, fun x => by simpa using hK x (mem_univ x)⟩, hB0, rfl⟩, hg⟩

/-- **Finitely many perturbations** with small free coefficients make all solutions regular. -/
theorem exists_isTameAt_and_surjective {S : Set Λ} (hS : IsCompact S) {𝓠 : Set (Perturbation F)}
    (h𝓠 : ∀ Q ∈ 𝓠, P.IsSeparatedFrom Q) (hT : ∀ k, T.source k ≠ univ)
    (hP : ∀ l ∈ S, P.IsTameAt l)
    (h : ∀ l ∈ S, ∀ A, (P.problem fun _ _ => ()).IsSolution (l, A) → P.IsDetectedAt 𝓠 l A) :
    ∃ (n : ℕ) (R : Fin n → 𝓠), ∀ᶠ m in 𝓝ˢ (S ×ˢ {0}),
      (P.withCoefficients fun i => h𝓠 _ (R i).2).IsTameAt m ∧ ∀ A,
        ((P.withCoefficients fun i => h𝓠 _ (R i).2).problem fun _ _ => ()).IsSolution (m, A) →
          ∀ L, ((P.withCoefficients fun i => h𝓠 _ (R i).2).problem fun _ _ => ()).IsLinearization
            (m, A) L → Surjective L := by
  have hC (l) (hl : l ∈ S) (A) (hA : (P.problem fun _ _ => ()).IsSolution (l, A)) :
      ∃ C, F.HasGap A C := by
    obtain ⟨C, b, hb, hC⟩ := (hP l hl).exists_hasGap
    exact ⟨C, hC.self_of_nhds A hA.isField.1 fun x =>
      (norm_eq_zero.2 (congrFun hA.equation_eq_zero x)).trans_le hb.le⟩
  obtain ⟨n, R, hR⟩ := exists_withCoefficients_surjective hS h𝓠 hC h fun n R l hl =>
    (hP l hl).withCoefficients.isProperAt hT
  refine ⟨n, R, (eventually_nhdsSet_iff_forall.2 ?_).and hR⟩
  rintro ⟨l, _⟩ ⟨hl, rfl⟩
  exact (hP l hl).withCoefficients.eventually

end FurtherProofs.InstantonKnot.Family
