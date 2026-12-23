/-
Connections and solutions on disjoint unions of framed four-manifolds.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Count.ClassFarOut
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.SumPerturbation
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Truncate
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.FrameMap
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.CovariantProjection

/-!
# Solutions on disjoint unions

A connection on a disjoint union of framed four-manifolds solves the perturbed equation, is gauge
equivalent to another one, has a gap or has trivial ends if and only if its restrictions to all
parts do.  Its charge is the sum of theirs.

## Main results

* `FurtherProofs.PropertyP.Piece.isGaugeEquivalent_sigma_iff`,
  `FurtherProofs.PropertyP.Piece.charge_eq_sum_sigma`,
  `FurtherProofs.PropertyP.Piece.hasTrivialEnds_sigma_iff`,
  `FurtherProofs.PropertyP.Piece.hasGap_sigma_iff`
* `FurtherProofs.PropertyP.Perturbation.IsSum.isSolution_iff`,
  `FurtherProofs.PropertyP.Perturbation.IsSum.hasEndLimit_iff`
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal
open Set Manifold MeasureTheory Function

noncomputable section

namespace FurtherProofs.PropertyP

variable {G : Type} [Group G] {q : G → ℍ[ℝ]}

namespace Piece

section Embedding

variable {X Y : Piece G q} {j : X → Y} (hj : IsEmbedding j) {A : Fin 4 → Y → ℍ[ℝ]}
  (hA : ∀ i, ContMDiff (𝓡 4) 𝓘(ℝ, ℍ[ℝ]) ∞ (A i))

include hj hA

/-- The curvature of a restriction. -/
theorem IsEmbedding.curvature_comp (i k : Fin 4) (x : X) :
    curvature X.isLocalFrameOn (fun i x => A i (j x)) i k x =
      curvature Y.isLocalFrameOn A i k (j x) :=
  curvature_eq_of_mfderiv Y.isLocalFrameOn X.isLocalFrameOn hj.contMDiff
    (fun x i => hj.mfderiv_frame i x) (fun i => (hA i).mdifferentiableAt (by simp)) i k

theorem IsEmbedding.energyDensity_comp (x : X) :
    energyDensity X.isLocalFrameOn (fun i x => A i (j x)) x =
      energyDensity Y.isLocalFrameOn A (j x) := by
  simp only [energyDensity, hj.curvature_comp hA]

theorem IsEmbedding.chargeDensity_comp (x : X) :
    chargeDensity X.isLocalFrameOn (fun i x => A i (j x)) x =
      chargeDensity Y.isLocalFrameOn A (j x) := by
  simp only [chargeDensity, hj.curvature_comp hA]

theorem IsEmbedding.selfDualCurvature_comp (i : Fin 3) (x : X) :
    selfDualCurvature X.isLocalFrameOn (fun i x => A i (j x)) i x =
      selfDualCurvature Y.isLocalFrameOn A i (j x) := by
  simp only [selfDualCurvature, selfDual, hj.curvature_comp hA]

end Embedding

section Sigma

variable {α : Type*} {M : α → Piece G q} {X : Piece G q} {j : ∀ a, M a → X}
  (hj : ∀ a, IsEmbedding (j a)) (hb : Bijective fun p : Σ a, M a => j p.1 p.2)
  {A B : Fin 4 → X → ℍ[ℝ]}

include hj hb

/-- Connections on a disjoint union. -/
theorem isConnection_sigma_iff {κ : Type*} {A : κ → X → ℍ[ℝ]} :
    IsConnection (𝓡 4) q A ↔ ∀ a, IsConnection (𝓡 4) q fun i x => A i (j a x) := by
  refine ⟨fun hA a => (hj a).isConnection_comp hA, fun hA i =>
    ⟨contMDiff_of_sigma hj hb fun a => (hA a i).1, fun z => ?_, fun g z => ?_⟩⟩ <;>
    obtain ⟨a, x, rfl⟩ := exists_eq_of_sigma hb z
  · exact (hA a i).2.1 x
  · rw [← (hj a).map_smul]
    exact (hA a i).2.2 g x

/-- Gauge transformations of a disjoint union. -/
theorem mem_gaugeGroup_sigma_iff {u : X → ℍ[ℝ]} :
    u ∈ gaugeGroup (𝓡 4) q ↔ ∀ a, (fun x => u (j a x)) ∈ gaugeGroup (𝓡 4) q := by
  refine ⟨fun hu a => (hj a).comp_mem_gaugeGroup hu, fun hu =>
    ⟨contMDiff_of_sigma hj hb fun a => (hu a).1, fun z => ?_, fun g z => ?_⟩⟩ <;>
    obtain ⟨a, x, rfl⟩ := exists_eq_of_sigma hb z
  · exact (hu a).2.1 x
  · rw [← (hj a).map_smul]
    exact (hu a).2.2 g x

/-- **Gauge equivalence on a disjoint union.** -/
theorem isGaugeEquivalent_sigma_iff : IsGaugeEquivalent X.frame q A B ↔ ∀ a,
    IsGaugeEquivalent (M a).frame q (fun i x => A i (j a x)) fun i x => B i (j a x) := by
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨u, hu, rfl⟩ a
    exact ⟨_, (hj a).comp_mem_gaugeGroup hu, ((hj a).gaugeTransform_comp A hu.1).symm⟩
  · choose u hu h1 using h
    have h2 : ∀ a, (fun x => sigmaElim hb u (j a x)) = u a := fun a => funext fun x =>
      sigmaElim_apply hb u a x
    have h3 : sigmaElim hb u ∈ gaugeGroup (𝓡 4) q :=
      (mem_gaugeGroup_sigma_iff hj hb).2 fun a => (h2 a).symm ▸ hu a
    refine ⟨_, h3, funext₂ fun i z => ?_⟩
    obtain ⟨a, x, rfl⟩ := exists_eq_of_sigma hb z
    have h4 := congrFun₂ ((hj a).gaugeTransform_comp A h3.1) i x
    rwa [h2, h1] at h4

variable [∀ a, MeasurableSpace (M a)] [∀ a, BorelSpace (M a)] [MeasurableSpace X] [BorelSpace X]

/-- **The volume of a disjoint union.** -/
theorem frameVolume_eq_sum_sigma [Countable α] :
    frameVolume X.frame = Measure.sum fun a => (frameVolume (M a).frame).map (j a) := by
  have h1 : ⋃ a, range (j a) = univ := eq_univ_of_forall fun z => by
    obtain ⟨a, x, rfl⟩ := exists_eq_of_sigma hb z
    exact mem_iUnion.2 ⟨a, x, rfl⟩
  have h2 : Pairwise (Disjoint on fun a => range (j a)) := fun a b hab =>
    disjoint_left.2 fun z ⟨x, hx⟩ ⟨y, hy⟩ => hab (eq_of_sigma_eq hb (hx.trans hy.symm))
  simp only [fun a => (hj a).map_frameVolume]
  rw [← Measure.restrict_iUnion h2 fun a => (hj a).isOpenEmbedding.isOpen_range.measurableSet, h1,
    Measure.restrict_univ]

variable {V : Type*} [NormedAddCommGroup V] {F : X → V}

theorem lintegral_eq_sum_sigma [Fintype α] (f : X → ℝ≥0∞) :
    ∫⁻ z, f z ∂frameVolume X.frame = ∑ a, ∫⁻ x, f (j a x) ∂frameVolume (M a).frame := by
  rw [frameVolume_eq_sum_sigma hj hb, lintegral_sum_measure, tsum_fintype]
  exact Finset.sum_congr rfl fun a _ => (hj a).measurableEmbedding.lintegral_map _

theorem integrable_sigma_iff [Fintype α] : Integrable F (frameVolume X.frame) ↔
    ∀ a, Integrable (fun x => F (j a x)) (frameVolume (M a).frame) := by
  rw [frameVolume_eq_sum_sigma hj hb, Measure.sum_fintype, integrable_finsetSum_measure]
  simp only [Finset.mem_univ, forall_true_left]
  exact forall_congr' fun a => (hj a).measurableEmbedding.integrable_map_iff

theorem integral_eq_sum_sigma [Fintype α] [NormedSpace ℝ V]
    (hF : Integrable F (frameVolume X.frame)) :
    ∫ z, F z ∂frameVolume X.frame = ∑ a, ∫ x, F (j a x) ∂frameVolume (M a).frame := by
  rw [frameVolume_eq_sum_sigma hj hb, Measure.sum_fintype] at hF ⊢
  rw [integral_finsetSum_measure (integrable_finsetSum_measure.1 hF)]
  exact Finset.sum_congr rfl fun a _ => (hj a).measurableEmbedding.integral_map _

/-- Functions on a disjoint union with integrable powers. -/
theorem memLp_sigma_iff [Finite α] {p : ℝ≥0∞} : MemLp F p (frameVolume X.frame) ↔
    ∀ a, MemLp (fun x => F (j a x)) p (frameVolume (M a).frame) := by
  have := Fintype.ofFinite α
  have h0 : ∀ a, MeasurableSet (range (j a)) := fun a =>
    (hj a).isOpenEmbedding.isOpen_range.measurableSet
  have h1 : ∀ a, MemLp F p ((frameVolume X.frame).restrict (range (j a))) ↔
      MemLp (fun x => F (j a x)) p (frameVolume (M a).frame) := fun a => by
    rw [← (hj a).map_frameVolume, (hj a).measurableEmbedding.memLp_map_measure_iff]
    rfl
  refine ⟨fun h a => (h1 a).1 (h.restrict _), fun h => ?_⟩
  have h2 : F = fun z => ∑ a, (range (j a)).indicator F z := by
    funext z
    obtain ⟨a, x, rfl⟩ := exists_eq_of_sigma hb z
    rw [Finset.sum_eq_single a (fun b _ hba => indicator_of_notMem (s := range (j b))
      (fun ⟨y, hy⟩ => hba (eq_of_sigma_eq hb hy)) F) (fun h => absurd (Finset.mem_univ a) h),
      indicator_of_mem (mem_range_self x)]
  rw [h2]
  exact memLp_finsetSum _ fun a _ => (memLp_indicator_iff_restrict (h0 a)).2 ((h1 a).2 (h a))

/-- The square of the norm in `L²` is the sum over the parts. -/
theorem eLpNorm_sq_eq_sum_sigma [Fintype α] : eLpNorm F 2 (frameVolume X.frame) ^ 2 =
    ∑ a, eLpNorm (fun x => F (j a x)) 2 (frameVolume (M a).frame) ^ 2 := by
  have h1 : ∀ {Y : Type} [MeasurableSpace Y] (μ : Measure Y) (f : Y → V),
      eLpNorm f 2 μ ^ 2 = ∫⁻ y, ‖f y‖ₑ ^ 2 ∂μ := fun μ f => by
    simpa using eLpNorm_nnreal_pow_eq_lintegral (μ := μ) (f := f) (p := 2) two_ne_zero
  simp only [h1, lintegral_eq_sum_sigma hj hb]

/-- **The charge on a disjoint union.** -/
theorem charge_eq_sum_sigma [Fintype α] (hA : IsConnection (𝓡 4) q A)
    (hi : Integrable (energyDensity X.isLocalFrameOn A) (frameVolume X.frame)) :
    charge X.isLocalFrameOn A = ∑ a, charge (M a).isLocalFrameOn fun i x => A i (j a x) := by
  have h1 : Integrable (chargeDensity X.isLocalFrameOn A) (frameVolume X.frame) :=
    hi.mono' hA.continuous_chargeDensity.aestronglyMeasurable
      (.of_forall fun x => abs_chargeDensity_le _ A x)
  simp only [charge, integral_eq_sum_sigma hj hb h1, Finset.mul_sum,
    (hj _).chargeDensity_comp fun i => (hA i).1]

/-- The energy on a disjoint union. -/
theorem integrable_energyDensity_sigma_iff [Fintype α] (hA : IsConnection (𝓡 4) q A) :
    Integrable (energyDensity X.isLocalFrameOn A) (frameVolume X.frame) ↔
      ∀ a, Integrable (energyDensity (M a).isLocalFrameOn fun i x => A i (j a x))
        (frameVolume (M a).frame) := by
  rw [integrable_sigma_iff hj hb]
  exact forall_congr' fun a => by
    rw [funext ((hj a).energyDensity_comp fun i => (hA i).1)]

omit [∀ a, MeasurableSpace (M a)] [∀ a, BorelSpace (M a)] [MeasurableSpace X] [BorelSpace X] hj in
/-- Bounded forms on a disjoint union. -/
theorem exists_norm_le_sigma_iff [Finite α] {κ : Type*} {A : κ → X → V} :
    (∃ K : ℝ, ∀ i z, ‖A i z‖ ≤ K) ↔ ∀ a, ∃ K : ℝ, ∀ i x, ‖A i (j a x)‖ ≤ K := by
  refine ⟨fun ⟨K, hK⟩ a => ⟨K, fun i x => hK i _⟩, fun h => ?_⟩
  choose K hK using h
  obtain ⟨C, hC⟩ := (finite_range K).bddAbove
  refine ⟨C, fun i z => ?_⟩
  obtain ⟨a, x, rfl⟩ := exists_eq_of_sigma hb z
  exact (hK a i x).trans (hC ⟨a, rfl⟩)

/-- **Gaps on a disjoint union.** -/
theorem hasGap_sigma_iff [Finite α] {C : ℝ≥0} : HasGap (I := 𝓡 4) X.frame q A C ↔
    ∀ a, HasGap (I := 𝓡 4) (M a).frame q (fun i x => A i (j a x)) C := by
  have := Fintype.ofFinite α
  have hc : ∀ {φ : X → ℍ[ℝ]} (a : α), IsTwistedTest (𝓡 4) q φ →
      (fun x => covForm X.frame A φ (j a x)) =
        covForm (M a).frame (fun i x => A i (j a x)) fun x => φ (j a x) := fun a hφ => by
    funext x
    ext i : 1
    rw [covForm_apply, covForm_apply, (hj a).frameDeriv_comp hφ.contMDiff]
  refine ⟨fun h a ψ hψ => ?_, fun h φ hφ => ?_⟩
  · classical
    let Ψ : ∀ b, M b → ℍ[ℝ] := update (fun _ _ => 0) a ψ
    let φ : X → ℍ[ℝ] := sigmaElim hb Ψ
    have h1 : ∀ x, φ (j a x) = ψ x := fun x => by
      rw [show φ (j a x) = Ψ a x from sigmaElim_apply hb Ψ a x, show Ψ a = ψ from update_self ..]
    have h2 : ∀ b x, b ≠ a → φ (j b x) = 0 := fun b x hba => by
      rw [show φ (j b x) = Ψ b x from sigmaElim_apply hb Ψ b x,
        show Ψ b = fun _ => 0 from update_of_ne hba ..]
    have hφ : IsTwistedTest (𝓡 4) q φ := by
      refine ⟨contMDiff_of_sigma hj hb fun b => ?_, .intro (hψ.hasCompactSupport.isCompact.image
        (hj a).contMDiff.continuous) fun z hz => ?_, fun z => ?_, fun g z => ?_⟩
      · by_cases hba : b = a
        · subst hba
          simpa only [h1] using hψ.contMDiff
        · simpa only [h2 b _ hba] using contMDiff_const
      all_goals
        obtain ⟨b, x, rfl⟩ := exists_eq_of_sigma hb z
        by_cases hba : b = a
      · subst hba
        rw [h1]
        exact image_eq_zero_of_notMem_tsupport fun hx => hz ⟨x, hx, rfl⟩
      · exact h2 b x hba
      · subst hba
        rw [h1, hψ.re_eq_zero]
      · rw [h2 b x hba, Quaternion.re_zero]
      · subst hba
        rw [← (hj b).map_smul, h1, h1, hψ.isTwisted g x]
      · rw [← (hj b).map_smul, h2 b _ hba, h2 b _ hba, mul_zero, zero_mul]
    have h3 : ∀ b ≠ a, eLpNorm (fun x => covForm X.frame A φ (j b x)) 2
        (frameVolume (M b).frame) = 0 := fun b hba => by
      have h4 : (fun x => φ (j b x)) = 0 := funext fun x => h2 b x hba
      rw [hc b hφ, h4]
      have h5 : covForm (M b).frame (fun i x => A i (j b x)) 0 = 0 := by
        funext x
        ext i : 1
        rw [covForm_apply, frameDeriv_eq_zero_of_notMem_tsupport _ _ (by simp)]
        simp [Ring.lie_def]
      rw [h5, eLpNorm_zero]
    have h6 := ENNReal.pow_le_pow_left (n := 2) (h φ hφ)
    rw [mul_pow, eLpNorm_sq_eq_sum_sigma hj hb, eLpNorm_sq_eq_sum_sigma hj hb,
      Finset.sum_eq_single a (fun b _ hba => by simp [h2 b _ hba])
        (fun h => absurd (Finset.mem_univ a) h),
      Finset.sum_eq_single a (fun b _ hba => by simp [h3 b hba])
        (fun h => absurd (Finset.mem_univ a) h), ← mul_pow, ENNReal.pow_le_pow_left_iff two_ne_zero,
      hc a hφ] at h6
    simpa only [h1] using h6
  · refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 ?_
    rw [mul_pow, eLpNorm_sq_eq_sum_sigma hj hb, eLpNorm_sq_eq_sum_sigma hj hb, Finset.mul_sum]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [← mul_pow, hc a hφ]
    exact ENNReal.pow_le_pow_left (h a _ ⟨hφ.contMDiff.comp (hj a).contMDiff,
      hφ.hasCompactSupport.comp_isClosedEmbedding (isClosedEmbedding_sigma hj hb a),
      fun x => hφ.re_eq_zero _, fun g x => (congrArg φ ((hj a).map_smul g x)).trans
        (hφ.isTwisted g _)⟩)

/-- **Trivial ends on a disjoint union.** -/
theorem hasTrivialEnds_sigma_iff [Finite α] {τ : X → ℝ} (hτ : Continuous τ) :
    HasTrivialEnds X.frame q τ A ↔ ∀ a,
      HasTrivialEnds (M a).frame q (fun x => τ (j a x)) fun i x => A i (j a x) := by
  have hS : ∀ R : ℝ, MeasurableSet {z | R < τ z} := fun R =>
    (isOpen_lt continuous_const hτ).measurableSet
  have hS' : ∀ (a : α) (R : ℝ), MeasurableSet {x | R < τ (j a x)} := fun a R =>
    (hj a).contMDiff.continuous.measurable (hS R)
  have h0 : ∀ {F : X → FormSpace} {R : ℝ},
      MemLp F 2 ((frameVolume X.frame).restrict {z | R < τ z}) ↔ ∀ a, MemLp (fun x => F (j a x)) 2
        ((frameVolume (M a).frame).restrict {x | R < τ (j a x)}) := fun {F R} => by
    rw [← memLp_indicator_iff_restrict (hS R), memLp_sigma_iff hj hb]
    refine forall_congr' fun a => ?_
    rw [← memLp_indicator_iff_restrict (hS' a R)]
    rfl
  have hg : ∀ {u : X → ℍ[ℝ]} {a : α} {x : M a}, ContMDiffAt (𝓡 4) 𝓘(ℝ, ℍ[ℝ]) ∞ u (j a x) →
      toForm (gaugeTransform X.frame u A) (j a x) =
        toForm (gaugeTransform (M a).frame (fun x => u (j a x)) fun i x => A i (j a x)) x :=
    fun {u a x} hu => by
      ext i : 1
      rw [toForm_apply, toForm_apply, gaugeTransform, gaugeTransform, frameDeriv_eq_of_mfderiv
        ((hj a).contMDiff.mdifferentiableAt (by simp)) ((hj a).mfderiv_frame i x)
        (hu.mdifferentiableAt (by simp))]
  refine ⟨fun ⟨u, R, hu, h2, C, hC⟩ a => ⟨fun x => u (j a x), R, fun x hx =>
    ⟨(hu _ hx).1.comp x ((hj a).contMDiff x), (hu _ hx).2.1, fun g => ?_⟩, ?_, C, fun x hx => ?_⟩,
    fun h => ?_⟩
  · exact (congrArg (fun y => u y * q g) ((hj a).map_smul g x)).trans ((hu _ hx).2.2 g)
  · exact (h0.1 h2 a).ae_eq (ae_restrict_of_forall_mem (hS' a R) fun x hx => hg (hu _ hx).1)
  · rw [← hg (hu _ hx).1]
    exact hC _ hx
  · choose u R hu h2 C hC using h
    obtain ⟨R', hR'⟩ := (finite_range R).bddAbove
    obtain ⟨C', hC'⟩ := (finite_range C).bddAbove
    have h3 : ∀ a, (fun x => sigmaElim hb u (j a x)) = u a := fun a => funext fun x =>
      sigmaElim_apply hb u a x
    have h4 : ∀ {a x}, R' < τ (j a x) → R a < τ (j a x) := fun hx => (hR' ⟨_, rfl⟩).trans_lt hx
    have h5 : ∀ {a x}, R' < τ (j a x) → ContMDiffAt (𝓡 4) 𝓘(ℝ, ℍ[ℝ]) ∞ (sigmaElim hb u) (j a x) :=
      fun {a x} hx => ((hj a).isLocalDiffeomorph x).contMDiffAt_comp_iff.1
        ((hu a x (h4 hx)).1.congr_of_eventuallyEq (.of_forall (congrFun (h3 a))))
    refine ⟨sigmaElim hb u, R', fun z hz => ?_, h0.2 fun a => ?_, C', fun z hz => ?_⟩
    · obtain ⟨a, x, rfl⟩ := exists_eq_of_sigma hb z
      refine ⟨h5 hz, ?_, fun g => ?_⟩
      · rw [sigmaElim_apply]
        exact (hu a x (h4 hz)).2.1
      · rw [← (hj a).map_smul, sigmaElim_apply, sigmaElim_apply]
        exact (hu a x (h4 hz)).2.2 g
    · refine ((h2 a).mono_measure (Measure.restrict_mono (fun x hx => h4 hx) le_rfl)).ae_eq
        (ae_restrict_of_forall_mem (hS' a R') fun x hx => ?_)
      beta_reduce
      rw [hg (h5 hx), h3]
    · obtain ⟨a, x, rfl⟩ := exists_eq_of_sigma hb z
      rw [hg (h5 hz), h3]
      exact (hC a x (h4 hz)).trans (hC' ⟨a, rfl⟩)

end Sigma

end Piece

namespace Perturbation.IsSum

open Piece

variable {α : Type*} {M : α → Piece G q} {X : Piece G q} {j : ∀ a, M a → X}
  [∀ a, MeasurableSpace (M a)] [∀ a, BorelSpace (M a)] [MeasurableSpace X] [BorelSpace X]
  [Fintype α] {P : Perturbation (I := 𝓡 4) X.frame q}
  {Q : ∀ a, Perturbation (I := 𝓡 4) (M a).frame q} (h : P.IsSum Q j)
  (hj : ∀ a, IsEmbedding (j a)) (hb : Bijective fun p : Σ a, M a => j p.1 p.2)
  {A B : Fin 4 → X → ℍ[ℝ]}

include h hj hb

/-- **Solutions on a disjoint union.** -/
theorem isSolution_iff : IsSolution X.isLocalFrameOn P A ↔
    ∀ a, IsSolution (M a).isLocalFrameOn (Q a) fun i x => A i (j a x) := by
  refine ⟨fun hA a => ⟨(hj a).isConnection_comp hA.isConnection, fun i x => ?_,
    (integrable_energyDensity_sigma_iff hj hb hA.isConnection).1 hA.integrable a⟩, fun hA => ?_⟩
  · rw [(hj a).selfDualCurvature_comp fun i => (hA.isConnection i).1, ← h.toFun_eq]
    exact hA.selfDualCurvature_add i _
  · have h1 : IsConnection (𝓡 4) q A := (isConnection_sigma_iff hj hb).2 fun a =>
      (hA a).isConnection
    refine ⟨h1, fun i z => ?_, (integrable_energyDensity_sigma_iff hj hb h1).2 fun a =>
      (hA a).integrable⟩
    obtain ⟨a, x, rfl⟩ := exists_eq_of_sigma hb z
    rw [← (hj a).selfDualCurvature_comp fun i => (h1 i).1, h.toFun_eq]
    exact (hA a).selfDualCurvature_add i x

/-- **Limits on the ends of a disjoint union.** -/
theorem hasEndLimit_iff {s : X → ℝ} :
    HasEndLimit X.isLocalFrameOn P s A B ↔ ∀ a, HasEndLimit (M a).isLocalFrameOn (Q a)
      (fun x => s (j a x)) (fun i x => A i (j a x)) fun i x => B i (j a x) := by
  refine ⟨fun hA a => ⟨(hj a).isConnection_comp hA.isConnection, fun i x hx => ?_,
    (memLp_sigma_iff hj hb).1 hA.memLp a, hA.exists_norm_le.imp fun m hm x hx => hm _ hx⟩,
    fun hA => ?_⟩
  · rw [(hj a).selfDualCurvature_comp fun i => (hA.isConnection i).1, ← h.toFun_eq]
    exact hA.selfDualCurvature_add i _ hx
  · have h1 : IsConnection (𝓡 4) q B := (isConnection_sigma_iff hj hb).2 fun a =>
      (hA a).isConnection
    choose m hm using fun a => (hA a).exists_norm_le
    refine ⟨h1, fun i z hz => ?_, (memLp_sigma_iff hj hb).2 fun a => (hA a).memLp, ∑ a, m a,
      fun z hz => ?_⟩ <;> obtain ⟨a, x, rfl⟩ := exists_eq_of_sigma hb z
    · rw [← (hj a).selfDualCurvature_comp fun i => (h1 i).1, h.toFun_eq]
      exact (hA a).selfDualCurvature_add i x hz
    · exact (hm a x hz).trans (NNReal.coe_le_coe.2 (Finset.single_le_sum (f := m)
        (fun _ _ => zero_le) (Finset.mem_univ a)))

end Perturbation.IsSum

end FurtherProofs.PropertyP
