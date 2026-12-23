/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.SquareIntegrable.Unitary
import Canon.Lemmas.KTheory.TensorHilbert
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.ProductMeasure

/-!
# Square integrable functions of infinitely many variables square to themselves

The even and the odd coordinates identify a countable power of a probability space with its
square.  So a tensor product `H ⊗ H ≅ H` gives one on the square integrable functions with values
in `H` of the power: `ξ ⊗ η` is the product at each point of the values of `ξ` at the even and of
`η` at the odd coordinates.

## Main results

* `MeasureTheory.measurePreserving_unzipEquiv`: the two halves of the coordinates.
* `MeasureTheory.exists_tensor_Lp`: the tensor product of functions.
-/

open Filter Set MeasureTheory
open scoped Topology

noncomputable section

namespace MeasureTheory

variable {A : Type*} [MeasurableSpace A]

/-- The sequences of the even and of the odd coordinates. -/
def unzipEquiv (A : Type*) [MeasurableSpace A] : (ℕ → A) ≃ᵐ (ℕ → A) × (ℕ → A) where
  toFun ω := (fun n => ω (2 * n), fun n => ω (2 * n + 1))
  invFun q n := if n % 2 = 0 then q.1 (n / 2) else q.2 (n / 2)
  left_inv ω := funext fun n => by
    dsimp only
    split_ifs with h <;> congr 1 <;> omega
  right_inv q := by
    refine Prod.ext (funext fun n => ?_) (funext fun n => ?_) <;> dsimp only
    · rw [if_pos (by omega)]
      exact congrArg q.1 (by omega)
    · rw [if_neg (by omega)]
      exact congrArg q.2 (by omega)
  measurable_toFun := (measurable_pi_lambda _ fun _ => measurable_pi_apply _).prodMk
    (measurable_pi_lambda _ fun _ => measurable_pi_apply _)
  measurable_invFun := measurable_pi_lambda _ fun n => by
    change Measurable fun q : (ℕ → A) × (ℕ → A) => if n % 2 = 0 then q.1 (n / 2) else q.2 (n / 2)
    split_ifs
    · exact (measurable_pi_apply _).comp measurable_fst
    · exact (measurable_pi_apply _).comp measurable_snd

/-- The values of the two halves. -/
theorem unzipEquiv_apply (ω : ℕ → A) :
    unzipEquiv A ω = (fun n => ω (2 * n), fun n => ω (2 * n + 1)) := rfl

/-- **The power of a probability space is its square.** -/
theorem measurePreserving_unzipEquiv (m : Measure A) [IsProbabilityMeasure m] :
    MeasurePreserving (unzipEquiv A) (Measure.infinitePi fun _ : ℕ => m)
      ((Measure.infinitePi fun _ : ℕ => m).prod (Measure.infinitePi fun _ : ℕ => m)) := by
  classical
  suffices h : MeasurePreserving (unzipEquiv A).symm
      ((Measure.infinitePi fun _ : ℕ => m).prod (Measure.infinitePi fun _ : ℕ => m))
      (Measure.infinitePi fun _ : ℕ => m) from h.symm (unzipEquiv A).symm
  refine ⟨(unzipEquiv A).symm.measurable, Measure.eq_infinitePi _ fun s t ht => ?_⟩
  rw [MeasurableEquiv.map_apply]
  have h₀ : Function.Injective fun n : ℕ => 2 * n := fun a b h => by simpa using h
  have h₁ : Function.Injective fun n : ℕ => 2 * n + 1 := fun a b h => by simpa using h
  have hpre : (unzipEquiv A).symm ⁻¹' Set.pi s t =
      Set.pi (s.preimage _ h₀.injOn : Set ℕ) (fun n => t (2 * n)) ×ˢ
        Set.pi (s.preimage _ h₁.injOn : Set ℕ) fun n => t (2 * n + 1) := by
    ext q
    simp only [mem_preimage, Set.mem_pi, Finset.mem_coe, mem_prod, Finset.mem_preimage]
    have hq := (unzipEquiv A).apply_symm_apply q
    rw [unzipEquiv_apply] at hq
    obtain ⟨hq₁, hq₂⟩ := Prod.ext_iff.1 hq
    refine ⟨fun h => ⟨fun n hn => by rw [← congrFun hq₁ n]; exact h _ hn,
      fun n hn => by rw [← congrFun hq₂ n]; exact h _ hn⟩, fun h n hn => ?_⟩
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · have := h.1 k hn
      rwa [← congrFun hq₁ k] at this
    · have := h.2 k hn
      rwa [← congrFun hq₂ k] at this
  rw [hpre, Measure.prod_prod, Measure.infinitePi_pi _ fun n _ => ht _,
    Measure.infinitePi_pi _ fun n _ => ht _, Finset.prod_preimage' (fun n : ℕ => 2 * n) s h₀.injOn
      fun n => m (t n), Finset.prod_preimage' (fun n : ℕ => 2 * n + 1) s h₁.injOn fun n => m (t n),
    ← Finset.prod_filter_mul_prod_filter_not s (fun n => n % 2 = 0)]
  refine congrArg₂ (· * ·) (Finset.prod_congr (Finset.filter_congr fun n _ => ?_) fun _ _ => rfl)
    (Finset.prod_congr (Finset.filter_congr fun n _ => ?_) fun _ _ => rfl)
  · exact ⟨by rintro ⟨k, rfl⟩; dsimp only; omega, fun h => ⟨n / 2, by dsimp only; omega⟩⟩
  · exact ⟨by rintro ⟨k, rfl⟩; dsimp only; omega, fun h => ⟨n / 2, by dsimp only; omega⟩⟩

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [SecondCountableTopology H]

/-- **The tensor product of square integrable functions.** -/
theorem exists_tensor_Lp (m : Measure A) [IsProbabilityMeasure m] {T : H →ₗ[ℂ] H →ₗ[ℂ] H}
    (hT : ∀ v v' w w', inner ℂ (T v w) (T v' w') = inner ℂ v v' * inner ℂ w w')
    (hd : (Submodule.span ℂ (range fun q : H × H => T q.1 q.2)).topologicalClosure = ⊤) :
    ∃ T' : Lp H 2 (Measure.infinitePi fun _ : ℕ => m) →ₗ[ℂ]
        Lp H 2 (Measure.infinitePi fun _ : ℕ => m) →ₗ[ℂ]
          Lp H 2 (Measure.infinitePi fun _ : ℕ => m),
      (∀ v v' w w', inner ℂ (T' v w) (T' v' w') = inner ℂ v v' * inner ℂ w w') ∧
      (Submodule.span ℂ (range fun q : Lp H 2 (Measure.infinitePi fun _ : ℕ => m) ×
          Lp H 2 (Measure.infinitePi fun _ : ℕ => m) => T' q.1 q.2)).topologicalClosure = ⊤ ∧
      ∀ ξ η, T' ξ η =ᵐ[Measure.infinitePi fun _ : ℕ => m] fun ω =>
        T (ξ (unzipEquiv A ω).1) (η (unzipEquiv A ω).2) := by
  classical
  set μ := Measure.infinitePi fun _ : ℕ => m
  have hU : MeasurePreserving (unzipEquiv A) μ (μ.prod μ) := measurePreserving_unzipEquiv m
  have h₁ : MeasurePreserving (fun ω => (unzipEquiv A ω).1) μ μ :=
    measurePreserving_fst.comp hU
  have h₂ : MeasurePreserving (fun ω => (unzipEquiv A ω).2) μ μ :=
    measurePreserving_snd.comp hU
  let B : H →L[ℂ] H →L[ℂ] H := T.mkContinuous₂ 1 fun x y => by
    rw [one_mul]
    exact (KTheory.norm_tensor_eq hT x y).le
  have hmeas : ∀ ξ η : Lp H 2 μ, AEStronglyMeasurable
      (fun ω => T (ξ (unzipEquiv A ω).1) (η (unzipEquiv A ω).2)) μ := fun ξ η =>
    B.continuous₂.comp_aestronglyMeasurable
      (((Lp.aestronglyMeasurable ξ).comp_measurePreserving h₁).prodMk
        ((Lp.aestronglyMeasurable η).comp_measurePreserving h₂))
  have hmem : ∀ ξ η : Lp H 2 μ,
      MemLp (fun ω => T (ξ (unzipEquiv A ω).1) (η (unzipEquiv A ω).2)) 2 μ := fun ξ η => by
    rw [memLp_two_iff_integrable_sq_norm (hmeas ξ η)]
    have h := ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable ξ)).1
      (Lp.memLp ξ)).mul_prod ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable η)).1
      (Lp.memLp η))
    refine (hU.integrable_comp_of_integrable h).congr (Eventually.of_forall fun ω => ?_)
    simp only [Function.comp_apply, KTheory.norm_tensor_eq hT, mul_pow]
  let T' : Lp H 2 μ →ₗ[ℂ] Lp H 2 μ →ₗ[ℂ] Lp H 2 μ :=
    LinearMap.mk₂ ℂ (fun ξ η => (hmem ξ η).toLp _)
      (fun ξ ξ' η => by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [h₁.quasiMeasurePreserving.ae (Lp.coeFn_add ξ ξ')] with ω h
        simp only [h, Pi.add_apply, map_add, LinearMap.add_apply])
      (fun c ξ η => by
        rw [← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [h₁.quasiMeasurePreserving.ae (Lp.coeFn_smul c ξ)] with ω h
        simp only [h, Pi.smul_apply, map_smul, LinearMap.smul_apply])
      (fun ξ η η' => by
        rw [← MemLp.toLp_add]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [h₂.quasiMeasurePreserving.ae (Lp.coeFn_add η η')] with ω h
        simp only [h, Pi.add_apply, map_add])
      (fun c ξ η => by
        rw [← MemLp.toLp_const_smul]
        refine MemLp.toLp_congr _ _ ?_
        filter_upwards [h₂.quasiMeasurePreserving.ae (Lp.coeFn_smul c η)] with ω h
        simp only [h, Pi.smul_apply, map_smul])
  have hval : ∀ ξ η, T' ξ η =ᵐ[μ] fun ω =>
      T (ξ (unzipEquiv A ω).1) (η (unzipEquiv A ω).2) := fun ξ η => (hmem ξ η).coeFn_toLp
  refine ⟨T', fun v v' w w' => ?_, ?_, hval⟩
  · rw [L2.inner_def, L2.inner_def, L2.inner_def, ← integral_prod_mul, ← hU.integral_comp']
    refine integral_congr_ae ?_
    filter_upwards [hval v w, hval v' w'] with ω ha hb
    rw [ha, hb, hT]
  · rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
    intro f hf
    obtain ⟨D, hD, hDd⟩ := TopologicalSpace.exists_countable_dense H
    have key : ∀ v w : H, ∀ᵐ ω ∂μ, inner ℂ (T v w) (f ω) = 0 := fun v w => by
      have hi : Integrable (fun ω => inner ℂ (T v w) (f ω)) μ :=
        ((Lp.memLp f).integrable one_le_two).const_inner (T v w)
      refine hi.ae_eq_zero_of_forall_setIntegral_eq_zero fun E hE _ => ?_
      have hE' : E = unzipEquiv A ⁻¹' ((unzipEquiv A).symm ⁻¹' E) := by
        ext ω
        simp
      rw [hE']
      refine MeasurableSpace.induction_on_inter
        (C := fun S _ => ∫ ω in unzipEquiv A ⁻¹' S, inner ℂ (T v w) (f ω) ∂μ = 0)
        generateFrom_prod.symm isPiSystem_prod (by simp) ?_ (fun S hS h => ?_)
        (fun g hg hgm h => ?_) _ ((unzipEquiv A).symm.measurable hE)
      · rintro _ ⟨S₁, hS₁, S₂, hS₂, rfl⟩
        rw [mem_ofPred_eq] at hS₁ hS₂
        have h := (Submodule.mem_orthogonal _ f).1 hf _ (Submodule.subset_span
          ⟨(indicatorConstLp 2 hS₁ (measure_ne_top μ _) v,
            indicatorConstLp 2 hS₂ (measure_ne_top μ _) w), rfl⟩)
        rw [L2.inner_def] at h
        rw [← integral_indicator ((unzipEquiv A).measurable (hS₁.prod hS₂)), ← h]
        refine integral_congr_ae ?_
        filter_upwards [hval (indicatorConstLp 2 hS₁ (measure_ne_top μ _) v)
            (indicatorConstLp 2 hS₂ (measure_ne_top μ _) w),
          h₁.quasiMeasurePreserving.ae (indicatorConstLp_coeFn (p := 2) (hs := hS₁)
            (hμs := measure_ne_top μ _) (c := v)),
          h₂.quasiMeasurePreserving.ae (indicatorConstLp_coeFn (p := 2) (hs := hS₂)
            (hμs := measure_ne_top μ _) (c := w))] with ω hω ha hb
        rw [hω, ha, hb]
        by_cases c₁ : (unzipEquiv A ω).1 ∈ S₁ <;> by_cases c₂ : (unzipEquiv A ω).2 ∈ S₂ <;>
          simp [c₁, c₂]
      · have htot : ∫ ω, inner ℂ (T v w) (f ω) ∂μ = 0 := by
          have h' := (Submodule.mem_orthogonal _ f).1 hf _ (Submodule.subset_span
            ⟨(indicatorConstLp 2 MeasurableSet.univ (measure_ne_top μ _) v,
              indicatorConstLp 2 MeasurableSet.univ (measure_ne_top μ _) w), rfl⟩)
          rw [L2.inner_def] at h'
          rw [← h']
          refine integral_congr_ae ?_
          filter_upwards [hval (indicatorConstLp 2 MeasurableSet.univ (measure_ne_top μ _) v)
              (indicatorConstLp 2 MeasurableSet.univ (measure_ne_top μ _) w),
            h₁.quasiMeasurePreserving.ae (indicatorConstLp_coeFn (p := 2)
              (hs := MeasurableSet.univ) (hμs := measure_ne_top μ _) (c := v)),
            h₂.quasiMeasurePreserving.ae (indicatorConstLp_coeFn (p := 2)
              (hs := MeasurableSet.univ) (hμs := measure_ne_top μ _) (c := w))] with ω hω ha hb
          rw [hω, ha, hb]
          simp
        rw [preimage_compl]
        have := integral_add_compl ((unzipEquiv A).measurable hS) hi
        rw [h, zero_add, htot] at this
        exact this
      · rw [preimage_iUnion, integral_iUnion (fun i => (unzipEquiv A).measurable (hgm i))
          (fun i j hij => (hg hij).preimage _) hi.integrableOn]
        simp [h]
    have hall : ∀ᵐ ω ∂μ, ∀ v ∈ D, ∀ w ∈ D, inner ℂ (T v w) (f ω) = 0 :=
      (ae_ball_iff hD).2 fun v _ => (ae_ball_iff hD).2 fun w _ => key v w
    refine Lp.ext ?_
    filter_upwards [hall, Lp.coeFn_zero H 2 μ] with ω hω h0
    rw [h0, Pi.zero_apply]
    have hz : ∀ q : H × H, inner ℂ (T q.1 q.2) (f ω) = 0 := congrFun <|
      (B.continuous₂.inner continuous_const).ext_on (hDd.prod hDd) continuous_const
        fun q hq => hω q.1 hq.1 q.2 hq.2
    refine inner_self_eq_zero.1 (congrFun (congrArg DFunLike.coe (ContinuousLinearMap.ext_on
      (f := innerSL ℂ (f ω)) (g := 0) (Submodule.dense_iff_topologicalClosure_eq_top.2 hd)
      (forall_mem_range.2 fun q => ?_))) (f ω))
    rw [innerSL_apply_apply, ← inner_conj_symm, hz, map_zero]
    rfl

end MeasureTheory
