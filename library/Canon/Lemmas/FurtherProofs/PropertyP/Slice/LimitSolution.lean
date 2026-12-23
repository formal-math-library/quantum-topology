/-
Limits of approximate solutions of the perturbed equation of anti-self-duality.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.Intertwining

/-!
# Limits of approximate solutions

Let smooth connections converge in `L²`, and let them solve the perturbed equation up to errors
which tend to zero in `L²`.  Then the values of the perturbation converge, since they depend on the
connection in a Lipschitz way, and so the self-dual parts of the curvature converge.

## Main definition

* `FurtherProofs.PropertyP.IsLimitSolution he P A₀`: limits of approximate solutions.

## Main result

* `FurtherProofs.PropertyP.IsLimitSolution.exists_hasPerturbation`: the value of the perturbation.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.PropertyP

/-- Sequences of functions with locally finite norm whose distance to `f` tends to zero. -/
theorem convergesLocally_of_sub {X V : Type*} [MeasurableSpace X] [TopologicalSpace X]
    [NormedAddCommGroup V] {μ : Measure X} {p : ℝ≥0∞} {F : ℕ → X → V} {f : X → V}
    (hF : ∀ n (K : Set X), IsCompact K → MemLp (F n) p (μ.restrict K))
    (h : ConvergesInMean p μ (fun n x => F n x - f x) 0) : ConvergesLocally p μ F f := by
  intro K hK
  have h1 := ((hF 0 K hK).sub ((h.1 0).restrict K))
  refine ⟨fun n => hF n K hK, h1.ae_eq (ae_of_all _ fun x => sub_sub_cancel _ _), ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h.2.2 (fun _ => zero_le)
    fun n => ?_
  simp only [sub_zero]
  exact eLpNorm_mono_measure _ Measure.restrict_le_self

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {P : Perturbation (I := I) e q}
  {A₀ : Fin 4 → M → ℍ[ℝ]}

/-- The form `A₀` is a limit in `L²` of smooth connections which solve the perturbed equation up to
errors which tend to zero in `L²`. -/
def IsLimitSolution (he : IsLocalFrameOn I E ∞ e univ) (P : Perturbation (I := I) e q)
    (A₀ : Fin 4 → M → ℍ[ℝ]) : Prop :=
  ∃ a : ℕ → Fin 4 → M → ℍ[ℝ], (∀ n, IsConnection I q (a n)) ∧
    ConvergesInMean 2 (frameVolume e)
      (fun n x => (WithLp.toLp 2 fun i => a n i x - A₀ i x : FormSpace)) 0 ∧
    ConvergesInMean 2 (frameVolume e)
      (fun n => selfDualForm (selfDualCurvature he (a n) + P.toFun (a n))) 0

omit [BoundarylessManifold I M] in
/-- Solutions. -/
theorem IsSolution.isLimitSolution (h : IsSolution he P A₀) : IsLimitSolution he P A₀ := by
  have h0 : ConvergesInMean 2 (frameVolume e) (fun _ => (0 : M → FormSpace)) 0 :=
    .const MemLp.zero
  refine ⟨fun _ => A₀, fun _ => h.isConnection, h0.congr (fun _ => ae_of_all _ fun x => ?_)
    (ae_eq_refl _), h0.congr (fun _ => ae_of_all _ fun x => ?_) (ae_eq_refl _)⟩
  · ext i : 1
    exact (sub_self _).symm
  · ext i : 1
    exact Fin.cases rfl (fun i => (h.selfDualCurvature_add i x).symm) i

omit [BoundarylessManifold I M] in
/-- The value of the perturbation is Lipschitz. -/
theorem eLpNorm_selfDualForm_sub_le (ht : IsTwist e q) (he : IsLocalFrameOn I E ∞ e univ)
    {a b : Fin 4 → M → ℍ[ℝ]} (ha : IsConnection I q a) (hb : IsConnection I q b) :
    eLpNorm (selfDualForm (P.toFun a - P.toFun b)) 2 (frameVolume e) ≤ 4 * P.majorant.bound *
      eLpNorm (fun x => (WithLp.toLp 2 fun i => b i x - a i x : FormSpace)) 2 (frameVolume e) := by
  have h := eLpNorm_intertwiningError_le P he hb ha (f := fun _ => 1) contMDiff_const
    fun g x => by simp [ht.ne_zero g]
  have h1 : intertwiningError P b a (fun _ => 1) = selfDualForm (P.toFun a - P.toFun b) := by
    simp only [intertwiningError, one_mul, mul_one]
    rfl
  simpa [h1, homDeriv_apply, frameDeriv_fun_const] using h

omit [BoundarylessManifold I M] in
/-- **The value of the perturbation** and the self-dual curvature of a limit of approximate
solutions. -/
theorem IsLimitSolution.exists_hasPerturbation [T2Space M] (h : IsLimitSolution he P A₀)
    (ht : IsTwist e q) : ∃ Q, HasPerturbation P A₀ Q ∧ HasSelfDualCurvature he A₀ (-Q) := by
  obtain ⟨a, ha, haA, haF⟩ := h
  have := isLocallyFiniteMeasure_frameVolume he
  set μ := frameVolume e
  set D : ℕ → M → FormSpace := fun n x => WithLp.toLp 2 fun i => a n i x - A₀ i x
  have hD : Tendsto (fun n => 4 * P.majorant.bound * eLpNorm (D n) 2 μ) atTop (𝓝 0) := by
    have h1 := haA.2.2
    simp only [sub_zero] at h1
    simpa using ENNReal.Tendsto.const_mul h1 (Or.inr (by finiteness))
  have hdist : ∀ n m, eLpNorm (selfDualForm (P.toFun (a n) - P.toFun (a m))) 2 μ ≤
      4 * P.majorant.bound * eLpNorm (D n) 2 μ + 4 * P.majorant.bound * eLpNorm (D m) 2 μ :=
    fun n m => by
      refine (eLpNorm_selfDualForm_sub_le ht he (ha n) (ha m)).trans ?_
      have h1 : (fun x => (WithLp.toLp 2 fun i => a m i x - a n i x : FormSpace)) = D m - D n := by
        funext x
        ext i : 1
        exact (sub_sub_sub_cancel_right _ _ _).symm
      rw [h1, ← mul_add, add_comm]
      exact mul_le_mul' le_rfl (eLpNorm_sub_le (haA.1 m).1 (haA.1 n).1 one_le_two)
  have hT : ∀ n, MemLp (selfDualForm (P.toFun (a n) - P.toFun (a 0))) 2 μ := fun n =>
    ⟨(continuous_selfDualForm fun i => (P.contMDiff i (ha n)).continuous.sub
      (P.contMDiff i (ha 0)).continuous).aestronglyMeasurable, (hdist n 0).trans_lt
        (by finiteness [(haA.1 n).2, (haA.1 0).2])⟩
  -- the values converge
  have hcauchy : CauchySeq fun n => (hT n).toLp _ := by
    refine EMetric.cauchySeq_iff.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hD.eventually (gt_mem_nhds (ENNReal.half_pos hε.ne')))
    refine ⟨N, fun n hn m hm => ?_⟩
    rw [Lp.edist_toLp_toLp]
    have h1 : selfDualForm (P.toFun (a n) - P.toFun (a 0)) -
        selfDualForm (P.toFun (a m) - P.toFun (a 0)) =
          selfDualForm (P.toFun (a n) - P.toFun (a m)) := by
      funext x
      rw [Pi.sub_apply, ← selfDualForm_sub, sub_sub_sub_cancel_right]
    rw [h1, ← ENNReal.add_halves ε]
    exact (hdist n m).trans_lt (ENNReal.add_lt_add (hN n hn) (hN m hm))
  obtain ⟨R, hR⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hTR : ConvergesInMean 2 μ
      (fun n => selfDualForm (P.toFun (a n) - P.toFun (a 0)) - (R : M → FormSpace)) 0 := by
    refine ⟨fun n => (hT n).sub (Lp.memLp R), MemLp.zero, ?_⟩
    simp only [sub_zero]
    refine ((Lp.tendsto_Lp_iff_tendsto_eLpNorm' _ _).1 hR).congr fun n => eLpNorm_congr_ae ?_
    exact (hT n).coeFn_toLp.sub (ae_eq_refl _)
  set Q : Fin 3 → M → ℍ[ℝ] := fun i x => P.toFun (a 0) i x + R x i.succ
  have hQ : ConvergesInMean 2 μ (fun n => selfDualForm (P.toFun (a n) - Q)) 0 := by
    refine (hTR.clm selfDualPart).congr (fun n => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
    · ext i : 1
      refine Fin.cases rfl (fun i => ?_) i
      exact sub_sub _ _ _
    · exact map_zero selfDualPart
  refine ⟨Q, ⟨a, ha, haA, hQ⟩, a, fun n i => ⟨(ha n i).1, (ha n i).2.1⟩, fun i => ?_, fun i => ?_⟩
  · exact convergesLocally_of_sub
      (fun n K hK => memLp_restrict_of_continuous he (ha n i).1.continuous 2 hK)
      (haA.clm (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) i))
  · have h1 := haF.clm (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) i.succ)
    have h2 := hQ.clm (-PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) i.succ)
    have hc : ∀ n, Continuous (selfDualCurvature he (a n) i) := fun n =>
      (contMDiff_curvature he (fun i => (ha n i).1) _ _).continuous.add
        (contMDiff_curvature he (fun i => (ha n i).1) _ _).continuous
    refine ConvergesLocally.of_two (convergesLocally_of_sub
      (fun n K hK => memLp_restrict_of_continuous he (hc n) 2 hK)
      ((h1.add h2).congr (fun n => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)))
    · show selfDualCurvature he (a n) i x + P.toFun (a n) i x + -(P.toFun (a n) i x - Q i x) =
        selfDualCurvature he (a n) i x - -Q i x
      abel
    · show (0 : ℍ[ℝ]) + -0 = 0
      simp

end FurtherProofs.PropertyP
