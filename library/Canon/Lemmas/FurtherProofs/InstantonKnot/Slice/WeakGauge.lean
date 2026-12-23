/-
Gauge transformations of local class `L²_1` and their limits.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Product
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.LocalRellich

/-!
# Weak gauge transformations

A section `u` of norm one of a bundle of quaternion algebras which is of class `L²_1` on compact
sets carries the connection `A` to the connection `B` with `∇u = u B - A u`.  The class is closed:
if `u k` carries `A₀` to `A + b k`, and the `b k` are bounded in `L²`, then a limit of the `u k`
carries `A₀` to `A + p` for a limit `p` of convex combinations of the `b k`.

## Main definition

* `FurtherProofs.InstantonKnot.QuaternionBundle.IsWeakGauge F A B u`: weak gauge transformations.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.exists_weakGauge_limit`: the class is closed.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter FurtherProofs.PropertyP

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- A pointwise limit of functions of norm one. -/
private theorem exists_unit_limit {X : Type*} {u : ℕ → X → ℍ[ℝ]} (h1 : ∀ k x, ‖u k x‖ = 1) :
    ∃ v : X → ℍ[ℝ], (∀ x, ‖v x‖ = 1) ∧
      ∀ x y, Tendsto (fun k => u k x) atTop (𝓝 y) → v x = y := by
  classical
  refine ⟨fun x => if h : ∃ y, Tendsto (fun k => u k x) atTop (𝓝 y) then h.choose else 1,
    fun x => ?_, fun x y h => ?_⟩
  · by_cases h : ∃ y, Tendsto (fun k => u k x) atTop (𝓝 y)
    · simp only [dif_pos h]
      exact tendsto_nhds_unique h.choose_spec.norm (by simp only [h1]; exact tendsto_const_nhds)
    · simp only [dif_neg h, norm_one]
  · have hex : ∃ y, Tendsto (fun k => u k x) atTop (𝓝 y) := ⟨y, h⟩
    simp only [dif_pos hex]
    exact tendsto_nhds_unique hex.choose_spec h

namespace QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] {n : ℕ} {T : MetricFrame I M n}
  {A B : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {u : M → ℍ[ℝ]}

/-- The section `u` of norm one and of local class `L²_1` carries the connection `A` to the
connection `B`. -/
structure IsWeakGauge (F : QuaternionBundle T) (A B : M → PiLp 2 fun _ : Fin n => ℍ[ℝ])
    (u : M → ℍ[ℝ]) : Prop where
  norm_eq_one (x : M) : ‖u x‖ = 1
  isLocalJet : F.IsLocalJet u fun x => WithLp.toLp 2 fun i => u x * B x i - A x i * u x

variable {F : QuaternionBundle T}

theorem IsWeakGauge.aestronglyMeasurable [SigmaCompactSpace M] (hu : F.IsWeakGauge A B u) :
    AEStronglyMeasurable u T.volume :=
  aestronglyMeasurable_of_restrict fun _ hK => (hu.isLocalJet.memLp hK).1

/-- Products with a section of norm one. -/
theorem norm_unit_mul_sub_mul_unit_le {p : ℍ[ℝ]} (hp : ‖p‖ = 1)
    (a b : PiLp 2 fun _ : Fin n => ℍ[ℝ]) :
    ‖(WithLp.toLp 2 fun i => p * b i - a i * p : PiLp 2 fun _ : Fin n => ℍ[ℝ])‖ ≤ ‖b‖ + ‖a‖ := by
  have h1 : ‖(WithLp.toLp 2 fun i => p * b i : PiLp 2 fun _ : Fin n => ℍ[ℝ])‖ = ‖b‖ := by
    simp [PiLp.norm_eq_of_L2, hp]
  have h2 : ‖(WithLp.toLp 2 fun i => a i * p : PiLp 2 fun _ : Fin n => ℍ[ℝ])‖ = ‖a‖ := by
    simp [PiLp.norm_eq_of_L2, hp]
  have h3 : (WithLp.toLp 2 fun i => p * b i - a i * p : PiLp 2 fun _ : Fin n => ℍ[ℝ]) =
      WithLp.toLp 2 (fun i => p * b i) - WithLp.toLp 2 fun i => a i * p := by
    ext i : 1
    rfl
  rw [h3]
  exact (norm_sub_le _ _).trans_eq (congrArg₂ (· + ·) h1 h2)

variable [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

/-- **Weak gauge transformations form a closed class.** -/
theorem exists_weakGauge_limit {A₀ : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
    (hA₀ : ∀ K : Set M, IsCompact K → MemLp A₀ 2 (T.volume.restrict K))
    (hA : ∀ K : Set M, IsCompact K → MemLp A 2 (T.volume.restrict K))
    {b : ℕ → M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (hb : ∀ k, MemLp (b k) 2 T.volume) {R : ℝ≥0}
    (hR : ∀ k, eLpNorm (b k) 2 T.volume ≤ R) {u : ℕ → M → ℍ[ℝ]}
    (hu : ∀ k, F.IsWeakGauge A₀ (fun x => A x + b k x) (u k)) :
    ∃ (φ : ℕ → ℕ) (w : ℕ → ℕ →₀ ℝ) (p : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) (v : M → ℍ[ℝ]),
      StrictMono φ ∧ (∀ n, IsTailWeight n (w n)) ∧
      ConvergesInMean 2 T.volume (fun n x => (w n).sum fun k a => a • b (φ k) x) p ∧
      (∀ᵐ x ∂T.volume, Tendsto (fun k => u (φ k) x) atTop (𝓝 (v x))) ∧
      ∀ p' : M → PiLp 2 fun _ : Fin n => ℍ[ℝ], p =ᵐ[T.volume] p' →
        F.IsWeakGauge A₀ (fun x => A x + p' x) v := by
  have hfin : ∀ {K : Set M}, IsCompact K → IsFiniteMeasure (T.volume.restrict K) := fun hK => ⟨by
    rw [Measure.restrict_apply_univ]; exact hK.measure_lt_top⟩
  set g : ℕ → M → PiLp 2 fun _ : Fin n => ℍ[ℝ] := fun k x => WithLp.toLp 2 fun i =>
    u k x * (A x + b k x) i - A₀ x i * u k x
  -- a common bound
  have hbd : ∀ K : Set M, IsCompact K → ∃ C : ℝ≥0, ∀ k,
      eLpNorm (u k) 2 (T.volume.restrict K) ≤ C ∧ eLpNorm (g k) 2 (T.volume.restrict K) ≤ C :=
    fun K hK => by
    have := hfin hK
    set ν := T.volume.restrict K
    set C : ℝ≥0∞ := eLpNorm (fun _ : M => (1 : ℍ[ℝ])) 2 ν +
      (eLpNorm A 2 ν + R + eLpNorm A₀ 2 ν)
    have hC : C ≠ ⊤ := ENNReal.add_ne_top.2 ⟨(memLp_const 1).eLpNorm_ne_top,
      ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨(hA K hK).eLpNorm_ne_top, ENNReal.coe_ne_top⟩,
        (hA₀ K hK).eLpNorm_ne_top⟩⟩
    refine ⟨C.toNNReal, fun k => ?_⟩
    rw [ENNReal.coe_toNNReal hC]
    refine ⟨le_add_right (eLpNorm_mono fun x => by rw [(hu k).norm_eq_one, norm_one]),
      le_add_left ?_⟩
    refine (eLpNorm_mono_real (g := fun x => ‖A x + b k x‖ + ‖A₀ x‖) fun x =>
      norm_unit_mul_sub_mul_unit_le ((hu k).norm_eq_one x) _ _).trans ?_
    refine (eLpNorm_add_le ((hA K hK).add ((hb k).restrict K)).1.norm (hA₀ K hK).1.norm
      one_le_two).trans ?_
    rw [eLpNorm_norm, eLpNorm_norm]
    gcongr
    refine (eLpNorm_add_le (hA K hK).1 (hb k).1.restrict one_le_two).trans ?_
    gcongr
    exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans (hR k)
  obtain ⟨φ, f, hφ, hf, hae⟩ :=
    MetricBundle.exists_subseq_convergesLocally (fun k => (hu k).isLocalJet) hbd
  obtain ⟨v, hv1, hv⟩ := exists_unit_limit fun k => (hu (φ k)).norm_eq_one
  have hUv : ConvergesLocally 2 T.volume (fun k => u (φ k)) v := fun K hK =>
    (hf K hK).congr (fun _ => ae_eq_refl _)
      (ae_restrict_of_ae (hae.mono fun x hx => (hv x _ hx).symm))
  obtain ⟨w, p, hw, hp⟩ := exists_tailSum_convergesInMean (fun k => hb (φ k)) fun k => hR (φ k)
  refine ⟨φ, w, p, v, hφ, hw, hp, ?_, fun p' hpp' => ⟨hv1, ?_⟩⟩
  · filter_upwards [hae] with x hx
    rwa [hv x _ hx]
  refine MetricBundle.IsLocalJet.of_bounded (fun n => MetricBundle.IsLocalJet.finsuppSum
    (fun k => (hu (φ k)).isLocalJet) (w n)) (fun K hK => convergesInMean_tailSum (hUv K hK) hw)
    (fun i K hK => ?_) fun K hK => ?_
  · have h1 : ConvergesInMean 2 (T.volume.restrict K)
        (fun m x => (w m).sum fun k a => a • (A x + b (φ k) x) i) fun x => (A x + p' x) i := by
      have h2 : ConvergesInMean 2 (T.volume.restrict K)
          (fun m x => (w m).sum fun k a => a • b (φ k) x) p' :=
        (hp.convergesLocally K hK).congr (fun _ => ae_eq_refl _) (ae_restrict_of_ae hpp')
      refine (((ConvergesInMean.const (hA K hK)).add h2).clm
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℍ[ℝ]) i)).congr
          (fun m => ae_of_all _ fun x => ?_) (ae_eq_refl _)
      have h3 : A x = (w m).sum fun _ a => a • A x := by
        rw [Finsupp.sum, ← Finset.sum_smul]
        exact (one_smul ℝ (A x)).symm.trans (congrArg (· • A x) (hw m).sum_eq_one.symm)
      have h4 : A x + (w m).sum (fun k a => a • b (φ k) x) =
          (w m).sum fun k a => a • (A x + b (φ k) x) := by
        refine (congrArg (· + _) h3).trans ?_
        simp only [Finsupp.sum, smul_add, Finset.sum_add_distrib]
      exact (congrArg (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℍ[ℝ]) i) h4).trans (map_sum _ _ _)
    have h2 := convergesInMean_tailSum_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) (hUv K hK)
      (b := fun k x => (A x + b (φ k) x) i) (R := (eLpNorm A 2 (T.volume.restrict K)).toNNReal + R)
      (fun k => ((hA K hK).add ((hb (φ k)).restrict K)).eval_piLp i) (fun k => ?_) hw h1
    · have h3 := convergesInMean_one_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ])
        (.const ((hA₀ K hK).eval_piLp i)) (convergesInMean_tailSum (hUv K hK) hw)
      refine (h2.add (h3.clm (-ContinuousLinearMap.id ℝ ℍ[ℝ]))).congr
        (fun m => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => (sub_eq_add_neg _ _).symm)
      refine Eq.trans ?_ (map_sum (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℍ[ℝ]) i) _ _).symm
      simp only [Pi.add_apply, _root_.neg_apply, ContinuousLinearMap.id_apply, Finsupp.sum, map_sum,
        map_smul, ← Finset.sum_add_distrib, ← smul_add, ContinuousLinearMap.mul_apply',
        ← sub_eq_add_neg]
      rfl
    · rw [ENNReal.coe_add, ENNReal.coe_toNNReal (hA K hK).eLpNorm_ne_top]
      refine (eLpNorm_mono (g := A + b (φ k)) fun x => PiLp.norm_apply_le _ i).trans
        ((eLpNorm_add_le (hA K hK).1 (hb _).1.restrict one_le_two).trans (add_le_add le_rfl ?_))
      exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans (hR _)
  · obtain ⟨C, hC⟩ := hbd K hK
    refine ⟨C, fun n => ?_⟩
    have h1 : (fun x => (w n).sum fun k a => a • g (φ k) x) =
        ∑ k ∈ (w n).support, w n k • g (φ k) := by
      funext x
      simp only [Finsupp.sum, Finset.sum_apply, Pi.smul_apply]
    refine (congrArg (eLpNorm · 2 _) h1).trans_le ((eLpNorm_sum_le (fun k _ =>
      ((hu (φ k)).isLocalJet.memLp_deriv hK).1.const_smul _) one_le_two).trans ?_)
    simp only [eLpNorm_const_smul]
    exact (hw n).sum_mul_le fun k _ => (hC (φ k)).2

end QuaternionBundle

end FurtherProofs.InstantonKnot
