/-
Perturbations of the equation of anti-self-duality and weak gauge transformations.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.RoughTerms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.Coclosed
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.DefectForm
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.Minimiser
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.Intertwining

/-!
# Perturbations and weak gauge transformations

A perturbation `P` is equivariant in the form of an estimate: a smooth section `f` intertwines the
terms of two connections up to averages of its defect.  On a manifold with slow cut-offs the
estimate in `L²` passes to sections of norm one and of local class `L²_1`, and one of the
connections may be a limit of smooth ones.  So if a weak gauge transformation `u` carries `A₀` to
`A + b`, the term of `A₀`, transformed by `u`, differs from that of `A` by a multiple of the norm of
`b`.

## Main definitions

* `FurtherProofs.InstantonKnot.Perturbation.intertwiningError P A B f`: the form by which `f`
  fails to intertwine the terms.
* `FurtherProofs.InstantonKnot.Perturbation.IntertwinesUpTo P K`: this form is at most `K` times
  the defect of `f`.

## Main results

* `FurtherProofs.InstantonKnot.Perturbation.IntertwinesUpTo.eLpNorm_smul_le`: the estimate for
  weak sections.
* `FurtherProofs.InstantonKnot.Perturbation.IsTerm.eLpNorm_sub_le`: weak gauge transformations.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.Perturbation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [CompleteSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4}
  {F : QuaternionBundle T} (P : Perturbation F) {A B : M → FormSpace} {f u : M → ℍ[ℝ]}
  {g : M → FormSpace}

/-- The form by which the section `f` fails to intertwine the terms of `A` and `B`. -/
def intertwiningError (A B : M → FormSpace) (f : M → ℍ[ℝ]) (x : M) : FormSpace :=
  WithLp.toLp 2 fun i => f x * P.toFun B x i - P.toFun A x i * f x

theorem aestronglyMeasurable_intertwiningError (hA : F.IsConnection A) (hB : F.IsConnection B)
    (hf : AEStronglyMeasurable f T.volume) :
    AEStronglyMeasurable (P.intertwiningError A B f) T.volume := by
  have h : ∀ {C : M → FormSpace}, F.IsConnection C → ∀ i,
      AEStronglyMeasurable (fun x => P.toFun C x i) T.volume := fun hC i =>
    (PiLp.continuous_apply 2 _ i).comp_aestronglyMeasurable
      (P.isSmooth hC).stronglyMeasurable.aestronglyMeasurable
  exact PropertyP.aestronglyMeasurable_form fun i => (hf.mul (h hB i)).sub ((h hA i).mul hf)

/-- Smooth sections intertwine the terms up to `K` times their defect in `L²`. -/
def IntertwinesUpTo (K : ℝ≥0) : Prop :=
  ∀ (A B : M → FormSpace) (f : M → ℍ[ℝ]), F.IsConnection A → F.IsConnection B → F.IsSmooth f →
    eLpNorm (P.intertwiningError A B f) 2 T.volume ≤ K * eLpNorm (F.defect A B f) 2 T.volume

/-- The estimate for smooth sections. -/
theorem intertwinesUpTo : P.IntertwinesUpTo P.majorant.bound := fun A B f hA hB hf => by
  refine (eLpNorm_mono_enorm (g := P.majorant.toFun fun y => ‖F.defect A B f y‖ₑ) fun x =>
    (P.enorm_mul_sub_le x hA hB hf).trans_eq (enorm_eq_self _).symm).trans ?_
  refine (P.majorant.eLpNorm_le
    (QuaternionBundle.isSmooth_defect hA.1 hB.1 hf).stronglyMeasurable.enorm one_le_two).trans_eq ?_
  rw [eLpNorm_enorm]

variable [T2Space M] [BoundarylessManifold I M] [SigmaCompactSpace M] {P} {L : ℝ≥0}

/-- **The estimate for weak sections**, multiplied by a cut-off. -/
theorem IntertwinesUpTo.eLpNorm_smul_le (hP : P.IntertwinesUpTo L) (hA : F.IsConnection A)
    (hB : F.IsConnection B) (hu : F.IsLocalJet u g) {χ : M → ℝ} (hχ : ContMDiff I 𝓘(ℝ) ∞ χ)
    (hc : HasCompactSupport χ) :
    eLpNorm (fun x => χ x • P.intertwiningError A B u x) 2 T.volume ≤
      L * eLpNorm (fun x =>
        χ x • (WithLp.toLp 2 fun i => g x i + A x i * u x - u x * B x i) +
          T.tensorDeriv ℍ[ℝ] χ x (u x)) 2 T.volume := by
  obtain ⟨w, hw, hwae, hwu, hwd⟩ := hu.exists_approx_ae
  obtain ⟨h1, h2⟩ := MetricBundle.convergesLocally_smul hw hwu hwd hχ
  set K := tsupport χ
  have hK : IsCompact K := hc
  have hf : ∀ n, F.IsSmooth fun x => χ x • w n x := fun n => (hw n).smul hχ
  have hi : ∀ {C : M → FormSpace}, F.IsConnection C → ∀ i,
      MemLp (fun x => C x i) ∞ (T.volume.restrict K) := fun hC i =>
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) i).comp_memLp' (hC.1.memLp_restrict ∞ hK)
  -- the defects converge
  have h3 : ConvergesInMean 2 (T.volume.restrict K) (fun n => F.defect A B fun x => χ x • w n x)
      fun x => χ x • (WithLp.toLp 2 fun i => g x i + A x i * u x - u x * B x i) +
        T.tensorDeriv ℍ[ℝ] χ x (u x) := convergesInMean_piLp fun i => by
    refine (((h2 i K hK).add (convergesInMean_top_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) (hi hA i)
      (h1 K hK))).add (convergesInMean_top_bilin (-(ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip) (hi hB i)
        (h1 K hK))).congr (fun n => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
    · simp [QuaternionBundle.defect_apply, sub_eq_add_neg]
    · simp [T.tensorDeriv_apply, smul_add, sub_eq_add_neg]
      abel
  have h0 : ∀ {v : M → FormSpace}, (∀ x ∉ K, v x = 0) →
      eLpNorm v 2 (T.volume.restrict K) = eLpNorm v 2 T.volume := fun hv =>
    eLpNorm_restrict_eq_of_support_subset fun x hx => by_contra fun h => hx (hv x h)
  have h4 := PropertyP.tendsto_eLpNorm_of_convergesInMean h3
  rw [h0 fun x hx => by
    ext i : 1
    simp [T.tensorDeriv_apply, image_eq_zero_of_notMem_tsupport hx,
      frameDeriv_eq_zero_of_notMem_tsupport _ i hx]] at h4
  have h5 : ∀ n, eLpNorm (F.defect A B fun x => χ x • w n x) 2 (T.volume.restrict K) = _ :=
    fun n => h0 fun x hx => by
      ext i : 1
      have h6 := MetricBundle.deriv_eq_zero_of_notMem_tsupport (F := F.toMetricBundle) i
        fun h => hx (tsupport_smul_subset_left χ (w n) h)
      simpa [QuaternionBundle.defect_apply, image_eq_zero_of_notMem_tsupport hx] using h6
  simp only [h5] at h4
  refine PropertyP.eLpNorm_le_of_ae_tendsto
    (F := fun n => P.intertwiningError A B fun x => χ x • w n x) (fun n => ?_) ?_
    (ENNReal.Tendsto.const_mul h4 (Or.inr (by finiteness)))
    fun n => hP A B _ hA hB (hf n)
  · exact P.aestronglyMeasurable_intertwiningError hA hB
      (hf n).stronglyMeasurable.aestronglyMeasurable
  · filter_upwards [hwae] with x hx
    refine (((PiLp.continuous_toLp 2 _).tendsto _).comp (tendsto_pi_nhds.2 fun i =>
      ((hx.mul_const _).sub (hx.const_mul _)))).const_smul (χ x) |>.congr fun n => ?_
    ext i : 1
    simp [intertwiningError, smul_sub]

variable {A₀ b Q : M → FormSpace}

/-- Forms whose components have the same norms. -/
private theorem norm_congr {v w : FormSpace} (h : ∀ i, ‖v i‖ = ‖w i‖) : ‖v‖ = ‖w‖ := by
  rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
  simp only [h]

/-- **Perturbations and weak gauge transformations.** -/
theorem IsTerm.eLpNorm_sub_le (hQ : P.IsTerm A₀ Q) (hP : P.IntertwinesUpTo L) {χ : ℕ → M → ℝ}
    (hχ : T.IsSlowCutoff χ) (hA : F.IsConnection A) (hu : F.IsWeakTransform A₀ A b u) :
    eLpNorm (fun x => (WithLp.toLp 2 fun i => star (u x) * Q x i * u x) - P.toFun A x) 2 T.volume ≤
      L * eLpNorm b 2 T.volume := by
  obtain ⟨a, ha, haA, haQ⟩ := hQ
  have hu1 := hu.isWeakGauge.norm_eq_one
  have hum := hu.isWeakGauge.aestronglyMeasurable
  have hm : ∀ {f : M → FormSpace}, (∀ K : Set M, IsCompact K → MemLp f 2 (T.volume.restrict K)) →
      AEStronglyMeasurable f T.volume := fun hf =>
    PropertyP.aestronglyMeasurable_of_restrict fun K hK => (hf K hK).1
  have hi : ∀ {f : M → FormSpace}, AEStronglyMeasurable f T.volume → ∀ i,
      AEStronglyMeasurable (fun x => f x i) T.volume := fun hf i =>
    (PiLp.continuous_apply 2 _ i).comp_aestronglyMeasurable hf
  have hA₀ := hm fun K hK => (haA K hK).2.1
  have hQm := hm fun K hK => (haQ K hK).2.1
  have hPm : ∀ {C : M → FormSpace}, F.IsConnection C → AEStronglyMeasurable (P.toFun C) T.volume :=
    fun hC => (P.isSmooth hC).stronglyMeasurable.aestronglyMeasurable
  -- the estimate for a cut-off
  have key : ∀ m, eLpNorm (fun x => χ m x • (WithLp.toLp 2 fun i =>
      u x * P.toFun A x i - Q x i * u x : FormSpace)) 2 T.volume ≤ L *
        (eLpNorm b 2 T.volume + eLpNorm (fun x => T.tensorDeriv ℍ[ℝ] (χ m) x (u x)) 2 T.volume) :=
    fun m => by
      set K := tsupport (χ m)
      have hK : IsCompact K := hχ.hasCompactSupport m
      have hcut : ∀ {v w : M → FormSpace}, (∀ x i, ‖v x i‖ = ‖w x i‖) →
          eLpNorm (fun x => χ m x • v x) 2 T.volume ≤ eLpNorm w 2 (T.volume.restrict K) :=
        fun {v w} h => by
          rw [← eLpNorm_restrict_eq_of_support_subset (s := K) fun x hx => by_contra fun h => hx (by
            rw [image_eq_zero_of_notMem_tsupport h, zero_smul])]
          refine eLpNorm_mono fun x => ?_
          rw [norm_smul, norm_congr (h x)]
          exact mul_le_of_le_one_left (norm_nonneg _) (hχ.abs_le_one m x)
      have h1 : ∀ n, eLpNorm (fun x => χ m x • (WithLp.toLp 2 fun i =>
          u x * P.toFun A x i - Q x i * u x : FormSpace)) 2 T.volume ≤ L *
            (eLpNorm b 2 T.volume + eLpNorm (a n - A₀) 2 (T.volume.restrict K) +
              eLpNorm (fun x => T.tensorDeriv ℍ[ℝ] (χ m) x (u x)) 2 T.volume) +
            eLpNorm (P.toFun (a n) - Q) 2 (T.volume.restrict K) := fun n => by
        have hχm : AEStronglyMeasurable (χ m) T.volume :=
          (hχ.contMDiff m).continuous.aestronglyMeasurable
        have hsum : ∀ {v w : M → FormSpace}, AEStronglyMeasurable v T.volume →
            AEStronglyMeasurable w T.volume → eLpNorm (fun x => v x + w x) 2 T.volume ≤
              eLpNorm v 2 T.volume + eLpNorm w 2 T.volume := fun hv hw =>
          eLpNorm_add_le hv hw one_le_two
        have hright : ∀ {f : M → FormSpace}, AEStronglyMeasurable f T.volume →
            AEStronglyMeasurable (fun x => χ m x • (WithLp.toLp 2 fun i => f x i * u x : FormSpace))
              T.volume := fun hf => hχm.smul
          (PropertyP.aestronglyMeasurable_form fun i => (hi hf i).mul hum)
        have hbm : AEStronglyMeasurable
            (fun x => χ m x • (WithLp.toLp 2 fun i => u x * b x i : FormSpace)) T.volume :=
          hχm.smul (PropertyP.aestronglyMeasurable_form fun i => hum.mul (hi hu.memLp.1 i))
        have hd : AEStronglyMeasurable (fun x => T.tensorDeriv ℍ[ℝ] (χ m) x (u x)) T.volume :=
          ((hχ.convergesInMean_tensorDeriv hum fun x => (hu1 x).le).1 m).1
        have h2 := hP.eLpNorm_smul_le (ha n) hA hu.isWeakGauge.isLocalJet
          (hχ.contMDiff m) hK
        have h3 : (fun x => χ m x • (WithLp.toLp 2 fun i =>
            u x * P.toFun A x i - Q x i * u x : FormSpace)) = fun x =>
              χ m x • P.intertwiningError (a n) A u x +
                χ m x • (WithLp.toLp 2 fun i => (P.toFun (a n) - Q) x i * u x : FormSpace) := by
          funext x
          rw [← smul_add]
          congr 1
          ext i : 1
          simp [intertwiningError, sub_mul]
        have h4 : (fun x => χ m x • (WithLp.toLp 2 fun i => u x * (A x + b x) i - A₀ x i * u x +
            a n x i * u x - u x * A x i : FormSpace) + T.tensorDeriv ℍ[ℝ] (χ m) x (u x)) = fun x =>
              χ m x • (WithLp.toLp 2 fun i => u x * b x i : FormSpace) +
                χ m x • (WithLp.toLp 2 fun i => (a n - A₀) x i * u x : FormSpace) +
                  T.tensorDeriv ℍ[ℝ] (χ m) x (u x) := by
          funext x
          rw [← smul_add]
          congr 2
          ext i : 1
          simp [mul_add, sub_mul]
          abel
        rw [h3]
        refine (hsum (hχm.smul (P.aestronglyMeasurable_intertwiningError (ha n) hA hum))
          (hright ((hPm (ha n)).sub hQm))).trans (add_le_add (h2.trans (mul_le_mul' le_rfl ?_)) ?_)
        · refine (congrArg (eLpNorm · 2 T.volume) h4).trans_le ?_
          refine (hsum (hbm.add (hright ((ha n).1.stronglyMeasurable.aestronglyMeasurable.sub hA₀)))
            hd).trans (add_le_add_left ((hsum hbm
              (hright ((ha n).1.stronglyMeasurable.aestronglyMeasurable.sub hA₀))).trans
                (add_le_add ((hcut fun x i => ?_).trans (eLpNorm_mono_measure _
                  Measure.restrict_le_self)) (hcut fun x i => ?_))) _)
          · simp [hu1]
          · simp [hu1]
        · exact hcut fun x i => by simp [hu1]
      have h2 := (ENNReal.Tendsto.const_mul (((haA K hK).2.2.const_add
        (eLpNorm b 2 T.volume)).add_const (eLpNorm (fun x => T.tensorDeriv ℍ[ℝ] (χ m) x (u x)) 2
          T.volume)) (Or.inr (by finiteness : (L : ℝ≥0∞) ≠ ⊤))).add (haQ K hK).2.2
      simp only [add_zero] at h2
      exact ge_of_tendsto' h2 h1
  have h1 := (hχ.convergesInMean_tensorDeriv hum fun x => (hu1 x).le).2.2
  simp only [sub_zero] at h1
  have h2 := PropertyP.eLpNorm_le_of_ae_tendsto (f := fun x => (WithLp.toLp 2 fun i =>
      u x * P.toFun A x i - Q x i * u x : FormSpace)) (fun m =>
        (hχ.contMDiff m).continuous.aestronglyMeasurable.smul
          (PropertyP.aestronglyMeasurable_form fun i =>
            (hum.mul (hi (hPm hA) i)).sub ((hi hQm i).mul hum)))
    (ae_of_all _ fun x => by simpa using (hχ.tendsto x).smul_const (WithLp.toLp 2 fun i =>
      u x * P.toFun A x i - Q x i * u x : FormSpace))
    (ENNReal.Tendsto.const_mul (h1.const_add (eLpNorm b 2 T.volume)) (Or.inr (by finiteness))) key
  rw [add_zero] at h2
  refine (eLpNorm_congr_norm_ae (ae_of_all _ fun x => norm_congr fun i => ?_)).trans_le h2
  have h3 : u x * star (u x) = 1 := by
    rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hu1, mul_one,
      Quaternion.coe_one]
  have h4 : u x * P.toFun A x i - Q x i * u x =
      -(u x * (star (u x) * Q x i * u x - P.toFun A x i)) := by
    rw [mul_sub (u x), ← mul_assoc (u x), ← mul_assoc (u x), h3, one_mul]
    noncomm_ring
  show ‖star (u x) * Q x i * u x - P.toFun A x i‖ = ‖u x * P.toFun A x i - Q x i * u x‖
  rw [h4, norm_neg, norm_mul, hu1, one_mul]

end FurtherProofs.InstantonKnot.Perturbation
