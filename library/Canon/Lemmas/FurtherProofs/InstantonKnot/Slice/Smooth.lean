/-
Sections whose covariant derivatives are smooth functions of them are smooth.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.BundleCurvature
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.FormsParallel
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Transform
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.Field
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.Class
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.WeakGauge
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.Smooth

/-!
# Smoothness of weak gauge transformations

A section of local class `L²_1` whose covariant derivative is the value of a smooth field of linear
maps on it is almost everywhere equal to a smooth section, because each of its derivatives is as
regular as the section.  So weak gauge transformations between smooth connections are smooth.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.IsLocalJet.exists_isSmooth_of_field`: smoothness of
  sections.
* `FurtherProofs.InstantonKnot.QuaternionBundle.IsWeakGauge.exists_mem_gaugeGroup`: smoothness of
  gauge transformations.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M] [T2Space M]
  [SigmaCompactSpace M] {n : ℕ} {T : MetricFrame I M n}

/-- **Smoothness.**  A section of local class `L²_1` whose covariant derivative is the value of a
smooth field of linear maps on it is almost everywhere equal to a smooth section. -/
theorem MetricBundle.IsLocalJet.exists_isSmooth_of_field {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : MetricBundle T V}
    {L : M → V →ₗ[ℝ] PiLp 2 fun _ : Fin n => V}
    (hL : ∀ w, F.IsSmooth w → F.forms.IsSmooth fun x => L x (w x)) {f : M → V}
    (h : F.IsLocalJet f fun x => L x (f x)) :
    ∃ w, F.IsSmooth w ∧ f =ᵐ[T.volume] w ∧ ∀ x, F.gradient w x = L x (w x) := by
  -- the equation in a gauge
  set B : (k : T.Index) → Fin n → T.piece k → V →L[ℝ] V := fun k i x =>
    ((PiLp.projₗ 2 (fun _ : Fin n => V) i) ∘ₗ (F.forms.turn k x).toLinearEquiv.toLinearMap ∘ₗ
      L x ∘ₗ (F.turn k x).symm.toLinearEquiv.toLinearMap).toContinuousLinearMap - F.gaugeForm k i x
  have hB (k : T.Index) (i : Fin n) (x : T.piece k) (p : V) :
      B k i x (F.turn k x p) = F.forms.turn k x (L x p) i - F.gaugeForm k i x (F.turn k x p) := by
    simp [B]
  have hBs (k : T.Index) (i : Fin n) : ContMDiff I 𝓘(ℝ, V →L[ℝ] V) ∞ (B k i) := fun x =>
    contMDiffAt_clm_of_apply fun p => by
      have h1 := (contMDiffOn_turn_comp hL k p).contMDiffAt ((T.isOpen_source k).mem_nhds x.2)
      have h2 := ((F.contMDiffAt_gaugeForm x.2 i).clm_apply (contMDiffAt_const (c := p)))
      exact contMDiffAt_subtype_iff.2 ((((PiLp.proj 2 (fun _ : Fin n => V) i :
        (PiLp 2 fun _ : Fin n => V) →L[ℝ] V).contMDiff.contMDiffAt.comp _ h1)).sub h2)
  have hloc (k : T.Index) : ∃ v : T.piece k → V, ContMDiff I 𝓘(ℝ, V) ∞ v ∧
      (fun x : T.piece k => F.read k f x) =ᵐ[frameVolume (T.gaugeFrame k)] v ∧
        ∀ i x, frameDeriv (T.gaugeFrame k) i v x = B k i x (v x) := by
    have := T.sigmaCompactSpace_piece k
    refine PropertyP.IsLocalJet.exists_contMDiff (he := T.isLocalFrameOn_gaugeFrame k) (hBs k) ?_
    refine (congrArg (PropertyP.IsLocalJet _ _) (funext₂ fun i x => ?_)).mp (h.read k)
    exact (hB k i x (f x)).symm
  choose v hvs hfv hvd using hloc
  obtain ⟨w, hw, hfw⟩ := exists_isSmooth_of_forall_exists (F := F) (f := f) fun k =>
    ⟨F.ofPiece k (v k), fun x hx => by
      have h1 : (fun x : T.piece k => F.read k (F.ofPiece k (v k)) x) = v k :=
        funext (F.read_ofPiece (v k))
      refine (isSmoothAt_iff hx).2 ((contMDiffAt_subtype_iff (U := T.piece k) (x := ⟨x, hx⟩)).1 ?_)
      rw [h1]
      exact hvs k _, (T.ae_gaugeFrame_iff k).1 <| (hfv k).mono fun x hx =>
        (F.turn k x).injective (hx.trans (F.read_ofPiece (v k) x).symm)⟩
  refine ⟨w, hw, hfw, fun x => ?_⟩
  set k := T.index x
  set y : T.piece k := ⟨x, T.mem_source_index x⟩
  have := isOpenPosMeasure_frameVolume (T.isLocalFrameOn_gaugeFrame k)
  have h1 : (fun z : T.piece k => F.read k w z) = v k :=
    (Continuous.ae_eq_iff_eq (frameVolume (T.gaugeFrame k)) ((hw k).continuousOn.comp_continuous
      continuous_subtype_val fun z => z.2) (hvs k).continuous).1 <| by
        filter_upwards [hfv k, (T.ae_gaugeFrame_iff k (p := fun z => F.read k f z = F.read k w z)).2
          (hfw.mono fun z hz _ => congrArg _ hz)] with z h1 h2
        exact h2.symm.trans h1
  refine (F.forms.turn k x).injective (PiLp.ext fun i => ?_)
  have h2 := hvd k i y
  rw [← h1, frameDeriv_read (hw.isDiffAt _) i] at h2
  exact sub_left_injective (h2.trans (hB k i y (w x)))

namespace QuaternionBundle

variable {F : QuaternionBundle T} {A B : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {u : M → ℍ[ℝ]}

/-- **Weak gauge transformations between smooth connections are smooth.** -/
theorem IsWeakGauge.exists_mem_gaugeGroup (hA : F.forms.IsSmooth A) (hB : F.forms.IsSmooth B)
    (hu : F.IsWeakGauge A B u) :
    ∃ v ∈ F.gaugeGroup, u =ᵐ[T.volume] v ∧ F.gaugeTransform v A = B := by
  set L : M → ℍ[ℝ] →ₗ[ℝ] PiLp 2 fun _ : Fin n => ℍ[ℝ] := fun x =>
    (mapForm n ∘ₗ LinearMap.mul ℝ ℍ[ℝ]).flip (B x) -
      (mapForm n ∘ₗ (LinearMap.mul ℝ ℍ[ℝ]).flip).flip (A x)
  obtain ⟨v, hv, huv, hd⟩ := MetricBundle.IsLocalJet.exists_isSmooth_of_field (L := L)
    (fun w hw => (F.isParallelPairing_mul.forms.isSmooth hw hB).sub
      (F.isParallelPairing_mul.flip.forms.isSmooth hw hA)) hu.isLocalJet
  have h1 (x : M) : ‖v x‖ = 1 := congrFun ((hv.continuous_norm.ae_eq_iff_eq T.volume
    continuous_const).1 (huv.mono fun y hy => (congrArg norm hy.symm).trans (hu.norm_eq_one y))) x
  refine ⟨v, ⟨hv, h1⟩, huv, funext fun x => PiLp.ext fun i => ?_⟩
  have h2 : F.deriv i v x = v x * B x i - A x i * v x := congrArg (fun p => p i) (hd x)
  have h3 : v x ≠ 0 := norm_ne_zero_iff.1 (by simp [h1 x])
  rw [gaugeTransform_apply, h2, mul_sub, inv_mul_cancel_left₀ h3, mul_assoc]
  abel

end QuaternionBundle

end FurtherProofs.InstantonKnot
