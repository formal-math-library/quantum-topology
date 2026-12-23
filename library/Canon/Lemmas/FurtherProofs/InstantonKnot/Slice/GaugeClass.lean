/-
Sobolev classes of weak gauge transformations.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Forms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Quaternion
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.Class
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.WeakGauge

/-!
# Sobolev classes of weak gauge transformations

A weak gauge transformation from a smooth connection to a form of class `L²_m` is of class
`L²_{m+1}`.

## Main result

* `FurtherProofs.InstantonKnot.QuaternionBundle.IsWeakGauge.memLoc`: the gain of a derivative.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal
open Set Manifold MeasureTheory Filter Module
open FurtherProofs.PropertyP (exists_isLocalJet memLocFrameL2Sobolev_bilin
  memLocFrameL2Sobolev_of_le)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

section Local

variable {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}
  {he : IsLocalFrameOn I E ∞ e univ} {u c : M → ℍ[ℝ]} {B C : ι → M → ℍ[ℝ]} {m : ℕ}
  (hE : finrank ℝ E = 4) (hu1 : ∀ x, ‖u x‖ ≤ 1)
  (hu : PropertyP.IsLocalJet he u fun i x => u x * B i x - C i x * u x)
  (hC : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (C i))
include hE hu1 hu hC

/-- Products with a bounded solution `u` of the equations `e i u = u B i - C i u`. -/
private theorem memLocFrameL2Sobolev_mul (hB : ∀ i, MemLocFrameL2Sobolev he m (B i))
    (hc : MemLocFrameL2Sobolev he m c) : MemLocFrameL2Sobolev he m fun x => u x * c x := by
  induction m generalizing c with
  | zero =>
    intro θ hθ hθc
    have hum : AEStronglyMeasurable u (frameVolume e) :=
      PropertyP.aestronglyMeasurable_of_restrict fun K hK => (hu.memLp K hK).1
    have h0 : MemLp (fun x => θ x • c x) 2 (frameVolume e) := hc θ hθ hθc
    refine h0.of_le ?_ (ae_of_all _ fun x => ?_)
    · refine (hum.mul h0.1).congr (ae_of_all _ fun x => ?_)
      exact mul_smul_comm _ _ _
    · rw [norm_smul, norm_smul, norm_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) (hu1 x))
        (norm_nonneg _)
  | succ m ih =>
    obtain ⟨c', hc'⟩ := exists_isLocalJet (memLocFrameL2Sobolev_of_le hc (by omega))
    have h0 := ih (fun i => (hB i).of_succ) hc.of_succ
    refine MemLocFrameL2Sobolev.succ_of_isWeakFrameDeriv
      (memLocFrameL2Sobolev_of_le h0 (Nat.zero_le m)) h0.locallyIntegrable
      (fun i => hu.isWeakFrameDeriv_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) hc' i) fun i => ?_
    have h1 := ih (fun i => (hB i).of_succ)
      (memLocFrameL2Sobolev_bilin hE (ContinuousLinearMap.mul ℝ ℍ[ℝ]) (hB i) hc)
    have h2 := h0.clm_field ((ContinuousLinearMap.mul ℝ ℍ[ℝ]).contDiff.comp_contMDiff (hC i))
    have h3 := ih (fun i => (hB i).of_succ) (hc.of_isWeakFrameDeriv (hc'.isWeakFrameDeriv i))
    simpa [sub_mul, mul_assoc] using (h1.sub h2).add h3

/-- A bounded solution of the equations `e i u = u B i - C i u` has one derivative more than the
coefficients. -/
private theorem memLocFrameL2Sobolev_succ (hB : ∀ i, MemLocFrameL2Sobolev he m (B i)) :
    MemLocFrameL2Sobolev he (m + 1) u := by
  have h0 : MemLocFrameL2Sobolev he m u := by
    simpa using memLocFrameL2Sobolev_mul hE hu1 hu hC hB
      (memLocFrameL2Sobolev_of_contMDiff he m (contMDiff_const (c := (1 : ℍ[ℝ]))))
  refine MemLocFrameL2Sobolev.succ_of_isWeakFrameDeriv
    (memLocFrameL2Sobolev_of_le h0 (Nat.zero_le m)) h0.locallyIntegrable hu.isWeakFrameDeriv
      fun i => (memLocFrameL2Sobolev_mul hE hu1 hu hC hB (hB i)).sub ?_
  exact h0.clm_field ((ContinuousLinearMap.mul ℝ ℍ[ℝ]).contDiff.comp_contMDiff (hC i))

end Local

variable {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {A B : M → PiLp 2 fun _ : Fin 4 => ℍ[ℝ]} {u : M → ℍ[ℝ]} {m : ℕ}

/-- **Weak gauge transformations** from a smooth connection have one derivative more than the form
to which they lead. -/
theorem QuaternionBundle.IsWeakGauge.memLoc (hE : finrank ℝ E = 4) (hA : F.forms.IsSmooth A)
    (hu : F.IsWeakGauge A B u) (hB : F.forms.MemLoc m B) : F.MemLoc (m + 1) u := fun k => by
  have := T.sigmaCompactSpace_piece k
  set q : Fin 4 → T.piece k → ℍ[ℝ] := fun i x => ∑ j, T.turn k x i j • F.potential k j x with hq
  have hq' (i : Fin 4) : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (q i) :=
    (F.contMDiffOn_potential k i).comp_contMDiff contMDiff_subtype_val fun x => x.2
  have hproj (i : Fin 4) : ContMDiff 𝓘(ℝ, PiLp 2 fun _ : Fin 4 => ℍ[ℝ]) 𝓘(ℝ, ℍ[ℝ]) ∞
      fun a : PiLp 2 fun _ : Fin 4 => ℍ[ℝ] => a i :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) i).contDiff.contMDiff
  refine memLocFrameL2Sobolev_succ hE
    (B := fun i (x : T.piece k) => F.forms.read k B x i + q i x)
    (C := fun i (x : T.piece k) => F.forms.read k A x i + q i x) (fun x => ?_) ?_ (fun i => ?_)
    fun i => ?_
  · rw [MetricBundle.read, LinearIsometryEquiv.norm_map, hu.norm_eq_one]
  · refine (congrArg (PropertyP.IsLocalJet _ _) (funext₂ fun i x => ?_)).mpr
      (hu.isLocalJet.read k)
    have h2 : F.gaugeForm k i x (F.read k u x) =
        q i x * F.read k u x - F.read k u x * q i x := by
      simp only [MetricBundle.gaugeForm_apply, F.form_apply, hq, Finset.sum_mul, Finset.mul_sum,
        Ring.lie_def, smul_sub, Finset.sum_sub_distrib, smul_mul_assoc, mul_smul_comm]
    rw [h2]
    simp only [MetricBundle.read, MetricBundle.forms_turn_apply, map_sub, F.turn_mul, smul_sub,
      Finset.sum_sub_distrib, mul_add, add_mul, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc,
      mul_smul_comm]
    abel
  · exact ((hproj i).comp ((hA k).comp_contMDiff contMDiff_subtype_val fun x => x.2)).add (hq' i)
  · exact ((hB k).clm_comp (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) i)).add
      (memLocFrameL2Sobolev_of_contMDiff _ m (hq' i))

end FurtherProofs.InstantonKnot
