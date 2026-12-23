/-
Perturbations of forms of class `L²_1` are local.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Equation.PerturbationMap

/-!
# Perturbations are local

If the averages of a perturbation on a set `K` depend on the values on a set `L` only, then the
perturbation of a form of class `L²_1` differs on `K` from that of a smooth form at most by a
multiple of the difference of the forms on `L`, in square mean.

## Main result

* `FurtherProofs.PropertyP.eLpNorm_variation_sub_perturbationMap_le`: the bound.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open Set Manifold MeasureTheory Filter Module

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {e : Fin 4 → (x : M) → TangentSpace I x}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}
  {P : Perturbation (I := I) e q} {A : Fin 4 → M → ℍ[ℝ]} {K L : Set M}

/-- The bound for smooth forms. -/
private theorem eLpNorm_variation_sub_variation_le (hK : MeasurableSet K) (hL : MeasurableSet L)
    (hKL : ∀ f h : M → ℝ≥0∞, EqOn f h L → EqOn (P.majorant.toFun f) (P.majorant.toFun h) K)
    (hA : IsConnection I q A) (ht : IsTwist e q) {w u : M → FormSpace}
    (hw : IsConnection I q (components w)) (hu : IsConnection I q (components u)) :
    eLpNorm (variation P A w - variation P A u) 2 ((frameVolume e).restrict K) ≤
      4 * P.majorant.bound * eLpNorm (w - u) 2 ((frameVolume e).restrict L) := by
  set f : M → ℝ≥0∞ := L.indicator (formSize (components (w - u)))
  have hf : Measurable f := (Finset.measurable_fun_sum _ fun i _ =>
    ((hw i).1.continuous.sub (hu i).1.continuous).enorm.measurable).indicator hL
  have h1 : ∀ x ∈ K, ‖(variation P A w - variation P A u) x‖ₑ ≤ ‖P.majorant.toFun f x‖ₑ :=
    fun x hx => by
      have h2 : (variation P A w - variation P A u) x =
          variation P (A + components u) (w - u) x := by
        simp only [Pi.sub_apply, variation, ← selfDualForm_sub, components_sub]
        congr 1
        abel_nf
      rw [h2, enorm_eq_self, hKL f _ eqOn_indicator hx]
      exact enorm_variation_le (w := w - u) (hA.add hu) (hw.sub hu) x ht
  calc eLpNorm (variation P A w - variation P A u) 2 ((frameVolume e).restrict K)
      ≤ eLpNorm (P.majorant.toFun f) 2 ((frameVolume e).restrict K) :=
        eLpNorm_mono_enorm_ae (ae_restrict_of_forall_mem hK h1)
    _ ≤ eLpNorm (P.majorant.toFun f) 2 (frameVolume e) :=
        eLpNorm_mono_measure _ Measure.restrict_le_self
    _ ≤ P.majorant.bound * eLpNorm f 2 (frameVolume e) := P.majorant.eLpNorm_le hf one_le_two
    _ ≤ P.majorant.bound * (4 * eLpNorm (w - u) 2 ((frameVolume e).restrict L)) := by
        rw [eLpNorm_indicator_eq_eLpNorm_restrict hL]
        gcongr
        exact eLpNorm_formSize_le (w - u) 2 _
    _ = _ := by ring

variable [BoundarylessManifold I M] {he : IsLocalFrameOn I E ∞ e univ} {C : ℝ≥0}
  (hA : IsConnection I q A) (hC : IsEmbedded he q C) (ht : IsTwist e q)
  (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he))

/-- **Perturbations are local** on forms of class `L²_1`, if the averages on `K` depend on the
values on `L`. -/
theorem eLpNorm_variation_sub_perturbationMap_le (hK : MeasurableSet K) (hL : MeasurableSet L)
    (hKL : ∀ f h : M → ℝ≥0∞, EqOn f h L → EqOn (P.majorant.toFun f) (P.majorant.toFun h) K)
    {w : M → FormSpace} (hw : IsConnection I q (components w))
    (J : TwistedJets (twistForm q) imaginaryForms he) :
    eLpNorm (fun x => variation P A w x - (perturbationMap P hA hC ht hd J).1 x) 2
        ((frameVolume e).restrict K) ≤
      4 * P.majorant.bound *
        eLpNorm (fun x => w x - (J.1.1 x).1) 2 ((frameVolume e).restrict L) := by
  set R := perturbationMap P hA hC ht hd
  have hR : Continuous R := continuous_iff_continuousAt.2 fun J =>
    (hasFDerivAt_perturbationMap hA hC ht hd J).continuousAt
  obtain ⟨u, hu, hlim⟩ := mem_closure_iff_seq_limit.1 (hd J)
  choose v hv using hu
  have hs (k : ℕ) : IsSmoothJet (u k) (v k).1 := hv k ▸ isSmoothJet_smoothJet (v k)
  have h1 : Tendsto (fun k => ‖R (u k) - R J‖ₑ) atTop (𝓝 0) := by
    simpa using (((hR.tendsto J).comp hlim).sub_const (R J)).enorm
  have h2 : Tendsto (fun k => ‖u k - J‖ₑ) atTop (𝓝 0) := by
    simpa using (hlim.sub_const J).enorm
  have hw' : Continuous w := (PiLp.continuous_toLp 2 fun _ : Fin 4 => ℍ[ℝ]).comp
    (continuous_pi fun i => (hw i).1.continuous)
  have h3 (k : ℕ) : eLpNorm (fun x => variation P A w x - (R J).1 x) 2
      ((frameVolume e).restrict K) ≤ 4 * P.majorant.bound *
        (eLpNorm (fun x => w x - (J.1.1 x).1) 2 ((frameVolume e).restrict L) + ‖u k - J‖ₑ) +
          ‖R (u k) - R J‖ₑ := by
    have h4 : eLpNorm (fun x => variation P A (v k).1 x - (R J).1 x) 2
        ((frameVolume e).restrict K) ≤ ‖R (u k) - R J‖ₑ := by
      refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans (le_of_eq ?_)
      refine (eLpNorm_congr_ae ?_).trans (Lp.enorm_def ((R (u k)).1 - (R J).1)).symm
      filter_upwards [coeFn_perturbationMap hA hC ht hd (hs k), Lp.coeFn_sub (R (u k)).1 (R J).1]
        with x h5 h6
      rw [h6, Pi.sub_apply, h5]
    have h5 : eLpNorm (fun x => (J.1.1 x).1 - (v k).1 x) 2 ((frameVolume e).restrict L) ≤
        ‖u k - J‖ₑ := by
      refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans ?_
      refine (eLpNorm_mono_ae ?_).trans_eq (Lp.enorm_def ((u k).1.1 - J.1.1)).symm
      filter_upwards [(hs k).ae_eq, Lp.coeFn_sub (u k).1.1 J.1.1] with x h6 h7
      rw [h7, Pi.sub_apply, h6, norm_sub_rev]
      exact norm_fst_le ((v k).1 x - (J.1.1 x).1, _)
    have hV {w : M → FormSpace} (hw : IsConnection I q (components w)) :
        Continuous (variation P A w) := continuous_selfDualForm fun i =>
      (P.contMDiff i (hA.add hw)).continuous.sub (P.contMDiff i hA).continuous
    have hJm : AEStronglyMeasurable (fun x => (J.1.1 x).1) (frameVolume e) :=
      (Lp.aestronglyMeasurable J.1.1).fst
    have h6 : eLpNorm (w - (v k).1) 2 ((frameVolume e).restrict L) ≤
        eLpNorm (fun x => w x - (J.1.1 x).1) 2 ((frameVolume e).restrict L) + ‖u k - J‖ₑ := by
      refine le_trans (le_of_eq_of_le (congrArg (fun f => eLpNorm f 2 _) (funext fun x => ?_))
        (eLpNorm_add_le (hw'.aestronglyMeasurable.sub hJm.restrict)
          (hJm.restrict.sub (hs k).contMDiff.continuous.aestronglyMeasurable) one_le_two))
            (add_le_add le_rfl h5)
      simp
    have h7 : eLpNorm (fun x => variation P A w x - (R J).1 x) 2 ((frameVolume e).restrict K) ≤
        eLpNorm (variation P A w - variation P A (v k).1) 2 ((frameVolume e).restrict K) +
          ‖R (u k) - R J‖ₑ := by
      refine le_trans (le_of_eq_of_le (congrArg (fun f => eLpNorm f 2 _) (funext fun x => ?_))
        (eLpNorm_add_le ((hV hw).sub (hV (hs k).isConnection)).aestronglyMeasurable
          ((hV (hs k).isConnection).aestronglyMeasurable.sub
            (Lp.aestronglyMeasurable (R J).1).restrict) one_le_two)) (add_le_add le_rfl h4)
      simp
    refine h7.trans (add_le_add ((eLpNorm_variation_sub_variation_le hK hL hKL hA ht hw
      (hs k).isConnection).trans ?_) le_rfl)
    gcongr
  have h4 := (ENNReal.Tendsto.const_mul (a := 4 * (P.majorant.bound : ℝ≥0∞)) (h2.const_add
    (eLpNorm (fun x => w x - (J.1.1 x).1) 2 ((frameVolume e).restrict L)))
      (Or.inr (by finiteness))).add h1
  rw [add_zero, add_zero] at h4
  exact ge_of_tendsto' h4 h3

end FurtherProofs.PropertyP
