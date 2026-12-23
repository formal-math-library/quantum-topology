/-
Perturbations keep the Sobolev classes.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Regularity.BoundedLimit
import Canon.Lemmas.FurtherProofs.PropertyP.Regularity.LocalPerturbation
import Canon.Lemmas.FurtherProofs.PropertyP.Regularity.TermBound
import Canon.Lemmas.FurtherProofs.PropertyP.Regularity.TwistedApproximation

/-!
# Perturbations keep the Sobolev classes

The term of a perturbation depends on the connection along paths and has as many derivatives as the
connection.  So the perturbation of a form of class `L²_1` which is locally of class `L²_m` is
locally of class `L²_m`: on a compact set it is the limit in square mean of the terms of smooth
connections which are bounded in `L²_m`.

## Main result

* `FurtherProofs.PropertyP.memLocFrameL2Sobolev_perturbationMap`: the statement.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open Set Manifold MeasureTheory Filter Module

noncomputable section

namespace FurtherProofs.PropertyP

section Derivatives

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} {e : ι → (x : M) → TangentSpace I x} {f : Fin 3 → M → ℍ[ℝ]}

/-- Smooth functions as the components of a self-dual form. -/
private theorem contMDiff_selfDualForm (hf : ∀ j, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (f j)) :
    ContMDiff I 𝓘(ℝ, FormSpace) ∞ (selfDualForm f) :=
  (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 4 => ℍ[ℝ]).symm.contDiff.comp_contMDiff
    (contMDiff_pi_space.2 (Fin.cases contMDiff_const hf))

/-- The derivatives of a self-dual form. -/
private theorem foldr_frameDeriv_selfDualForm [IsManifold I ∞ M] (he : IsLocalFrameOn I E ∞ e univ)
    (hf : ∀ j, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (f j)) (l : List ι) :
    l.foldr (frameDeriv e) (selfDualForm f) =
      selfDualForm fun j => l.foldr (frameDeriv e) (f j) := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    have hl (j : Fin 3) := contMDiff_foldr_frameDeriv he (hf j) l
    rw [List.foldr_cons, ih]
    funext x
    ext k : 1
    refine (frameDeriv_clm_apply e i (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) k)
      ((contMDiff_selfDualForm hl).mdifferentiableAt (by simp))).symm.trans ?_
    exact Fin.cases (frameDeriv_fun_const e i (0 : ℍ[ℝ]) x) (fun _ => rfl) k

end Derivatives

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {G : Type*} [Group G] [MulAction G M] [Fintype G] {q : G → ℍ[ℝ]}
  {P : Perturbation (I := I) e q} {A : Fin 4 → M → ℍ[ℝ]} {C : ℝ≥0}
  (hA : IsConnection I q A) (hC : IsEmbedded he q C) (ht : IsTwist e q)
  (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he))

/-- **Perturbations keep the Sobolev classes.** -/
theorem memLocFrameL2Sobolev_perturbationMap (hE : finrank ℝ E = 4)
    (J : TwistedJets (twistForm q) imaginaryForms he) (m : ℕ)
    (h : MemLocFrameL2Sobolev he m fun x => (J.1.1 x).1) :
    MemLocFrameL2Sobolev he m (perturbationMap P hA hC ht hd J).1 := by
  set R := perturbationMap P hA hC ht hd J
  intro θ hθ hθc
  obtain ⟨L, hL, hKL⟩ := P.exists_isCompact hθc.isCompact
  -- the connection and the form as one twisted function
  set A' : M → FormSpace := fun x => WithLp.toLp 2 fun i => A i x
  have hA' : ContMDiff I 𝓘(ℝ, FormSpace) ∞ A' :=
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 4 => ℍ[ℝ]).symm.contDiff.comp_contMDiff
      (contMDiff_pi_space.2 fun i => (hA i).1)
  obtain ⟨J', hJJ', hJ'⟩ := J.2
  have ha : MemLocFrameL2Sobolev he m fun x => A' x + (J' x).1 :=
    (memLocFrameL2Sobolev_of_contMDiff he m hA').add
      (h.congr_ae (hJJ'.mono fun x hx => congrArg Prod.fst hx))
  have hac : IsCarried (twistForm q) imaginaryForms fun x => A' x + (J' x).1 :=
    ⟨fun x => imaginaryForms.add_mem (fun i => (hA i).2.1 x) (mem_jetSubspace.1 (hJ'.mem x)).1,
      fun g x => by
        rw [map_add, hJ'.smul g x]
        refine congrArg₂ (· + ·) ?_ rfl
        ext i : 1
        exact (hA i).2.2 g x⟩
  obtain ⟨S, B, C₁, hS, hB, hBs, hC₁, hlim⟩ := ht.exists_seq_isConnection he m ha hac hL
  obtain ⟨D, hD⟩ := P.exists_eLpNorm_orderSize_le hE he m hS hθc.isCompact C₁
  have hP (n : ℕ) (j : Fin 3) : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (P.toFun (components (B n)) j) :=
    P.contMDiff j (hB n)
  obtain ⟨T, hT⟩ := hθ.continuous.bounded_above_of_compact_support hθc
  -- the terms of the approximations, cut off
  set v : ℕ → M → FormSpace := fun n =>
    selfDualForm fun j x => θ x • P.toFun (components (B n)) j x with hv
  have hvs (n : ℕ) (j : Fin 3) :
      ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => θ x • P.toFun (components (B n)) j x := hθ.smul (hP n j)
  have hR : AEStronglyMeasurable R.1 (frameVolume e) := Lp.aestronglyMeasurable R.1
  have hPA : ContMDiff I 𝓘(ℝ, FormSpace) ∞ (selfDualForm (P.toFun A)) :=
    contMDiff_selfDualForm fun j => P.contMDiff j hA
  have key : MemFrameL2Sobolev he m fun x => θ x • (selfDualForm (P.toFun A) x + R.1 x) := by
    refine memFrameL2Sobolev_of_tendsto he m (v := v) (fun n => contMDiff_selfDualForm (hvs n))
      (fun l hl => ?_)
      (hθ.continuous.aestronglyMeasurable.smul (hPA.continuous.aestronglyMeasurable.add hR)) ?_
    · obtain ⟨C₂, hC₂⟩ := exists_enorm_foldr_smul_le (κ := Fin 3) he hθ hθc subset_rfl hl
      refine ⟨3 * C₂ * D, fun n => ?_⟩
      have h1 (x : M) : ‖l.foldr (frameDeriv e) (v n) x‖ₑ ≤ (3 * C₂ : ℝ≥0) *
          ‖(tsupport θ).indicator (orderSize e m (P.toFun (components (B n)))) x‖ₑ := by
        rw [hv, foldr_frameDeriv_selfDualForm he (hvs n)]
        refine (enorm_selfDualForm_le _ x).trans ((Finset.sum_le_sum fun j _ =>
          hC₂ _ (hP n) j x).trans_eq ?_)
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, enorm_eq_self,
          ENNReal.coe_mul, mul_assoc]
        norm_num
      refine (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul' (ae_of_all _ h1) 2).trans ?_
      rw [eLpNorm_indicator_eq_eLpNorm_restrict (isClosed_tsupport θ).measurableSet,
        ENNReal.coe_mul]
      exact mul_le_mul' le_rfl (hD _ (hB n) (hBs n) (hC₁ n))
    · have h1 (n : ℕ) : eLpNorm (v n - fun x => θ x • (selfDualForm (P.toFun A) x + R.1 x)) 2
          (frameVolume e) ≤ T.toNNReal * (4 * P.majorant.bound *
            eLpNorm (B n - fun x => A' x + (J' x).1) 2 ((frameVolume e).restrict L)) := by
        have h2 : IsConnection I q (components (B n - A')) := (hB n).sub hA
        have h3 := eLpNorm_variation_sub_perturbationMap_le hA hC ht hd
          (isClosed_tsupport θ).measurableSet hL.measurableSet hKL h2 J
        have h4 : eLpNorm (fun x => (B n - A') x - (J.1.1 x).1) 2 ((frameVolume e).restrict L) =
            eLpNorm (B n - fun x => A' x + (J' x).1) 2 ((frameVolume e).restrict L) := by
          refine eLpNorm_congr_ae (ae_restrict_of_ae ?_)
          filter_upwards [hJJ'] with x hx
          have h5 : (J.1.1 x).1 = (J' x).1 := congrArg Prod.fst hx
          rw [h5, Pi.sub_apply, Pi.sub_apply, sub_sub]
        have h5 (x : M) : v n x - θ x • (selfDualForm (P.toFun A) x + R.1 x) =
            θ x • (variation P A (B n - A') x - R.1 x) := by
          have h6 : A + components (B n - A') = components (B n) :=
            add_sub_cancel A (components (B n))
          have h7 : v n x = θ x • selfDualForm (P.toFun (components (B n))) x :=
            selfDualForm_smul (θ x) (P.toFun (components (B n))) x
          rw [variation, h6, selfDualForm_sub, h7, ← smul_sub, sub_sub]
        rw [h4] at h3
        refine le_trans ?_ (mul_le_mul' le_rfl h3)
        rw [← eLpNorm_indicator_eq_eLpNorm_restrict (isClosed_tsupport θ).measurableSet]
        refine eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul' (ae_of_all _ fun x => ?_) 2
        rw [Pi.sub_apply, h5, enorm_smul]
        by_cases hx : x ∈ tsupport θ
        · rw [indicator_of_mem hx]
          refine mul_le_mul' ?_ le_rfl
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (hT x)
        · rw [image_eq_zero_of_notMem_tsupport hx, enorm_zero, zero_mul]
          exact zero_le
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => zero_le) h1
      have h2 := ENNReal.Tendsto.const_mul (a := (T.toNNReal : ℝ≥0∞)) (ENNReal.Tendsto.const_mul
        (a := 4 * (P.majorant.bound : ℝ≥0∞)) hlim (Or.inr (by finiteness)))
          (Or.inr ENNReal.coe_ne_top)
      simpa using h2
  have h1 := key.add ((memLocFrameL2Sobolev_of_contMDiff he m hPA θ hθ hθc).const_smul (-1))
  refine h1.congr_ae (ae_of_all _ fun x => ?_)
  simp

end FurtherProofs.PropertyP
