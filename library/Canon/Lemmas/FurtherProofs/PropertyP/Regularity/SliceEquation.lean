/-
Solutions of class `L²_1` of the equation of anti-self-duality in a slice are smooth.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Equation.SliceMap
import Canon.Lemmas.FurtherProofs.PropertyP.Regularity.PerturbationClass
import Canon.Lemmas.FurtherProofs.PropertyP.Regularity.Quadratic

/-!
# Regularity of solutions in a slice

A twisted form of class `L²_1` which solves the perturbed equation of anti-self-duality in the slice
of a smooth connection is smooth.  The form is moved by a smooth one which is close to it in `L²_1`;
the difference is small in `L⁴`, so the derivatives of the difference are again of class `L²_1`, and
so on.

## Main results

* `FurtherProofs.PropertyP.isSmoothJet_of_ae_eq`: jets with a smooth value.
* `FurtherProofs.PropertyP.exists_isSmoothJet_of_sliceMap`: regularity.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open MeasureTheory Set Filter Manifold Module

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}

/-- A twisted jet whose value is almost everywhere equal to a smooth function is its jet. -/
theorem isSmoothJet_of_ae_eq {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {r : G → V →L[ℝ] V} {V₀ : Submodule ℝ V}
    {e : ι → (x : M) → TangentSpace I x} (ht : IsTwist e q) {he : IsLocalFrameOn I E ∞ e univ}
    {J : TwistedJets r V₀ he} {w : M → V} (hw : ContMDiff I 𝓘(ℝ, V) ∞ w)
    (h : (fun x => (J.1.1 x).1) =ᵐ[frameVolume e] w) : IsSmoothJet J w := by
  have := isOpenPosMeasure_frameVolume he
  obtain ⟨a, ha, ha'⟩ := exists_isCarried_value J
  have hwa : w =ᵐ[frameVolume e] a := h.symm.trans ha
  have hd : ∀ i, ∀ᵐ x ∂frameVolume e, (J.1.1 x).2 i = frameDeriv e i w x := fun i =>
    ((J.1.2 i).congr h (ae_eq_refl _)).ae_eq (isWeakFrameDeriv_frameDeriv he i (hw.of_le (by simp)))
  refine ⟨hw, ⟨fun x => ?_, fun g => congrFun ((Continuous.ae_eq_iff_eq (frameVolume e)
    (hw.continuous.comp (ht.contMDiff_smul g).continuous) ((r g).continuous.comp
      hw.continuous)).1 ?_)⟩, ?_⟩
  · have hcl : IsClosed {x | w x ∈ V₀} := V₀.closed_of_finiteDimensional.preimage hw.continuous
    have hdense : Dense {x | w x ∈ V₀} := (frameVolume e).dense_of_ae (hwa.mono fun x hx => by
      rw [hx]
      exact ha'.mem x)
    have hx := hdense x
    rwa [hcl.closure_eq] at hx
  · filter_upwards [hwa, (ht.measurePreserving g).quasiMeasurePreserving.ae hwa] with x hx hgx
    rw [Function.comp_apply, Function.comp_apply, hgx, ha'.smul, hx]
  · filter_upwards [h, ae_all_iff.2 hd] with x hx hx'
    exact Prod.ext hx (funext hx')

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
/-- A field of linear maps is smooth if its values on every vector are. -/
private theorem contMDiff_of_forall_apply {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] {F : M → V →L[ℝ] W}
    (h : ∀ v, ContMDiff I 𝓘(ℝ, W) ∞ fun x => F x v) : ContMDiff I 𝓘(ℝ, V →L[ℝ] W) ∞ F := by
  set b := finBasis ℝ V
  have hF : F = fun x => ∑ j, ContinuousLinearMap.smulRightL ℝ V W
      (b.coord j).toContinuousLinearMap (F x (b j)) := funext fun x => by
    refine ContinuousLinearMap.ext fun v => ?_
    conv_lhs => rw [← b.sum_repr v, map_sum]
    simp
  rw [hF]
  exact ContMDiff.sum fun j _ =>
    (ContinuousLinearMap.smulRightL ℝ V W _).contDiff.comp_contMDiff (h (b j))

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
/-- The part of order zero of the deformation operator is smooth. -/
theorem contMDiff_deformationPotential {e : Fin 4 → (x : M) → TangentSpace I x}
    (he : IsLocalFrameOn I E ∞ e univ) {A : Fin 4 → M → ℍ[ℝ]}
    (hA : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A i)) :
    ContMDiff I 𝓘(ℝ, FormSpace →L[ℝ] FormSpace) ∞ (deformationPotential he A) := by
  have := FiniteDimensional.complete ℝ E
  have hl : ∀ i (v : ℍ[ℝ]), ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => ⁅A i x, v⁆ := fun i v =>
    ((ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip v -
      ContinuousLinearMap.mul ℝ ℍ[ℝ] v).contDiff.comp_contMDiff (hA i)
  have hc : ∀ j l k (v : ℍ[ℝ]), ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ fun x =>
      structureFunction he j l k x • v := fun j l k v =>
    (contMDiff_structureFunction he j l k).smul contMDiff_const
  refine contMDiff_of_forall_apply fun a => (PiLp.continuousLinearEquiv 2 ℝ
    fun _ : Fin 4 => ℍ[ℝ]).symm.contDiff.comp_contMDiff (contMDiff_pi_space.2 fun i => ?_)
  refine Fin.cases ?_ (fun i => ?_) i
  · simp only [Fin.cons_zero, frameDivergence, Finset.sum_smul]
    exact ContMDiff.sum fun k _ => (ContMDiff.sum fun l _ => hc _ _ _ _).add (hl k _)
  · exact (((hl _ _).sub (hl _ _)).sub (ContMDiff.sum fun k _ => hc _ _ k _)).add
      (((hl _ _).sub (hl _ _)).sub (ContMDiff.sum fun k _ => hc _ _ k _))

variable [Fintype G] {e : Fin 4 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {P : Perturbation (I := I) e q} {A : Fin 4 → M → ℍ[ℝ]} {C : ℝ≥0} (ht : IsTwist e q)
  (hA : IsConnection I q A) (hm : MemLp (deformationPotential he A) ∞ (frameVolume e))
  (hC : IsEmbedded he q C) (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he))

/-- **Solutions of class `L²_1` are smooth.** -/
theorem exists_isSmoothJet_of_sliceMap (hE : finrank ℝ E = 4) {τ : M → ℝ} (hτ : IsExhaustion e τ)
    {N : ℝ} (hN : ∀ x i j k, |structureFunction he i j k x| ≤ N) {S : ℝ≥0}
    (hS : ∀ J : ↥(frameSobolevJets FormSpace he),
      eLpNorm (fun x => (J.1 x).1) 4 (frameVolume e) ≤ S * ‖J‖ₑ)
    {J : TwistedJets (twistForm q) imaginaryForms he} {h : M → FormSpace}
    (hh : ContMDiff I 𝓘(ℝ, FormSpace) ∞ h)
    (hJ : (sliceMap P ht hA hm hC hd J).1 =ᵐ[frameVolume e] h) : ∃ w, IsSmoothJet J w := by
  set D := deformationOperator ht hA hm J
  set B := bracketMap hC ht J J
  obtain ⟨w, hw, hJw⟩ := exists_contMDiff_of_quadratic hτ isDiracSymbol_deformationSymbol hN hS hS
    hE (contMDiff_deformationPotential he fun i => (hA i).1) ((1 / 2 : ℝ) • formBracket) J.1
    (κ := fun x => h x - (perturbationMap P hA hC ht hd J).1 x)
    (fun k hk => (memLocFrameL2Sobolev_of_contMDiff he _ hh).sub
      (memLocFrameL2Sobolev_perturbationMap hA hC ht hd hE J _ hk)) (by
      filter_upwards [hJ, Lp.coeFn_add (D.1 + (1 / 2 : ℝ) • B.1)
        (perturbationMap P hA hC ht hd J).1, Lp.coeFn_add D.1 ((1 / 2 : ℝ) • B.1),
        Lp.coeFn_smul (1 / 2 : ℝ) B.1, coeFn_deformationOperator ht hA hm J,
        coeFn_bracketMap hC ht J J] with x h1 h2 h3 h4 h5 h6
      have h8 := h2.symm.trans h1
      rw [Pi.add_apply, h3, Pi.add_apply, h4, Pi.smul_apply, h5, h6] at h8
      exact eq_sub_of_add_eq h8)
  exact ⟨w, isSmoothJet_of_ae_eq ht hw hJw⟩

end FurtherProofs.PropertyP
