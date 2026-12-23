/-
Cutting off and glueing of twisted functions along identifications of framed manifolds.
-/
import Canon.Lemmas.Manifold.FrameIdentification.SharedCutoff
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Symmetry
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.TwistedSpaces

/-!
# Cutting off twisted functions

An identification of open sets of two framed manifolds with actions of a group, and a cut-off
shared by them, both compatible with the actions, cut twisted functions of one manifold off into
twisted functions of the other one.  An operator which is a constant symbol in the derivatives
along the frame and a bounded operator in the values commutes with cutting off up to the
derivatives of the cut-off and the commutator of the bounded operators.

## Main definitions

* `FurtherProofs.PropertyP.IsTwistedCutoff`: identifications and cut-offs with symmetry.
* `FurtherProofs.PropertyP.jetMap`: operators given by a linear map of jets.

## Main results

* `FurtherProofs.PropertyP.IsTwistedCutoff.exists_cutJets`,
  `FurtherProofs.PropertyP.IsTwistedCutoff.exists_cutLp`: cutting off twisted functions.
* `FurtherProofs.PropertyP.norm_symbol_cut_sub_le`: the commutator with a symbol.
-/

open scoped Manifold ContDiff ENNReal Topology Quaternion
open MeasureTheory Set Filter Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  {G : Type*} [Group G] [MulAction G M] [MulAction G N]
  {ι : Type*} {e : ι → (x : M) → TangentSpace I x} {e' : ι → (x : N) → TangentSpace I x}
  {j : OpenPartialHomeomorph N M} {δ : ℝ} {χ : N → ℝ} {χ' : M → ℝ}

variable (G) in
/-- An identification of open sets of two framed manifolds and a shared cut-off, compatible with
the actions of `G`. -/
structure IsTwistedCutoff (e' : ι → (x : N) → TangentSpace I x)
    (e : ι → (x : M) → TangentSpace I x) (j : OpenPartialHomeomorph N M) (δ : ℝ) (χ : N → ℝ)
    (χ' : M → ℝ) : Prop where
  identification : IsFrameIdentification e' e j
  cutoff : IsSharedCutoff e j δ χ χ'
  smul_mem (g : G) (x : N) : x ∈ j.source → g • x ∈ j.source
  map_smul (g : G) (x : N) : x ∈ j.source → j (g • x) = g • j x
  apply_smul (g : G) (y : M) : χ' (g • y) = χ' y

namespace IsTwistedCutoff

variable (h : IsTwistedCutoff G e' e j δ χ χ')
include h

omit [IsManifold I ∞ M] [IsManifold I ∞ N] in
theorem smul_mem_iff (g : G) (x : N) : g • x ∈ j.source ↔ x ∈ j.source :=
  ⟨fun hx => by simpa using h.smul_mem g⁻¹ _ hx, h.smul_mem g x⟩

omit [IsManifold I ∞ M] [IsManifold I ∞ N] in
/-- The cut-off on the model is invariant. -/
theorem left_smul (g : G) (x : N) : χ (g • x) = χ x := by
  by_cases hx : x ∈ j.source
  · rw [← h.cutoff.apply_eq _ (h.smul_mem g x hx), h.map_smul g x hx, h.apply_smul,
      h.cutoff.apply_eq x hx]
  · rw [h.cutoff.eq_zero hx, h.cutoff.eq_zero (mt (h.smul_mem_iff g x).1 hx)]

omit [IsManifold I ∞ M] [IsManifold I ∞ N] in
/-- The same seen from the other manifold. -/
theorem symm : IsTwistedCutoff G e e' j.symm δ χ' χ where
  identification := h.identification.symm
  cutoff := h.cutoff.symm h.identification
  smul_mem g y hy := by
    rw [← j.right_inv hy, ← h.map_smul g _ (j.map_target hy)]
    exact j.map_source (h.smul_mem g _ (j.map_target hy))
  map_smul g y hy := by
    have h1 := h.map_smul g _ (j.map_target hy)
    rw [j.right_inv hy] at h1
    rw [← h1, j.left_inv (h.smul_mem g _ (j.map_target hy))]
  apply_smul := h.left_smul

omit [IsManifold I ∞ M] [IsManifold I ∞ N] in
/-- The derivatives of the cut-off are invariant. -/
theorem frameDeriv_smul {q : G → ℍ[ℝ]} (ht : IsTwist e' q) (i : ι) (g : G) (x : N) :
    frameDeriv e' i χ (g • x) = frameDeriv e' i χ x := by
  have h1 := (ht.isFrameIdentification g).frameDeriv_comp (x := x) (mem_univ x) i (f := χ)
    (h.cutoff.contMDiff.mdifferentiableAt (by simp))
  have h2 : χ ∘ (ht.homeomorph g).toOpenPartialHomeomorph = χ := funext (h.left_smul g)
  rw [h2] at h1
  exact h1.symm

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [MeasurableSpace N] [BorelSpace N] [BoundarylessManifold I N]
  [SigmaCompactSpace N] [Fintype ι]

/-- **Cutting off twisted square integrable functions.** -/
theorem exists_cutLp {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {s : G → W →L[ℝ] W}
    {W₀ : Submodule ℝ W} :
    ∃ C : ↥(twistedLp s W₀ 2 (frameVolume e)) →L[ℝ] ↥(twistedLp s W₀ 2 (frameVolume e')),
      (∀ F, ‖C F‖ ≤ ‖F‖) ∧ ∀ F, (C F).1 =ᵐ[frameVolume e'] fun x => χ x • F.1 (j x) := by
  obtain ⟨C, hC, hC'⟩ := h.cutoff.exists_cutLp (W := W) h.identification
  have hmem : ∀ F : ↥(twistedLp s W₀ 2 (frameVolume e)),
      C F.1 ∈ twistedLp s W₀ 2 (frameVolume e') := by
    rintro ⟨F, F', hF, hF'⟩
    refine ⟨fun x => χ x • F' (j x), ?_, fun x => W₀.smul_mem _ (hF'.mem _), fun g x => ?_⟩
    · filter_upwards [hC' F, h.identification.ae_eq_comp hF] with x h1 h2
      rw [h1]
      by_cases hx : x ∈ j.source
      · rw [h2 hx]
      · rw [h.cutoff.eq_zero hx, zero_smul, zero_smul]
    · by_cases hx : x ∈ j.source
      · simp only [h.left_smul, h.map_smul g x hx, hF'.smul, ContinuousLinearMap.map_smul]
      · simp only [h.left_smul, h.cutoff.eq_zero hx, zero_smul, map_zero]
  refine ⟨(C.comp (Submodule.subtypeL _)).codRestrict _ hmem, fun F => ?_, fun F => hC' F.1⟩
  exact (C.le_opNorm F.1).trans (mul_le_of_le_one_left (norm_nonneg _) hC)

/-- **Cutting off twisted functions of class `L²_1`.** -/
theorem exists_cutJets [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
    {q : G → ℍ[ℝ]} (ht : IsTwist e' q) (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ) {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] [SecondCountableTopologyEither N V] {r : G → V →L[ℝ] V}
    {V₀ : Submodule ℝ V} :
    ∃ C : ↥(twistedJets r V₀ he) →L[ℝ] ↥(twistedJets r V₀ he'),
      (∀ J, ‖C J‖ ≤ (1 + δ) * ‖J‖) ∧ ∀ J,
        ((C J).1.1 : N → V × (ι → V)) =ᵐ[frameVolume e'] fun x => (χ x • (J.1.1 (j x)).1,
          fun i => χ x • (J.1.1 (j x)).2 i + frameDeriv e' i χ x • (J.1.1 (j x)).1) := by
  obtain ⟨C, hC, hC'⟩ := h.identification.exists_cutJets (he := he) (he' := he') (V := V)
    h.cutoff.contMDiff h.cutoff.tsupport_subset h.cutoff.nonneg h.cutoff.abs_le_left
    (h.cutoff.abs_frameDeriv_left_le h.identification)
  have h0 : ∀ x ∉ j.source, χ x = 0 ∧ ∀ i, frameDeriv e' i χ x = 0 := fun x hx =>
    ⟨h.cutoff.eq_zero hx, fun i =>
      frameDeriv_eq_zero_of_notMem_tsupport e' i fun h' => hx (h.cutoff.tsupport_subset h')⟩
  have hmem : ∀ J : ↥(twistedJets r V₀ he), C J.1 ∈ twistedJets r V₀ he' := by
    rintro ⟨J, J', hJ, hJ'⟩
    refine ⟨fun x => (χ x • (J' (j x)).1,
      fun i => χ x • (J' (j x)).2 i + frameDeriv e' i χ x • (J' (j x)).1), ?_, fun x => ?_,
      fun g x => ?_⟩
    · filter_upwards [hC' J, h.identification.ae_eq_comp hJ] with x h1 h2
      refine h1.trans ?_
      by_cases hx : x ∈ j.source
      · rw [← h2 hx]
        rfl
      · simp [h0 x hx]
    · obtain ⟨h1, h2⟩ := mem_jetSubspace.1 (hJ'.mem (j x))
      exact mem_jetSubspace.2 ⟨V₀.smul_mem _ h1, fun i =>
        V₀.add_mem (V₀.smul_mem _ (h2 i)) (V₀.smul_mem _ h1)⟩
    · by_cases hx : x ∈ j.source
      · simp only [h.left_smul, h.map_smul g x hx, hJ'.smul, jetAction_apply,
          h.frameDeriv_smul ht, ContinuousLinearMap.map_smul, map_add]
      · have hx' := mt (h.smul_mem_iff g x).1 hx
        simp [h0 x hx, h0 _ hx']
  refine ⟨(C.comp (Submodule.subtypeL _)).codRestrict _ hmem, fun J => ?_, fun J => hC' J.1⟩
  exact (C.le_opNorm J.1).trans (mul_le_mul_of_nonneg_right hC (norm_nonneg _))

end IsTwistedCutoff

section Symbol

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [Fintype ι]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The operator given at every point by a linear map of the values and derivatives. -/
def jetMap (he : IsLocalFrameOn I E ∞ e univ) (ℓ : V × (ι → V) →L[ℝ] W) :
    ↥(frameSobolevJets V he) →L[ℝ] Lp W 2 (frameVolume e) :=
  (ℓ.compLpL 2 (frameVolume e)).comp (frameSobolevJets V he).subtypeL

theorem coeFn_jetMap (he : IsLocalFrameOn I E ∞ e univ) (ℓ : V × (ι → V) →L[ℝ] W)
    (J : ↥(frameSobolevJets V he)) :
    jetMap he ℓ J =ᵐ[frameVolume e] fun y => ℓ (J.1 y) :=
  ℓ.coeFn_compLpL J.1

theorem norm_jetMap_fst_le (he : IsLocalFrameOn I E ∞ e univ) (J : ↥(frameSobolevJets V he)) :
    ‖jetMap he (.fst ℝ V (ι → V)) J‖ ≤ ‖J‖ := by
  refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [coeFn_jetMap he (.fst ℝ V (ι → V)) J] with x hx
  rw [hx]
  exact norm_fst_le _

variable [MeasurableSpace N] [BorelSpace N] [BoundarylessManifold I N] [SigmaCompactSpace N]

/-- **A symbol commutes with cutting off** up to the derivatives of the cut-off. -/
theorem norm_symbol_cut_sub_le (h : IsSharedCutoff e j δ χ χ') (hj : IsFrameIdentification e' e j)
    (he : IsLocalFrameOn I E ∞ e univ) (he' : IsLocalFrameOn I E ∞ e' univ) (σ : (ι → V) →L[ℝ] W)
    (J : ↥(frameSobolevJets V he)) {J' : ↥(frameSobolevJets V he')}
    (hJ' : (J'.1 : N → V × (ι → V)) =ᵐ[frameVolume e'] fun x =>
      (χ x • (J.1 (j x)).1, fun i => χ x • (J.1 (j x)).2 i + frameDeriv e' i χ x • (J.1 (j x)).1))
    {f : Lp W 2 (frameVolume e')}
    (hf : f =ᵐ[frameVolume e'] fun x => χ x • jetMap he (σ.comp (.snd ℝ V (ι → V))) J (j x)) :
    ‖jetMap he' (σ.comp (.snd ℝ V (ι → V))) J' - f‖ ≤ ‖σ‖ * δ * ‖J‖ := by
  obtain ⟨hP, hPn⟩ := hj.memLp_indicator_comp (Lp.memLp J.1)
  set P := j.source.indicator (J.1 ∘ j)
  have hK : 0 ≤ ‖σ‖ * δ := mul_nonneg (norm_nonneg _) h.nonneg
  set D := jetMap he' (σ.comp (.snd ℝ V (ι → V))) J' - f
  have hpt : ∀ᵐ x ∂frameVolume e', ‖D x‖ ≤ ‖σ‖ * δ * ‖P x‖ := by
    filter_upwards [Lp.coeFn_sub (jetMap he' (σ.comp (.snd ℝ V (ι → V))) J') f,
      coeFn_jetMap he' (σ.comp (.snd ℝ V (ι → V))) J', hJ', hf,
      hj.ae_eq_comp (coeFn_jetMap he (σ.comp (.snd ℝ V (ι → V))) J)] with x h1 h2 h3 h4 h5
    rw [h1, Pi.sub_apply, h2, h3, h4]
    by_cases hx : x ∈ j.source
    · rw [h5 hx]
      have h6 : (σ.comp (.snd ℝ V (ι → V))) (χ x • (J.1 (j x)).1, fun i =>
            χ x • (J.1 (j x)).2 i + frameDeriv e' i χ x • (J.1 (j x)).1) -
          χ x • (σ.comp (.snd ℝ V (ι → V))) (J.1 (j x)) =
            σ fun i => frameDeriv e' i χ x • (J.1 (j x)).1 := by
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', ← map_smul,
          ← map_sub]
        congr 1
        funext i
        simp
      rw [h6, mul_assoc]
      refine (σ.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      simp only [P, indicator_of_mem hx, Function.comp_apply]
      refine (pi_norm_le_iff_of_nonneg (mul_nonneg h.nonneg (norm_nonneg _))).2 fun i => ?_
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (h.abs_frameDeriv_left_le hj i x) (norm_fst_le _) (norm_nonneg _) h.nonneg
    · have h0 : ∀ i, frameDeriv e' i χ x = 0 := fun i =>
        frameDeriv_eq_zero_of_notMem_tsupport e' i fun h' => hx (h.tsupport_subset h')
      have h7 : (σ.comp (.snd ℝ V (ι → V))) ((0 : V), fun _ => (0 : V)) = 0 := map_zero _
      simp only [h.eq_zero hx, h0, zero_smul, add_zero, h7, sub_zero, norm_zero]
      positivity
  refine (Lp.norm_le_mul_norm_of_ae_le_mul (g := hP.toLp) ?_).trans
    (mul_le_mul_of_nonneg_left ?_ hK)
  · filter_upwards [hpt, hP.coeFn_toLp] with x h1 h2
    rwa [h2]
  · rw [Lp.norm_toLp]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top _) hPn

end Symbol

end FurtherProofs.PropertyP
