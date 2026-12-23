/-
The kernel of the deformation operator with a weight, given by translations and rotations.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Degree.KernelForm
import Canon.Lemmas.FurtherProofs.PropertyP.EndParameter.TotalDerivative
import Canon.Lemmas.FurtherProofs.PropertyP.Gluing.NearSolution
import Canon.Lemmas.FurtherProofs.PropertyP.Signs.ComplexLinear

/-!
# Infinitesimal motions and the deformation operator with a weight

The contractions of the curvature of an anti-self-dual connection with the velocities of the motions
are a complex line in the kernel of the deformation operator with a weight, if the curvature decays
faster than the weight grows.

## Main result

* `FurtherProofs.PropertyP.IsPlaneMotion.exists_kernel`: the complex line.
-/

open scoped Manifold ContDiff ENNReal NNReal Quaternion Topology
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP.IsPlaneMotion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {G : Type*} [Group G] [MulAction G M] {e : Fin 4 → (x : M) → TangentSpace I x}
  {v : Fin 4 → M → ℂ} {ρ : M → ℂ} {μ : ℂ → M → M} {A : Fin 4 → M → ℍ[ℝ]} {s : M → ℍ[ℝ]}
  {q : G → ℍ[ℝ]} {he : IsLocalFrameOn I E ∞ e univ} (h : IsPlaneMotion G e v ρ μ)
include h

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- Invariant functions are bounded. -/
theorem exists_norm_le {V : Type*} [NormedAddCommGroup V] {f : M → V} (hf : Continuous f)
    (hμ : ∀ z x, f (μ z x) = f x) : ∃ C, ∀ x, ‖f x‖ ≤ C := by
  obtain ⟨C, hC⟩ := h.isCompact_place.exists_bound_of_continuousOn hf.continuousOn
  exact ⟨C, fun x => hμ _ x ▸ hC _ (h.place_neg_log x)⟩

variable (he) in
/-- The structure functions of the frame are bounded. -/
theorem exists_structureFunction_le : ∃ N, ∀ x i j k, |structureFunction he i j k x| ≤ N := by
  obtain ⟨C, hC⟩ := h.exists_norm_le (f := fun x i j k => structureFunction he i j k x)
    (continuous_pi fun i => continuous_pi fun j => continuous_pi fun k =>
      (contMDiff_structureFunction he i j k).continuous) fun z x =>
        funext fun i => funext fun j => funext fun k => (structureFunction_eq_of_mfderiv he he
          (h.contMDiff_move z x) (.of_forall fun x i => h.mfderiv_eq z x i) i j k).symm
  exact ⟨C, fun x i j k => (norm_le_pi_norm _ k).trans ((norm_le_pi_norm _ j).trans
    ((norm_le_pi_norm _ i).trans (hC x)))⟩

theorem isConnection_moveForm (ht : IsTwist e q) (hA : IsConnection I q A) (c : ℂ) :
    IsConnection I q (moveForm he v A c) := fun i =>
  ⟨contMDiff_finsetSum fun j _ => (h.contMDiff_inner_velocity c j).smul
    (contMDiff_curvature he (fun i => (hA i).1) j i), fun x => by
      simp [moveForm, Fin.sum_univ_four, hA.re_curvature], fun g x => by
      have h1 := fun j => hA.isTwisted_curvature (he := he) ht j i g x
      simp only [moveForm, h.velocity_smul he ht, h1, Finset.mul_sum, Finset.sum_mul,
        mul_smul_comm, smul_mul_assoc]⟩

omit h [FiniteDimensional ℝ E] in
/-- The contraction depends linearly on the direction. -/
theorem toForm_moveForm_eq_add (c : ℂ) (x : M) : toForm (moveForm he v A c) x =
    c.re • toForm (moveForm he v A 1) x + c.im • toForm (moveForm he v A Complex.I) x := by
  ext i : 1
  simp only [PiLp.add_apply, PiLp.smul_apply, toForm_apply, moveForm, Finset.smul_sum, smul_smul,
    ← Finset.sum_add_distrib, ← add_smul]
  refine Finset.sum_congr rfl fun j _ => congrArg (· • _) ?_
  simp [Complex.inner]
  ring

variable [BoundarylessManifold I M] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [SigmaCompactSpace M] [T2Space M] [Fintype G] {τ : M → ℝ} {δ : ℝ}
  (ht : IsTwist e q) (hA : IsConnection I q A)
  (hm : MemLp (deformationPotential he A) ∞ (frameVolume e))
  (hτ : IsExhaustion e τ) (hτG : ∀ (g : G) (x : M), τ (g • x) = τ x) (hδ : 0 ≤ δ)
  (hF2 : ∀ i j, MemLp (fun x => Real.exp (δ * τ x) • curvature he A i j x) 2 (frameVolume e))

omit [SigmaCompactSpace M] [T2Space M] [Fintype G] [BoundarylessManifold I M] in
include hF2 in
theorem memLp_exp_moveForm (c : ℂ) :
    MemLp (fun x => Real.exp (δ * τ x) • toForm (moveForm he v A c) x) 2 (frameVolume e) := by
  refine memLp_piLp_iff.2 fun i => ?_
  have h1 : ∀ x, (Real.exp (δ * τ x) • toForm (moveForm he v A c) x) i =
      ∑ j, inner ℝ c (v j x) • Real.exp (δ * τ x) • curvature he A j i x := fun x => by
    simp only [PiLp.smul_apply, toForm_apply, moveForm, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _
  simp only [h1]
  refine memLp_finsetSum _ fun j _ => ?_
  obtain ⟨C, hC⟩ := h.exists_norm_le (f := fun x => inner ℝ c (v j x))
    (h.contMDiff_inner_velocity c j).continuous fun z x => by rw [h.velocity_move he]
  refine (hF2 j i).of_le_mul (c := C) ?_ (ae_of_all _ fun x => ?_)
  · exact (h.contMDiff_inner_velocity c j).continuous.aestronglyMeasurable.smul (hF2 j i).1
  · rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hC x) (norm_nonneg _)

variable (hF : ∀ i x, selfDualCurvature he A i x = 0) (hs : IsComplexField he G s)
  (h0 : ∀ x, leftCommutator he s x = 0)
  (hI : ∀ x, moveVector v Complex.I x = s x * moveVector v 1 x)

include hF hs h0 hI hF2 in
private theorem exists_exp_kernel : ∃ κ : ℂ →L[ℝ] TwistedJets (twistForm q) imaginaryForms he,
    ∀ c, IsSmoothJet (κ c) (fun x => Real.exp (δ * τ x) • toForm (moveForm he v A c) x) ∧
      weightedDeformation ht hA hm hτ hτG δ (κ c) = 0 := by
  obtain ⟨N, hN⟩ := h.exists_structureFunction_le he
  have h0w : IsWeightFunction e G (0 : M → ℝ) :=
    ⟨contMDiff_const, ⟨0, fun x i => by
      rw [show (0 : M → ℝ) = fun _ => 0 from rfl, frameDeriv_fun_const, abs_zero]⟩, fun _ _ => rfl⟩
  have key : ∀ c : ℂ, ∃ K : TwistedJets (twistForm q) imaginaryForms he,
      IsSmoothJet K (fun x => Real.exp (δ * τ x) • toForm (moveForm he v A c) x) ∧
      weightedDeformation ht hA hm hτ hτG δ K = 0 := fun c => by
    have h1 := h.contMDiff_moveForm (he := he) (fun i => (hA i).1) c
    have h2 := h.memLp_exp_moveForm hF2 c
    have h3 : ∀ x, Real.exp (-((0 : M → ℝ) x - δ * τ x)) = Real.exp (δ * τ x) := fun x => by
      rw [Pi.zero_apply, zero_sub, neg_neg]
    have h4 := h.isConnection_moveForm (he := he) ht hA c
    obtain ⟨K, hK, hDK⟩ := exists_twistedValue_eq ht hA hm hτ hτG h0w (fun _ => le_rfl) hN h1
      ⟨fun x i => (h4 i).2.1 x, fun g x => PiLp.ext fun i => (h4 i).2.2 g x⟩ (δ := δ)
      (by simpa only [h3] using h2) (d := 0) ((Lp.coeFn_zero _ _ _).trans (ae_of_all _ fun x => by
        beta_reduce
        rw [h.deformationAt_moveForm (fun i => (hA i).1) hF hs.contMDiff hs.mul_self h0 hI,
          smul_zero, Pi.zero_apply]))
    refine ⟨K, isSmoothJet_of_ae_eq ht (ContMDiff.smul ((by fun_prop : ContDiff ℝ ∞ fun t =>
      Real.exp (δ * t)).comp_contMDiff hτ.contMDiff) h1) (by simpa only [h3] using hK), ?_⟩
    have h5 : ∀ x v, symbolAt e deformationSymbol (0 : M → ℝ) x v = 0 := fun x v => by
      simp only [symbolAt, FunLike.coe_sum, Finset.sum_apply, _root_.smul_apply]
      exact Finset.sum_eq_zero fun k _ => (congrArg (fun t : ℝ => t • deformationSymbol k v)
        (frameDeriv_fun_const e k (0 : ℝ) x)).trans (zero_smul ℝ _)
    have h6 : gradientTerm ht he h0w (twistedValue (twistForm q) imaginaryForms he K) = 0 :=
      Subtype.ext (Lp.ext (by
        filter_upwards [coeFn_twistedField (h0w.memLp_top he) (h0w.isTwistedField ht)
          (twistedValue (twistForm q) imaginaryForms he K),
          Lp.coeFn_zero FormSpace 2 (frameVolume e)] with x h6 h7
        exact h6.trans ((h5 x _).trans h7.symm)))
    rw [h6, map_zero] at hDK
    exact (add_zero _).symm.trans hDK
  choose K hK hDK using key
  refine ⟨Complex.reCLM.smulRight (K 1) + Complex.imCLM.smulRight (K Complex.I), fun c => ?_⟩
  have h1 : (Complex.reCLM.smulRight (K 1) + Complex.imCLM.smulRight (K Complex.I)) c =
    c.re • K 1 + c.im • K Complex.I := rfl
  rw [h1]
  refine ⟨?_, by rw [map_add, map_smul, map_smul, hDK, hDK, smul_zero, smul_zero, add_zero]⟩
  convert ((hK 1).smul c.re).add ((hK Complex.I).smul c.im) using 2 with x
  rw [toForm_moveForm_eq_add, smul_add, smul_comm, smul_comm _ c.im]
  rfl

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [SigmaCompactSpace M] [T2Space M] [Fintype G] [BoundarylessManifold I M] in
include hF in
/-- The motions change a connection which is not flat. -/
theorem eq_zero_of_moveForm_eq_zero (hne : ∃ x i j, curvature he A i j x ≠ 0) {c : ℂ}
    (hc : toForm (moveForm he v A c) = 0) : c = 0 := by
  obtain ⟨x, i, j, hx⟩ := hne
  have h1 : toForm (moveForm he v A c) x = 0 := congrFun hc x
  rw [toForm_moveForm (hF · x), ← norm_eq_zero, norm_formLeft, mul_eq_zero, norm_eq_zero,
    norm_eq_zero] at h1
  rcases h1 with h1 | h1
  · have h2 : ∀ i, inner ℝ c (v i x) = 0 := fun i => by
      fin_cases i
      exacts [congrArg QuaternionAlgebra.re h1, congrArg QuaternionAlgebra.imI h1,
        congrArg QuaternionAlgebra.imJ h1, congrArg QuaternionAlgebra.imK h1]
    have h3 := h.sum_inner_placeRate c x
    simpa only [h2, zero_smul, Finset.sum_const_zero, eq_comm] using h3
  · have h2 : ∀ i : Fin 3, curvature he A 0 i.succ x = 0 := fun i => by
      fin_cases i
      exacts [congrArg (fun v : FormSpace => v 1) h1, congrArg (fun v : FormSpace => v 2) h1,
        congrArg (fun v : FormSpace => v 3) h1]
    have h3 : energyDensity he A x = 0 := Finset.sum_eq_zero fun i _ => by
      have h3 : curvature he A 0 i.succ x + curvature he A (i + 1).succ (i + 2).succ x = 0 := hF i x
      rw [h2, zero_add] at h3
      simp [h2, h3]
    have h4 := sq_norm_curvature_le he A i j x
    rw [h3] at h4
    exact absurd (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (h4.antisymm (sq_nonneg _)))) hx

include hF hs h0 hI hF2 in
/-- **The kernel of the deformation operator with a weight** given by the motions. -/
theorem exists_kernel (hne : ∃ x i j, curvature he A i j x ≠ 0) :
    ∃ κ : ℂ →L[ℝ] TwistedJets (twistForm q) imaginaryForms he, Function.Injective κ ∧
      (∀ c, κ (Complex.I * c) = leftJets ht hs (κ c)) ∧ ∀ c,
        weightedDeformation ht hA hm hτ hτG δ (κ c) = 0 ∧
        IsSmoothJet (expJets ht he hτ hτG hδ (κ c)) (toForm (moveForm he v A c)) := by
  obtain ⟨κ, hκ⟩ := h.exists_exp_kernel ht hA hm hτ hτG hF2 hF hs h0 hI
  have h1 : ∀ c, IsSmoothJet (expJets ht he hτ hτG hδ (κ c)) (toForm (moveForm he v A c)) :=
    fun c => by
      have h1 := (hκ c).1.twistedJetSmul ht ht.isIsometricAction_twistForm
        (hτ.isBoundedCutoff_exp hδ) fun g x => by rw [hτG]
      have h2 : (fun x => Real.exp (-(δ * τ x)) • Real.exp (δ * τ x) •
          toForm (moveForm he v A c) x) = toForm (moveForm he v A c) := funext fun x => by
        rw [smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]
      rw [h2] at h1
      exact h1
  refine ⟨κ, (injective_iff_map_eq_zero κ).2 fun c hc => ?_, fun c => ?_, fun c =>
    ⟨(hκ c).2, h1 c⟩⟩
  · have h2 := h1 c
    rw [hc, map_zero] at h2
    exact h.eq_zero_of_moveForm_eq_zero hF hne (h2.eq (.zero _ _ he))
  · refine (hκ _).1.jet_eq (isSmoothJet_of_ae_eq ht (hκ _).1.contMDiff ?_)
    filter_upwards [coeFn_twistedJetMul he ht hs.isBoundedField (hs.isTwistedField q) (κ c),
      (hκ c).1.ae_eq] with x h2 h3
    refine (congrArg Prod.fst h2).trans ?_
    rw [h3, toForm_moveForm (hF · x), toForm_moveForm (hF · x),
      moveVector_I_mul (hs.mul_self x) (hI x), ← formLeft_formLeft, map_smul]

end FurtherProofs.PropertyP.IsPlaneMotion
