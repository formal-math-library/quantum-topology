/-
Auxiliary pairs of regular trajectories of index one exist.
-/
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.ComplexPathFraming
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.ConstantData
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.FlowLineRegular
import Canon.Lemmas.GaugeAnalysis.ClosedFraming.Shift
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.FramingFromIndex
import Canon.Lemmas.TopologicalTheories.InstantonFloer.VelocityEquation

/-!
# Auxiliary pairs

Along a regular trajectory of index one between non-degenerate irreducible critical points the
linearised operator is onto the decaying sections and its kernel there is the line of the
velocity.  The gap at the early end keeps both facts on the sections of the orientations, so one
equation, positive on the velocity, frames it.  With the complex framing of the complex linear
operator this is an auxiliary pair.

## Main results

* `FarTopology.InstantonClosed.Cylinder.velocity_spans_kernel`: the kernel.
* `FarTopology.InstantonClosed.Cylinder.linearizedOperator_orientation`: the operator on the
  sections of the orientations.
* `FarTopology.InstantonClosed.Cylinder.exists_isAuxiliaryPair`: auxiliary pairs.
-/

open Set Module Filter Topology UniformSpace InstantonFloer.Closed
open Real (exp exp_add abs_exp exp_le_one_iff smoothTransition)
open SingularInstanton (Border)
open scoped Manifold ContDiff RealInnerProductSpace BoundedContinuousFunction

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed.Cylinder

section Abstract

variable {S H : Type*} [AddCommGroup S] [Module ℝ S] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {i A : S →ₗ[ℝ] H}

variable [CompleteSpace H] {B : ℝ →ᵇ (H →L[ℝ] H)} {Bp Bm : H →L[ℝ] H} {γ : ℝ}
  {Gp Gm : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)}
  (hp : IsEndOperator i A Bp Gp)
  (hm : IsEndOperator i A (Bm - γ • ContinuousLinearMap.id ℝ H) Gm)
  (hBp : Tendsto B atTop (𝓝 Bp)) (hBm : Tendsto B atBot (𝓝 Bm))

include hp hm hBp hBm in
/-- With an end beside zero early, weighted right hand sides have weighted solutions where bounded
ones have bounded ones. -/
theorem exists_weightedSolution_of_top (hγ : 0 ≤ γ) (htop : rightHandSides i A B = ⊤) {f : ℝ → H}
    (hf : f ∈ weightedBounded (weightExponent γ 0)) :
    ∃ x ∈ weightedBounded (weightExponent γ 0), IsWeak i A B f x := by
  set φ := weightExponent γ 0
  have hφ : ∀ t, HasDerivAt φ (deriv φ t) t := fun t =>
    ((contDiff_weightExponent γ 0).differentiable (by simp) t).hasDerivAt
  have hd : Continuous (deriv φ) := (contDiff_weightExponent γ 0).continuous_deriv (by simp)
  have hφc : Continuous φ := (contDiff_weightExponent γ 0).continuous
  have hφle : ∀ t, φ t ≤ 0 := fun t => by
    simp only [φ, weightExponent, zero_mul, add_zero]
    rcases le_total t 0 with ht | ht
    · exact mul_nonpos_of_nonneg_of_nonpos hγ
        (mul_nonpos_of_nonpos_of_nonneg ht (smoothTransition.nonneg _))
    · rw [smoothTransition.zero_of_nonpos (neg_nonpos.2 ht), mul_zero, mul_zero]
  obtain ⟨Cd, hCd⟩ := (isBddSmooth_deriv_weightExponent γ 0 0).exists_bound
  set B₁ : ℝ →ᵇ (H →L[ℝ] H) :=
    B - scalePath (deriv φ) hd (C := Cd) hCd
      (BoundedContinuousFunction.const ℝ (ContinuousLinearMap.id ℝ _))
  have hB₁ : (B₁ : ℝ → H →L[ℝ] H) = fun t => B t - deriv φ t • ContinuousLinearMap.id ℝ _ :=
    funext fun t => by simp [B₁]
  have htp : Tendsto B₁ atTop (𝓝 Bp) := by
    simpa [hB₁] using hBp.sub
      ((tendsto_deriv_weightExponent_atTop γ 0).smul_const (ContinuousLinearMap.id ℝ H))
  have htm : Tendsto B₁ atBot (𝓝 (Bm - γ • ContinuousLinearMap.id ℝ H)) := by
    simpa [hB₁] using hBm.sub
      ((tendsto_deriv_weightExponent_atBot γ 0).smul_const (ContinuousLinearMap.id ℝ H))
  have hall : rightHandSides i A B₁ = ⊤ := by
    have h := sup_rightHandSides_eq_top hp hm htp htm dense_univ (rightHandSides i A B₁)
      fun χ hχ hs v _ => ?_
    · rwa [sup_idem] at h
    obtain ⟨R, hR⟩ := (hs.mul_left (f := fun t => exp (-φ t))).exists_bound_of_continuous
      (hφc.neg.rexp.mul hχ.continuous)
    let g : ℝ →ᵇ H := BoundedContinuousFunction.ofNormedAddCommGroup
      (fun t => (exp (-φ t) * χ t) • v) ((hφc.neg.rexp.mul hχ.continuous).smul continuous_const)
      (R * ‖v‖) fun t => (norm_smul_le _ _).trans
        (mul_le_mul_of_nonneg_right (hR t) (norm_nonneg _))
    obtain ⟨x, hx⟩ : g ∈ rightHandSides i A B := htop ▸ Submodule.mem_top
    let y : ℝ →ᵇ H := BoundedContinuousFunction.ofNormedAddCommGroup (fun t => exp (φ t) • x t)
      (hφc.rexp.smul x.continuous) ‖x‖ fun t => by
        rw [norm_smul, Real.norm_eq_abs, abs_exp]
        exact (mul_le_of_le_one_left (norm_nonneg _) (exp_le_one_iff.2 (hφle t))).trans
          (x.norm_coe_le_norm t)
    have hy : IsWeak i A B₁ (fun t => exp (φ t) • g t) y := by
      rw [hB₁]
      exact hx.expSmul hφ
    obtain ⟨R', hR'⟩ := hs.exists_bound_of_continuous hχ.continuous
    let z : ℝ →ᵇ H := BoundedContinuousFunction.ofNormedAddCommGroup (fun t => χ t • v)
      (hχ.continuous.smul continuous_const) (R' * ‖v‖)
      fun t => (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_right (hR' t) (norm_nonneg _))
    exact ⟨z, ⟨y, by
      convert hy using 1
      funext t
      simp [z, g, smul_smul, ← mul_assoc, ← exp_add]⟩, fun t => rfl⟩
  obtain ⟨hfc, Cf, hCf⟩ := hf
  let F : ℝ →ᵇ H := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t => exp (φ t) • f t) (hφc.rexp.smul hfc) Cf hCf
  obtain ⟨v, hv⟩ : F ∈ rightHandSides i A B₁ := hall ▸ Submodule.mem_top
  refine ⟨fun t => exp (-φ t) • v t, ⟨hφc.neg.rexp.smul v.continuous, ‖v‖, fun t => ?_⟩,
    IsWeak.of_expSmul hφ ?_⟩
  · simpa [smul_smul, ← exp_add] using v.norm_coe_le_norm t
  · rw [hB₁] at hv
    convert hv using 1
    all_goals
      funext t
      simp [F, φ, smul_smul, ← exp_add]

end Abstract

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  [ConnectedSpace M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {α β : Form M} {A : ℝ → Form M}

omit [T2Space M] in
/-- The Hessian at a non-degenerate irreducible point is injective. -/
theorem injective_hessianEnd_of_isNondegenerate {c : Form M} (hc : IsConnection c)
    (hirr : IsIrreducible e c) (hnd : IsNondegenerate P π c) :
    Function.Injective (hessianEnd P π hc) :=
  (injective_iff_map_eq_zero _).2 fun u hu => by
    refine toPair_injective ?_
    rw [map_zero]
    refine eq_zero_of_isNondegenerate P π hirr hnd (isSmoothPair_toPair u) ?_
    rw [← toPair_hessianEnd P π hc, hu, map_zero]

omit [T2Space M] [ConnectedSpace M] in
/-- Index one and onto give a line of solutions. -/
theorem exists_kernel_line (h : IsFlowLine P π α β A) (hone : HasIndexOne P π A)
    (hon : ∀ w ∈ sections e, ∃ u ∈ sections e, linearizedOperator P π A u = w) :
    ∃ v₀, v₀ ≠ 0 ∧ v₀ ∈ sections e ∧ linearizedOperator P π A v₀ = 0 ∧
      ∀ u ∈ sections e, linearizedOperator P π A u = 0 → ∃ a : ℝ, a • v₀ = u := by
  obtain ⟨m, v, z, hv, hvker, hspan, hz, huniq⟩ := hone
  obtain rfl : m = 0 := by
    by_contra hm0
    obtain ⟨u, hu, hDu⟩ := hon (-z ⟨0, Nat.pos_of_ne_zero hm0⟩) (by
        rw [← coe_sectionsSubmodule]
        exact Submodule.neg_mem _ ((Set.ext_iff.1 coe_sectionsSubmodule _).2 (hz _)))
    have h0 : (0 : PairPath M) ∈ sections e :=
      (Set.ext_iff.1 coe_sectionsSubmodule _).1 (Submodule.zero_mem _)
    obtain ⟨c, -, hc⟩ := huniq 0 h0
    have hlin := isLinearMap_linearizedOperator (P := P) (π := π) h.1
      (sectionsSubmodule_le_smoothPaths (e := e))
    have h1 := hc (Pi.single ⟨0, Nat.pos_of_ne_zero hm0⟩ 1) ⟨u, hu, by
      rw [Finset.sum_eq_single ⟨0, Nat.pos_of_ne_zero hm0⟩ (fun j _ hj => by simp [hj])
        (fun hj => absurd (Finset.mem_univ _) hj), Pi.single_eq_same, one_smul, hDu,
        neg_add_cancel]⟩
    have h2 := hc 0 ⟨0, h0, by
      simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero]
      exact hlin.map_zero⟩
    simpa using congrFun (h1.trans h2.symm) ⟨0, Nat.pos_of_ne_zero hm0⟩
  refine ⟨v 0, hv.ne_zero 0, (hvker 0).1, (hvker 0).2, fun u hu hu0 => ?_⟩
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 (hspan u hu hu0)
  exact ⟨c 0, by rw [← hc, Fin.sum_univ_one]⟩

/-- **The velocity spans the kernel on decaying sections** of a regular trajectory of index one. -/
theorem velocity_spans_kernel {hα : IsConnection α} {hβ : IsConnection β}
    (h : IsFlowLine P π α β A) (hreg : IsRegular P π A) (hone : HasIndexOne P π A)
    (hinjα : Function.Injective (hessianEnd P π hα))
    (hinjβ : Function.Injective (hessianEnd P π hβ)) :
    velocity A ≠ 0 ∧
      ∀ u ∈ sections e, linearizedOperator P π A u = 0 → ∃ c : ℝ, u = c • velocity A := by
  obtain ⟨v₀, hv0, hv₀, hDv₀, hspan⟩ := exists_kernel_line h hone
    (exists_linearizedOperator_eq h hreg hinjα hinjβ)
  have hne : velocity A ≠ 0 := fun h0 => by
    have hconst : A = fun _ => A 0 := funext fun t => funext fun a => funext fun x =>
      is_const_of_deriv_eq_zero
        ((contDiff_time (h.2.1 a) x).differentiable (by simp))
        (fun s => congrFun (congrFun (congrArg Prod.snd (congrFun h0 s)) a) x) t 0
    refine hv0 (eq_zero_of_linearizedOperator_const (P := P) (π := π) (h.1 0) hv₀ ?_)
    rw [← hconst]
    exact hDv₀
  refine ⟨hne, fun u hu hu0 => ?_⟩
  obtain ⟨a, ha⟩ := hspan u hu hu0
  obtain ⟨b, hb⟩ := hspan _ (velocity_mem_sections h) (linearizedOperator_velocity h)
  have hb0 : b ≠ 0 := fun h0 => hne (by rw [← hb, h0, zero_smul])
  exact ⟨a / b, by rw [← hb, smul_smul, div_mul_cancel₀ a hb0, ha]⟩

/-- A homogeneous solution with the weights of the orientation sections decays early as well. -/
theorem orientation_kernel_mem_sections {A₀ : Form M} {hA₀ : IsConnection A₀}
    {K : ℝ → End ℝ (PairFields e)}
    {B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    {Bm : Completion (PairFields e) →L[ℝ] Completion (PairFields e)} {μ κ C : ℝ}
    {D : PairPath M → PairPath M} (hK : IsZeroOrderPath hA₀ K B)
    (hD : ∀ (u : smoothPaths M) t, D u t = timeDeriv (u : PairPath M) t +
      toPair (K t (smoothField e u t) - extendedHessianEnd hA₀ (smoothField e u t)))
    (hκ : 0 < κ) (hm : ∀ t, t ≤ 0 → ‖B t - Bm‖ ≤ C * exp (κ * t))
    (hgm : IsEndGap toCompletion (-(toCompletion ∘ₗ extendedHessianEnd hA₀)) Bm μ)
    {u : PairPath M} (hu : u ∈ orientationSections e) (h0 : D u = 0) : u ∈ sections e := by
  have hμ : 0 < μ := hgm.pos
  obtain ⟨ρ, hρ, hb⟩ := mem_orientationSections_iff.1 hu
  have hbη := hb (μ / 2) (half_pos hμ)
  let w : smoothPaths M := ⟨u, mem_smoothPaths_of_exp_smul hbη⟩
  have hweak := hK.isWeak_smoothField hA₀ hD (u := w) (f := 0) hbη h0
  simp only [map_zero, Pi.zero_apply, Completion.coe_zero] at hweak
  obtain ⟨hxc, ⟨Cm, hCm⟩, ⟨Cp, hCp⟩⟩ :=
    mem_weightedBounded_weightExponent_iff.1 (coe_smoothField_mem_weightedBounded hA₀ (u := w) hbη)
  obtain ⟨C', hC'⟩ := exists_norm_le_exp_of_gap_atBot (g := 0) (s := μ / 2) (r := -(μ / 2))
    (D := 0) (by simpa using hgm) hκ B.continuous hweak continuous_const hxc
    (by rw [sub_zero, abs_of_pos (half_pos hμ)]; linarith)
    (by rw [sub_zero, abs_neg, abs_of_pos (half_pos hμ)]; linarith) hm hCm
    fun t _ => by simp
  have hzero : IsBddPairPath e fun t =>
      exp (weightExponent (-(μ / 2)) ρ t) • ((0 : smoothPaths M) : PairPath M) t :=
    (isBddPairPath_exp_smul_iff _ _).2 ⟨(0 : smoothPaths M).2.1, (0 : smoothPaths M).2.2,
      isBoundedBy_zero⟩
  obtain ⟨w', hw', -, hwx⟩ := hK.exists_weightedSolution hA₀ hD (f := 0) hzero
    (mem_weightedBounded_weightExponent_iff.2 ⟨hxc, ⟨C', hC'⟩, ⟨Cp, hCp⟩⟩) (by
      convert hweak using 1
      funext t
      simp only [map_zero, Pi.zero_apply, Completion.coe_zero])
  have hww : (w' : PairPath M) = u := funext fun t => by
    have h := congrArg toPair (Completion.coe_injective _ (hwx t))
    simpa [w] using h
  rw [hww] at hw'
  exact mem_sections_iff.2 ⟨min (μ / 2) ρ, lt_min (half_pos hμ) hρ,
    isBddPairPath_exp_smul_of_le (a := -(μ / 2)) (b := ρ) (neg_le_neg (min_le_left _ _))
      (min_le_right _ _) hw'⟩

/-- Onto the sections of the orientations, where the equation reaches every bounded right hand
side and has gaps around zero at both ends. -/
theorem exists_orientation_preimage {A₀ : Form M} {hA₀ : IsConnection A₀}
    {K : ℝ → End ℝ (PairFields e)}
    {B : ℝ →ᵇ (Completion (PairFields e) →L[ℝ] Completion (PairFields e))}
    {Bp Bm : Completion (PairFields e) →L[ℝ] Completion (PairFields e)} {μp μm κ C : ℝ}
    {D : PairPath M → PairPath M} (hK : IsZeroOrderPath hA₀ K B)
    (hD : ∀ (u : smoothPaths M) t, D u t = timeDeriv (u : PairPath M) t +
      toPair (K t (smoothField e u t) - extendedHessianEnd hA₀ (smoothField e u t)))
    (hκ : 0 < κ) (hp : ∀ t, 0 ≤ t → ‖B t - Bp‖ ≤ C * exp (-κ * t))
    (hm : ∀ t, t ≤ 0 → ‖B t - Bm‖ ≤ C * exp (κ * t))
    (hgp : IsEndGap toCompletion (-(toCompletion ∘ₗ extendedHessianEnd hA₀)) Bp μp)
    (hgm : IsEndGap toCompletion (-(toCompletion ∘ₗ extendedHessianEnd hA₀)) Bm μm)
    (htop : rightHandSides toCompletion (-(toCompletion ∘ₗ extendedHessianEnd hA₀)) B = ⊤)
    {f : PairPath M} (hf : f ∈ orientationSections e) :
    ∃ u ∈ orientationSections e, D u = f := by
  have hμm : 0 < μm := hgm.pos
  set γ := μm / 2
  have hγ : 0 < γ := half_pos hμm
  obtain ⟨ρ, hρ, hb⟩ := mem_orientationSections_iff.1 hf
  let g : smoothPaths M := ⟨f, mem_smoothPaths_of_exp_smul (hb 1 one_pos)⟩
  have hg : ∀ η, 0 < η → (fun t => (smoothField e g t : Completion (PairFields e))) ∈
      weightedBounded (weightExponent η ρ) := fun η hη =>
    coe_smoothField_mem_weightedBounded hA₀ (u := g) (hb η hη)
  have hgm' := hgm.beside hγ (by simp [γ]; linarith)
  obtain ⟨Gp, hGp⟩ := hgp.exists_end 0 (by simpa using hgp.pos)
  obtain ⟨Gm, hGm⟩ := hgm'.exists_end 0 (by simpa using hγ)
  rw [zero_smul, add_zero] at hGp hGm
  obtain ⟨x, hx, hw⟩ := exists_weightedSolution_of_top hGp hGm
    (tendsto_atTop_of_norm_sub_le hκ hp) (tendsto_atBot_of_norm_sub_le hκ hm) hγ.le htop
    (weightedBounded_weightExponent_mono le_rfl hρ.le (hg γ hγ))
  obtain ⟨r, hr, hxr⟩ := exists_orientation_decay (gp := 0) (d := γ) (b := 0) hκ B.continuous hw
    hp hm (by simpa using hgp) hgm' ⟨hgp.pos.le, neg_lt_zero.2 hgp.pos⟩ ⟨hγ, by linarith⟩
    (by simpa using hgp.pos) hx hρ hg
  have hrρ : 0 < min r ρ := lt_min hr hρ
  have hsol : ∀ η, 0 < η → ∃ u : smoothPaths M,
      IsBddPairPath e (fun t => exp (weightExponent η (min r ρ) t) • (u : PairPath M) t) ∧
        D u = (g : PairPath M) ∧
        ∀ t, (smoothField e u t : Completion (PairFields e)) = x t := fun η hη =>
    hK.exists_weightedSolution hA₀ hD
      (isBddPairPath_exp_smul_of_le le_rfl (min_le_right _ _) (hb η hη))
      (weightedBounded_weightExponent_mono le_rfl (min_le_left _ _) (hxr η hη)) hw
  obtain ⟨u, -, hDu, hux⟩ := hsol 1 one_pos
  refine ⟨u, mem_orientationSections_iff.2 ⟨_, hrρ, fun η hη => ?_⟩, hDu⟩
  obtain ⟨u', hu', -, hux'⟩ := hsol η hη
  have huu : (u' : PairPath M) = u := funext fun t => by
    have h := congrArg toPair (Completion.coe_injective _ ((hux' t).trans (hux t).symm))
    simpa using h
  rwa [huu] at hu'

/-- **The linearised operator on the sections of the orientations** keeps them, is onto, and has
only multiples of the velocity in its kernel. -/
theorem linearizedOperator_orientation {hα : IsConnection α} {hβ : IsConnection β}
    (h : IsFlowLine P π α β A) (hreg : IsRegular P π A) (hone : HasIndexOne P π A)
    (hinjα : Function.Injective (hessianEnd P π hα))
    (hinjβ : Function.Injective (hessianEnd P π hβ)) :
    (∀ u ∈ orientationSubmodule e, linearizedOperator P π A u ∈ orientationSubmodule e) ∧
      (∀ f ∈ orientationSubmodule e, ∃ u ∈ orientationSubmodule e,
        linearizedOperator P π A u = f) ∧
      ∀ u ∈ orientationSubmodule e, linearizedOperator P π A u = 0 →
        ∃ c : ℝ, u = c • velocity A := by
  obtain ⟨K, B, hK, hBs, hD, κ, hκ, C, -, hp, hm⟩ := exists_linearizedData hα h hα hβ
  obtain ⟨Bp, hBp, -⟩ := exists_endBasis_hessian P π hα hβ hinjβ
  obtain ⟨Bm, hBm, -⟩ := exists_endBasis_hessian P π hα hα hinjα
  obtain ⟨μp, hμp, hgp⟩ := exists_isEndGap_hessian hα hβ hinjβ hBp
  obtain ⟨μm, hμm, hgm⟩ := exists_isEndGap_hessian hα hα hinjα hBm
  have htop := rightHandSides_eq_top_of_isRegular hα h hα hβ hreg hinjα hinjβ hK hBs hD hκ hp hm
  refine ⟨(hK.exists_finite_orientation hD hκ (hp Bp hBp) (hm Bm hBm)
    (hgp.beside (half_pos hμp) (by linarith)) (hgm.beside (half_pos hμm) (by linarith))).1,
    fun f hf => ?_, fun u hu hu0 => ?_⟩
  · rw [← SetLike.mem_coe, coe_orientationSubmodule] at hf
    obtain ⟨u, hu, hDu⟩ :=
      exists_orientation_preimage hK hD hκ (hp Bp hBp) (hm Bm hBm) hgp hgm htop hf
    exact ⟨u, by rwa [← SetLike.mem_coe, coe_orientationSubmodule], hDu⟩
  · rw [← SetLike.mem_coe, coe_orientationSubmodule] at hu
    exact (velocity_spans_kernel h hreg hone hinjα hinjβ).2 u
      (orientation_kernel_mem_sections hK hD hκ (hm Bm hBm) hgm hu hu0) hu0

/-- **Auxiliary pairs exist** for a regular trajectory of index one between non-degenerate
irreducible critical points. -/
theorem exists_isAuxiliaryPair (hα : α ∈ criticalSet P π) (hβ : β ∈ criticalSet P π)
    (hirrα : IsIrreducible e α) (hirrβ : IsIrreducible e β) (hndα : IsNondegenerate P π α)
    (hndβ : IsNondegenerate P π β) (h : IsFlowLine P π α β A) (hreg : IsRegular P π A)
    (hone : HasIndexOne P π A) : ∃ bA c, IsAuxiliaryPair P π bA c A := by
  have hinjα := injective_hessianEnd_of_isNondegenerate hα.1 hirrα hndα
  have hinjβ := injective_hessianEnd_of_isNondegenerate hβ.1 hirrβ hndβ
  obtain ⟨hmaps, hon, hker⟩ := linearizedOperator_orientation h hreg hone hinjα hinjβ
  obtain ⟨hdiff, κ, hκ, C, -, hp, hm⟩ :=
    exists_hessianEnd_sub_le_of_isFlowLine hα.1 h hα.1 hβ.1
  obtain ⟨c, hc⟩ :=
    exists_isComplexFraming_pathOperator P π hα.1 h.1 hα.1 hβ.1 hdiff hκ hp hm
  have hv : velocity A ∈ orientationSubmodule e := by
    rw [← SetLike.mem_coe, coe_orientationSubmodule, mem_orientationSections_iff]
    obtain ⟨δ, hδ, hv⟩ := mem_sections_iff.1 (velocity_mem_sections h)
    exact ⟨δ, hδ, fun η hη => isBddPairPath_exp_smul_of_le (a := -δ) (b := δ)
      (by linarith) le_rfl hv⟩
  obtain ⟨b, hbm, hbn, hb, hbv⟩ := exists_isFraming_line
    (isLinearMap_linearizedOperator h.1 (orientationSubmodule_le_smoothPaths (e := e))) hmaps
    (fun q hq => isLinearMap_evalForms _ hq) (fun u _ hu => exists_evalForms_pos hu) hon hv
    (linearizedOperator_velocity h) (velocity_spans_kernel h hreg hone hinjα hinjβ).1 hker
  rw [coe_orientationSubmodule] at hb
  exact ⟨b, c, hbm, hbn, hb, hbv, hc⟩

end FarTopology.InstantonClosed.Cylinder

end
