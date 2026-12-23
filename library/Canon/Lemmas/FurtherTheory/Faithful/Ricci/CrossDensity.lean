/-
An antisymmetric density of two variations of the complex structure.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.ConjugateDerivative

/-!
# The density of two variations

Two variations of the complex structure of a bundle, inserted between two copies of a kernel with a
simple pole, give an antisymmetric function of two points of the surface.  Its poles along the
diagonal are simple, so its double integral vanishes.

## Main definition

* `FurtherTheory.Faithful.FormFrame.crossDensity`: the density.

## Main results

* `FurtherTheory.Faithful.FormFrame.IsPoleKernel.isPoleBounded_crossDensity`: the poles are simple.
* `FurtherTheory.Faithful.FormFrame.IsPoleKernel.integral_integral_crossDensity`: the double
  integral.
-/

open Complex MeasureTheory Set Filter Topology Metric
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open LowDimensionalTopology.TwistedHodge
open scoped ComplexConjugate ContDiff MatrixGroups InnerProduct Real

noncomputable section

namespace FurtherTheory.Faithful.FormFrame

variable {Γ : Type*} [Group Γ] {ι : Γ →* SL(2, ℝ)} {χ : ℂ → ℝ}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set E} {κ : Type*}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  (F : FormFrame ι U κ V W) {s : E} {z w : ℂ} (i : κ)

/-- The adjoints of the variations are twisted forms of type `(0, 1)`. -/
theorem adjoint_variation_moebius (hs : s ∈ U) (γ : Γ) (hz : z ∈ upperHalfPlaneSet) :
    conj (deriv (moebius (ι γ)) z) • (F.variation i (s, moebius (ι γ) z))† ∘L repMap F.rep γ s =
      repMap F.rep γ s ∘L (F.variation i (s, z))† := by
  set ρ := repMap F.rep γ s with hρ
  have hcd : ∀ w ∈ upperHalfPlaneSet,
      HasDerivAt (fun u => F.conn i (s, u)) (F.variation i (s, w)) w :=
    fun w hw => ((F.differentiableOn_conn i hs).differentiableAt
      (isOpen_upperHalfPlaneSet.mem_nhds hw)).hasDerivAt
  have h1 : HasDerivAt (fun w => F.conn i (s, moebius (ι γ) w))
      (deriv (moebius (ι γ)) z • F.variation i (s, moebius (ι γ) z)) z :=
    (hcd _ (moebius_mem (ι γ) hz)).scomp z (differentiableAt_moebius _ hz).hasDerivAt
  have h2 := ((ContinuousLinearMap.compL ℂ V V V).flip ρ).hasFDerivAt.comp_hasDerivAt z h1
  have h3 := ((ContinuousLinearMap.compL ℂ V V V ρ).hasFDerivAt.comp_hasDerivAt z
    (hcd z hz)).const_add (cderiv (F.vec i) (repMap F.rep γ) s)
  have h4 : deriv (moebius (ι γ)) z • F.variation i (s, moebius (ι γ) z) ∘L ρ =
      ρ ∘L F.variation i (s, z) := by
    rw [← ContinuousLinearMap.smul_comp]
    exact h2.unique (h3.congr_of_eventuallyEq (eventually_of_mem
      (isOpen_upperHalfPlaneSet.mem_nhds hz) fun w hw => F.conn_moebius i s hs γ w hw))
  have h5 := congrArg (fun f => ρ ∘L f† ∘L ρ) h4
  simp only [← ContinuousLinearMap.smul_comp, ContinuousLinearMap.adjoint_comp, map_smulₛₗ,
    ContinuousLinearMap.comp_assoc] at h5
  rw [adjoint_repMap_comp, ContinuousLinearMap.comp_id, ← ContinuousLinearMap.comp_assoc,
    repMap_comp_adjoint, ContinuousLinearMap.id_comp] at h5
  rw [← ContinuousLinearMap.smul_comp]
  exact h5

/-- The adjoints of the variations are smooth on the surface. -/
theorem contDiffAt_adjoint_variation (hs : s ∈ U) (hz : z ∈ upperHalfPlaneSet) :
    ContDiffAt ℝ ∞ (fun u => (F.variation i (s, u))†) z :=
  contDiffAt_adjoint ((((F.differentiableOn_conn i hs).analyticOnNhd
    isOpen_upperHalfPlaneSet).deriv z hz).contDiffAt.restrict_scalars ℝ)

/-- The adjoints of the variations factor through the projection. -/
theorem adjoint_variation_comp_proj (hs : s ∈ U) (hz : z ∈ upperHalfPlaneSet) :
    (F.variation i (s, z))† ∘L F.proj = (F.variation i (s, z))† ∧
      F.proj ∘L (F.variation i (s, z))† = (F.variation i (s, z))† := by
  have hcd := ((F.differentiableOn_conn i hs).differentiableAt
    (isOpen_upperHalfPlaneSet.mem_nhds hz)).hasDerivAt
  have hU := isOpen_upperHalfPlaneSet.mem_nhds hz
  have h1 := ((ContinuousLinearMap.compL ℂ V V V F.proj).hasFDerivAt.comp_hasDerivAt z hcd).unique
    (hcd.congr_of_eventuallyEq (eventually_of_mem hU fun w hw =>
      F.proj_comp_conn i (s, w) ⟨hs, hw⟩))
  have h2 := (((ContinuousLinearMap.compL ℂ V V V).flip F.proj).hasFDerivAt.comp_hasDerivAt z
    hcd).unique (hcd.congr_of_eventuallyEq (eventually_of_mem hU fun w hw =>
      F.conn_comp_proj i (s, w) ⟨hs, hw⟩))
  have h3 := congrArg (fun f => f†) h1
  have h4 := congrArg (fun f => f†) h2
  simp only [ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.adjoint_comp, F.adjoint_proj] at h3 h4
  exact ⟨h3, h4⟩

/-- The density of two variations, an antisymmetric function of two points of the surface. -/
def crossDensity (N : E → ℂ → ℂ → V →L[ℂ] V) (i j : κ) (s : E) (z w : ℂ) : ℂ :=
  traceCLM V (N s z w ∘L (F.variation i (s, w))† ∘L N s w z ∘L (F.variation j (s, z))†) -
    traceCLM V (N s z w ∘L (F.variation j (s, w))† ∘L N s w z ∘L (F.variation i (s, z))†)

/-- The density is antisymmetric. -/
theorem crossDensity_swap (N : E → ℂ → ℂ → V →L[ℂ] V) (i j : κ) (s : E) (z w : ℂ) :
    F.crossDensity N i j s w z = -F.crossDensity N i j s z w := by
  have h : ∀ a b c d : V →L[ℂ] V, traceCLM V (a ∘L b ∘L c ∘L d) = traceCLM V (c ∘L d ∘L a ∘L b) :=
    fun a b c d => by
      rw [← ContinuousLinearMap.comp_assoc, traceCLM_comp_comm, ContinuousLinearMap.comp_assoc]
  rw [crossDensity, crossDensity, h, h (N s w z), neg_sub]

namespace IsPoleKernel

variable [FiniteDimensional ℂ W] {F} {N : E → ℂ → ℂ → V →L[ℂ] V} (hN : F.IsPoleKernel χ N) (j : κ)

include hN

/-- The density near the diagonal. -/
theorem isBigO_crossDensity (hs : s ∈ U) (hz : z ∈ upperHalfPlaneSet) :
    (fun p : ℂ × ℂ => F.crossDensity N i j s p.1 p.2)
      =O[𝓝 (z, z) ⊓ 𝓟 {p : ℂ × ℂ | OffOrbit ι p.1 p.2}] fun p => (p.1 - p.2)⁻¹ := by
  set l := 𝓝 (z, z) ⊓ 𝓟 {p : ℂ × ℂ | OffOrbit ι p.1 p.2} with hl
  set R₁ : ℂ × ℂ → V →L[ℂ] V := fun p => N s p.1 p.2 - ((π : ℂ) * (p.1 - p.2))⁻¹ • F.proj
  set R₂ : ℂ × ℂ → V →L[ℂ] V := fun p => N s p.2 p.1 - ((π : ℂ) * (p.2 - p.1))⁻¹ • F.proj
  set a : κ → ℂ → V →L[ℂ] V := fun i u => (F.variation i (s, u))† with ha
  have hR₁ : ContinuousAt R₁ (z, z) := (hN.contDiffAt_diag s hs z hz).continuousAt.comp
    (x := (z, z)) (f := fun p : ℂ × ℂ => (s, p.1, p.2)) (by fun_prop)
  have hR₂ : ContinuousAt R₂ (z, z) := (hN.contDiffAt_diag s hs z hz).continuousAt.comp
    (x := (z, z)) (f := fun p : ℂ × ℂ => (s, p.2, p.1)) (by fun_prop)
  have ha1 : ∀ i, ContinuousAt (fun p : ℂ × ℂ => a i p.1) (z, z) := fun i =>
    ContinuousAt.comp (g := a i) (f := Prod.fst) (x := (z, z))
      (F.contDiffAt_adjoint_variation i hs hz).continuousAt continuousAt_fst
  have ha2 : ∀ i, ContinuousAt (fun p : ℂ × ℂ => a i p.2) (z, z) := fun i =>
    ContinuousAt.comp (g := a i) (f := Prod.snd) (x := (z, z))
      (F.contDiffAt_adjoint_variation i hs hz).continuousAt continuousAt_snd
  have ha' : ∀ i, (fun p : ℂ × ℂ => a i p.2 - a i p.1) =O[l] fun p => p.1 - p.2 := fun i => by
    have h1 := (((F.contDiffAt_adjoint_variation i hs hz).hasStrictFDerivAt
      (by simp)).isBigO_sub).mono (inf_le_left : l ≤ _)
    exact h1.neg_left.congr_left fun p => neg_sub _ _
  -- the three parts of the density
  have hcc : ∀ {f g : ℂ × ℂ → V →L[ℂ] V}, ContinuousAt f (z, z) → ContinuousAt g (z, z) →
      ContinuousAt (fun p => f p ∘L g p) (z, z) := fun hf hg => hf.clm_comp hg
  have htr : ∀ {f : ℂ × ℂ → V →L[ℂ] V}, ContinuousAt f (z, z) →
      ContinuousAt (fun p => traceCLM V (f p)) (z, z) := fun hf =>
    (traceCLM V).continuous.continuousAt.comp hf
  set E₀ : ℂ × ℂ → ℂ := fun p => traceCLM V (R₁ p ∘L a i p.2 ∘L R₂ p ∘L a j p.1) -
    traceCLM V (R₁ p ∘L a j p.2 ∘L R₂ p ∘L a i p.1) with hE₀
  set E₁ : ℂ × ℂ → ℂ := fun p => traceCLM V (a i p.2 ∘L R₂ p ∘L a j p.1) -
    traceCLM V (a j p.2 ∘L R₂ p ∘L a i p.1) - (traceCLM V (R₁ p ∘L a i p.2 ∘L a j p.1) -
    traceCLM V (R₁ p ∘L a j p.2 ∘L a i p.1)) with hE₁
  set E₂ : ℂ × ℂ → ℂ := fun p => traceCLM V ((a i p.2 - a i p.1) ∘L a j p.1) -
    traceCLM V ((a j p.2 - a j p.1) ∘L a i p.1) with hE₂
  have h0 : E₀ =O[l] fun _ => (1 : ℂ) := by
    have h : ContinuousAt E₀ (z, z) := (htr (hcc hR₁ (hcc (ha2 i) (hcc hR₂ (ha1 j))))).sub
      (htr (hcc hR₁ (hcc (ha2 j) (hcc hR₂ (ha1 i)))))
    exact (h.tendsto.isBigO_one ℂ).mono inf_le_left
  have h1 : E₁ =O[l] fun _ => (1 : ℂ) := by
    have h : ContinuousAt E₁ (z, z) := ((htr (hcc (ha2 i) (hcc hR₂ (ha1 j)))).sub
      (htr (hcc (ha2 j) (hcc hR₂ (ha1 i))))).sub ((htr (hcc hR₁ (hcc (ha2 i) (ha1 j)))).sub
      (htr (hcc hR₁ (hcc (ha2 j) (ha1 i)))))
    exact (h.tendsto.isBigO_one ℂ).mono inf_le_left
  have h2 : E₂ =O[l] fun p => p.1 - p.2 := by
    have h : ∀ i j, (fun p : ℂ × ℂ => traceCLM V ((a i p.2 - a i p.1) ∘L a j p.1)) =O[l]
        fun p => p.1 - p.2 := fun i j => by
      have h3 := ((traceCLM V).isBigO_comp
        (fun p : ℂ × ℂ => (a i p.2 - a i p.1) ∘L a j p.1) l).trans
        ((isBoundedBilinearMap_comp (𝕜 := ℂ)).isBigO_comp
          (g := fun p : ℂ × ℂ => a i p.2 - a i p.1) (h := fun p : ℂ × ℂ => a j p.1))
      have h4 := h3.trans ((ha' i).norm_norm.mul (((ha1 j).tendsto.isBigO_one ℝ).mono
        (inf_le_left : l ≤ _)).norm_left)
      exact Asymptotics.isBigO_norm_right.1 (h4.congr_right fun p => mul_one _)
    exact (h i j).sub (h j i)
  have hl1 : ∀ᶠ p in l, p.1 ∈ upperHalfPlaneSet ∧ p.2 ∈ upperHalfPlaneSet ∧ p.1 - p.2 ≠ 0 := by
    have hU : ∀ᶠ u in 𝓝 z, u ∈ upperHalfPlaneSet := isOpen_upperHalfPlaneSet.mem_nhds hz
    filter_upwards [(continuousAt_fst.eventually hU).filter_mono (inf_le_left : l ≤ _),
      (continuousAt_snd.eventually hU).filter_mono (inf_le_left : l ≤ _),
      mem_inf_of_right (mem_principal_self _)] with p h1 h2 h3
    exact ⟨h1, h2, sub_ne_zero.2 fun e => h3 1 (by rw [map_one, moebius_one h1, e])⟩
  have h1' : (fun _ => (1 : ℂ)) =O[l] fun p => (p.1 - p.2)⁻¹ := by
    have h : ContinuousAt (fun p : ℂ × ℂ => p.1 - p.2) (z, z) := by fun_prop
    have h3 := ((h.tendsto.isBigO_one ℂ).mono (inf_le_left : l ≤ _)).mul
      (Asymptotics.isBigO_refl (fun p : ℂ × ℂ => (p.1 - p.2)⁻¹) l)
    refine h3.congr' (hl1.mono fun p hp => mul_inv_cancel₀ hp.2.2) (by simp)
  have hc : (fun p : ℂ × ℂ => ((π : ℂ) * (p.1 - p.2))⁻¹) =O[l] fun p => (p.1 - p.2)⁻¹ := by
    simp only [mul_inv]
    exact (Asymptotics.isBigO_refl _ l).const_mul_left _
  have h3 : (fun p => E₀ p + ((π : ℂ) * (p.1 - p.2))⁻¹ * E₁ p - ((π : ℂ) * (p.1 - p.2))⁻¹ *
      (((π : ℂ) * (p.1 - p.2))⁻¹ * E₂ p)) =O[l] fun p => (p.1 - p.2)⁻¹ := by
    refine ((h0.trans h1').add ((hc.mul h1).congr_right fun p => mul_one _)).sub ?_
    refine (hc.mul ((hc.mul h2).congr' EventuallyEq.rfl
      (hl1.mono fun p hp => inv_mul_cancel₀ hp.2.2))).congr_right fun p => mul_one _
  refine h3.congr' (hl1.mono fun p hp => ?_) EventuallyEq.rfl
  have hP : ∀ i, ∀ u ∈ upperHalfPlaneSet, F.proj ∘L a i u = a i u := fun i u hu =>
    (F.adjoint_variation_comp_proj i hs hu).2
  have hP' : ∀ i, ∀ u ∈ upperHalfPlaneSet, ∀ X : V →L[ℂ] V, F.proj ∘L a i u ∘L X = a i u ∘L X :=
    fun i u hu X => by rw [← ContinuousLinearMap.comp_assoc, hP i u hu]
  have e1 : N s p.1 p.2 = R₁ p + ((π : ℂ) * (p.1 - p.2))⁻¹ • F.proj := (sub_add_cancel _ _).symm
  have e2 : N s p.2 p.1 = R₂ p - ((π : ℂ) * (p.1 - p.2))⁻¹ • F.proj := by
    rw [sub_eq_add_neg, ← neg_smul, ← inv_neg, ← mul_neg, neg_sub]
    exact (sub_add_cancel _ _).symm
  have e0 : F.crossDensity N i j s p.1 p.2 =
      traceCLM V (N s p.1 p.2 ∘L a i p.2 ∘L N s p.2 p.1 ∘L a j p.1) -
        traceCLM V (N s p.1 p.2 ∘L a j p.2 ∘L N s p.2 p.1 ∘L a i p.1) := rfl
  refine Eq.trans ?_ e0.symm
  rw [e1, e2]
  simp only [hE₀, hE₁, hE₂, ContinuousLinearMap.add_comp, ContinuousLinearMap.sub_comp,
    ContinuousLinearMap.comp_sub, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul,
    hP _ _ hp.1, hP' _ _ hp.2.1, map_add, map_sub, map_smul, smul_eq_mul]
  rw [traceCLM_comp_comm (a i p.1) (a j p.1)]
  ring

/-- The density is invariant. -/
theorem crossDensity_moebius_left (hs : s ∈ U) (γ : Γ) (hz : z ∈ upperHalfPlaneSet)
    (hw : w ∈ upperHalfPlaneSet) (h : OffOrbit ι z w) :
    ‖deriv (moebius (ι γ)) z‖ ^ 2 • F.crossDensity N i j s (moebius (ι γ) z) w =
      F.crossDensity N i j s z w := by
  set D := deriv (moebius (ι γ)) z
  set ρ := repMap F.rep γ s
  have key : ∀ i j, D * conj D * traceCLM V (N s (moebius (ι γ) z) w ∘L (F.variation i (s, w))† ∘L
      N s w (moebius (ι γ) z) ∘L (F.variation j (s, moebius (ι γ) z))†) =
        traceCLM V (N s z w ∘L (F.variation i (s, w))† ∘L N s w z ∘L (F.variation j (s, z))†) :=
    fun i j => by
    have h1 := F.adjoint_variation_moebius j hs γ hz
    rw [hN.moebius_left s hs γ z hz w hw h, ← hN.moebius_right s hs γ w hw z hz (h.symm hw),
      ContinuousLinearMap.comp_assoc, traceCLM_comp_comm]
    simp only [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul,
      ContinuousLinearMap.comp_assoc]
    rw [← h1]
    simp only [ContinuousLinearMap.comp_smul, map_smul, smul_eq_mul, mul_assoc]
    rfl
  rw [crossDensity, crossDensity, ← key i j, ← key j i, Complex.real_smul, Complex.ofReal_pow,
    ← Complex.mul_conj']
  ring

/-- **The density has simple poles along the orbits.** -/
theorem isPoleBounded_crossDensity (hs : s ∈ U) : IsPoleBounded ι (F.crossDensity N i j s) := by
  refine .of_diag (fun z hz w hw h => ?_) (fun z hz => ?_) fun γ z hz => ?_
  · have h1 := (hN.isPoleBounded hs).continuousAt z hz w hw h
    have h2 : ContinuousAt (fun p : ℂ × ℂ => N s p.2 p.1) (z, w) :=
      ContinuousAt.comp (g := fun p : ℂ × ℂ => N s p.1 p.2) (f := Prod.swap) (x := (z, w))
        ((hN.isPoleBounded hs).continuousAt w hw z hz (h.symm hw)) continuous_swap.continuousAt
    have h3 : ∀ i, ContinuousAt (fun p : ℂ × ℂ => (F.variation i (s, p.1))†) (z, w) := fun i =>
      ContinuousAt.comp (g := fun u => (F.variation i (s, u))†) (f := Prod.fst) (x := (z, w))
        (F.contDiffAt_adjoint_variation i hs hz).continuousAt continuousAt_fst
    have h4 : ∀ i, ContinuousAt (fun p : ℂ × ℂ => (F.variation i (s, p.2))†) (z, w) := fun i =>
      ContinuousAt.comp (g := fun u => (F.variation i (s, u))†) (f := Prod.snd) (x := (z, w))
        (F.contDiffAt_adjoint_variation i hs hw).continuousAt continuousAt_snd
    have h5 : ∀ i j, ContinuousAt (fun p : ℂ × ℂ => traceCLM V (N s p.1 p.2 ∘L
        (F.variation i (s, p.2))† ∘L N s p.2 p.1 ∘L (F.variation j (s, p.1))†)) (z, w) := fun i j =>
      (traceCLM V).continuous.continuousAt.comp (h1.clm_comp ((h4 i).clm_comp (h2.clm_comp (h3 j))))
    exact (h5 i j).sub (h5 j i)
  · obtain ⟨C, hC⟩ := (hN.isBigO_crossDensity i j hs hz).bound
    refine ⟨C, (eventually_inf_principal.1 hC).mono fun p hp hO => (hp hO).trans_eq ?_⟩
    rw [norm_inv, norm_sub_rev]
  · have h1 : ContinuousAt (fun u => ‖deriv (moebius (ι γ)) u‖ ^ 2) z :=
      (((differentiableOn_halfPlane_moebius (ι γ)).analyticOnNhd isOpen_upperHalfPlaneSet).deriv
        z hz).continuousAt.norm.pow 2
    refine ⟨‖deriv (moebius (ι γ)) z‖ ^ 2 + 1, ?_⟩
    filter_upwards [h1.eventually_le_const (lt_add_one _), isOpen_upperHalfPlaneSet.mem_nhds hz]
      with u h2 hu w hw h
    rw [← hN.crossDensity_moebius_left i j hs γ hu hw h, norm_smul, norm_pow, norm_norm]
    exact mul_le_mul_of_nonneg_right h2 (norm_nonneg _)

/-- **The double integral of the density vanishes.** -/
theorem integral_integral_crossDensity (hι : IsProperCocompact ι) (hχ : IsCutoff ι χ)
    (hs : s ∈ U) : ∫ z, χ z • ∫ w, χ w • F.crossDensity N i j s z w = 0 :=
  (hN.isPoleBounded_crossDensity i j hs).integral_integral_eq_zero hι hχ
    fun z _ w _ => F.crossDensity_swap N i j s z w

end IsPoleKernel

end FurtherTheory.Faithful.FormFrame
