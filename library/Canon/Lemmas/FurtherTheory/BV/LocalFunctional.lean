/-
Local functionals have smooth first derivatives.
-/
import Canon.Lemmas.FurtherTheory.BV.DiagonalTranspose
import Canon.Lemmas.FieldTheory.BV.FirstDerivative.Determined
import Canon.Lemmas.FieldTheory.BV.PoissonBracket.Differential
import Canon.Lemmas.FieldTheory.BV.Quantum.Contraction.Admissible
import Canon.Lemmas.FieldTheory.BV.DiffOp.Calculus

/-!
# The first derivative of a local functional

A functional that is the integral over the diagonal of a differential operator on `M^(1+k)` has a
smooth first derivative: integration by parts in the first point gives, for each point, a
functional supported at that point of the diagonal.

## Main results

* `BVTheory.IsLocalFunctional.exists_isFirstDerivative`: the derivative exists.
* `BVTheory.IsLocalFunctional.distSupport_firstDerivative_subset`: it lives at the point.
* `BVTheory.integral_diag_eq_zero_of_forall_firstTensor`: an integral over the diagonal that
  vanishes on products vanishes.
-/

open scoped Manifold ContDiff Topology
open MeasureTheory Set Filter

noncomputable section

universe u

namespace BVTheory

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {E : FieldBundle n M} {k r : ℕ}

/-- The projection of a function of the first point times an array of the others. -/
theorem projectKernel_firstTensor (f : M → ℝ) (c : Fin E.size) (w : Kernel E k) :
    E.projectKernel (firstTensor f c w) =
      ∑ a, firstTensor (fun y => f y * E.proj y a c) a (E.projectKernel w) := by
  funext y α
  simp only [Finset.sum_apply, firstTensor, FieldBundle.projectKernel,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [← (Fin.appendEquiv 1 k).sum_comp, Fintype.sum_prod_type,
    Fintype.sum_eq_single (fun _ : Fin 1 => c) fun β hβ => Finset.sum_eq_zero fun β' _ => ?_,
    Finset.mul_sum]
  · refine Finset.sum_congr rfl fun β _ => ?_
    simp only [Fin.appendEquiv, Equiv.coe_fn_mk, Fin.prod_univ_add, Fin.append_left,
      Fin.append_right, Fin.prod_univ_one, if_true, Function.comp_def]
    ring
  · simp only [Fin.appendEquiv, Equiv.coe_fn_mk, Fin.append_left]
    rw [if_neg fun h0 => hβ (funext fun i => by rw [Subsingleton.elim i 0]; exact h0), mul_zero]

/-- The product of a function of the first point and an array of the others is linear in the
latter. -/
theorem firstTensor_add_smul (f : M → ℝ) (c : Fin E.size) (a : ℝ) (v w : Kernel E k) :
    firstTensor f c (v + a • w) = firstTensor f c v + a • firstTensor f c w := by
  funext y α
  simp only [firstTensor, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> ring

variable [MeasurableSpace M]

/-- The candidate for the first derivative at a point and an index of the functional of `D`. -/
def diagDerivative (μ : Measure M) (D : Kernel E (1 + k) → (Fin (1 + k) → M) → ℝ) (x : M)
    (c : Fin E.size) : Functional E k :=
  onSmooth fun w => diagTranspose μ D (firstTensor (fun _ => 1) c w) x

variable [T2Space M] [IsManifold (𝓡 n) ∞ M] [BorelSpace M] {μ : Measure M}
  {D : Kernel E (1 + k) → (Fin (1 + k) → M) → ℝ} {F : Functional E (1 + k)}
  (hμ : IsSmoothPositiveDensity n μ) (hD : IsDiffOpOfOrder (powModel n (1 + k)) r D)
  (hF : IsDistribution F)
  (hFD : ∀ s, IsTestKernel s → F s = ∫ x, D s (fun _ => x) ∂μ)
include hμ hD hF hFD

/-- **The candidate is a functional supported at the point.** -/
theorem diagDerivative_spec (x : M) (c : Fin E.size) :
    IsDistribution (diagDerivative μ D x c) ∧
      distSupport (diagDerivative μ D x c) ⊆ {fun _ => x} := by
  have ht : ∀ {w : Kernel E k}, IsSmoothKernel w →
      IsSmoothKernel (firstTensor (fun _ => (1 : ℝ)) c w) :=
    fun hw => isSmoothKernel_firstTensor contMDiff_const c hw
  refine isDistribution_of_localised isCompact_singleton (fun v w hv hw => ?_) (fun a w hw => ?_)
    (fun w hw => onSmooth_of_not _ hw) (fun φ hφ h1 w hw => ?_) (fun w hw => ?_) fun m σ hσ => ?_
  · simp only [diagDerivative, onSmooth_apply _ hv, onSmooth_apply _ hw,
      onSmooth_apply _ (hv.add hw)]
    have e := firstTensor_add_smul (fun _ : M => (1 : ℝ)) c 1 v w
    rw [one_smul, one_smul] at e
    rw [e, diagTranspose_add hμ hD (ht hv) (ht hw)]
    rfl
  · simp only [diagDerivative, onSmooth_apply _ hw, onSmooth_apply _ (hw.const_smul a)]
    have e : firstTensor (fun _ : M => (1 : ℝ)) c (a • w) = a • firstTensor (fun _ => 1) c w := by
      funext y α
      simp only [firstTensor, Pi.smul_apply, smul_eq_mul]
      split_ifs <;> ring
    rw [e, diagTranspose_smul hμ hD a (ht hw)]
  · simp only [diagDerivative, onSmooth_apply _ hw, onSmooth_apply _ (hw.mul_fun hφ)]
    refine diagTranspose_congr_nhds hμ hD (ht (hw.mul_fun hφ)) (ht hw) ?_
    filter_upwards [((contMDiff_pow_comp (n := n) (r := ∞) (Fin.natAdd 1)).continuous.tendsto
      fun _ : Fin (1 + k) => x).eventually (h1 _ rfl)] with y hy
    funext α
    simp only [firstTensor, Pi.smul_apply', Pi.smul_apply, smul_eq_mul]
    rw [show φ (y ∘ Fin.natAdd 1) = 1 from hy, one_mul]
  · simp only [diagDerivative, onSmooth_apply _ hw, onSmooth_apply _ hw.projectKernel]
    rw [← diagTranspose_projectKernel hμ hD hF hFD (ht hw.projectKernel),
      ← diagTranspose_projectKernel hμ hD hF hFD (ht hw), projectKernel_firstTensor,
      projectKernel_firstTensor, projectKernel_projectKernel]
  · have hσt : ∀ t, IsSmoothKernel (σ t) := fun t =>
      hσ.comp (contMDiff_const.prodMk contMDiff_id)
    simp only [diagDerivative, onSmooth_apply _ (hσt _)]
    refine contDiff_diagTranspose_family hμ hD (contMDiff_pi_space.2 fun α => ?_) x
    by_cases h : α (Fin.castAdd k 0) = c
    · simp only [firstTensor, if_pos h, one_mul]
      exact (contMDiff_pi_space.1 hσ _).comp
        (contMDiff_fst.prodMk ((contMDiff_pow_comp _).comp contMDiff_snd))
    · simp only [firstTensor, if_neg h]
      exact contMDiff_const

/-- **The function of an array is the sum of the candidates on its slices.** -/
theorem diagTranspose_eq_sum_diagDerivative {s : Kernel E (1 + k)} (hs : IsSmoothKernel s)
    (x : M) :
    diagTranspose μ D s x = ∑ c, diagDerivative μ D x c (sliceFirst x c s) := by
  have hδ := fun c => (diagDerivative_spec hμ hD hF hFD x c).1
  have hδs := fun c => (diagDerivative_spec hμ hD hF hFD x c).2
  have hδc : ∀ c, IsCompact (distSupport (diagDerivative μ D x c)) := fun c =>
    isCompact_singleton.of_isClosed_subset (isClosed_distSupport _) (hδs c)
  have hadm : ∀ c {w : Kernel E k}, IsSmoothKernel w → IsAdmissible (diagDerivative μ D x c) w :=
    fun c _ hw => (isAdmissible_iff (hδc c)).2 hw
  refine sub_eq_zero.1 (eq_zero_of_forall_firstTensor
    (Δ := fun s => diagTranspose μ D s x - ∑ c, diagDerivative μ D x c (sliceFirst x c s))
    (isCompact_singleton (x := x)) (fun s t hs ht => ?_) (fun a s hs => ?_)
    (fun φ hφ h1 s hs => ?_) (fun m σ hσ => ?_) (fun f c w hf _ hw => ?_) hs)
  · rw [diagTranspose_add hμ hD hs ht, Pi.add_apply,
      show ∑ c, diagDerivative μ D x c (sliceFirst x c (s + t)) =
        ∑ c, diagDerivative μ D x c (sliceFirst x c s) +
          ∑ c, diagDerivative μ D x c (sliceFirst x c t) by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun c _ =>
          (hδ c).map_add _ _ (hadm c (hs.sliceFirst x c)) (hadm c (ht.sliceFirst x c))]
    ring
  · rw [diagTranspose_smul hμ hD a hs, mul_sub, Finset.mul_sum]
    exact congrArg (_ - ·) (Finset.sum_congr rfl fun c _ =>
      (hδ c).map_smul a _ (hadm c (hs.sliceFirst x c)))
  · have hdiag : ∀ {m : ℕ}, (fun _ : Fin m => x) ∈ univ.pi fun _ : Fin m => ({x} : Set M) :=
      fun _ _ => rfl
    refine congrArg₂ (· - ·) (diagTranspose_congr_nhds hμ hD (hs.mul_fun hφ) hs
      ((h1 _ hdiag).mono fun y hy => by simp [hy])) (Finset.sum_congr rfl fun c _ => ?_)
    refine (hδ c).apply_congr (hδc c) ((hs.mul_fun hφ).sliceFirst x c) (hs.sliceFirst x c)
      fun z hz => ?_
    obtain rfl : z = fun _ => x := hδs c hz
    have hz' : (Fin.append ![x] fun _ : Fin k => x) ∈ univ.pi fun _ : Fin (1 + k) =>
        ({x} : Set M) := fun i _ => by
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i
      · rw [Fin.append_left, Subsingleton.elim j 0]
        rfl
      · rw [Fin.append_right]
        rfl
    have ht : Tendsto (fun w : Fin k → M => Fin.append ![x] w) (𝓝 fun _ => x)
        (𝓝 (Fin.append ![x] fun _ => x)) :=
      ((contMDiff_append (n := n)).continuous.comp
        (continuous_const.prodMk continuous_id)).tendsto _
    filter_upwards [ht.eventually (h1 _ hz')] with w hw
    funext β
    simp [sliceFirst, hw]
  · have hsl : ∀ c, ContMDiff ((𝓡 m).prod (powModel n k)) 𝓘(ℝ, (Fin k → Fin E.size) → ℝ) ∞
        fun p : EuclideanSpace ℝ (Fin m) × (Fin k → M) => sliceFirst x c (σ p.1) p.2 := fun c =>
      contMDiff_pi_space.2 fun β => (contMDiff_pi_space.1 hσ (Fin.append ![c] β)).comp
        (contMDiff_fst.prodMk (contMDiff_append.comp
          ((contMDiff_const (c := ![x])).prodMk contMDiff_snd)))
    exact (contDiff_diagTranspose_family hμ hD hσ x).sub (ContDiff.sum fun c _ =>
      (hδ c).contDiff_family m _ (hsl c) fun t₀ =>
        ⟨univ, univ_mem, _, hδc c, fun _ _ => inter_subset_right⟩)
  · have ht : IsSmoothKernel (firstTensor (fun _ : M => (1 : ℝ)) c w) :=
      isSmoothKernel_firstTensor contMDiff_const c hw.1
    have e : firstTensor f c w = (fun y : Fin (1 + k) → M => f (y (Fin.castAdd k 0))) •
        firstTensor (fun _ => 1) c w := by
      funext y α
      simp [firstTensor]
    refine sub_eq_zero.2 ?_
    conv_lhs => rw [e, diagTranspose_mul_first hμ hD ht hf]
    simp only [sliceFirst_firstTensor, (hδ _).map_smul _ _ (hadm _ hw.1)]
    simp [diagDerivative, onSmooth_apply _ hw.1]

omit hF hFD in
/-- The integral over the diagonal is that of the function. -/
theorem integral_diag_eq_integral_diagTranspose {s : Kernel E (1 + k)} (hs : IsTestKernel s) :
    ∫ x, D s (fun _ => x) ∂μ = ∫ x, diagTranspose μ D s x ∂μ := by
  obtain ⟨hg, es⟩ := diagTranspose_spec hμ hD hs.1
  have hp : Continuous fun y : Fin (1 + k) → M => y (Fin.castAdd k 0) := continuous_apply _
  obtain ⟨χ, hχ, hχc, h1⟩ := exists_cutoff (n := n) (hs.2.image hp)
  have e : s = (fun y : Fin (1 + k) → M => χ (y (Fin.castAdd k 0))) • s := by
    funext y α
    by_cases hy : y ∈ tsupport s
    · simp [(h1 _ ⟨y, hy, rfl⟩).self_of_nhds]
    · simp [image_eq_zero_of_notMem_tsupport hy]
  conv_lhs => rw [e]
  rw [es χ hχ hχc]
  refine integral_congr_ae (.of_forall fun x => ?_)
  by_cases hx : x ∈ (fun y : Fin (1 + k) → M => y (Fin.castAdd k 0)) '' tsupport s
  · simp [(h1 x hx).self_of_nhds]
  · have h0 : diagTranspose μ D s x = 0 := diagTranspose_eq_zero hμ hD hs.1
      (notMem_tsupport_iff_eventuallyEq.1 fun h => hx ⟨_, h, rfl⟩)
    simp [h0]

omit hF hFD in
/-- **An integral over the diagonal that vanishes on products vanishes.** -/
theorem integral_diag_eq_zero_of_forall_firstTensor
    (h : ∀ (f : M → ℝ) (c : Fin E.size) (w : Kernel E k), ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f →
      HasCompactSupport f → IsTestKernel w → ∫ x, D (firstTensor f c w) (fun _ => x) ∂μ = 0)
    {s : Kernel E (1 + k)} (hs : IsTestKernel s) : ∫ x, D s (fun _ => x) ∂μ = 0 := by
  rw [integral_diag_eq_integral_diagTranspose hμ hD hs]
  refine integral_eq_zero_of_ae (.of_forall fun x => eq_zero_of_forall_firstTensor
    (Δ := fun s => diagTranspose μ D s x) (isCompact_singleton (x := x))
    (fun s t hs ht => by rw [diagTranspose_add hμ hD hs ht, Pi.add_apply])
    (fun a s hs => by rw [diagTranspose_smul hμ hD a hs])
    (fun φ hφ h1 s hs => diagTranspose_congr_nhds hμ hD (hs.mul_fun hφ) hs
      ((h1 _ fun _ _ => rfl).mono fun y hy => by simp [hy]))
    (fun m σ hσ => contDiff_diagTranspose_family hμ hD hσ x) (fun f c w hf _ hw => ?_) hs.1)
  have ht : IsSmoothKernel (firstTensor (fun _ : M => (1 : ℝ)) c w) :=
    isSmoothKernel_firstTensor contMDiff_const c hw.1
  have e : ∀ g : M → ℝ, (fun y : Fin (1 + k) → M => g (y (Fin.castAdd k 0))) •
      firstTensor (fun _ => 1) c w = firstTensor g c w := fun g => by
    funext y α
    simp [firstTensor]
  have h0 : diagTranspose μ D (firstTensor (fun _ : M => (1 : ℝ)) c w) = 0 :=
    diagTranspose_eq hμ contMDiff_const fun g hg hgc => by
      rw [e, h g c w hg hgc hw]
      simp
  rw [← e, diagTranspose_mul_first hμ hD ht hf, h0]
  simp

/-- The candidates represent the functional. -/
theorem isFirstDerivative_diagDerivative : IsFirstDerivative μ F (diagDerivative μ D) := by
  refine ⟨fun x c => (diagDerivative_spec hμ hD hF hFD x c).1, fun c w hw => ?_, fun s hs => ?_⟩
  · simp only [diagDerivative, onSmooth_apply _ hw.1]
    exact (diagTranspose_spec hμ hD (isSmoothKernel_firstTensor contMDiff_const c hw.1)).1
  · simp only [← diagTranspose_eq_sum_diagDerivative hμ hD hF hFD hs.1]
    rw [hFD s hs, integral_diag_eq_integral_diagTranspose hμ hD hs]

omit hD hFD in
/-- **A local functional has a smooth first derivative.** -/
theorem IsLocalFunctional.exists_isFirstDerivative (h : IsLocalFunctional μ F) :
    ∃ δ, IsFirstDerivative μ F δ := by
  obtain ⟨D, ⟨r, hD⟩, hFD⟩ := h
  exact ⟨_, isFirstDerivative_diagDerivative hμ hD hF hFD⟩

/-- The chosen first derivative of a functional of `D` is that candidate. -/
theorem firstDerivative_eq_diagDerivative : firstDerivative μ F = diagDerivative μ D := by
  have hδ := isFirstDerivative_diagDerivative hμ hD hF hFD
  have h : IsFirstDerivative μ F (firstDerivative μ F) := Classical.epsilon_spec ⟨_, hδ⟩
  funext x c
  have e : ∀ w, IsTestKernel w → firstDerivative μ F x c w = diagDerivative μ D x c w :=
    fun w hw => h.apply_eq_apply hμ hδ x c hw
  have hc : IsCompact (distSupport (diagDerivative μ D x c)) :=
    isCompact_singleton.of_isClosed_subset (isClosed_distSupport _)
      (diagDerivative_spec hμ hD hF hFD x c).2
  exact (h.isDistribution x c).ext_testKernel (hδ.isDistribution x c)
    (distSupport_congr e ▸ hc) hc e

namespace IsLocalFunctional

omit hD hFD in
/-- **The derivative of a local functional lives at the point.** -/
theorem distSupport_firstDerivative_subset (h : IsLocalFunctional μ F) (x : M) (c : Fin E.size) :
    distSupport (firstDerivative μ F x c) ⊆ {fun _ => x} := by
  obtain ⟨D, ⟨r, hD⟩, hFD⟩ := h
  rw [firstDerivative_eq_diagDerivative hμ hD hF hFD]
  exact (diagDerivative_spec hμ hD hF hFD x c).2

omit hD hFD in
/-- The chosen derivative of a local functional is one. -/
theorem isFirstDerivative_firstDerivative (h : IsLocalFunctional μ F) :
    IsFirstDerivative μ F (firstDerivative μ F) :=
  Classical.epsilon_spec (h.exists_isFirstDerivative hμ hF)

end IsLocalFunctional

omit hD hFD in
/-- The chosen derivative of the zero functional is zero. -/
theorem firstDerivative_eq_zero_of_eq_zero (h : F = 0) : firstDerivative μ F = 0 := by
  subst h
  have hz : IsDiffOpOfOrder (powModel n (1 + k)) 0
      fun (_ : Kernel E (1 + k)) => (0 : (Fin (1 + k) → M) → ℝ) :=
    ⟨fun _ _ => contMDiff_const, fun _ _ _ _ => (add_zero _).symm,
      fun c _ _ => (smul_zero c).symm, fun fs _ _ u _ => congrFun (iteratedCommutator_zero_op fs) u⟩
  rw [firstDerivative_eq_diagDerivative hμ hz hF fun s _ => by simp]
  funext x c w
  by_cases hw : IsSmoothKernel w
  · have h0 : diagTranspose μ (fun _ : Kernel E (1 + k) => (0 : (Fin (1 + k) → M) → ℝ))
        (firstTensor (fun _ => 1) c w) = 0 := diagTranspose_eq hμ contMDiff_const (by simp)
    simp [diagDerivative, onSmooth_apply _ hw, h0]
  · exact onSmooth_of_not _ hw

end BVTheory
