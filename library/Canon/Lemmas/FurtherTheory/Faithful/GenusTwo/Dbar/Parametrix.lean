/-
An approximate inverse of `∂̄` on the compact quotients of a family, with a smooth error kernel.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Dbar.Cauchy
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Dbar.Family
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Dbar.KernelOperator
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# The parametrix in a family

The average of the cut-off Cauchy transform inverts `∂̄` up to an integral operator with a smooth
kernel on a compact set, which depends smoothly on the parameters.

## Main definitions

* `FurtherTheory.Faithful.errorKernel`

## Main results

* `FurtherTheory.Faithful.contDiffAt_errorKernel`
-/

open Complex Set Filter Topology MeasureTheory LowDimensionalTopology.TwistedHodge
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open StableMappingClass.Moduli
open scoped ContDiff ComplexConjugate Manifold MatrixGroups Real

noncomputable section

namespace FurtherTheory.Faithful

/-- A smooth function with compact support in an open set that is one near a compact part. -/
theorem exists_eventuallyEq_one {K U : Set ℂ} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ ψ : ℂ → ℂ, ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ U ∧
      ∀ z ∈ K, ψ =ᶠ[𝓝 z] fun _ => 1 := by
  obtain ⟨L, hL, hKL, hLU⟩ := exists_compact_between hK hU hKU
  obtain ⟨f, hf1, hf0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior 𝓘(ℝ, ℂ)
    (n := (⊤ : ℕ∞)) hK.isClosed hKL
  have hts : tsupport (fun z => (f z : ℂ)) ⊆ L := closure_minimal (fun z hz => by_contra fun hn =>
    hz (by simp only [hf0 z hn, ofReal_zero])) hL.isClosed
  refine ⟨fun z => f z, ofRealCLM.contDiff.comp f.contMDiff.contDiff,
    hL.of_isClosed_subset (isClosed_tsupport _) hts, hts.trans hLU, fun z hz => ?_⟩
  exact (eventually_nhdsSet_iff_forall.1 hf1 z hz).mono fun w hw => by simp only [hw, ofReal_one]

/-- The kernel of the Cauchy transform times the `∂̄`-derivative of a cut-off. -/
def poleKernel (ψ : ℂ → ℂ) (y ζ : ℂ) : ℂ :=
  wirtingerBar ψ y * ((π : ℂ)⁻¹ * (y - ζ)⁻¹)

/-- The kernel is smooth where the cut-off is constant. -/
theorem contDiffAt_poleKernel {ψ : ℂ → ℂ} (hψ : ContDiff ℝ ∞ ψ) {ζ : ℂ}
    (hζ : ψ =ᶠ[𝓝 ζ] fun _ => 1) (y : ℂ) :
    ContDiffAt ℝ ∞ (Function.uncurry (poleKernel ψ)) (y, ζ) := by
  by_cases h : y = ζ
  · subst h
    refine (contDiffAt_const (c := 0)).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_fst.eventually hζ.eventually_nhds] with p hp
    have h1 : wirtingerBar ψ p.1 = 0 := by
      rw [← dzbar_eq_wirtingerBar, (dz_congr hp).2]
      simp [dzbar]
    rw [Function.uncurry, poleKernel, h1, zero_mul]
  · refine ((contDiff_wirtinger hψ).2.contDiffAt.comp (y, ζ) contDiffAt_fst).mul
      (contDiffAt_const.mul ?_)
    exact (contDiffAt_fst.sub contDiffAt_snd).inv (sub_ne_zero.2 h)

variable {Γ : Type*} [Group Γ] {E A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedRing A] [NormedAlgebra ℂ A] {R : Set E} {x₀ : E} {ι : E → Γ →* SL(2, ℝ)}
  {m : Γ → E → ℂ → ℂ} {j : Γ → E → ℂ → A} {χ : E → ℂ → ℂ} {K : Set ℂ} {ψ : ℂ → ℂ} {S : Finset Γ}

/-- A family of cut-offs with support in `K`, a function that is one near `K`, and the elements of
the group that matter. -/
structure IsParametrix (R : Set E) (x₀ : E) (ι : E → Γ →* SL(2, ℝ)) (χ : E → ℂ → ℂ) (K : Set ℂ)
    (ψ : ℂ → ℂ) : Prop where
  isCompact : IsCompact K
  subset : K ⊆ upperHalfPlaneSet
  eq_zero : ∀ x, ∀ z ∉ K, χ x z = 0
  contDiffAt : ∀ z, ContDiffAt ℝ ∞ (Function.uncurry χ) (x₀, z)
  eventually : ∀ᶠ x in 𝓝[R] x₀, ContDiff ℝ ∞ (χ x) ∧
    ∀ z ∈ upperHalfPlaneSet, ∑ᶠ γ, χ x (moebius (ι x γ) z) = 1
  contDiff : ContDiff ℝ ∞ ψ
  hasCompactSupport : HasCompactSupport ψ
  tsupport_subset : tsupport ψ ⊆ upperHalfPlaneSet
  eventuallyEq : ∀ z ∈ K, ψ =ᶠ[𝓝 z] fun _ => 1

/-- There are such data. -/
theorem IsFactorFamily.exists_isParametrix (h : IsFactorFamily R x₀ ι m j) :
    ∃ χ K ψ, IsParametrix R x₀ ι χ K ψ := by
  obtain ⟨χ, K, hK, hKU, h0, hχ, hev⟩ := h.exists_cutoff
  obtain ⟨ψ, h1, h2, h3, h4⟩ := exists_eventuallyEq_one hK isOpen_upperHalfPlaneSet hKU
  exact ⟨χ, K, ψ, hK, hKU, h0, hχ, hev, h1, h2, h3, h4⟩

/-- The sum over finitely many elements of the translates of a family of functions. -/
def twistedSum (m : Γ → E → ℂ → ℂ) (b : Γ → E → ℂ → A) (S : Finset Γ) (g : E → ℂ → A) (x : E)
    (z : ℂ) : A :=
  ∑ γ ∈ S, b γ x z * g x (m γ x z)

/-- The sums are smooth in the family. -/
theorem IsFactorFamily.contDiffAt_twistedSum (h : IsFactorFamily R x₀ ι m j) {b : Γ → E → ℂ → A}
    {z : ℂ} (hz : z ∈ upperHalfPlaneSet) (hb : ∀ γ, ContDiffAt ℝ ∞ (Function.uncurry (b γ)) (x₀, z))
    {g : E → ℂ → A} (hg : ∀ y, ContDiffAt ℝ ∞ (Function.uncurry g) (x₀, y)) (S : Finset Γ) :
    ContDiffAt ℝ ∞ (Function.uncurry (twistedSum m b S g)) (x₀, z) := by
  refine ContDiffAt.sum fun γ _ => (hb γ).mul ?_
  exact (hg (m γ x₀ z)).comp (x₀, z) (f := fun p : E × ℂ => (p.1, m γ p.1 p.2))
    (contDiffAt_fst.prodMk (h.contDiffAt_moebius γ z hz))

/-- On the parameter set the sums are averages. -/
theorem IsFactorFamily.twistedSum_eq (h : IsFactorFamily R x₀ ι m j) {x : E} (hx : x ∈ R) {z : ℂ}
    (hz : z ∈ upperHalfPlaneSet) {L : Set ℂ} (hS : ∀ γ, moebius (ι x γ) z ∈ L → γ ∈ S)
    {g : E → ℂ → A} (hg : Function.support (g x) ⊆ L) :
    twistedSum m j S g x z = average (ι x) (fun γ => j γ x) (g x) z ∧
      twistedSum m (barFamily m j) S g x z =
        average (ι x) (barFactor (ι x) fun γ => j γ x) (g x) z := by
  rw [average_eq_sum hS hg, average_eq_sum hS hg]
  exact ⟨Finset.sum_congr rfl fun γ _ => by rw [h.eq_moebius x hx γ z hz],
    Finset.sum_congr rfl fun γ _ => by rw [h.eq_moebius x hx γ z hz, h.barFamily_eq hx γ hz]⟩

/-- The kernel of the error of the parametrix. -/
def errorKernel (m : Γ → E → ℂ → ℂ) (b : Γ → E → ℂ → A) (χ : E → ℂ → ℂ) (ψ : ℂ → ℂ) (S : Finset Γ)
    (x : E) (z ζ : ℂ) : A :=
  χ x z • ∑ γ ∈ S, poleKernel ψ (m γ x z) ζ • b γ x z

/-- **The error kernel is smooth in the family.** -/
theorem IsParametrix.contDiffAt_errorKernel (hp : IsParametrix R x₀ ι χ K ψ)
    (h : IsFactorFamily R x₀ ι m j) (S : Finset Γ) {z ζ : ℂ} (hz : z ∈ K) (hζ : ζ ∈ K) :
    ContDiffAt ℝ ∞ (fun p : E × ℂ × ℂ => errorKernel m (barFamily m j) χ ψ S p.1 p.2.1 p.2.2)
      (x₀, z, ζ) := by
  have h1 : ContDiffAt ℝ ∞ (fun p : E × ℂ × ℂ => (p.1, p.2.1)) (x₀, z, ζ) := by fun_prop
  have h2 : ContDiffAt ℝ ∞ (fun p : E × ℂ × ℂ => p.2.2) (x₀, z, ζ) := by fun_prop
  have hχ : ContDiffAt ℝ ∞ (fun p : E × ℂ × ℂ => χ p.1 p.2.1) (x₀, z, ζ) :=
    ContDiffAt.comp (g := Function.uncurry χ) (x₀, z, ζ) (hp.contDiffAt z) h1
  refine ContDiffAt.smul hχ (ContDiffAt.sum fun γ _ => ?_)
  have h3 : ContDiffAt ℝ ∞ (fun p : E × ℂ × ℂ => m γ p.1 p.2.1) (x₀, z, ζ) :=
    ContDiffAt.comp (g := Function.uncurry (m γ)) (x₀, z, ζ)
      (h.contDiffAt_moebius γ z (hp.subset hz)) h1
  have h4 : ContDiffAt ℝ ∞ (fun p : E × ℂ × ℂ => barFamily m j γ p.1 p.2.1) (x₀, z, ζ) :=
    ContDiffAt.comp (g := Function.uncurry (barFamily m j γ)) (x₀, z, ζ)
      (h.contDiffAt_barFamily γ (hp.subset hz)) h1
  have h5 : ContDiffAt ℝ ∞ (fun p : E × ℂ × ℂ => poleKernel ψ (m γ p.1 p.2.1) p.2.2) (x₀, z, ζ) :=
    (contDiffAt_poleKernel hp.contDiff (hp.eventuallyEq ζ hζ) (m γ x₀ z)).comp (x₀, z, ζ)
      (f := fun p : E × ℂ × ℂ => (m γ p.1 p.2.1, p.2.2)) (h3.prodMk h2)
  exact h5.smul h4

variable [CompactSpace K]

/-- The Cauchy transform of a function on `K` times the `∂̄`-derivative of the cut-off. -/
def poleIntegral (K : Set ℂ) [CompactSpace K] (ψ : ℂ → ℂ) (G : C(K, A)) (y : ℂ) : A :=
  integralMul (areaMeasure K) (onCompact K fun ζ => poleKernel ψ y ζ • (1 : A)) G

namespace IsParametrix

omit [CompactSpace K] in
/-- The kernel is continuous on `K`. -/
theorem continuousOn_poleKernel (hp : IsParametrix R x₀ ι χ K ψ) (y : ℂ) :
    ContinuousOn (poleKernel ψ y) K := fun ζ hζ =>
  ((contDiffAt_poleKernel hp.contDiff (hp.eventuallyEq ζ hζ) y).continuousAt.comp
    (f := fun ζ => (y, ζ)) (by fun_prop)).continuousWithinAt

/-- The value of the integral. -/
theorem poleIntegral_apply (hp : IsParametrix R x₀ ι χ K ψ) (G : C(K, A)) (y : ℂ) :
    poleIntegral K ψ G y = ∫ ζ, poleKernel ψ y ζ • G ζ ∂areaMeasure K := by
  have h1 : ContinuousOn (fun ζ => poleKernel ψ y ζ • (1 : A)) K :=
    (hp.continuousOn_poleKernel y).smul continuousOn_const
  rw [poleIntegral, integralMul_apply]
  exact integral_congr_ae (ae_of_all _ fun ζ => by
    beta_reduce; rw [onCompact_apply h1, smul_mul_assoc, one_mul])

/-- The integral is smooth in the family. -/
theorem contDiffAt_poleIntegral (hp : IsParametrix R x₀ ι χ K ψ) {G : E → C(K, A)}
    (hG : ContDiffAt ℝ ∞ G x₀) (y : ℂ) :
    ContDiffAt ℝ ∞ (Function.uncurry fun x => poleIntegral K ψ (G x)) (x₀, y) := by
  have h1 : ∀ ζ ∈ K, ContDiffAt ℝ ∞ (fun p : E × ℂ × ℂ => poleKernel ψ p.2.1 p.2.2 • (1 : A))
      (x₀, y, ζ) := fun ζ hζ => by
    have h2 : ContDiffAt ℝ ∞ (fun p : E × ℂ × ℂ => poleKernel ψ p.2.1 p.2.2) (x₀, y, ζ) :=
      ContDiffAt.comp (g := Function.uncurry (poleKernel ψ)) (x₀, y, ζ)
        (contDiffAt_poleKernel hp.contDiff (hp.eventuallyEq ζ hζ) y) contDiffAt_snd
    exact h2.smul contDiffAt_const
  have h3 : ContDiffAt ℝ ∞ (fun p : E × ℂ => G p.1) (x₀, y) :=
    ContDiffAt.comp (g := G) (x₀, y) hG contDiffAt_fst
  exact contDiffAt_clm_apply_complex (contDiffAt_integralMul (t := fun (_ : E) y ζ =>
    poleKernel ψ y ζ • (1 : A)) h1) h3

/-- The integral is smooth. -/
theorem contDiff_poleIntegral (hp : IsParametrix R x₀ ι χ K ψ) (G : C(K, A)) :
    ContDiff ℝ ∞ (poleIntegral K ψ G) := contDiff_iff_contDiffAt.2 fun y =>
  ContDiffAt.comp (g := Function.uncurry fun _ : E => poleIntegral K ψ G) (f := fun y => (x₀, y)) y
    (hp.contDiffAt_poleIntegral contDiffAt_const y) (by fun_prop)

/-- The integral vanishes off the support of the cut-off. -/
theorem poleIntegral_eq_zero (hp : IsParametrix R x₀ ι χ K ψ) (G : C(K, A)) {y : ℂ}
    (hy : y ∉ tsupport ψ) : poleIntegral K ψ G y = 0 := by
  have h1 : wirtingerBar ψ y = 0 := by
    rw [← dzbar_eq_wirtingerBar, (dz_of_notMem_tsupport hy).2]
  rw [hp.poleIntegral_apply]
  simp [poleKernel, h1]

/-- The integral has support in that of the cut-off. -/
theorem tsupport_poleIntegral (hp : IsParametrix R x₀ ι χ K ψ) (G : C(K, A)) :
    tsupport (poleIntegral K ψ G) ⊆ tsupport ψ :=
  closure_minimal (fun _ hy => by_contra fun hn => hy (hp.poleIntegral_eq_zero G hn))
    (isClosed_tsupport ψ)

/-- **The error operator**: the average of the integral, cut off. -/
theorem kernelOperator_errorKernel [CompleteSpace A] (hp : IsParametrix R x₀ ι χ K ψ)
    (h : IsFactorFamily R x₀ ι m j)
    (hS : ∀ᶠ x in 𝓝[R] x₀, ∀ z ∈ K, ∀ γ, moebius (ι x γ) z ∈ tsupport ψ → γ ∈ S) :
    ∀ᶠ x in 𝓝[R] x₀, ∀ (G : C(K, A)) (z : K),
      kernelOperator K (errorKernel m (barFamily m j) χ ψ S x) G z =
        χ x z • average (ι x) (barFactor (ι x) fun γ => j γ x) (poleIntegral K ψ G) z := by
  have hc := eventually_continuousOn (hp.isCompact.prod hp.isCompact) (q₀ := x₀)
    (f := fun x => Function.uncurry (errorKernel m (barFamily m j) χ ψ S x))
    fun q hq => hp.contDiffAt_errorKernel h S hq.1 hq.2
  filter_upwards [hS, self_mem_nhdsWithin, hc.filter_mono nhdsWithin_le_nhds] with x hx hxR hxc G z
  have hz := hp.subset z.2
  rw [kernelOperator_apply hxc, ← (h.twistedSum_eq hxR hz (hx z z.2) (g := fun _ =>
    poleIntegral K ψ G) fun y hy => by_contra fun hn => hy (hp.poleIntegral_eq_zero G hn)).2]
  have h1 : ∀ γ, Integrable (fun ζ : K => poleKernel ψ (m γ x z) ζ • G ζ) (areaMeasure K) :=
    fun γ => integrable_of_compactSpace _
      ⟨_, (hp.continuousOn_poleKernel (m γ x z)).domRestrict.smul G.continuous⟩
  have h2 : ∀ γ, Integrable (fun ζ : K => barFamily m j γ x z * (poleKernel ψ (m γ x z) ζ • G ζ))
      (areaMeasure K) := fun γ =>
    (ContinuousLinearMap.mul ℂ A (barFamily m j γ x z)).integrable_comp (h1 γ)
  calc ∫ ζ : K, errorKernel m (barFamily m j) χ ψ S x z ζ * G ζ ∂areaMeasure K
      = ∫ ζ : K, χ x z • ∑ γ ∈ S, barFamily m j γ x z * (poleKernel ψ (m γ x z) ζ • G ζ)
          ∂areaMeasure K := by
        refine integral_congr_ae (ae_of_all _ fun ζ => ?_)
        simp only [errorKernel, smul_mul_assoc, Finset.sum_mul, mul_smul_comm]
    _ = _ := by
        rw [integral_smul, integral_finsetSum _ fun γ _ => h2 γ]
        refine congrArg _ (Finset.sum_congr rfl fun γ _ => ?_)
        beta_reduce
        rw [hp.poleIntegral_apply]
        exact (ContinuousLinearMap.mul ℂ A (barFamily m j γ x z)).integral_comp_comm (h1 γ)

end IsParametrix

end FurtherTheory.Faithful

end
