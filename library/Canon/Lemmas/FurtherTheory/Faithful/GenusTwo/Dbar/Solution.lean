/-
The equation `∂̄ u = η` on the compact quotients of a family.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Dbar.Duality
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Dbar.FredholmFamily
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Dbar.Parametrix

/-!
# The equation `∂̄ u = η` in families

If at one parameter there is no holomorphic form of the dual factor but zero, then near this
parameter every automorphic form is `∂̄` of an automorphic function, the average of a function with
compact support that depends smoothly on the parameters.  In general it is so up to a combination of
given forms, if these detect the holomorphic forms of the dual factor.

## Main results

* `FurtherTheory.Faithful.IsFactorFamily.exists_solutionOperator`
-/

open Complex Set Filter Topology MeasureTheory LowDimensionalTopology.TwistedHodge
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open StableMappingClass.Moduli
open scoped ContDiff ComplexConjugate Manifold MatrixGroups Real

noncomputable section

namespace FurtherTheory.Faithful

variable {Γ : Type*} [Group Γ] {E A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedRing A] [NormedAlgebra ℂ A] {R : Set E} {x₀ : E} {ι : E → Γ →* SL(2, ℝ)}
  {m : Γ → E → ℂ → ℂ} {j : Γ → E → ℂ → A} {χ : E → ℂ → ℂ} {K : Set ℂ} {ψ : ℂ → ℂ} {S : Finset Γ}

/-- `∂̄` of a smooth function is smooth. -/
theorem contDiff_dzbar {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {v : ℂ → V}
    (hv : ContDiff ℝ ∞ v) : ContDiff ℝ ∞ (dzbar v) := by
  have h1 : ContDiff ℝ ∞ (fderiv ℝ v) := hv.fderiv_right le_rfl
  exact contDiff_const.smul ((h1.clm_apply contDiff_const).add
    (contDiff_const.smul (h1.clm_apply contDiff_const)))

variable [CompactSpace K]

/-- The columns of an integral operator. -/
def kernelColumn (K : Set ℂ) [CompactSpace K] (t : ℂ → ℂ → A) (ζ : ℂ) : A →L[ℂ] C(K, A) :=
  flipOperator (onCompact K fun z => ContinuousLinearMap.mul ℂ A (t z ζ))

/-- The columns of a smooth kernel depend smoothly on the point. -/
theorem contDiffAt_kernelColumn {t : ℂ → ℂ → A} {ζ : ℂ}
    (ht : ∀ z ∈ K, ContDiffAt ℝ ∞ (Function.uncurry t) (z, ζ)) :
    ContDiffAt ℝ ∞ (kernelColumn K t) ζ := by
  refine contDiffAt_flipOperator (f := fun ζ z => ContinuousLinearMap.mul ℂ A (t z ζ))
    fun z hz => ?_
  have h1 : ContDiffAt ℝ ∞ (fun p : ℂ × ℂ => t p.2 p.1) (ζ, z) :=
    ContDiffAt.comp (g := Function.uncurry t) (ζ, z) (ht z hz)
      (contDiffAt_snd.prodMk contDiffAt_fst)
  exact ((ContinuousLinearMap.mul ℂ A).restrictScalars ℝ).contDiff.contDiffAt.comp (ζ, z) h1

/-- The integral operator as an integral of its columns. -/
theorem kernelOperator_eq_integral [CompleteSpace A] {t : ℂ → ℂ → A}
    (ht : ∀ z ∈ K, ∀ ζ ∈ K, ContDiffAt ℝ ∞ (Function.uncurry t) (z, ζ)) (G : C(K, A)) :
    Integrable (fun ζ : K => kernelColumn K t ζ (G ζ)) (areaMeasure K) ∧
      kernelOperator K t G = ∫ ζ, kernelColumn K t ζ (G ζ) ∂areaMeasure K := by
  have hc : Continuous fun ζ : K => kernelColumn K t ζ (G ζ) := by
    refine Continuous.clm_apply (continuous_iff_continuousAt.2 fun ζ => ?_) G.continuous
    exact (contDiffAt_kernelColumn fun z hz => ht z hz ζ ζ.2).continuousAt.comp
      continuous_subtype_val.continuousAt
  have hi : Integrable (fun ζ : K => kernelColumn K t ζ (G ζ)) (areaMeasure K) :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine ⟨hi, ContinuousMap.ext fun z => ?_⟩
  have ht' : ContinuousOn (Function.uncurry t) (K ×ˢ K) := fun p hp =>
    (ht p.1 hp.1 p.2 hp.2).continuousAt.continuousWithinAt
  rw [kernelOperator_apply ht']
  refine Eq.trans ?_ ((ContinuousMap.evalCLM ℂ z).integral_comp_comm hi)
  refine integral_congr_ae (ae_of_all _ fun ζ => ?_)
  have h1 : ContinuousOn (fun z => ContinuousLinearMap.mul ℂ A (t z ζ)) K :=
    (ContinuousLinearMap.mul ℂ A).continuous.comp_continuousOn (ht'.comp
      (f := fun z => (z, (ζ : ℂ))) (by fun_prop) fun z hz => ⟨hz, ζ.2⟩)
  simp [kernelColumn, onCompact_apply h1]

/-- `∂̄` of a test function is a test function. -/
theorem IsTestFunction.dzbar {v : ℂ → A} (hv : IsTestFunction v) : IsTestFunction (dzbar v) :=
  have hs : tsupport (LowDimensionalTopology.TwistedHodge.dzbar v) ⊆ tsupport v :=
    closure_minimal (fun _ hz => by_contra fun hn => hz (dz_of_notMem_tsupport hn).2)
      (isClosed_tsupport v)
  ⟨contDiff_dzbar hv.contDiff, hv.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) hs,
    hs.trans hv.tsupport_subset⟩

/-- **Duality.**  No functional vanishes on the range of `1` plus the error operator, on `∂̄` of the
averages of test functions and on averages that detect the holomorphic forms of the dual factor. -/
theorem IsParametrix.functional_eq_zero [CompleteSpace A] (hp : IsParametrix R x₀ ι χ K ψ)
    (h : IsFactorFamily R x₀ ι m j)
    (hS : ∀ᶠ x in 𝓝[R] x₀, ∀ z ∈ K, ∀ γ, moebius (ι x γ) z ∈ tsupport ψ → γ ∈ S) {κ : Type*}
    {ε : κ → ℂ → A} (hε : ∀ k, IsTestFunction (ε k))
    (hdual : ∀ φ, IsDualForm (ι x₀) (fun γ => j γ x₀) φ →
      (∀ k, ∫ z in upperHalfPlaneSet, φ z (ε k z) = 0) → ∀ z ∈ upperHalfPlaneSet, φ z = 0)
    (l : C(K, A) →L[ℂ] ℂ)
    (h1 : ∀ G, l (G + kernelOperator K (errorKernel m (barFamily m j) χ ψ S x₀) G) = 0)
    (h2 : ∀ v, IsTestFunction v → l (onCompact K fun z => χ x₀ z •
      average (ι x₀) (barFactor (ι x₀) fun γ => j γ x₀) (dzbar v) z) = 0)
    (h2' : ∀ k, l (onCompact K fun z => χ x₀ z •
      average (ι x₀) (barFactor (ι x₀) fun γ => j γ x₀) (ε k) z) = 0) : l = 0 := by
  set t := errorKernel m (barFamily m j) χ ψ S x₀ with ht
  set av := average (ι x₀) (barFactor (ι x₀) fun γ => j γ x₀) with hav
  have hts : ∀ z ∈ K, ∀ ζ ∈ K, ContDiffAt ℝ ∞ (Function.uncurry t) (z, ζ) := fun z hz ζ hζ =>
    ContDiffAt.comp (g := fun p : E × ℂ × ℂ => errorKernel m (barFamily m j) χ ψ S p.1 p.2.1 p.2.2)
      (f := fun q : ℂ × ℂ => (x₀, q)) (z, ζ) (hp.contDiffAt_errorKernel h S hz hζ) (by fun_prop)
  -- the density of the functional
  let d : ℂ → A →L[ℂ] ℂ := fun ζ => χ x₀ ζ • l.comp (kernelColumn K t ζ)
  have hd0 : ∀ ζ ∉ K, d ζ = 0 := fun ζ hζ => by
    simp only [d, hp.eq_zero x₀ ζ hζ]
    exact zero_smul ℂ (l.comp (kernelColumn K t ζ))
  have hχ : Continuous (χ x₀) := continuous_iff_continuousAt.2 fun ζ =>
    ContinuousAt.comp (g := Function.uncurry χ) (f := fun ζ => (x₀, ζ)) (x := ζ)
      (hp.contDiffAt ζ).continuousAt (by fun_prop)
  have hav' : ∀ g, IsTestFunction g → ContinuousOn (av g) upperHalfPlaneSet := fun g hg =>
    (contDiffOn_average h.isProperCocompact hg.hasCompactSupport hg.tsupport_subset
      (subset_tsupport g) (fun γ => (contDiffOn_barFactor (j := fun γ => j γ x₀)
        (h.differentiableOn x₀ h.mem γ)).2) hg.contDiff).continuousOn
  have hdc : Continuous d := continuous_iff_continuousAt.2 fun ζ => by
    by_cases hζ : ζ ∈ K
    · have e2 : ContinuousAt (kernelColumn K t) ζ :=
        (contDiffAt_kernelColumn fun z hz => hts z hz ζ hζ).continuousAt
      exact hχ.continuousAt.smul
        ((ContinuousLinearMap.compL ℂ A C(K, A) ℂ l).continuous.continuousAt.comp e2)
    · refine (continuousAt_const (y := (0 : A →L[ℂ] ℂ))).congr ?_
      filter_upwards [hp.isCompact.isClosed.isOpen_compl.mem_nhds hζ] with w hw
      exact (hd0 w hw).symm
  have hdl : ∀ g : ℂ → A, ContinuousOn (av g) upperHalfPlaneSet →
      l (onCompact K fun z => χ x₀ z • av g z) = -∫ z in upperHalfPlaneSet, d z (av g z) := by
    intro g hg
    have hG : ContinuousOn (fun z => χ x₀ z • av g z) K := hχ.continuousOn.smul (hg.mono hp.subset)
    set G := onCompact K fun z => χ x₀ z • av g z with hGdef
    obtain ⟨hi, hT⟩ := kernelOperator_eq_integral hts G
    have e1 := h1 G
    rw [map_add, hT, ← l.integral_comp_comm hi] at e1
    rw [eq_neg_of_add_eq_zero_left e1, neg_inj,
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero isOpen_upperHalfPlaneSet.measurableSet
        hp.subset fun z hz => by rw [hd0 z hz.2, zero_apply],
      ← integral_subtype_comap hp.isCompact.measurableSet]
    refine integral_congr_ae (ae_of_all _ fun ζ => ?_)
    simp only [d, hGdef, onCompact_apply hG, map_smul]
    rfl
  have h3 : ∀ g, IsTestFunction g → l (onCompact K fun z => χ x₀ z • av g z) = 0 := by
    intro g hg
    rw [hdl g (hav' g hg), neg_eq_zero]
    exact integral_average_eq_zero (h.isFactor x₀ h.mem) (h.differentiableOn x₀ h.mem)
      h.isProperCocompact hdual hp.isCompact hp.subset
      (fun z hz => by_contra fun hn => hz (hd0 z hn)) hdc
      (fun v hv => by rw [← neg_eq_zero, ← hdl (dzbar v) (hav' _ hv.dzbar), h2 v hv]) hε
      (fun k => by rw [← neg_eq_zero, ← hdl (ε k) (hav' _ (hε k)), h2' k]) hg.hasCompactSupport
      hg.tsupport_subset (subset_tsupport g) hg.contDiff.continuous
  ext G
  have hs := hp.tsupport_poleIntegral (A := A) G
  have hP : IsTestFunction (poleIntegral K ψ G) := ⟨hp.contDiff_poleIntegral G,
    hp.hasCompactSupport.of_isClosed_subset (isClosed_tsupport _) hs, hs.trans hp.tsupport_subset⟩
  have h4 := h1 G
  have h5 : kernelOperator K t G = onCompact K fun z => χ x₀ z • av (poleIntegral K ψ G) z := by
    ext z
    rw [ht, (hp.kernelOperator_errorKernel h hS).self_of_nhdsWithin h.mem G z, onCompact_apply]
    exact hχ.continuousOn.smul ((hav' _ hP).mono hp.subset)
  rw [map_add, h5, h3 _ hP, add_zero] at h4
  exact h4

omit [CompactSpace K] in
/-- A product of a cut-off with support in `K` and a function smooth on the half-plane is smooth. -/
theorem contDiff_smul_of_eq_zero {χ : ℂ → ℂ} (hK : IsCompact K) (hKU : K ⊆ upperHalfPlaneSet)
    (hχ : ContDiff ℝ ∞ χ) (hχ0 : ∀ z ∉ K, χ z = 0) {H : ℂ → A}
    (hH : ContDiffOn ℝ ∞ H upperHalfPlaneSet) : ContDiff ℝ ∞ fun z => χ z • H z :=
  contDiff_iff_contDiffAt.2 fun z => by
    by_cases hz : z ∈ K
    · exact hχ.contDiffAt.smul (hH.contDiffAt (isOpen_upperHalfPlaneSet.mem_nhds (hKU hz)))
    · refine (contDiffAt_const (c := 0)).congr_of_eventuallyEq ?_
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hz] with w hw
      rw [hχ0 w hw, zero_smul]

/-- **The solution** from a solution of the equation on `K`. -/
theorem IsParametrix.average_dzbar_eq [CompleteSpace A] {ι : Γ →* SL(2, ℝ)} {j : Γ → ℂ → A}
    {ι' : E → Γ →* SL(2, ℝ)} {χ' : E → ℂ → ℂ} (hp : IsParametrix R x₀ ι' χ' K ψ)
    (hj : IsFactor ι j) (hjh : ∀ γ, DifferentiableOn ℂ (j γ) upperHalfPlaneSet)
    (h : IsProperCocompact ι) {χ : ℂ → ℂ} (hχ : ContDiff ℝ ∞ χ) (hχ0 : ∀ z ∉ K, χ z = 0)
    (hχ1 : ∀ z ∈ upperHalfPlaneSet, ∑ᶠ γ, χ (moebius (ι γ) z) = 1) {η : ℂ → A}
    (hη : ContDiffOn ℝ ∞ η upperHalfPlaneSet) (hηa : IsAutomorphic ι (barFactor ι j) η)
    {v r : ℂ → A} (hv : ContDiff ℝ ∞ v) (hr : ContDiff ℝ ∞ r) {L : Set ℂ} (hL : IsCompact L)
    (hLU : L ⊆ upperHalfPlaneSet) (hψL : tsupport ψ ⊆ L) (hvL : tsupport v ⊆ L)
    (hrL : Function.support r ⊆ L) {G : C(K, A)} {w : ℂ → A}
    (hw : w = fun y => poleIntegral K ψ G y + (dzbar v y + r y))
    (hG : ∀ z : K, G z = χ z • (η z - average ι (barFactor ι j) w z)) {V : ℂ → A}
    (hV : V = fun y => ψ y • cauchyTransform (fun z =>
      χ z • (η z - average ι (barFactor ι j) w z)) y + v y) :
    ContDiff ℝ ∞ V ∧ ∀ z ∈ upperHalfPlaneSet,
      average ι (barFactor ι j) (fun y => dzbar V y + r y) z = η z := by
  set H : ℂ → A := fun z => η z - average ι (barFactor ι j) w z with hH
  set g : ℂ → A := fun z => χ z • H z with hg
  have hws : ContDiff ℝ ∞ w :=
    hw ▸ (hp.contDiff_poleIntegral G).add ((contDiff_dzbar hv).add hr)
  have hwL : Function.support w ⊆ L := fun y hy => by_contra fun hn => hy (by
    rw [hw]
    simp only [hp.poleIntegral_eq_zero G fun hm => hn (hψL hm),
      (dz_of_notMem_tsupport fun hm => hn (hvL hm)).2, Function.notMem_support.1 fun hm =>
        hn (hrL hm), add_zero])
  have hHs : ContDiffOn ℝ ∞ H upperHalfPlaneSet :=
    hη.sub (contDiffOn_average h hL hLU hwL (fun γ => (contDiffOn_barFactor (hjh γ)).2) hws)
  have hgs : ContDiff ℝ ∞ g := contDiff_smul_of_eq_zero hp.isCompact hp.subset hχ hχ0 hHs
  have hg0 : ∀ z ∉ K, g z = 0 := fun z hz => by simp only [hg, hχ0 z hz, zero_smul]
  have hgc : HasCompactSupport g := HasCompactSupport.intro hp.isCompact hg0
  have hC := contDiff_cauchyTransform hgs hgc
  have hVs : ContDiff ℝ ∞ V := hV ▸ (hp.contDiff.smul hC).add hv
  refine ⟨hVs, fun z hz => ?_⟩
  have hψ1 : ∀ y, ψ y • g y = g y := fun y => by
    by_cases hy : y ∈ K
    · rw [(hp.eventuallyEq y hy).self_of_nhds, one_smul]
    · rw [hg0 y hy, smul_zero]
  have hd : (fun y => dzbar V y + r y) = fun y => w y + g y := funext fun y => by
    have e1 : DifferentiableAt ℝ (cauchyTransform g) y := hC.differentiable (by simp) y
    have e2 : DifferentiableAt ℝ ψ y := hp.contDiff.differentiable (by simp) y
    have e3 : dzbar ψ y • cauchyTransform g y = poleIntegral K ψ G y := by
      rw [hp.poleIntegral_apply, integral_congr_ae (ae_of_all _ fun ζ : K => congrArg _ (hG ζ)),
        integral_subtype_comap hp.isCompact.measurableSet fun ζ => poleKernel ψ y ζ • g ζ,
        setIntegral_eq_integral_of_forall_compl_eq_zero fun ζ hζ => by rw [hg0 ζ hζ, smul_zero],
        cauchyTransform_eq, ← integral_smul, dzbar_eq_wirtingerBar]
      simp only [poleKernel, smul_smul]
    have e4 : w y = poleIntegral K ψ G y + (dzbar v y + r y) := congrFun hw y
    have e5 : dzbar V y = dzbar (fun y => ψ y • cauchyTransform g y) y + dzbar v y :=
      (congrArg (fun f => dzbar f y) hV).trans (dz_add (f := fun y => ψ y • cauchyTransform g y)
        (e2.smul e1) (hv.differentiable (by simp) y)).2
    rw [e5, dzbar_smul e2 e1, dzbar_cauchyTransform hgs hgc, hψ1, e3, e4]
    abel
  have hHa : IsAutomorphic ι (barFactor ι j) H := fun γ z hz => by
    rw [hH]
    beta_reduce
    rw [mul_sub, hηa γ z hz, hj.barFactor.isAutomorphic_average h hL hLU hwL γ z hz]
  rw [hd, average_add h hL hLU hwL ?_ hz, hg, hHa.average_smul hz (hχ1 z hz)]
  · simp [hH]
  · exact fun y hy => hψL (subset_tsupport ψ (by
      have hyK : y ∈ K := by_contra fun hn => hy (hg0 y hn)
      rw [Function.mem_support, (hp.eventuallyEq y hyK).self_of_nhds]
      exact one_ne_zero))

/-- An operator that solves the equation `∂̄ u = η` for the parameters near `x₀`, up to a
combination of the functions `ε k`: the solution is the average of `V x η`, which has support in `L`
and depends only on the form on `L`, smoothly in the family. -/
structure IsSolutionOperator {κ : Type*} [Fintype κ] (R : Set E) (x₀ : E) (ι : E → Γ →* SL(2, ℝ))
    (j : Γ → E → ℂ → A) (ε : κ → ℂ → A) (V : E → (ℂ → A) → ℂ → A) (c : E → (ℂ → A) → κ → ℂ)
    (L : Set ℂ) : Prop where
  isCompact : IsCompact L
  subset : L ⊆ upperHalfPlaneSet
  eq_zero : ∀ x η, ∀ y ∉ L, V x η y = 0
  map_zero : ∀ x, V x 0 = 0 ∧ c x 0 = 0
  congr : ∀ x η η', EqOn η η' L → V x η = V x η' ∧ c x η = c x η'
  contDiffAt : ∀ η : E → ℂ → A, (∀ z ∈ L, ContDiffAt ℝ ∞ (Function.uncurry η) (x₀, z)) →
    (∀ y, ContDiffAt ℝ ∞ (Function.uncurry fun x => V x (η x)) (x₀, y)) ∧
      ∀ k, ContDiffAt ℝ ∞ (fun x => c x (η x) k) x₀
  eventually : ∀ᶠ x in 𝓝[R] x₀, ∀ η, ContDiffOn ℝ ∞ η upperHalfPlaneSet →
    IsAutomorphic (ι x) (barFactor (ι x) fun γ => j γ x) η → ContDiff ℝ ∞ (V x η) ∧
      ∀ z ∈ upperHalfPlaneSet, average (ι x) (barFactor (ι x) fun γ => j γ x)
        (fun y => dzbar (V x η) y + ∑ k, c x η k • ε k y) z = η z

omit [CompactSpace K] in
/-- **The equation `∂̄ u = η` in families.**  Let a holomorphic form of the dual factor at `x₀` be
zero as soon as its integrals against the functions `ε k` are.  Then near `x₀` every automorphic
form is `∂̄` of an automorphic function up to a combination of the averages of the `ε k`. -/
theorem IsFactorFamily.exists_solutionOperator [CompleteSpace A] [ProperSpace A]
    (h : IsFactorFamily R x₀ ι m j) {κ : Type*} [Fintype κ] {ε : κ → ℂ → A}
    (hε : ∀ k, IsTestFunction (ε k)) (hdual : ∀ φ, IsDualForm (ι x₀) (fun γ => j γ x₀) φ →
      (∀ k, ∫ z in upperHalfPlaneSet, φ z (ε k z) = 0) → ∀ z ∈ upperHalfPlaneSet, φ z = 0) :
    ∃ V c L, IsSolutionOperator R x₀ ι j ε V c L := by
  classical
  obtain ⟨χ, K, ψ, hp⟩ := h.exists_isParametrix
  have : CompactSpace K := isCompact_iff_compactSpace.1 hp.isCompact
  obtain ⟨S, hS⟩ := h.exists_finset hp.isCompact hp.subset hp.hasCompactSupport hp.tsupport_subset
  let T : E → C(K, A) →L[ℂ] C(K, A) := fun x =>
    kernelOperator K (errorKernel m (barFamily m j) χ ψ S x)
  have hT : ContDiffAt ℝ ∞ T x₀ :=
    contDiffAt_kernelOperator fun z hz ζ hζ => hp.contDiffAt_errorKernel h S hz hζ
  -- the test functions with combinations of the given ones
  let I := {v : ℂ → A // IsTestFunction v} × (κ → ℂ)
  let r : (κ → ℂ) → ℂ → A := fun a y => ∑ k, a k • ε k y
  let f : I → ℂ → A := fun i y => dzbar i.1.1 y + r i.2 y
  let M : I → Set ℂ := fun i => tsupport i.1.1 ∪ ⋃ k, tsupport (ε k)
  have hM : ∀ i, IsCompact (M i) := fun i =>
    i.1.2.hasCompactSupport.isCompact.union (isCompact_iUnion fun k => (hε k).hasCompactSupport)
  have hMU : ∀ i, M i ⊆ upperHalfPlaneSet := fun i =>
    union_subset i.1.2.tsupport_subset (iUnion_subset fun k => (hε k).tsupport_subset)
  have hM0 : ∀ i : I, ∀ y ∉ M i, i.1.1 y = 0 ∧ dzbar i.1.1 y = 0 ∧ ∀ k, ε k y = 0 :=
    fun i y hy => ⟨image_eq_zero_of_notMem_tsupport fun hm => hy (Or.inl hm),
      (dz_of_notMem_tsupport fun hm => hy (Or.inl hm)).2, fun k =>
        image_eq_zero_of_notMem_tsupport fun hm => hy (Or.inr (mem_iUnion.2 ⟨k, hm⟩))⟩
  have hr0 : ∀ i : I, ∀ a, ∀ y ∉ M i, r a y = 0 := fun i a y hy =>
    Finset.sum_eq_zero fun k _ => by rw [(hM0 i y hy).2.2 k, smul_zero]
  have hrs : ∀ a, ContDiff ℝ ∞ (r a) := fun a =>
    ContDiff.sum fun k _ => (hε k).contDiff.const_smul (a k)
  have hfs : ∀ i, ContDiff ℝ ∞ (f i) := fun i => (contDiff_dzbar i.1.2.contDiff).add (hrs i.2)
  have hfM : ∀ i, Function.support (f i) ⊆ M i := fun i y hy => by_contra fun hn => hy (by
    simp only [f, (hM0 i y hn).2.1, hr0 i _ y hn, add_zero])
  choose Sv hSv using fun i : I => h.exists_finset hp.isCompact hp.subset (hM i) (hMU i)
  let e : I → E → C(K, A) := fun i x => onCompact K fun z =>
    χ x z • twistedSum m (barFamily m j) (Sv i) (fun _ => f i) x z
  have hdv : ∀ i : I, ∀ y, ContDiffAt ℝ ∞ (Function.uncurry fun _ : E => f i) (x₀, y) :=
    fun i y => (hfs i).contDiffAt.comp (x₀, y) contDiffAt_snd
  have heK : ∀ i : I, ∀ z ∈ K, ContDiffAt ℝ ∞ (Function.uncurry fun x z =>
      χ x z • twistedSum m (barFamily m j) (Sv i) (fun _ => f i) x z) (x₀, z) :=
    fun i z hz => (hp.contDiffAt z).smul (h.contDiffAt_twistedSum (hp.subset hz)
      (fun γ => h.contDiffAt_barFamily γ (hp.subset hz)) (hdv i) _)
  have he : ∀ i, ContDiffAt ℝ ∞ (e i) x₀ := fun i => contDiffAt_onCompact (heK i)
  have hd : ∀ l : C(K, A) →L[ℂ] ℂ, (∀ g, l (g + T x₀ g) = 0) → (∀ i, l (e i x₀) = 0) → l = 0 := by
    intro l h1 h2
    have h3 : ∀ i, l (onCompact K fun z => χ x₀ z •
        average (ι x₀) (barFactor (ι x₀) fun γ => j γ x₀) (f i) z) = 0 := fun i => by
      refine (congrArg l (onCompact_congr fun z hz => ?_)).trans (h2 i)
      rw [(h.twistedSum_eq h.mem (hp.subset hz) ((hSv i).self_of_nhdsWithin h.mem z hz)
        (g := fun _ => f i) (hfM i)).2]
    have h0 : IsTestFunction (0 : ℂ → A) :=
      ⟨contDiff_const, HasCompactSupport.zero, by simp [tsupport]⟩
    refine hp.functional_eq_zero h hS hε hdual l h1 (fun v hv => ?_) fun k => ?_
    · rw [← h3 (⟨v, hv⟩, 0)]
      simp [f, r]
    · rw [← h3 (⟨0, h0⟩, Pi.single k 1)]
      have : f (⟨0, h0⟩, Pi.single k 1) = ε k := funext fun y => by
        simp [f, r, Pi.single_apply, dzbar]
      rw [this]
  obtain ⟨s, Q, c, hQ, hc, hsol⟩ :=
    exists_solution_family hT he (isCompactOperator_kernelOperator _) hd
  -- the solution
  let S' := S ∪ s.biUnion Sv
  let a : E → (ℂ → A) → C(K, A) := fun x η => onCompact K fun z => χ x z • η z
  let v₀ : E → (ℂ → A) → ℂ → A := fun x η y => ∑ i ∈ s, c i x (a x η) • i.1.1 y
  let c₀ : E → (ℂ → A) → κ → ℂ := fun x η k => ∑ i ∈ s, c i x (a x η) * i.2 k
  let w : E → (ℂ → A) → ℂ → A := fun x η y =>
    poleIntegral K ψ (Q x (a x η)) y + ∑ i ∈ s, c i x (a x η) • f i y
  let g : E → (ℂ → A) → ℂ → A := fun x η z =>
    χ x z • (η z - twistedSum m (barFamily m j) S' (fun x => w x η) x z)
  set L := tsupport ψ ∪ ⋃ i ∈ s, M i with hL
  have hψL : tsupport ψ ⊆ L := subset_union_left
  have hLc : IsCompact L :=
    hp.hasCompactSupport.isCompact.union (s.isCompact_biUnion fun i _ => hM i)
  have hLU : L ⊆ upperHalfPlaneSet :=
    union_subset hp.tsupport_subset (iUnion₂_subset fun i _ => hMU i)
  have hKL : K ⊆ L := fun z hz => hψL (subset_tsupport ψ (by
    rw [Function.mem_support, (hp.eventuallyEq z hz).self_of_nhds]
    exact one_ne_zero))
  have hvL : ∀ i ∈ s, M i ⊆ L := fun i hi =>
    (subset_biUnion_of_mem (u := M) hi).trans subset_union_right
  have hv0 : ∀ y ∉ L, ∀ i ∈ s, i.1.1 y = 0 ∧ f i y = 0 ∧ ∀ a, r a y = 0 := fun y hy i hi =>
    have hn := fun hm => hy (hvL i hi hm)
    ⟨(hM0 i y hn).1, by_contra fun h0 => hn (hfM i h0), fun a => hr0 i a y hn⟩
  have hrc : ∀ x η y, r (c₀ x η) y = ∑ i ∈ s, c i x (a x η) • r i.2 y := fun x η y => by
    simp only [r, c₀, Finset.sum_smul, Finset.smul_sum, mul_smul]
    exact Finset.sum_comm
  refine ⟨fun x η y => ψ y • cauchyTransform (g x η) y + v₀ x η y, c₀, L, hLc, hLU,
    fun x η y hy => ?_, fun x => ?_, fun x η η' hη => ?_,
    fun η hη => ⟨fun y => ?_, fun k => ?_⟩, ?_⟩
  · have h1 : ψ y = 0 := image_eq_zero_of_notMem_tsupport fun hm => hy (hψL hm)
    simp only [h1, zero_smul, zero_add, v₀]
    exact Finset.sum_eq_zero fun i hi => by rw [(hv0 y hy i hi).1, smul_zero]
  · have ha : a x 0 = 0 := ContinuousMap.ext fun z => by
      have h1 : (fun z => χ x z • (0 : ℂ → A) z) = fun _ => 0 := funext fun z => smul_zero _
      simp only [a, h1]
      exact onCompact_apply continuousOn_const z
    have hw0 : w x 0 = 0 := funext fun y => by
      simp [w, ha, hp.poleIntegral_apply]
    have hg0 : g x 0 = 0 := funext fun y => by
      simp [g, twistedSum, hw0]
    exact ⟨funext fun y => by simp [hg0, v₀, ha, cauchyTransform_eq],
      funext fun k => by simp [c₀, ha]⟩
  · have ha : a x η = a x η' := onCompact_congr fun z hz => by rw [hη (hKL hz)]
    have hg : g x η = g x η' := funext fun z => by
      by_cases hz : z ∈ K
      · simp only [g, twistedSum, w, ha, hη (hKL hz)]
      · simp only [g, hp.eq_zero x z hz, zero_smul]
    simp only [v₀, c₀, ha, hg, and_self]
  · have ha : ContDiffAt ℝ ∞ (fun x => a x (η x)) x₀ :=
      contDiffAt_onCompact (f := fun x z => χ x z • η x z) fun z hz =>
        (hp.contDiffAt z).smul (hη z (hKL hz))
    have hQa := contDiffAt_clm_apply_complex hQ ha
    have hca : ∀ i y, ContDiffAt ℝ ∞ (fun p : E × ℂ => c i p.1 (a p.1 (η p.1))) (x₀, y) :=
      fun i y => ContDiffAt.comp (g := fun x => c i x (a x (η x))) (x₀, y)
        (contDiffAt_clm_apply_complex (hc i) ha) contDiffAt_fst
    have hw : ∀ y, ContDiffAt ℝ ∞ (Function.uncurry fun x => w x (η x)) (x₀, y) := fun y =>
      (hp.contDiffAt_poleIntegral hQa y).add (ContDiffAt.sum fun i _ => (hca i y).smul (hdv i y))
    have hg : ∀ z ∈ K, ContDiffAt ℝ ∞ (Function.uncurry fun x => g x (η x)) (x₀, z) :=
      fun z hz => (hp.contDiffAt z).smul ((hη z (hKL hz)).sub
        (h.contDiffAt_twistedSum (hp.subset hz) (fun γ => h.contDiffAt_barFamily γ (hp.subset hz))
          hw S'))
    have hC := contDiffAt_cauchyTransform hp.isCompact (g := fun x => g x (η x))
      (fun x z hz => by simp only [g, hp.eq_zero x z hz, zero_smul]) hg y
    have hψ : ContDiffAt ℝ ∞ (fun p : E × ℂ => ψ p.2) (x₀, y) :=
      hp.contDiff.contDiffAt.comp (x₀, y) contDiffAt_snd
    exact (hψ.smul hC).add (ContDiffAt.sum fun i _ => (hca i y).smul
      (i.1.2.contDiff.contDiffAt.comp (x₀, y) contDiffAt_snd))
  · have ha : ContDiffAt ℝ ∞ (fun x => a x (η x)) x₀ :=
      contDiffAt_onCompact (f := fun x z => χ x z • η x z) fun z hz =>
        (hp.contDiffAt z).smul (hη z (hKL hz))
    exact ContDiffAt.sum fun i _ => (contDiffAt_clm_apply_complex (hc i) ha).mul contDiffAt_const
  · obtain ⟨N, -, -, hN⟩ := h.exists_isCompact
    have hcont : ∀ᶠ x in 𝓝 x₀, ∀ i ∈ s, ContinuousOn (fun z =>
        χ x z • twistedSum m (barFamily m j) (Sv i) (fun _ => f i) x z) K :=
      (Filter.eventually_all_finset s).2 fun i _ => eventually_continuousOn hp.isCompact (heK i)
    filter_upwards [hsol.filter_mono nhdsWithin_le_nhds, hp.kernelOperator_errorKernel h hS, hS,
      (Filter.eventually_all_finset s).2 fun i _ => hSv i, hp.eventually, hN, self_mem_nhdsWithin,
      hcont.filter_mono nhdsWithin_le_nhds] with x hx hxT hxS hxv hxχ hxM hxR hxc η hη hηa
    set b := barFactor (ι x) fun γ => j γ x with hb
    have hLS : ∀ z ∈ K, ∀ γ, moebius (ι x γ) z ∈ L → γ ∈ S' := fun z hz γ hγ => by
      rcases hγ with hγ | hγ
      · exact Finset.mem_union_left _ (hxS z hz γ hγ)
      · obtain ⟨i, hi, hγ⟩ := mem_iUnion₂.1 hγ
        exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i, hi, hxv i hi z hz γ hγ⟩)
    have hpole : Function.support (poleIntegral K ψ (Q x (a x η))) ⊆ L :=
      (subset_tsupport _).trans ((hp.tsupport_poleIntegral _).trans hψL)
    have hwL : Function.support (w x η) ⊆ L := fun y hy => by_contra fun hn => hy (by
      simp only [w, Function.notMem_support.1 fun hm => hn (hpole hm), zero_add]
      exact Finset.sum_eq_zero fun i hi => by rw [(hv0 y hn i hi).2.1, smul_zero])
    have hav : ∀ z ∈ K, average (ι x) b (w x η) z =
        average (ι x) b (poleIntegral K ψ (Q x (a x η))) z +
        ∑ i ∈ s, c i x (a x η) • average (ι x) b (f i) z := fun z hz => by
      have e1 : ∀ i ∈ s, c i x (a x η) • average (ι x) b (f i) z =
          ∑ γ ∈ S', b γ z * c i x (a x η) • f i (moebius (ι x γ) z) := fun i hi => by
        rw [average_eq_sum (hLS z hz) ((hfM i).trans (hvL i hi)), Finset.smul_sum]
        exact Finset.sum_congr rfl fun γ _ => (mul_smul_comm _ _ _).symm
      rw [average_eq_sum (hLS z hz) hwL, average_eq_sum (hLS z hz) hpole, Finset.sum_congr rfl e1,
        Finset.sum_comm, ← Finset.sum_add_distrib]
      simp only [w, mul_add, Finset.mul_sum]
    have htw : ∀ z ∈ K, twistedSum m (barFamily m j) S' (fun x => w x η) x z =
        average (ι x) b (w x η) z := fun z hz =>
      (h.twistedSum_eq hxR (hp.subset hz) (hLS z hz) (g := fun x => w x η) hwL).2
    refine hp.average_dzbar_eq (h.isFactor x hxR) (h.differentiableOn x hxR) hxM.1 hxχ.1
      (hp.eq_zero x) hxχ.2 hη hηa (v := v₀ x η) (r := r (c₀ x η)) ?_ (hrs _) hLc hLU hψL ?_ ?_
      (G := Q x (a x η)) (w := w x η) ?_ ?_ ?_
    · exact ContDiff.sum fun i _ => i.1.2.contDiff.const_smul _
    · refine closure_minimal (fun y hy => by_contra fun hn => hy ?_) hLc.isClosed
      exact Finset.sum_eq_zero fun i hi => by rw [(hv0 y hn i hi).1, smul_zero]
    · exact fun y hy => by_contra fun hn => hy (by
        rw [hrc]
        exact Finset.sum_eq_zero fun i hi => by rw [(hv0 y hn i hi).2.2, smul_zero])
    · refine funext fun y => ?_
      simp only [w, v₀, hrc, f, smul_add, Finset.sum_add_distrib]
      rw [dzbar_sum_smul fun i : I => i.1.2.contDiff.differentiable (by simp) y]
    · intro z
      have hzU := hp.subset z.2
      have h1 := congrArg (fun f : C(K, A) => f z) (hx (a x η))
      have h2 : a x η z = χ x z • η z :=
        onCompact_apply (hxχ.1.continuous.continuousOn.smul (hη.continuousOn.mono hp.subset)) z
      have h3 : ∀ i ∈ s, c i x (a x η) • e i x z =
          χ x z • c i x (a x η) • average (ι x) b (f i) z := fun i hi => by
        rw [onCompact_apply (hxc i hi) z, (h.twistedSum_eq hxR hzU (hxv i hi z z.2)
          (g := fun _ => f i) (hfM i)).2, smul_comm]
      have h4 : T x (Q x (a x η)) z = χ x z • average (ι x) b (poleIntegral K ψ (Q x (a x η))) z :=
        hxT _ z
      simp only [ContinuousMap.add_apply, ContinuousMap.coe_sum, Finset.sum_apply,
        ContinuousMap.smul_apply, h2, h4, Finset.sum_congr rfl h3, ← Finset.smul_sum] at h1
      rw [hav z z.2, smul_sub, smul_add, ← h1]
      abel
    · refine funext fun y => ?_
      have h1 : g x η = fun z => χ x z • (η z - average (ι x) b (w x η) z) := funext fun z => by
        by_cases hz : z ∈ K
        · simp only [g, htw z hz]
        · simp only [g, hp.eq_zero x z hz, zero_smul]
      rw [h1]

end FurtherTheory.Faithful

end
