/-
The kernel of `∂̄` near factors of automorphy with holomorphic forms.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Dbar.Normalised
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Dbar.Openness

/-!
# The kernel near factors with holomorphic forms

Let `p` and `q` be points such that the meromorphic automorphic functions with at most a simple pole
at `q` are determined by their values at `p`.  Then these functions are smooth in families.  They
give the behaviour of the kernel of `∂̄` near the parameters where it does not exist.

## Main results

* `FurtherTheory.Faithful.IsFactorFamily.exists_isPoleForm`
-/

open Complex Set Filter Topology LowDimensionalTopology.TwistedHodge
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ContDiff MatrixGroups Real

noncomputable section

namespace FurtherTheory.Faithful

variable {Γ : Type*} [Group Γ] {E A σ : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedRing A] [NormedAlgebra ℂ A] [FiniteDimensional ℂ A] [Fintype σ] {R : Set E} {x₀ : E}
  {ι : E → Γ →* SL(2, ℝ)} {m : Γ → E → ℂ → ℂ} {j : Γ → E → ℂ → A} {V : E → ℂ → A} {P : σ → E → ℂ}
  {a : σ → E → A} {p q : ℂ}

/-- Meromorphic automorphic functions in families, with one additional pole at a point that detects
the holomorphic forms of the dual factor. -/
theorem IsFactorFamily.exists_isMeromorphicData_at (h : IsFactorFamily R x₀ ι m j)
    (hq : q ∈ upperHalfPlaneSet)
    (hdual : ∀ φ, IsDualForm (ι x₀) (fun γ => j γ x₀) φ → φ q = 0 →
      ∀ z ∈ upperHalfPlaneSet, φ z = 0)
    (hV : IsPoleFamily x₀ V P a) (hVs : ∀ᶠ x in 𝓝[R] x₀, ContDiff ℝ ∞ (V x)) :
    ∃ (W : E → ℂ → A) (c : E → A),
      IsPoleFamily x₀ W (Sum.elim P fun (_ : Unit) _ => q) (Sum.elim a fun _ => c) ∧
      (∀ᶠ x in 𝓝[R] x₀, IsMeromorphicData (ι x) (fun γ => j γ x) (W x)
        (Sum.elim (fun i => P i x) fun _ : Unit => q) (Sum.elim (fun i => a i x) fun _ => c x)) ∧
      ((∀ z ∈ upperHalfPlaneSet, average (ι x₀) (barFactor (ι x₀) fun γ => j γ x₀)
        (poleFunctionBar (V x₀) (fun i => P i x₀) fun i => a i x₀) z = 0) →
          W x₀ = V x₀ ∧ c x₀ = 0) := by
  have := FiniteDimensional.proper ℂ A
  have := FiniteDimensional.complete ℂ A
  set b := Module.finBasis ℂ A
  obtain ⟨W, e, hW, hdata, h0⟩ := h.exists_isMeromorphicData (q := fun _ => q) (b := b)
    (fun _ => hq) (fun φ hφ hk => hdual φ hφ (ContinuousLinearMap.ext fun a => by
      have h1 : (φ q : A →ₗ[ℂ] ℂ) = 0 := b.ext hk
      exact LinearMap.congr_fun h1 a)) hV hVs
  refine ⟨W, fun x => ∑ k, e k x • b k, ⟨hW.contDiffAt, hW.exists_isCompact,
    Sum.rec (fun i => hV.contDiffAt_point i) fun _ => contDiffAt_const,
    Sum.rec (fun i => hV.mem i) fun _ => hq, Sum.rec (fun i => hV.contDiffAt_coeff i) fun _ =>
      ContDiffAt.sum fun k _ => hW.contDiffAt_coeff (Sum.inr k)⟩, ?_, fun h1 => ?_⟩
  · filter_upwards [hdata] with x hx
    refine ⟨hx.isTestFunction, Sum.rec (fun i => hx.mem (Sum.inl i)) fun _ => hq, fun z hz => ?_⟩
    rw [← hx.average_eq_zero z hz]
    congr 1
    funext y
    simp [poleFunctionBar, Fintype.sum_sum_type, ← Finset.smul_sum]
  · exact ⟨(h0 h1).1, by simp [(h0 h1).2]⟩

omit [FiniteDimensional ℂ A] in
/-- The product of an automorphic function with a pole with a constant from the right. -/
theorem IsPoleForm.mul_const {ι : Γ →* SL(2, ℝ)} {j : Γ → ℂ → A} {c : A} {u : ℂ → A}
    (hu : IsPoleForm ι j q c u) (b : A) : IsPoleForm ι j q (c * b) fun z => u z * b where
  isAutomorphic γ z hz := by rw [← mul_assoc, hu.isAutomorphic γ z hz]
  differentiableAt z hz hne := (hu.differentiableAt z hz hne).mul_const b
  hasResidue := hu.hasResidue.clm ((ContinuousLinearMap.mul ℂ A).flip b)

/-- A test function with one pole gives an automorphic function with one pole. -/
theorem IsMeromorphicData.isPoleForm {ι : Γ →* SL(2, ℝ)} {j : Γ → ℂ → A} {c : A} {V : ℂ → A}
    (hV : IsMeromorphicData ι j V (fun _ : Unit => q) fun _ => c) (hj : IsFactor ι j)
    (hjh : ∀ γ, DifferentiableOn ℂ (j γ) upperHalfPlaneSet) (h : IsProperCocompact ι)
    (hfree : ∀ γ, moebius (ι γ) q = q → γ = 1) :
    IsPoleForm ι j q ((π : ℂ)⁻¹ • c)
      (average ι j (poleFunction V (fun _ : Unit => q) fun _ => c)) where
  isAutomorphic := hV.isAutomorphic hj h
  differentiableAt z hz hne := by
    have := FiniteDimensional.complete ℂ A
    exact hV.differentiableAt hj hjh h hz fun _ => moebius_ne_of_forall_ne hz hne
  hasResidue := by
    have := FiniteDimensional.complete ℂ A
    exact hV.hasResidue hj hjh h (i := ()) fun _ γ hγ => ⟨hfree γ hγ, rfl⟩

omit [FiniteDimensional ℂ A] in
/-- Near the base point the stabilisers of a point are trivial. -/
theorem IsFactorFamily.eventually_eq_one (h : IsFactorFamily R x₀ ι m j)
    (hq : q ∈ upperHalfPlaneSet) (hfree : ∀ γ, moebius (ι x₀ γ) q = q → γ = 1) :
    ∀ᶠ x in 𝓝[R] x₀, ∀ γ, moebius (ι x γ) q = q → γ = 1 := by
  have t : Tendsto (fun x : E => ((x, q), q)) (𝓝[R] x₀)
      (𝓝[(R ×ˢ univ) ×ˢ univ] ((x₀, q), q)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((Continuous.tendsto (by fun_prop) x₀).mono_left nhdsWithin_le_nhds)
      (eventually_mem_nhdsWithin.mono fun x hx => ⟨⟨hx, mem_univ _⟩, mem_univ _⟩)
  filter_upwards [t.eventually (h.eventually_moebius_ne hq hq fun γ hγ e => hγ (hfree γ e))]
    with x hx γ hγ using by_contra fun hn => hx γ hn hγ

/-- **Automorphic functions with one pole in families**, normalised at a point. -/
theorem IsFactorFamily.exists_isPoleForm (h : IsFactorFamily R x₀ ι m j)
    (hp : p ∈ upperHalfPlaneSet) (hq : q ∈ upperHalfPlaneSet)
    (hpq : ∀ γ, moebius (ι x₀ γ) q ≠ p) (hfree : ∀ γ, moebius (ι x₀ γ) q = q → γ = 1)
    (hdual : ∀ φ, IsDualForm (ι x₀) (fun γ => j γ x₀) φ → φ q = 0 →
      ∀ z ∈ upperHalfPlaneSet, φ z = 0) {V₀ : ℂ → A} {c₀ : A}
    (h₀ : IsMeromorphicData (ι x₀) (fun γ => j γ x₀) V₀ (fun _ : Unit => q) fun _ => c₀)
    (h₁ : average (ι x₀) (fun γ => j γ x₀)
      (poleFunction V₀ (fun _ : Unit => q) fun _ => c₀) p = 1) :
    ∃ (M : E → ℂ → A) (r : E → A), IsSmoothWithin r R x₀ ∧
      (∀ z ∈ upperHalfPlaneSet, (∀ γ, moebius (ι x₀ γ) q ≠ z) →
        IsSmoothWithin (fun y : E × ℂ => M y.1 y.2) (R ×ˢ univ) (x₀, z)) ∧
      ∀ᶠ x in 𝓝[R] x₀, IsPoleForm (ι x) (fun γ => j γ x) q (r x) (M x) ∧ M x p = 1 ∧
        ∀ φ, IsDualForm (ι x) (fun γ => j γ x) φ → ∀ a, φ q (r x * a) = 0 := by
  have := FiniteDimensional.complete ℂ A
  have hV : IsPoleFamily x₀ (fun _ => V₀) (fun (_ : Unit) _ => q) fun _ _ => c₀ :=
    ⟨fun y => h₀.isTestFunction.contDiff.contDiffAt.comp (x₀, y) contDiffAt_snd,
      ⟨tsupport V₀, h₀.isTestFunction.hasCompactSupport, h₀.isTestFunction.tsupport_subset,
        fun _ y hy => image_eq_zero_of_notMem_tsupport hy⟩,
      fun _ => contDiffAt_const, fun _ => hq, fun _ => contDiffAt_const⟩
  obtain ⟨W, c, hW, hdata, h2⟩ := h.exists_isMeromorphicData_at hq hdual hV
    (Eventually.of_forall fun _ => h₀.isTestFunction.contDiff)
  obtain ⟨hWx, hcx⟩ := h2 h₀.average_eq_zero
  set s : E → A := fun x => c₀ + c x with hs
  have hsx : ContDiffAt ℝ ∞ s x₀ := contDiffAt_const.add (hW.contDiffAt_coeff (Sum.inr ()))
  have hW' : IsPoleFamily x₀ W (fun (_ : Unit) _ => q) fun _ => s :=
    ⟨hW.contDiffAt, hW.exists_isCompact, fun _ => contDiffAt_const, fun _ => hq, fun _ => hsx⟩
  have hdata' : ∀ᶠ x in 𝓝[R] x₀, IsMeromorphicData (ι x) (fun γ => j γ x) (W x)
      (fun _ : Unit => q) fun _ => s x := by
    filter_upwards [hdata] with x hx
    refine ⟨hx.isTestFunction, fun _ => hq, fun z hz => ?_⟩
    rw [← hx.average_eq_zero z hz]
    congr 1
    funext y
    simp [poleFunctionBar, hs]
  set M : E → ℂ → A := fun x => average (ι x) (fun γ => j γ x)
    (poleFunction (W x) (fun _ : Unit => q) fun _ => s x) with hM
  have hMs : ∀ z ∈ upperHalfPlaneSet, (∀ γ, moebius (ι x₀ γ) q ≠ z) →
      IsSmoothWithin (fun y : E × ℂ => M y.1 y.2) (R ×ˢ univ) (x₀, z) := fun z hz hne =>
    h.isSmoothWithin_average_poleFunction hW' hz fun _ => moebius_ne_of_forall_ne hz hne
  have hM1 : M x₀ p = 1 := by
    simp only [hM, hWx, hs, hcx, add_zero, h₁]
  have hinv' : ContDiffAt ℝ ∞ (Ring.inverse : A → A) (M x₀ p) := by
    rw [hM1]
    exact contDiffAt_ringInverse ℝ (1 : Aˣ)
  have hinv : ∀ b : A, ContDiffAt ℝ ∞ (fun y : A × A => y.1 * Ring.inverse y.2) (b, M x₀ p) :=
    fun b => contDiffAt_fst.mul (ContDiffAt.comp (b, M x₀ p) hinv' contDiffAt_snd)
  have hMp : IsSmoothWithin (fun x => M x p) R x₀ :=
    (hMs p hp hpq).comp (φ := fun x : E => (x, p)) (by fun_prop)
      (eventually_mem_nhdsWithin.mono fun x hx => ⟨hx, mem_univ _⟩)
  refine ⟨fun x z => M x z * Ring.inverse (M x p),
    fun x => (π : ℂ)⁻¹ • s x * Ring.inverse (M x p), ?_, fun z hz hne => ?_, ?_⟩
  · exact (hsx.const_smul (π : ℂ)⁻¹).isSmoothWithin.comp₂ hMp h.mem (hinv _)
  · have h3 : IsSmoothWithin (fun y : E × ℂ => M y.1 p) (R ×ˢ univ) (x₀, z) :=
      hMp.comp (φ := fun y : E × ℂ => y.1) (z := (x₀, z)) contDiffAt_fst
        (eventually_mem_nhdsWithin.mono fun y hy => hy.1)
    exact (hMs z hz hne).comp₂ h3 ⟨h.mem, mem_univ _⟩ (hinv _)
  · obtain ⟨N, -, -, hN⟩ := h.exists_isCompact
    have hu : ∀ᶠ x in 𝓝[R] x₀, IsUnit (M x p) :=
      (hMp.continuousWithinAt h.mem).eventually
        (Units.isOpen.mem_nhds (show IsUnit (M x₀ p) from hM1 ▸ isUnit_one))
    filter_upwards [hdata', hu, hN, self_mem_nhdsWithin, h.eventually_eq_one hq hfree]
      with x hx hxu hxN hxR hxf
    have hj := h.isFactor x hxR
    have hjh := h.differentiableOn x hxR
    refine ⟨(hx.isPoleForm hj hjh hxN.1 hxf).mul_const _, Ring.mul_inverse_cancel _ hxu,
      fun φ hφ a => ?_⟩
    have h4 := hx.sum_residue_eq_zero (hφ.mulRight (Ring.inverse (M x p) * a)) hj hjh hxN.1
    simpa [mul_assoc] using h4

end FurtherTheory.Faithful

end
