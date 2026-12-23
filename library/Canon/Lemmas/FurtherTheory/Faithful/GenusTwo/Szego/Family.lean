/-
The Szegő kernels of a smooth family of flat bundles of rank two.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Dbar.Openness
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Szego.Existence

/-!
# Families of Szegő kernels

Groups and representations are parametrised by a subset of a vector space, and their matrices are
restrictions of smooth functions.  The set of parameters without spinors is open, and there the
Szegő kernels are smooth in the parameter and both points.

## Main definitions

* `FurtherTheory.Faithful.IsSpinorFamily`

## Main results

* `FurtherTheory.Faithful.IsSpinorFamily.eventually_hasNoSpinor`
* `FurtherTheory.Faithful.IsSpinorFamily.isSmoothWithin_szegoKernel`: off the orbits;
* `FurtherTheory.Faithful.IsSpinorFamily.exists_contDiffAt_szegoKernel`: near the diagonal.
-/

open Complex Set Filter Topology
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open LowDimensionalTopology.TwistedHodge QuantumRep.SUn
open scoped ContDiff MatrixGroups Matrix.Norms.L2Operator

noncomputable section

namespace FurtherTheory.Faithful

/-- If the dual of the factor of spinors has no holomorphic forms, then there are no spinors. -/
theorem HasNoDualForm.hasNoSpinor {Γ : Type*} [Group Γ] {ι : Γ →* SL(2, ℝ)}
    {ρ : Γ →* Matrix.specialUnitaryGroup (Fin 2) ℂ} (h : HasNoDualForm ι (spinorFactor ι ρ)) :
    HasNoSpinor ι ρ := fun s hs z hz => by
  set φ : ℂ → Matrix (Fin 2) (Fin 2) ℂ →L[ℂ] ℂ := fun z =>
    s z 0 • entryCLM 1 0 - s z 1 • entryCLM 0 0
  have h1 : ∀ z a, φ z a = s z 0 * a 1 0 - s z 1 * a 0 0 := fun _ _ => rfl
  have h2 := h φ ⟨fun a => ?_, fun γ z hz a => ?_⟩ z hz
  · refine funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
    · simpa [h1] using congrArg (fun φ => φ (Matrix.single 1 0 1)) h2
    · simpa [h1] using congrArg (fun φ => φ (Matrix.single 0 0 1)) h2
  · have h3 := differentiableOn_pi.1 hs.differentiableOn
    exact ((h3 0).mul_const _).sub ((h3 1).mul_const _)
  · have h3 := automorphyFactor_ne_zero (ι γ) hz
    rw [h1, h1, hs.equivariant γ z hz, deriv_moebius_eq _ hz, spinorFactor, star_eq_adjugate,
      Matrix.adjugate_fin_two]
    simp [Matrix.mul_apply]
    field_simp
    ring

/-- A matrix-valued function with smooth entries is smooth. -/
theorem contDiffAt_of_entries {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X → Matrix (Fin 2) (Fin 2) ℂ} {x : X}
    (hf : ∀ i k, ContDiffAt ℝ ∞ (fun x => f x i k) x) : ContDiffAt ℝ ∞ f x := by
  have h1 : f = fun x => ∑ i, ∑ k, f x i k • Matrix.single i k (1 : ℂ) := funext fun x => by
    simpa [Matrix.smul_single] using Matrix.matrix_eq_sum_single (f x)
  rw [h1]
  exact ContDiffAt.sum fun i _ => ContDiffAt.sum fun k _ => (hf i k).smul contDiffAt_const

variable {Γ : Type*} [Group Γ] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {R : Set E}
  {x₀ : E} {ι : E → Γ →* SL(2, ℝ)} {ρ : E → Γ →* Matrix.specialUnitaryGroup (Fin 2) ℂ}

/-- A family of groups and representations, parametrised by a set `R`, such that the entries of the
matrices are on `R` restrictions of functions that are smooth at `x₀`. -/
structure IsSpinorFamily (R : Set E) (x₀ : E) (ι : E → Γ →* SL(2, ℝ))
    (ρ : E → Γ →* Matrix.specialUnitaryGroup (Fin 2) ℂ) : Prop where
  mem : x₀ ∈ R
  isProperCocompact : IsProperCocompact (ι x₀)
  exists_matrix : ∀ γ i k, ∃ F : E → ℝ, ContDiffAt ℝ ∞ F x₀ ∧ ∀ x ∈ R, ι x γ i k = F x
  exists_rep : ∀ γ i k, ∃ F : E → ℂ, ContDiffAt ℝ ∞ F x₀ ∧ ∀ x ∈ R, (ρ x γ).1 i k = F x

namespace IsSpinorFamily

/-- The factors of spinors of a family form a family. -/
theorem exists_isFactorFamily (h : IsSpinorFamily R x₀ ι ρ) :
    ∃ (m : Γ → E → ℂ → ℂ) (j : Γ → E → ℂ → Matrix (Fin 2) (Fin 2) ℂ), IsFactorFamily R x₀ ι m j ∧
      ∀ x ∈ R, (fun γ => j γ x) = spinorFactor (ι x) (ρ x) := by
  choose M hM hMR using h.exists_matrix
  choose P hP hPR using h.exists_rep
  have hR : ∀ x ∈ R, ∀ γ, (Matrix.of fun i k => P γ i k x) = (ρ x γ).1 := fun x hx γ =>
    Matrix.ext fun i k => (hPR γ i k x hx).symm
  set f : Γ → Fin 2 → E × ℂ → ℂ := fun γ i p => (M γ i 0 p.1 : ℂ) * p.2 + (M γ i 1 p.1 : ℂ)
  have hj : ∀ x ∈ R, (fun γ z => (f γ 1 (x, z))⁻¹ • star (Matrix.of fun i k => P γ i k x)) =
      spinorFactor (ι x) (ρ x) := fun x hx => by
    funext γ z
    rw [hR x hx, spinorFactor, automorphyFactor, hMR γ 1 0 x hx, hMR γ 1 1 x hx]
  have hc : ∀ γ i z, ContDiffAt ℝ ∞ (f γ i) (x₀, z) := fun γ i z =>
    ((ofRealCLM.contDiff.contDiffAt.comp (x₀, z) ((hM γ i 0).comp (x₀, z) contDiffAt_fst)).mul
      contDiffAt_snd).add (ofRealCLM.contDiff.contDiffAt.comp (x₀, z)
        ((hM γ i 1).comp (x₀, z) contDiffAt_fst))
  have h0 : ∀ γ, ∀ z ∈ upperHalfPlaneSet, f γ 1 (x₀, z) ≠ 0 := fun γ z hz => by
    have h1 := denom_moebius_ne_zero (ι x₀ γ) hz
    rwa [hMR γ 1 0 x₀ h.mem, hMR γ 1 1 x₀ h.mem] at h1
  refine ⟨fun γ x z => f γ 0 (x, z) / f γ 1 (x, z), fun γ x z =>
    (f γ 1 (x, z))⁻¹ • star (Matrix.of fun i k => P γ i k x), ⟨h.mem, h.isProperCocompact,
      fun γ i k => ?_, fun γ z hz => ?_, fun γ z hz => ?_, fun x hx γ z _ => ?_, fun x hx => ?_,
      fun x hx γ => ?_⟩, hj⟩
  · exact (hM γ i k).continuousAt.continuousWithinAt.congr (fun x hx => hMR γ i k x hx)
      (hMR γ i k x₀ h.mem)
  · exact ((hc γ 0 z).mul ((hc γ 1 z).inv (h0 γ z hz))).congr_of_eventuallyEq
      (Eventually.of_forall fun p => div_eq_mul_inv _ _)
  · refine ((hc γ 1 z).inv (h0 γ z hz)).smul (contDiffAt_of_entries fun i k => ?_)
    exact conjCLE.contDiff.contDiffAt.comp (x₀, z) ((hP γ k i).comp (x₀, z) contDiffAt_fst)
  · simp only [f, moebius, ← hMR γ _ _ x hx]
  · exact (hj x hx) ▸ isFactor_spinorFactor
  · exact (congrFun (hj x hx) γ) ▸ differentiableOn_spinorFactor γ

/-- **The parameters without spinors form an open set.** -/
theorem eventually_hasNoSpinor (h : IsSpinorFamily R x₀ ι ρ) (h0 : HasNoSpinor (ι x₀) (ρ x₀)) :
    ∀ᶠ x in 𝓝[R] x₀, HasNoSpinor (ι x) (ρ x) := by
  obtain ⟨m, j, hj, hjR⟩ := h.exists_isFactorFamily
  have h1 : HasNoDualForm (ι x₀) fun γ => j γ x₀ := hjR x₀ h.mem ▸ h0.hasNoDualForm
  filter_upwards [hj.eventually_hasNoDualForm h1, self_mem_nhdsWithin] with x hx hxR
  exact HasNoDualForm.hasNoSpinor (hjR x hxR ▸ hx)

variable {S : E → ℂ → ℂ → Matrix (Fin 2) (Fin 2) ℂ} {z w : ℂ}

/-- The Szegő kernels of a family as kernels of `∂̄` of a family of factors of automorphy. -/
theorem exists_isPoleForm (h : IsSpinorFamily R x₀ ι ρ) (h0 : HasNoSpinor (ι x₀) (ρ x₀))
    (hS : ∀ᶠ x in 𝓝[R] x₀, IsSzegoKernel (ι x) (ρ x) (S x)) :
    ∃ (m : Γ → E → ℂ → ℂ) (j : Γ → E → ℂ → Matrix (Fin 2) (Fin 2) ℂ), IsFactorFamily R x₀ ι m j ∧
      (HasNoDualForm (ι x₀) fun γ => j γ x₀) ∧
      (∀ᶠ x in 𝓝[R] x₀, ∀ w ∈ upperHalfPlaneSet,
        IsPoleForm (ι x) (fun γ => j γ x) w 1 fun z => S x z w) ∧
      ∀ᶠ x in 𝓝[R] x₀, HasNoForm (ι x) fun γ => j γ x := by
  obtain ⟨m, j, hj, hjR⟩ := h.exists_isFactorFamily
  refine ⟨m, j, hj, hjR x₀ h.mem ▸ h0.hasNoDualForm, ?_, ?_⟩
  · filter_upwards [hS, self_mem_nhdsWithin] with x hx hxR
    exact hjR x hxR ▸ hx.isDbarKernel.isPoleForm
  · filter_upwards [h.eventually_hasNoSpinor h0, self_mem_nhdsWithin] with x hx hxR
    exact hjR x hxR ▸ hx.hasNoForm

/-- **The Szegő kernels are smooth** in the parameter and both points, off the orbits. -/
theorem isSmoothWithin_szegoKernel (h : IsSpinorFamily R x₀ ι ρ)
    (hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι x₀ γ) z = z → γ = 1)
    (h0 : HasNoSpinor (ι x₀) (ρ x₀))
    (hS : ∀ᶠ x in 𝓝[R] x₀, IsSzegoKernel (ι x) (ρ x) (S x)) (hz : z ∈ upperHalfPlaneSet)
    (hw : w ∈ upperHalfPlaneSet) (hne : ∀ γ, moebius (ι x₀ γ) w ≠ z) (i k : Fin 2) :
    IsSmoothWithin (fun q : E × ℂ × ℂ => S q.1 q.2.1 q.2.2 i k) (R ×ˢ univ) (x₀, z, w) := by
  have := FiniteDimensional.proper ℂ (Matrix (Fin 2) (Fin 2) ℂ)
  obtain ⟨m, j, hj, h1, h2, h3⟩ := h.exists_isPoleForm h0 hS
  obtain ⟨F, hF, hSF⟩ := hj.isSmoothWithin_kernel hfree h1 h2 h3 hw hz hne
  have h4 : IsSmoothWithin (fun q : (E × ℂ) × ℂ => S q.1.1 q.2 q.1.2 i k)
      ((R ×ˢ univ) ×ˢ univ) ((x₀, w), z) :=
    ⟨fun q => F q i k, ((entryCLM i k).restrictScalars ℝ).contDiff.contDiffAt.comp _ hF,
      hSF.mono fun q hq => congrArg (fun M => M i k) hq⟩
  have hφ : ContDiffAt ℝ ∞ (fun q : E × ℂ × ℂ => ((q.1, q.2.2), q.2.1)) (x₀, z, w) := by fun_prop
  exact h4.comp (z := (x₀, z, w)) (φ := fun q : E × ℂ × ℂ => ((q.1, q.2.2), q.2.1)) hφ
    (eventually_mem_nhdsWithin.mono fun q hq => ⟨⟨hq.1, mem_univ _⟩, mem_univ _⟩)

/-- **The Szegő kernels near the diagonal**: up to the pole they are smooth in the parameter and
both points. -/
theorem exists_contDiffAt_szegoKernel (h : IsSpinorFamily R x₀ ι ρ)
    (hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι x₀ γ) z = z → γ = 1)
    (h0 : HasNoSpinor (ι x₀) (ρ x₀))
    (hS : ∀ᶠ x in 𝓝[R] x₀, IsSzegoKernel (ι x) (ρ x) (S x)) (hw : w ∈ upperHalfPlaneSet) :
    ∃ B : E × ℂ × ℂ → Matrix (Fin 2) (Fin 2) ℂ,
      (∀ i k, ContDiffAt ℝ ∞ (fun q => B q i k) (x₀, w, w)) ∧
        ∀ᶠ q in 𝓝[R ×ˢ univ] (x₀, w, w), q.2.1 ≠ q.2.2 →
          S q.1 q.2.1 q.2.2 = (q.2.1 - q.2.2)⁻¹ • 1 + B q := by
  have := FiniteDimensional.proper ℂ (Matrix (Fin 2) (Fin 2) ℂ)
  obtain ⟨m, j, hj, h1, h2, h3⟩ := h.exists_isPoleForm h0 hS
  obtain ⟨B, hB, hSB⟩ := hj.exists_isSmoothWithin_kernel hfree h1 h2 h3 hw
  have hφ : ContDiffAt ℝ ∞ (fun q : E × ℂ × ℂ => ((q.1, q.2.2), q.2.1)) (x₀, w, w) := by fun_prop
  have t : Tendsto (fun q : E × ℂ × ℂ => ((q.1, q.2.2), q.2.1)) (𝓝[R ×ˢ univ] (x₀, w, w))
      (𝓝[(R ×ˢ univ) ×ˢ univ] ((x₀, w), w)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (hφ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (eventually_mem_nhdsWithin.mono fun q hq => ⟨⟨hq.1, mem_univ _⟩, mem_univ _⟩)
  exact ⟨fun q => B ((q.1, q.2.2), q.2.1), fun i k =>
    ((entryCLM i k).restrictScalars ℝ).contDiff.contDiffAt.comp _ (hB.comp (x₀, w, w) hφ),
    (t.eventually hSB).mono fun q hq hne => hq hne.symm⟩

end IsSpinorFamily

end FurtherTheory.Faithful

end
