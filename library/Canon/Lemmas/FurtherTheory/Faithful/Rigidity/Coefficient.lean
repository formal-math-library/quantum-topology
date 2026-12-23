/-
Coefficients of sections over the base of a submersion.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Rigidity.Holomorphic
import Canon.Lemmas.FurtherTheory.Faithful.Sections.Basic
import Canon.Lemmas.Disproofs.HitchinConnection.SecondOrder
import Canon.Lemmas.Disproofs.HitchinConnection.Slice

/-!
# Coefficients of sections

The sections of the powers of a Hermitian line bundle over `M` are functions on its circle bundle.
Where a section `e` has no zero every section of the same power is the product of `e` with a smooth
function on `M`, and if `e` is holomorphic the product is holomorphic exactly where the function is.

## Main results

* `FurtherTheory.Faithful.exists_coefficient`;
* `FurtherTheory.Faithful.isHolomorphicSectionAt_mul_iff`.
-/

open Filter Function Module QuantumRep.SUn Disproofs Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherTheory.Faithful

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Type*} [TopologicalSpace K]
  {I' : ModelWithCorners ℝ F K} {P : Type*} [TopologicalSpace P] [ChartedSpace K P] {π : P → M}

/-- The covariant derivative of the product of a section with a function on the base. -/
theorem covDeriv_mul_base (θ : Π p : P, TangentSpace I' p →L[ℝ] ℝ) (k : ℕ) {φ : M → ℂ} {e : P → ℂ}
    {p : P} (hπ : MDifferentiableAt I' I π p) (hφ : MDifferentiableAt I 𝓘(ℝ, ℂ) φ (π p))
    (he : MDifferentiableAt I' 𝓘(ℝ, ℂ) e p) (v : F) :
    covDeriv I' θ k (fun q => φ (π q) * e q) p v =
      dComplex I φ (π p) (rawDeriv I' I π p v) * e p + φ (π p) * covDeriv I' θ k e p v := by
  have h1 := covDeriv_mul θ 0 k (hφ.comp p hπ) he v
  rw [zero_add] at h1
  refine h1.trans ?_
  have h2 : covDeriv I' θ 0 (φ ∘ π) p v = dComplex I φ (π p) (rawDeriv I' I π p v) := by
    simp only [covDeriv, (hφ.hasMFDerivAt.comp p hπ.hasMFDerivAt).mfderiv, Nat.cast_zero, zero_mul,
      Complex.ofReal_zero, add_zero]
    rfl
  rw [h2, comp_apply]

/-- The product of a holomorphic section without zero with a function on the base is holomorphic
exactly where the function is. -/
theorem isHolomorphicSectionAt_mul_iff (θ : Π p : P, TangentSpace I' p →L[ℝ] ℝ) (k : ℕ)
    {J : M → E → E} {φ : M → ℂ} {e : P → ℂ} {p : P} (hπ : MDifferentiableAt I' I π p)
    (hsurj : Surjective (rawDeriv I' I π p)) (hφ : ContMDiffAt I 𝓘(ℝ, ℂ) ∞ φ (π p))
    (he : MDifferentiableAt I' 𝓘(ℝ, ℂ) e p) (he0 : e p ≠ 0)
    (hol : IsHolomorphicSectionAt I' θ k (rawDeriv I' I π p) (J (π p)) e p) :
    IsHolomorphicSectionAt I' θ k (rawDeriv I' I π p) (J (π p)) (fun q => φ (π q) * e q) p ↔
      IsHolomorphicFunctionAt I J φ (π p) := by
  have hm := hφ.mdifferentiableAt (by simp)
  constructor
  · refine fun h => ⟨hφ, fun X => ?_⟩
    obtain ⟨v, rfl⟩ := hsurj X
    obtain ⟨w, hw⟩ := hsurj (J (π p) (rawDeriv I' I π p v))
    have h1 := h v w hw
    rw [covDeriv_mul_base θ k hπ hm he, covDeriv_mul_base θ k hπ hm he, hol v w hw, hw] at h1
    refine mul_right_cancel₀ he0 ?_
    linear_combination h1
  · intro h v w hw
    rw [covDeriv_mul_base θ k hπ hm he, covDeriv_mul_base θ k hπ hm he, hol v w hw, hw, h.2]
    ring

/-- Holomorphy at a point depends on the section near the point only. -/
theorem isHolomorphicSectionAt_congr {θ : Π p : P, TangentSpace I' p →L[ℝ] ℝ} {k : ℕ} {W : Type*}
    {dproj : F → W} {J : W → W} {s s' : P → ℂ} {p : P} (h : s =ᶠ[𝓝 p] s') :
    IsHolomorphicSectionAt I' θ k dproj J s p ↔ IsHolomorphicSectionAt I' θ k dproj J s' p := by
  have h1 : covDeriv I' θ k s p = covDeriv I' θ k s' p := funext (covDeriv_congr θ h k)
  simp only [IsHolomorphicSectionAt, h1]

/-- The powers of a holomorphic section are holomorphic. -/
theorem isHolomorphicSectionAt_pow {θ : Π p : P, TangentSpace I' p →L[ℝ] ℝ} {W : Type*}
    {dproj : F → W} {J : W → W} {s : P → ℂ} {p : P} (hs : MDifferentiableAt I' 𝓘(ℝ, ℂ) s p)
    (h : IsHolomorphicSectionAt I' θ 1 dproj J s p) (k : ℕ) :
    MDifferentiableAt I' 𝓘(ℝ, ℂ) (s ^ k) p ∧
      IsHolomorphicSectionAt I' θ k dproj J (s ^ k) p := by
  induction k with
  | zero =>
    rw [pow_zero]
    refine ⟨mdifferentiableAt_const (c := (1 : ℂ)), fun v w _ => ?_⟩
    have h1 : ∀ v, covDeriv I' θ 0 1 p v = 0 := fun v => by
      have h2 : mfderiv I' 𝓘(ℝ, ℂ) (1 : P → ℂ) p = 0 := mfderiv_const
      simp only [covDeriv, h2, Nat.cast_zero, zero_mul, Complex.ofReal_zero, add_zero]
      rfl
    rw [h1, h1, mul_zero]
  | succ k ih =>
    rw [pow_succ]
    refine ⟨(ih.1.hasMFDerivAt.mul hs.hasMFDerivAt).mdifferentiableAt, fun v w hvw => ?_⟩
    rw [covDeriv_mul θ k 1 ih.1 hs, covDeriv_mul θ k 1 ih.1 hs, ih.2 v w hvw, h v w hvw]
    ring

/-- Where a function `e` on the total space of a submersion has no zero, every function with the
same behaviour on the fibres is the product of `e` with a smooth function on the base. -/
theorem exists_coefficient [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [I'.Boundaryless]
    [IsManifold I ∞ M] [IsManifold I' ∞ P] [T2Space M] (hπ : ContMDiff I' I ∞ π)
    (hsurj : ∀ p, Surjective (mfderiv I' I π p)) (hπs : Surjective π) {s e : P → ℂ} {m : M}
    (hs : ContMDiff I' 𝓘(ℝ, ℂ) ∞ s) (he : ContMDiff I' 𝓘(ℝ, ℂ) ∞ e)
    (hse : ∀ p q, π p = π q → s p * e q = s q * e p)
    (he0 : ∀ᶠ p in (𝓝 m).comap π, e p ≠ 0) :
    ∃ φ : M → ℂ, ContMDiff I 𝓘(ℝ, ℂ) ∞ φ ∧ ∀ᶠ p in (𝓝 m).comap π, s p = φ (π p) * e p := by
  obtain ⟨p₀, rfl⟩ := hπs m
  obtain ⟨σ, -, hσ, hσπ⟩ :=
    Manifold.exists_contMDiffAt_section_of_surjective_mfderiv hπ (hsurj p₀)
  have h0 := eventually_comap.1 he0
  obtain ⟨φ, hφ, hφσ⟩ := exists_contMDiff_eventuallyEq_of_eventually (I := I)
    (f := fun x => s (σ x) * (e (σ x))⁻¹) (x := π p₀) (by
      filter_upwards [hσ, hσπ, h0] with x h1 h2 h3
      have h4 : ContMDiffAt I 𝓘(ℝ, ℂ) ∞ (fun x => (e (σ x))⁻¹) x :=
        ((contDiffAt_inv ℝ (h3 _ h2)).contMDiffAt.comp x ((he (σ x)).comp x h1))
      exact contDiff_mul.contMDiff.contMDiffAt.comp x (((hs (σ x)).comp x h1).prodMk_space h4))
  refine ⟨φ, hφ, eventually_comap.2 ?_⟩
  filter_upwards [hφσ, hσπ, h0] with x h1 h2 h3 p hp
  subst hp
  rw [h1, mul_right_comm, eq_mul_inv_iff_mul_eq₀ (h3 _ h2)]
  exact hse _ _ h2.symm

end FurtherTheory.Faithful

end
