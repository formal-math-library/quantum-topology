/-
The place function of a tube and the place function of the motions.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Count.OtherPlace
import Canon.Lemmas.FurtherProofs.PropertyP.Genus.Proofs.TubePlaces
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.PointChart

/-!
# The place functions of a tube and of the motions

In a tube of the standard neck the surfaces lie where `neckRadius (c * t) * w` is one, and for the
translations and rotations where `exp (2 * π * t) * w` is one.  Here `t` is the time and `w` has the
norm one.  So both have the same complete lists of solutions.

## Main result

* `FurtherProofs.PropertyP.IsSignedList.neckPlace`
-/

open scoped Manifold ContDiff ENNReal Quaternion
open MeasureTheory Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

/-- The function by which the places differ. -/
private theorem exists_hasFDerivAt_place {c : ℝ} (hc : c ≠ 0) : ∃ (F : ℂ → ℂ) (L : ℂ ≃L[ℝ] ℂ),
    HasFDerivAt F (L : ℂ →L[ℝ] ℂ) 0 ∧ ∀ (t : ℝ) (w : ℂ), ‖w‖ = 1 →
      F (Complex.exp (2 * Real.pi * t) * w - 1) = 1 - neckRadius (c * t) * w := by
  obtain ⟨b, hb, hb'⟩ := hasStrictDerivAt_neckRadius 0
  set k : ℝ := c / (2 * Real.pi)
  have hk : k ≠ 0 := div_ne_zero hc (by positivity)
  let L : ℂ →L[ℝ] ℂ :=
    -(Complex.reCLM.smulRight ((b * k : ℝ) : ℂ) + Complex.imCLM.smulRight Complex.I)
  have hL : Function.Injective L := (injective_iff_map_eq_zero _).2 fun z hz => by
    have h1 := Complex.ext_iff.1 (neg_eq_zero.1 hz)
    simp [hb.ne', hk] at h1
    exact Complex.ext h1.1 h1.2
  have hG : HasFDerivAt (fun z : ℂ => 1 - (neckRadius (k * z.re) : ℂ) *
      Complex.exp (z.im * Complex.I)) L 0 := by
    have h1 : HasFDerivAt (fun z : ℂ => ((neckRadius (k * z.re) : ℝ) : ℂ)) _ 0 :=
      Complex.ofRealCLM.hasFDerivAt.comp (0 : ℂ) (HasDerivAt.comp_hasFDerivAt (h₂ := neckRadius)
        (0 : ℂ) (h₂' := b) (by simpa using hb'.hasDerivAt) (Complex.reCLM.hasFDerivAt.const_mul k))
    have h2 : HasFDerivAt (fun z : ℂ => (z.im * Complex.I : ℂ)) _ 0 :=
      (Complex.ofRealCLM.hasFDerivAt.comp (0 : ℂ) Complex.imCLM.hasFDerivAt).mul_const Complex.I
    refine ((h1.mul h2.cexp).const_sub 1).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp [neckRadius_zero, L]
    ring
  refine ⟨fun ζ => 1 - neckRadius (k * (Complex.log (1 + ζ)).re) *
    Complex.exp ((Complex.log (1 + ζ)).im * Complex.I),
      (LinearEquiv.ofInjectiveEndo L.toLinearMap hL).toContinuousLinearEquiv, ?_, fun t w hw => ?_⟩
  · have h1 : HasFDerivAt (fun ζ : ℂ => Complex.log (1 + ζ)) (.id ℝ ℂ) 0 := by
      have h2 := ((hasDerivAt_id (0 : ℂ)).const_add 1).clog (by simp)
      refine (h2.hasFDerivAt.restrictScalars ℝ).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
      simp
    exact HasFDerivAt.comp (g := fun z : ℂ => 1 - (neckRadius (k * z.re) : ℂ) *
      Complex.exp (z.im * Complex.I)) (g' := L) (0 : ℂ) (by simpa using hG) h1
  · have h1 : (Complex.exp (2 * Real.pi * t) : ℂ) = (Real.exp (2 * Real.pi * t) : ℝ) := by
      push_cast
      rfl
    have h2 := Real.exp_pos (2 * Real.pi * t)
    beta_reduce
    rw [add_sub_cancel, Complex.log_re, Complex.log_im, h1, norm_mul, hw, mul_one,
      Complex.norm_real, Real.norm_of_nonneg h2.le, Real.log_exp, Complex.arg_real_mul _ h2]
    have h3 := Complex.norm_mul_exp_arg_mul_I w
    rw [hw, Complex.ofReal_one, one_mul] at h3
    rw [h3, show k * (2 * Real.pi * t) = c * t by simp only [k]; field_simp]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] {e : Fin 4 → (x : M) → TangentSpace I x}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {ι κ α : Type*} [Fintype ι] [Fintype κ]
  {he : IsLocalFrameOn I E ∞ e univ} {P : Perturbation (I := I) e q} {C : Insertions e G ι κ ℂ}
  {A₀ : Fin 4 → M → ℍ[ℝ]} {B : α → Fin 4 → M → ℍ[ℝ]} {y : α → ι → M} {ε : α → ℤ}

/-- **Complete lists for the place function of a tube**, from those for the place function of the
translations and rotations. -/
theorem IsSignedList.neckPlace (h : IsSignedList he P C A₀ B y ε)
    (hC : ∀ i, MDifferentiable I 𝓘(ℝ, ℂ) (C.place i)) {c : ℝ} (hc : c ≠ 0) {p : ι → M → ℂ}
    {t : M → ℝ} {w : M → ℂ} (hw : ∀ x, ‖w x‖ = 1)
    (hCt : ∀ i x, C.place i x = Complex.exp (2 * Real.pi * t x) * w x - 1)
    (hp : ∀ i x, p i x = 1 - neckRadius (c * t x) * w x) :
    IsSignedList he P { C with place := p } A₀ B y ε := by
  obtain ⟨F, L, hL, hF⟩ := exists_hasFDerivAt_place hc
  have hpF : ∀ i, p i = fun x => F (C.place i x) := fun i => funext fun x => by
    rw [hp, hCt, hF _ _ (hw x)]
  refine h.withPlace (fun _ => L) (fun i x hx => ?_) fun i x hx h0 => ?_
  · rw [hp, hCt, sub_eq_zero, sub_eq_zero]
    have h1 : ∀ {r : ℝ}, 0 < r → (r * w x = 1 ↔ r = 1 ∧ w x = 1) := fun {r} hr =>
      ⟨fun h2 => by
        have h3 := congrArg norm h2
        rw [norm_mul, hw, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.le, norm_one] at h3
        rw [h3, Complex.ofReal_one, one_mul] at h2
        exact ⟨h3, h2⟩, fun ⟨h2, h3⟩ => by rw [h2, h3, Complex.ofReal_one, one_mul]⟩
    have h2 : (Complex.exp (2 * Real.pi * t x) : ℂ) = (Real.exp (2 * Real.pi * t x) : ℝ) := by
      push_cast
      rfl
    rw [h2, h1 (Real.exp_pos _), eq_comm, h1 (neckRadius_pos _), Real.exp_eq_one_iff]
    refine and_congr_left fun _ => ?_
    rw [← neckRadius_zero, injective_neckRadius.eq_iff]
    simp [hc, Real.pi_ne_zero]
  · have h1 : HasFDerivAt F (L : ℂ →L[ℝ] ℂ) (C.place i x) := h0 ▸ hL
    have h2 : ∀ j, frameDeriv e j (p i) x = L (frameDeriv e j (C.place i) x) := fun j => by
      rw [hpF]
      exact congrArg (fun D : TangentSpace I x →L[ℝ] ℂ => D (e j x))
        (h1.hasMFDerivAt.comp x (hC i x).hasMFDerivAt).mfderiv
    refine ContinuousLinearMap.ext fun ξ => ?_
    rw [ContinuousLinearMap.comp_apply, frameDifferential_apply, frameDifferential_apply]
    simp only [h2]
    exact ((map_sum L _ _).trans (Finset.sum_congr rfl fun j _ => map_smul L _ _)).symm

end FurtherProofs.PropertyP
