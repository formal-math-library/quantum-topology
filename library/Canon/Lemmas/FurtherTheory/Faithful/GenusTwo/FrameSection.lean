/-
Sections of the powers of the line bundle in homogeneous coordinates of the moduli space.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.FrameOperator
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.SecondDerivative

/-!
# Sections in homogeneous coordinates

The function on the cone of a section is determined by the section near each point, it is smooth
where the section is and holomorphic where the section is.

## Main results

* `FurtherTheory.Faithful.isHolomorphicAt_comp`: homogeneous functions of holomorphic sections.
* `FurtherTheory.Faithful.IsMovingFrame.eventually_frame`: properties near a point of the cone.
* `FurtherTheory.Faithful.IsMovingFrame.differentiableAt_coneFunction`
-/

open FlatConnection Filter QuantumRep.SUn Topology Module
open scoped Manifold ContDiff MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

variable {g n N m : ℕ} {d : ZMod n} {Q : QuantumModuli g n d}

/-- **Euler's formula** for functions that are homogeneous near a point of a ray. -/
theorem fderiv_smul_self {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {φ : V → ℂ} {z : V}
    (hφ : DifferentiableAt ℝ φ z) {k : ℕ} (h : ∀ᶠ a in 𝓝 (1 : ℂ), φ (a • z) = a ^ k * φ z) (a : ℂ) :
    fderiv ℝ φ z (a • z) = k * a * φ z := by
  have h1 : HasDerivAt (fun t : ℝ => 1 + t * a) a 0 := by
    simpa using (Complex.ofRealCLM.hasDerivAt.mul_const a).const_add 1
  have h0 : (1 : ℂ) + (0 : ℝ) * a = 1 := by simp
  have h2 : HasDerivAt (fun t : ℝ => φ ((1 + t * a) • z)) (fderiv ℝ φ z (a • z)) 0 :=
    HasFDerivAt.comp_hasDerivAt (0 : ℝ) (by rw [h0, one_smul]; exact hφ.hasFDerivAt)
      (h1.smul_const z)
  have h3 : HasDerivAt (fun t : ℝ => (1 + t * a) ^ k * φ z) (k * a * φ z) 0 := by
    simpa using (h1.pow k).mul_const (φ z)
  have h4 : Tendsto (fun t : ℝ => 1 + t * a) (𝓝 0) (𝓝 1) := by
    simpa using h1.continuousAt.tendsto
  exact h2.unique (h3.congr_of_eventuallyEq (h4.eventually h))

/-- Euler's formula for the complex differential. -/
theorem fderiv_self {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {φ : V → ℂ} {z : V}
    (hφ : DifferentiableAt ℂ φ z) {k : ℕ} (h : ∀ᶠ a in 𝓝 (1 : ℂ), φ (a • z) = a ^ k * φ z) :
    fderiv ℂ φ z z = k * φ z := by
  have h1 := fderiv_smul_self (hφ.restrictScalars ℝ) h 1
  rw [one_smul, mul_one, hφ.fderiv_restrictScalars ℝ] at h1
  exact h1

section Holomorphic

variable {ζ : IrrTotal Q → Fin m → ℂ} {p : IrrTotal Q} {k : ℕ+} {φ : (Fin m → ℂ) → ℂ}
  {h : SurfaceGroupExtension g →* SL(2, ℝ)} {hh : IsTeichmullerPoint h}

/-- The covariant derivative of a homogeneous holomorphic function of sections. -/
theorem cov_comp (hζ : MDifferentiableAt (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, Fin m → ℂ) ζ p)
    (hφ : DifferentiableAt ℂ φ (ζ p)) (hk : fderiv ℂ φ (ζ p) (ζ p) = (k : ℕ) * φ (ζ p))
    (v : EuclideanSpace ℝ (Fin (moduliDim g n + 1))) :
    Q.cov k (fun p => φ (ζ p)) p v = fderiv ℂ φ (ζ p) fun a => Q.cov 1 (fun p => ζ p a) p v := by
  have h1 : (id (mfderiv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, ℂ) (fun p => φ (ζ p)) p v) : ℂ) =
      fderiv ℂ φ (ζ p) (id (mfderiv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, Fin m → ℂ) ζ p v) :
        Fin m → ℂ) := by
    have h := (hφ.hasFDerivAt.restrictScalars ℝ).hasMFDerivAt.comp p hζ.hasMFDerivAt
    exact congrArg (fun L : EuclideanSpace ℝ (Fin (moduliDim g n + 1)) →L[ℝ] ℂ => L v) h.mfderiv
  have h2 : ∀ a, (id (mfderiv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, Fin m → ℂ) ζ p v) : Fin m → ℂ) a =
      (id (mfderiv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, ℂ) (fun p => ζ p a) p v) : ℂ) := fun a => by
    have h := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => ℂ) a).hasMFDerivAt
      (x := ζ p)).comp p hζ.hasMFDerivAt
    exact (congrArg (fun L : EuclideanSpace ℝ (Fin (moduliDim g n + 1)) →L[ℝ] ℂ => L v)
      h.mfderiv).symm
  have h3 : (fun a => Q.cov 1 (fun p => ζ p a) p v) =
      (id (mfderiv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, Fin m → ℂ) ζ p v) : Fin m → ℂ) +
        ((Q.θ p v : ℝ) * Complex.I : ℂ) • ζ p := funext fun a => by
    rw [Pi.add_apply, h2, Pi.smul_apply, smul_eq_mul]
    simp [QuantumModuli.cov, covDeriv]
  rw [h3, map_add, ← h1, map_smul, hk, smul_eq_mul]
  simp only [QuantumModuli.cov, covDeriv, id]
  push_cast
  congr 1
  ring

/-- Homogeneous holomorphic functions of holomorphic sections are holomorphic sections. -/
theorem isHolomorphicAt_comp
    (hζ : MDifferentiableAt (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, Fin m → ℂ) ζ p)
    (hζh : ∀ a, Q.IsHolomorphicAt h hh 1 (fun p => ζ p a) p)
    (hφ : DifferentiableAt ℂ φ (ζ p)) (hk : fderiv ℂ φ (ζ p) (ζ p) = (k : ℕ) * φ (ζ p)) :
    Q.IsHolomorphicAt h hh k (fun p => φ (ζ p)) p := fun v w hvw => by
  change Q.cov k _ p w = Complex.I * Q.cov k _ p v
  rw [cov_comp hζ hφ hk, cov_comp hζ hφ hk, ← smul_eq_mul, ← map_smul]
  exact congrArg _ (funext fun a => hζh a v w hvw)

end Holomorphic

namespace IsMovingFrame

variable {C : TeichmullerCoordinates g N} {W : Set (EuclideanSpace ℝ (Fin N))}
  {Z : EuclideanSpace ℝ (Fin N) → Q.Total → Fin m → ℂ}
  (hF : IsMovingFrame Q C W Z) {y : EuclideanSpace ℝ (Fin N)} (hy : y ∈ W) {k : ℕ+}
  {s s' : IrrTotal Q → ℂ} (hm : moduliDim g n + 2 = 2 * m)

include hF hy hm

/-- A property of the multiples of the coordinates of the points near `p` holds near the coordinates
of `p`. -/
theorem eventually_frame {A : (Fin m → ℂ) → Prop} {p : IrrTotal Q}
    (h : ∀ᶠ p' in 𝓝 p, ∀ a : ℂ, a ≠ 0 → A (a • Z y p'.1)) : ∀ᶠ z in 𝓝 (Z y p.1), A z := by
  obtain ⟨ρ, σ, hρ, hσ, hρ1, hσp, hx⟩ := exists_polar (T := EuclideanSpace ℝ (Fin N))
    (Z := fun t (p : IrrTotal Q) => Z t p.1) (hF.contMDiffAt_frame hy p)
    (hF.eq_zero_of_smul_add hy p) (by
      rw [← finrank_mul_finrank ℝ ℂ (Fin m → ℂ), Complex.finrank_real_complex, finrank_fin_fun]
      omega)
  have hi : ContinuousAt (fun z : Fin m → ℂ => (y, z)) (Z y p.1) := by fun_prop
  have h1 : ∀ᶠ x in 𝓝 (y, Z y p.1), ρ x ≠ 0 := hρ.continuousAt.eventually_ne (by simp [hρ1])
  have h2 : ∀ᶠ x in 𝓝 (y, Z y p.1), ∀ a : ℂ, a ≠ 0 → A (a • Z y (σ x).1) :=
    hσ.continuousAt.eventually (by rw [hσp]; exact h)
  filter_upwards [hi.eventually hx, hi.eventually h1, hi.eventually h2] with z hz1 hz2 hz3
  have h3 := hz3 (ρ (y, z)) (Complex.ofReal_ne_zero.2 hz2)
  rw [Complex.coe_smul] at h3
  exact hz1 ▸ h3

/-- The function on the cone of a smooth section is smooth. -/
theorem contDiffAt_coneFunction (hs : s ∈ Q.smoothSections k) (p : IrrTotal Q) :
    ContDiffAt ℝ ∞ (coneFunction (fun p : IrrTotal Q => Z y p.1) k s) (Z y p.1) :=
  ContDiffAt.comp (Z y p.1) (g := fun x : (EuclideanSpace ℝ (Fin N) × ℝ) × (Fin m → ℂ) =>
    coneFunction (fun p : IrrTotal Q => Z x.1.1 p.1) k s x.2) (f := fun z => ((y, 0), z))
      (hF.contDiffAt_coneFunction_frame hy hm (fun _ => hs) (hs.1.comp contMDiff_snd) 0 p)
        (by fun_prop)

/-- The function on the cone of a section is determined near a point by its values there. -/
theorem coneFunction_eventuallyEq {k : ℕ}
    (hs : IsHomogeneousAlong (fun p : IrrTotal Q => Z y p.1) k s) {ψ : (Fin m → ℂ) → ℂ}
    {p : IrrTotal Q} (h : ∀ᶠ p' in 𝓝 p, ∀ a : ℂ, a ≠ 0 → ψ (a • Z y p'.1) = a ^ k * s p') :
    coneFunction (fun p : IrrTotal Q => Z y p.1) k s =ᶠ[𝓝 (Z y p.1)] ψ :=
  hF.eventually_frame hy hm (h.mono fun p' hp' a ha => by
    rw [hp' a ha]
    exact hs.coneFunction_apply ha p')

/-- Every vector is the sum of a multiple of the coordinates and of a derivative of them. -/
theorem exists_eq_smul_add (p : IrrTotal Q) (w : Fin m → ℂ) :
    ∃ (r : ℝ) (v : EuclideanSpace ℝ (Fin (moduliDim g n + 1))),
      w = r • Z y p.1 + (id (mfderiv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, Fin m → ℂ)
        (fun p : IrrTotal Q => Z y p.1) p v) : Fin m → ℂ) := by
  let D : EuclideanSpace ℝ (Fin (moduliDim g n + 1)) →L[ℝ] Fin m → ℂ :=
    mfderiv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, Fin m → ℂ) (fun p : IrrTotal Q => Z y p.1) p
  let K : ℝ × EuclideanSpace ℝ (Fin (moduliDim g n + 1)) →ₗ[ℝ] Fin m → ℂ :=
    (LinearMap.toSpanSingleton ℝ _ (Z y p.1)).comp (LinearMap.fst ℝ ℝ _) +
      D.toLinearMap.comp (LinearMap.snd ℝ ℝ _)
  have hK : Function.Injective K := (injective_iff_map_eq_zero K).2 fun x hx => by
    obtain ⟨h1, h2⟩ := hF.eq_zero_of_smul_add hy p x.1 x.2 hx
    exact Prod.ext h1 h2
  obtain ⟨x, hx⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
    rw [finrank_prod, finrank_self, finrank_euclideanSpace_fin,
      ← finrank_mul_finrank ℝ ℂ (Fin m → ℂ), Complex.finrank_real_complex, finrank_fin_fun]
    omega)).1 hK w
  exact ⟨x.1, x.2, hx.symm⟩

/-- The function on the cone of a section is holomorphic where the section is. -/
theorem differentiableAt_coneFunction (hs : s ∈ Q.smoothSections k) {p : IrrTotal Q}
    (hp : Q.IsHolomorphicAt (C.lift y) (C.isTeichmullerPoint_lift y) k s p) :
    DifferentiableAt ℂ (coneFunction (fun p : IrrTotal Q => Z y p.1) k s) (Z y p.1) := by
  have hφ := (hF.contDiffAt_coneFunction hy hm hs p).differentiableAt (by simp)
  have hh := hF.isHomogeneousAlong hy hs
  set φ := coneFunction (fun p : IrrTotal Q => Z y p.1) k s with hφdef
  have hφs : ∀ p : IrrTotal Q, φ (Z y p.1) = s p := fun p => by
    simpa using hh.coneFunction_apply one_ne_zero p
  -- the derivative along the ray and along the moduli space
  have h1 : ∀ r : ℝ, fderiv ℝ φ (Z y p.1) (r • Z y p.1) = (k : ℕ) * r * s p := fun r => by
    rw [← Complex.coe_smul, fderiv_smul_self hφ (k := k), hφs]
    filter_upwards [isOpen_ne.mem_nhds (one_ne_zero (α := ℂ))] with a ha
    exact hh.coneFunction_smul_apply ha _
  have h2 : ∀ v : EuclideanSpace ℝ (Fin (moduliDim g n + 1)),
      fderiv ℝ φ (Z y p.1) (id (mfderiv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, Fin m → ℂ)
        (fun p : IrrTotal Q => Z y p.1) p v) : Fin m → ℂ) =
          (id (mfderiv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, ℂ) s p v) : ℂ) := fun v => by
    have h := hφ.hasFDerivAt.hasMFDerivAt.comp p
      ((hF.contMDiff_frame hy).mdifferentiable (by simp) p).hasMFDerivAt
    have h' : (φ ∘ fun p : IrrTotal Q => Z y p.1) = s := funext hφs
    rw [h'] at h
    exact (congrArg (fun L : EuclideanSpace ℝ (Fin (moduliDim g n + 1)) →L[ℝ] ℂ => L v)
      h.mfderiv).symm
  refine differentiableAt_of_dBar_eq_zero hφ fun a => ?_
  obtain ⟨r, v, hw⟩ := hF.exists_eq_smul_add hy hm p (Pi.single a 1)
  obtain ⟨v', hv'⟩ := exists_rotated (h := C.lift y) (hh := C.isTeichmullerPoint_lift y) p v r
  have hw' : Complex.I • (Pi.single a 1 : Fin m → ℂ) = (Q.θ p v : ℝ) • Z y p.1 +
      (id (mfderiv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, Fin m → ℂ)
        (fun p : IrrTotal Q => Z y p.1) p v') : Fin m → ℂ) := funext fun b => by
    have h3 := hv' 1 _ ((hF.mem_verlindeFibre y hy b).2.1 p)
    rw [PNat.one_coe, Nat.cast_one, one_mul, one_mul] at h3
    rw [hw, Pi.smul_apply, Pi.add_apply, Pi.add_apply, hF.mfderiv_frame_apply hy,
      hF.mfderiv_frame_apply hy, Pi.smul_apply, Pi.smul_apply, Complex.real_smul,
      Complex.real_smul, smul_eq_mul]
    exact h3.symm
  have h4 := hv' k s hp
  rw [dBar, wirtinger, hw', hw, map_add, map_add, h1, h1, h2, h2, smul_eq_mul, smul_eq_mul]
  linear_combination (2⁻¹ * Complex.I) * h4 + (2⁻¹ * ((k : ℕ) * r * s p +
    (id (mfderiv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, ℂ) s p v) : ℂ))) * Complex.I_sq

end IsMovingFrame

end FurtherTheory.Faithful

end
