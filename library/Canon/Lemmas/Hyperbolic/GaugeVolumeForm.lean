/-
The imaginary part of the Chern–Simons density of a gauge is the volume form up to an exact form.
-/
import Canon.Hyperbolic.ChernSimons
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Complex.Basic

/-!
# The imaginary part of the Chern–Simons density

Let `g : H³ → SL(2, ℂ)` lie over the identity, `g p • (0, 1) = p`, and write `θ = g⁻¹ dg`.  Then
the imaginary part of `-1/6 tr (θ³)` is the hyperbolic volume form `dx dy dt / t³` minus half the
exterior derivative of the 2-form `(u, v) ↦ Im tr (θ u (θ v)ᴴ)`.  This 2-form is built from `θ`,
which a gauge makes invariant, so on a closed manifold the imaginary part integrates to the volume.

## Main result

* `Hyperbolic.chernSimonsDensity_im_eq_volumeForm_sub_exact`.
-/

open ComplexConjugate Matrix
open scoped Topology MatrixGroups ContDiff

noncomputable section

namespace Hyperbolic.GaugeVolumeForm

/-- The determinant of three rows. -/
def det₃ {R : Type*} [CommRing R] (a₁ b₁ c₁ a₂ b₂ c₂ a₃ b₃ c₃ : R) : R :=
  a₁ * (b₂ * c₃ - c₂ * b₃) - b₁ * (a₂ * c₃ - c₂ * a₃) + c₁ * (a₂ * b₃ - b₂ * a₃)

/-- The velocity of the orbit of `(0, 1)` under a traceless matrix, as a horizontal part. -/
def horiz (β γ : ℂ) : ℂ := β + conj γ

/-- The pairing `Im tr (A Bᴴ)` of two traceless matrices. -/
def pairing (α β γ α' β' γ' : ℂ) : ℝ := (2 * α * conj α' + β * conj β' + γ * conj γ').im

/-- The pairing of a bracket with a traceless matrix. -/
def bracketPairing (α β γ α' β' γ' α'' β'' γ'' : ℂ) : ℝ :=
  pairing (β * γ' - β' * γ) (2 * (α * β' - α' * β)) (2 * (γ * α' - γ' * α)) α'' β'' γ''

/-- For three traceless matrices the imaginary part of `-1/2 tr (A [B, C])` is the determinant of
their velocities plus half the cyclic sum of `Im tr ([A, B] Cᴴ)`. -/
theorem im_neg_det_eq (α₁ β₁ γ₁ α₂ β₂ γ₂ α₃ β₃ γ₃ : ℂ) :
    (-det₃ α₁ β₁ γ₁ α₂ β₂ γ₂ α₃ β₃ γ₃).im =
      det₃ (horiz β₁ γ₁).re (horiz β₁ γ₁).im (2 * α₁.re) (horiz β₂ γ₂).re (horiz β₂ γ₂).im
          (2 * α₂.re) (horiz β₃ γ₃).re (horiz β₃ γ₃).im (2 * α₃.re) +
        (bracketPairing α₁ β₁ γ₁ α₂ β₂ γ₂ α₃ β₃ γ₃ + bracketPairing α₂ β₂ γ₂ α₃ β₃ γ₃ α₁ β₁ γ₁ +
          bracketPairing α₃ β₃ γ₃ α₁ β₁ γ₁ α₂ β₂ γ₂) / 2 := by
  simp [det₃, horiz, pairing, bracketPairing]
  ring

/-- The horizontal part of the image of a velocity under the differential of a Möbius map at
`(0, 1)`, without its factor. -/
def imageHoriz (c d w : ℂ) (h : ℝ) : ℂ :=
  conj d ^ 2 * w - conj c ^ 2 * conj w + 2 * conj c * conj d * h

/-- The vertical part of the image of a velocity. -/
def imageVert (c d w : ℂ) (h : ℝ) : ℝ :=
  -((Complex.normSq c - Complex.normSq d) * h + 2 * (c * conj d * w).re)

/-- The determinant of the differential of a Möbius map at `(0, 1)`. -/
theorem det₃_image (c d w₁ w₂ w₃ : ℂ) (h₁ h₂ h₃ : ℝ) :
    det₃ (imageHoriz c d w₁ h₁).re (imageHoriz c d w₁ h₁).im (imageVert c d w₁ h₁)
        (imageHoriz c d w₂ h₂).re (imageHoriz c d w₂ h₂).im (imageVert c d w₂ h₂)
        (imageHoriz c d w₃ h₃).re (imageHoriz c d w₃ h₃).im (imageVert c d w₃ h₃) =
      (Complex.normSq c + Complex.normSq d) ^ 3 *
        det₃ w₁.re w₁.im h₁ w₂.re w₂.im h₂ w₃.re w₃.im h₃ := by
  simp [det₃, imageHoriz, imageVert, pow_two, Complex.normSq_apply]
  ring

variable {g : UpperHalfSpace → SL(2, ℂ)} {x u v w : ℂ × ℝ}

/-- An entry of a map of `H³` to `SL(2, ℂ)`. -/
def entry (g : UpperHalfSpace → SL(2, ℂ)) (i j : Fin 2) (x : ℂ × ℝ) : ℂ := gaugeEntries g x i j

/-- The entry `(0, 0)` of `g⁻¹ dg`. -/
def formA (g : UpperHalfSpace → SL(2, ℂ)) (v x : ℂ × ℝ) : ℂ :=
  entry g 1 1 x * fderiv ℝ (entry g 0 0) x v - entry g 0 1 x * fderiv ℝ (entry g 1 0) x v

/-- The entry `(0, 1)` of `g⁻¹ dg`. -/
def formB (g : UpperHalfSpace → SL(2, ℂ)) (v x : ℂ × ℝ) : ℂ :=
  entry g 1 1 x * fderiv ℝ (entry g 0 1) x v - entry g 0 1 x * fderiv ℝ (entry g 1 1) x v

/-- The entry `(1, 0)` of `g⁻¹ dg`. -/
def formC (g : UpperHalfSpace → SL(2, ℂ)) (v x : ℂ × ℝ) : ℂ :=
  entry g 0 0 x * fderiv ℝ (entry g 1 0) x v - entry g 1 0 x * fderiv ℝ (entry g 0 0) x v

theorem det_entry (g : UpperHalfSpace → SL(2, ℂ)) (hx : 0 < x.2) :
    entry g 0 0 x * entry g 1 1 x - entry g 0 1 x * entry g 1 0 x = 1 := by
  have h := Matrix.SpecialLinearGroup.det_coe (g (UpperHalfSpace.mk x.1 x.2 hx))
  rw [Matrix.det_fin_two] at h
  simpa [entry, gaugeEntries, hx] using h

theorem contDiffAt_entry (hg : ContDiffAt ℝ 2 (gaugeEntries g) x) (i j : Fin 2) :
    ContDiffAt ℝ 2 (entry g i j) x :=
  (contDiffAt_pi.1 ((contDiffAt_pi.1 hg) i)) j

theorem hasFDerivAt_entry (hg : ContDiffAt ℝ 2 (gaugeEntries g) x) (i j : Fin 2) :
    HasFDerivAt (entry g i j) (fderiv ℝ (entry g i j) x) x :=
  ((contDiffAt_entry hg i j).differentiableAt (by simp)).hasFDerivAt

theorem fderiv_entry (hg : DifferentiableAt ℝ (gaugeEntries g) x) (i j : Fin 2) (v : ℂ × ℝ) :
    fderiv ℝ (gaugeEntries g) x v i j = fderiv ℝ (entry g i j) x v := by
  have h := (hasFDerivAt_pi'.1 ((hasFDerivAt_pi'.1 hg.hasFDerivAt) i)) j
  exact (DFunLike.congr_fun h.fderiv v).symm

theorem eventually_pos (hx : 0 < x.2) : ∀ᶠ y in 𝓝 x, 0 < y.2 :=
  continuous_snd.continuousAt.eventually_mem (Ioi_mem_nhds hx)

/-- `g⁻¹ dg` is traceless. -/
theorem trace_form (hx : 0 < x.2) (hg : ContDiffAt ℝ 2 (gaugeEntries g) x) (v : ℂ × ℝ) :
    -entry g 1 0 x * fderiv ℝ (entry g 0 1) x v + entry g 0 0 x * fderiv ℝ (entry g 1 1) x v =
      -formA g v x := by
  have h := hasFDerivAt_entry hg
  have h' := ((h 0 0).mul (h 1 1)).sub ((h 0 1).mul (h 1 0))
  have hc : (fun y => entry g 0 0 y * entry g 1 1 y - entry g 0 1 y * entry g 1 0 y) =ᶠ[𝓝 x]
      fun _ => (1 : ℂ) := by
    filter_upwards [eventually_pos hx] with y hy
    exact det_entry g hy
  have e := DFunLike.congr_fun ((h'.congr_of_eventuallyEq hc.symm).unique
    (hasFDerivAt_const (1 : ℂ) x)) v
  simp [formA] at e ⊢
  linear_combination e

/-- The matrix `g⁻¹ dg` by its entries. -/
theorem form_eq (hx : 0 < x.2) (hg : ContDiffAt ℝ 2 (gaugeEntries g) x) (v : ℂ × ℝ) :
    (Matrix.of (gaugeEntries g x))⁻¹ * Matrix.of (fderiv ℝ (gaugeEntries g) x v) =
      !![formA g v x, formB g v x; formC g v x, -formA g v x] := by
  have hd : (Matrix.of (gaugeEntries g x)).det = 1 := by
    rw [Matrix.det_fin_two]; exact det_entry g hx
  have ht := trace_form hx hg v
  have hdiff := hg.differentiableAt (by simp)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.inv_def, hd, Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
      fderiv_entry hdiff, ← show ∀ i j, entry g i j x = gaugeEntries g x i j from fun _ _ => rfl,
      formA, formB, formC] at ht ⊢
  · ring
  · ring
  · ring
  · linear_combination ht

/-- The differentials of the entries from `g⁻¹ dg`. -/
theorem fderiv_entry_eq (hx : 0 < x.2) (hg : ContDiffAt ℝ 2 (gaugeEntries g) x) (v : ℂ × ℝ) :
    fderiv ℝ (entry g 0 0) x v = entry g 0 0 x * formA g v x + entry g 0 1 x * formC g v x ∧
    fderiv ℝ (entry g 0 1) x v = entry g 0 0 x * formB g v x - entry g 0 1 x * formA g v x ∧
    fderiv ℝ (entry g 1 0) x v = entry g 1 0 x * formA g v x + entry g 1 1 x * formC g v x ∧
    fderiv ℝ (entry g 1 1) x v = entry g 1 0 x * formB g v x - entry g 1 1 x * formA g v x := by
  have hd := det_entry g hx
  have ht := trace_form hx hg v
  simp only [formA, formB, formC] at ht ⊢
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination -(fderiv ℝ (entry g 0 0) x v) * hd
  · linear_combination -(fderiv ℝ (entry g 0 1) x v) * hd + (entry g 0 1 x) * ht
  · linear_combination -(fderiv ℝ (entry g 1 0) x v) * hd
  · linear_combination -(fderiv ℝ (entry g 1 1) x v) * hd + (entry g 1 1 x) * ht

/-- Over the identity the velocities of `g⁻¹ dg` span the volume `1 / t³`. -/
theorem det₃_velocity (hx : 0 < x.2) (hg : ContDiffAt ℝ 2 (gaugeEntries g) x)
    (hover : ∀ p, moebius (g p) (UpperHalfSpace.mk 0 1 one_pos) = p) :
    let e₁ : ℂ × ℝ := (1, 0); let e₂ : ℂ × ℝ := (Complex.I, 0); let e₃ : ℂ × ℝ := (0, 1)
    det₃ (horiz (formB g e₁ x) (formC g e₁ x)).re (horiz (formB g e₁ x) (formC g e₁ x)).im
      (2 * (formA g e₁ x).re) (horiz (formB g e₂ x) (formC g e₂ x)).re
      (horiz (formB g e₂ x) (formC g e₂ x)).im (2 * (formA g e₂ x).re)
      (horiz (formB g e₃ x) (formC g e₃ x)).re (horiz (formB g e₃ x) (formC g e₃ x)).im
      (2 * (formA g e₃ x).re) = 1 / x.2 ^ 3 := by
  intro e₁ e₂ e₃
  let N : ℂ × ℝ → ℂ := fun y => entry g 1 0 y * conj (entry g 1 0 y) +
    entry g 1 1 y * conj (entry g 1 1 y)
  let P : ℂ × ℝ → ℂ := fun y => entry g 0 1 y * conj (entry g 1 1 y) +
    entry g 0 0 y * conj (entry g 1 0 y)
  have heq : ∀ y : ℂ × ℝ, 0 < y.2 → P y = y.1 * N y ∧ N y * (y.2 : ℂ) = 1 := by
    intro y hy
    have h := hover (UpperHalfSpace.mk y.1 y.2 hy)
    set M := g (UpperHalfSpace.mk y.1 y.2 hy) with hM
    have hz : (M 0 1 * conj (M 1 1) + M 0 0 * conj (M 1 0)) /
        ((Complex.normSq (M 1 1) + Complex.normSq (M 1 0) : ℝ) : ℂ) = y.1 := by
      simpa [moebius, HSMul.hSMul, SMul.smul, poincareExtension] using
        congrArg UpperHalfSpace.z h
    have ht : 1 / (Complex.normSq (M 1 1) + Complex.normSq (M 1 0)) = y.2 := by
      simpa [moebius, HSMul.hSMul, SMul.smul, poincareExtension] using
        congrArg UpperHalfSpace.t h
    have hne : Complex.normSq (M 1 1) + Complex.normSq (M 1 0) ≠ 0 := by
      intro h0; rw [h0, div_zero] at ht; exact hy.ne ht
    have hN : N y = ((Complex.normSq (M 1 1) + Complex.normSq (M 1 0) : ℝ) : ℂ) := by
      simp [N, entry, gaugeEntries, hy, ← hM, Complex.mul_conj, add_comm]
    have hne' : N y ≠ 0 := by rw [hN]; exact_mod_cast hne
    refine ⟨?_, ?_⟩
    · rw [← hz, ← hN, div_mul_cancel₀ _ hne']
      simp [P, entry, gaugeEntries, hy, ← hM]
    · rw [hN, ← ht]
      push_cast
      field_simp
      exact div_self (by exact_mod_cast hne)
  have h := hasFDerivAt_entry hg
  have hc := fun i j => Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp x (h i j)
  have hdN := ((h 1 0).mul (hc 1 0)).add ((h 1 1).mul (hc 1 1))
  have hdP := ((h 0 1).mul (hc 1 1)).add ((h 0 0).mul (hc 1 0))
  have h1 : HasFDerivAt (fun y : ℂ × ℝ => y.1) (ContinuousLinearMap.fst ℝ ℂ ℝ) x :=
    hasFDerivAt_fst
  have h2 : HasFDerivAt (fun y : ℂ × ℝ => (y.2 : ℂ))
      (Complex.ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℝ)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x hasFDerivAt_snd
  have hev := eventually_pos hx
  have eP := fun v => DFunLike.congr_fun
    (hdP.unique ((h1.mul hdN).congr_of_eventuallyEq (hev.mono fun y hy => (heq y hy).1))) v
  have eN := fun v => DFunLike.congr_fun (((hdN.mul h2).congr_of_eventuallyEq
    (hev.mono fun y hy => (heq y hy).2.symm)).unique (hasFDerivAt_const (1 : ℂ) x)) v
  obtain ⟨hP0, hN0⟩ := heq x hx
  have key : ∀ v : ℂ × ℝ,
      v.1 = (x.2 : ℂ) ^ 2 * imageHoriz (entry g 1 0 x) (entry g 1 1 x)
          (horiz (formB g v x) (formC g v x)) (2 * (formA g v x).re) ∧
        v.2 = x.2 ^ 2 * imageVert (entry g 1 0 x) (entry g 1 1 x)
          (horiz (formB g v x) (formC g v x)) (2 * (formA g v x).re) := by
    intro v
    obtain ⟨ha, hb, hc', hd'⟩ := fderiv_entry_eq hx hg v
    have eP' := eP v
    have eN' := eN v
    simp [ha, hb, hc', hd', N, P, map_mul] at eP' eN' hP0 hN0
    have hdet := det_entry g hx
    have hdet' : conj (entry g 0 0 x) * conj (entry g 1 1 x) -
        conj (entry g 0 1 x) * conj (entry g 1 0 x) = 1 := by
      simpa using congrArg conj hdet
    have hre : ((2 * (formA g v x).re : ℝ) : ℂ) = formA g v x + conj (formA g v x) := by
      rw [Complex.add_conj]
    constructor
    · simp only [imageHoriz, horiz, hre, map_add, Complex.conj_conj]
      grobner
    · apply Complex.ofReal_injective
      have hv : ∀ c : ℂ, ((2 * c.re : ℝ) : ℂ) = c + conj c := fun c => (Complex.add_conj c).symm
      simp only [imageVert, Complex.ofReal_neg, Complex.ofReal_add, Complex.ofReal_mul,
        Complex.ofReal_sub, Complex.ofReal_pow, ← Complex.mul_conj] at hre ⊢
      rw [← Complex.ofReal_mul 2, ← Complex.ofReal_mul 2, hv, hv]
      simp only [horiz, map_add, map_mul, Complex.conj_conj]
      grobner
  have hdet3 := det₃_image (entry g 1 0 x) (entry g 1 1 x)
    (horiz (formB g e₁ x) (formC g e₁ x)) (horiz (formB g e₂ x) (formC g e₂ x))
    (horiz (formB g e₃ x) (formC g e₃ x))
    (2 * (formA g e₁ x).re) (2 * (formA g e₂ x).re) (2 * (formA g e₃ x).re)
  have hN : (Complex.normSq (entry g 1 0 x) + Complex.normSq (entry g 1 1 x)) * x.2 = 1 := by
    have := hN0
    simp only [N, Complex.mul_conj] at this
    exact_mod_cast this
  have comp : ∀ v : ℂ × ℝ, v.1.re = x.2 ^ 2 * (imageHoriz (entry g 1 0 x) (entry g 1 1 x)
        (horiz (formB g v x) (formC g v x)) (2 * (formA g v x).re)).re ∧
      v.1.im = x.2 ^ 2 * (imageHoriz (entry g 1 0 x) (entry g 1 1 x)
        (horiz (formB g v x) (formC g v x)) (2 * (formA g v x).re)).im := fun v => by
    have h := (key v).1
    rw [← Complex.ofReal_pow] at h
    exact ⟨(congrArg Complex.re h).trans (Complex.re_ofReal_mul _ _),
      (congrArg Complex.im h).trans (Complex.im_ofReal_mul _ _)⟩
  have hone : ∀ r₁ i₁ t₁ r₂ i₂ t₂ r₃ i₃ t₃ : ℝ, e₁.1.re = r₁ → e₁.1.im = i₁ → e₁.2 = t₁ →
      e₂.1.re = r₂ → e₂.1.im = i₂ → e₂.2 = t₂ → e₃.1.re = r₃ → e₃.1.im = i₃ → e₃.2 = t₃ →
      det₃ r₁ i₁ t₁ r₂ i₂ t₂ r₃ i₃ t₃ = 1 := by
    rintro _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl
    simp [e₁, e₂, e₃, det₃]
  have hone := hone _ _ _ _ _ _ _ _ _ (comp e₁).1 (comp e₁).2 (key e₁).2 (comp e₂).1 (comp e₂).2
    (key e₂).2 (comp e₃).1 (comp e₃).2 (key e₃).2
  set D := det₃ (horiz (formB g e₁ x) (formC g e₁ x)).re
    (horiz (formB g e₁ x) (formC g e₁ x)).im (2 * (formA g e₁ x).re)
    (horiz (formB g e₂ x) (formC g e₂ x)).re
    (horiz (formB g e₂ x) (formC g e₂ x)).im (2 * (formA g e₂ x).re)
    (horiz (formB g e₃ x) (formC g e₃ x)).re (horiz (formB g e₃ x) (formC g e₃ x)).im
    (2 * (formA g e₃ x).re)
  set n := Complex.normSq (entry g 1 0 x) + Complex.normSq (entry g 1 1 x)
  rw [eq_div_iff (pow_ne_zero 3 hx.ne')]
  simp only [det₃] at hone hdet3
  linear_combination hone - x.2 ^ 6 * hdet3 -
    (x.2 ^ 3 * D * ((n * x.2) ^ 2 + n * x.2 + 1)) * hN

/-- The exterior derivative of `g⁻¹ dg`, entry by entry. -/
theorem fderiv_form_sub (hx : 0 < x.2) (hg : ContDiffAt ℝ 2 (gaugeEntries g) x) (u v : ℂ × ℝ) :
    fderiv ℝ (formA g v) x u - fderiv ℝ (formA g u) x v =
        -(formB g u x * formC g v x - formB g v x * formC g u x) ∧
    fderiv ℝ (formB g v) x u - fderiv ℝ (formB g u) x v =
        -(2 * (formA g u x * formB g v x - formA g v x * formB g u x)) ∧
    fderiv ℝ (formC g v) x u - fderiv ℝ (formC g u) x v =
        -(2 * (formC g u x * formA g v x - formC g v x * formA g u x)) := by
  have h := hasFDerivAt_entry hg
  have h2 : ∀ i j (v : ℂ × ℝ), HasFDerivAt (fun y => fderiv ℝ (entry g i j) y v)
      ((fderiv ℝ (fderiv ℝ (entry g i j)) x).flip v) x := fun i j v => by
    have hd := ((contDiffAt_entry hg i j).fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
    simpa using hd.hasFDerivAt.clm_apply (hasFDerivAt_const v x)
  have hs : ∀ i j (u v : ℂ × ℝ), fderiv ℝ (fderiv ℝ (entry g i j)) x u v =
      fderiv ℝ (fderiv ℝ (entry g i j)) x v u :=
    fun i j => (contDiffAt_entry hg i j).isSymmSndFDerivAt (by simp)
  have hA : ∀ v, fderiv ℝ (formA g v) x = _ := fun v =>
    (((h 1 1).mul (h2 0 0 v)).sub ((h 0 1).mul (h2 1 0 v))).fderiv
  have hB : ∀ v, fderiv ℝ (formB g v) x = _ := fun v =>
    (((h 1 1).mul (h2 0 1 v)).sub ((h 0 1).mul (h2 1 1 v))).fderiv
  have hC : ∀ v, fderiv ℝ (formC g v) x = _ := fun v =>
    (((h 0 0).mul (h2 1 0 v)).sub ((h 1 0).mul (h2 0 0 v))).fderiv
  obtain ⟨au, bu, cu, du⟩ := fderiv_entry_eq hx hg u
  obtain ⟨av, bv, cv, dv⟩ := fderiv_entry_eq hx hg v
  have hd := det_entry g hx
  rw [hA, hA, hB, hB, hC, hC]
  simp [hs 0 0 v u, hs 0 1 v u, hs 1 0 v u, hs 1 1 v u, au, bu, cu, du, av, bv, cv, dv]
  refine ⟨?_, ?_, ?_⟩ <;> grobner

/-- The pairing of the values of `g⁻¹ dg` on two vectors, with its differential. -/
theorem fderiv_pairing (hg : ContDiffAt ℝ 2 (gaugeEntries g) x) (u v w : ℂ × ℝ) :
    fderiv ℝ (fun y => pairing (formA g u y) (formB g u y) (formC g u y)
        (formA g v y) (formB g v y) (formC g v y)) x w =
      pairing (fderiv ℝ (formA g u) x w) (fderiv ℝ (formB g u) x w) (fderiv ℝ (formC g u) x w)
          (formA g v x) (formB g v x) (formC g v x) +
        pairing (formA g u x) (formB g u x) (formC g u x)
          (fderiv ℝ (formA g v) x w) (fderiv ℝ (formB g v) x w) (fderiv ℝ (formC g v) x w) := by
  have h1 : ∀ i j, DifferentiableAt ℝ (entry g i j) x := fun i j =>
    (contDiffAt_entry hg i j).differentiableAt (by simp)
  have h2 : ∀ i j v, DifferentiableAt ℝ (fun y => fderiv ℝ (entry g i j) y v) x := fun i j v =>
    (((contDiffAt_entry hg i j).fderiv_right (m := 1) le_rfl).differentiableAt
        one_ne_zero).clm_apply
      (differentiableAt_const v)
  have dA : ∀ v, HasFDerivAt (formA g v) (fderiv ℝ (formA g v) x) x := fun v =>
    (((h1 1 1).mul (h2 0 0 v)).sub ((h1 0 1).mul (h2 1 0 v))).hasFDerivAt
  have dB : ∀ v, HasFDerivAt (formB g v) (fderiv ℝ (formB g v) x) x := fun v =>
    (((h1 1 1).mul (h2 0 1 v)).sub ((h1 0 1).mul (h2 1 1 v))).hasFDerivAt
  have dC : ∀ v, HasFDerivAt (formC g v) (fderiv ℝ (formC g v) x) x := fun v =>
    (((h1 0 0).mul (h2 1 0 v)).sub ((h1 1 0).mul (h2 0 0 v))).hasFDerivAt
  have cc : ∀ {f : ℂ × ℝ → ℂ} {f'}, HasFDerivAt f f' x →
      HasFDerivAt (fun y => conj (f y)) (Complex.conjCLE.toContinuousLinearMap.comp f') x :=
    fun h => Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp x h
  have h := Complex.imCLM.hasFDerivAt.comp x
    (((((dA u).const_mul 2).mul (cc (dA v))).add ((dB u).mul (cc (dB v)))).add
      ((dC u).mul (cc (dC v))))
  refine (DFunLike.congr_fun (HasFDerivAt.fderiv (h.congr_of_eventuallyEq ?_)) w).trans ?_
  · exact Filter.Eventually.of_forall fun y => by simp [pairing]
  · simp [pairing]
    ring

/-- `Im tr (θ u (θ v)ᴴ)` by the entries of `θ`. -/
theorem trace_mul_conjTranspose_im (hx : 0 < x.2) (hg : ContDiffAt ℝ 2 (gaugeEntries g) x)
    (u v : ℂ × ℝ) :
    (((Matrix.of (gaugeEntries g x))⁻¹ * Matrix.of (fderiv ℝ (gaugeEntries g) x u)) *
        ((Matrix.of (gaugeEntries g x))⁻¹ * Matrix.of (fderiv ℝ (gaugeEntries g) x v))ᴴ).trace.im =
      pairing (formA g u x) (formB g u x) (formC g u x)
        (formA g v x) (formB g v x) (formC g v x) := by
  rw [form_eq hx hg u, form_eq hx hg v]
  simp [Matrix.trace_fin_two, Matrix.vecMul, dotProduct, pairing]
  ring

end GaugeVolumeForm

open GaugeVolumeForm

/-- **The imaginary part of the form is the volume form up to an exact form.**  Let the smooth map
`g : H³ → SL(2, ℂ)` lie over the identity, `g p • (0, 1) = p`, put `θ = g⁻¹ dg` and let
`η u v = Im tr (θ u (θ v)ᴴ)`.  Then the imaginary part of the coefficient of `dx dy dt` in
`-1/6 tr (θ³)` is `1 / t³` minus half the coefficient of the exterior derivative of `η`. -/
theorem chernSimonsDensity_im_eq_volumeForm_sub_exact {g : UpperHalfSpace → SL(2, ℂ)}
    (hg : ContDiffOn ℝ ∞ (gaugeEntries g) {x | 0 < x.2})
    (hover : ∀ p, moebius (g p) (UpperHalfSpace.mk 0 1 one_pos) = p) {x : ℂ × ℝ} (hx : 0 < x.2) :
    let η : ℂ × ℝ → ℂ × ℝ → ℂ × ℝ → ℝ := fun u v y =>
      (((Matrix.of (gaugeEntries g y))⁻¹ * Matrix.of (fderiv ℝ (gaugeEntries g) y u)) *
        ((Matrix.of (gaugeEntries g y))⁻¹ * Matrix.of (fderiv ℝ (gaugeEntries g) y v))ᴴ).trace.im
    (chernSimonsDensity g x).im = 1 / x.2 ^ 3 -
      1 / 2 * (fderiv ℝ (η (Complex.I, 0) (0, 1)) x (1, 0) +
        fderiv ℝ (η (0, 1) (1, 0)) x (Complex.I, 0) +
        fderiv ℝ (η (1, 0) (Complex.I, 0)) x (0, 1)) := by
  intro η
  have hopen : IsOpen {y : ℂ × ℝ | 0 < y.2} := isOpen_lt continuous_const continuous_snd
  have hat : ∀ y : ℂ × ℝ, 0 < y.2 → ContDiffAt ℝ 2 (gaugeEntries g) y := fun y hy =>
    (hg.contDiffAt (hopen.mem_nhds hy)).of_le (WithTop.coe_le_coe.2 le_top)
  have hη : ∀ u v w : ℂ × ℝ, fderiv ℝ (η u v) x w = fderiv ℝ (fun y => pairing (formA g u y)
      (formB g u y) (formC g u y) (formA g v y) (formB g v y) (formC g v y)) x w := fun u v w => by
    rw [Filter.EventuallyEq.fderiv_eq]
    filter_upwards [eventually_pos hx] with y hy
    exact trace_mul_conjTranspose_im hy (hat y hy) u v
  have hdens : chernSimonsDensity g x =
      -det₃ (formA g (1, 0) x) (formB g (1, 0) x) (formC g (1, 0) x)
        (formA g (Complex.I, 0) x) (formB g (Complex.I, 0) x) (formC g (Complex.I, 0) x)
        (formA g (0, 1) x) (formB g (0, 1) x) (formC g (0, 1) x) := by
    rw [chernSimonsDensity]
    simp only [form_eq hx (hat x hx)]
    simp [det₃, Matrix.trace_fin_two]
    ring
  rw [hdens, im_neg_det_eq, det₃_velocity hx (hat x hx) hover, hη, hη, hη,
    fderiv_pairing (hat x hx), fderiv_pairing (hat x hx), fderiv_pairing (hat x hx)]
  obtain ⟨a₁, b₁, c₁⟩ := fderiv_form_sub hx (hat x hx) (1, 0) (Complex.I, 0)
  obtain ⟨a₂, b₂, c₂⟩ := fderiv_form_sub hx (hat x hx) (Complex.I, 0) (0, 1)
  obtain ⟨a₃, b₃, c₃⟩ := fderiv_form_sub hx (hat x hx) (0, 1) (1, 0)
  rw [sub_eq_iff_eq_add] at a₁ b₁ c₁ a₂ b₂ c₂ a₃ b₃ c₃
  rw [a₁, b₁, c₁, a₂, b₂, c₂, a₃, b₃, c₃]
  simp [bracketPairing, pairing]
  ring

end Hyperbolic
