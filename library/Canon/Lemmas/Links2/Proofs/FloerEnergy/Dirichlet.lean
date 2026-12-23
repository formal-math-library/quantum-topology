/-
The Dirichlet integral of the proofs and the official energy.
-/
import Canon.FloerAnalysis.Energy
import Canon.Lemmas.FloerAnalysis.CPT.Chain
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.Riemannian.Basic

/-!
# The Dirichlet integral of the compactness proofs and the official energy

The compactness proofs read a map of the strip into a Riemannian manifold in a Euclidean space, to
which the manifold is mapped isometrically, and integrate the squared operator norm of the
derivative, for the maximum norm on the plane of the strip: `FloerAnalysis.dirichletIntegral`.  The
official `FloerAnalysis.energy` is half the integral of the squared Hilbert-Schmidt norm.

For conformal maps, such as the pseudoholomorphic ones for a Hermitian metric, the first is twice
the second.  For every differentiable map it lies between two and four times the energy, and both
factors occur, so the two notions differ on maps that are not conformal.

## Main statements

* `Published2.Links.FloerEnergy.dirichletIntegral_eq_two_mul_energy`: conformal maps.
* `Published2.Links.FloerEnergy.dirichletIntegral_eq_two_mul_energy_of_holomorphic`:
  pseudoholomorphic maps.
* `Published2.Links.FloerEnergy.two_mul_energy_le_dirichletIntegral`,
  `Published2.Links.FloerEnergy.dirichletIntegral_le_four_mul_energy`: all differentiable maps.
* `Published2.Links.FloerEnergy.exists_energy_eq_dirichletIntegral_ne`: two maps with the same
  energy and different Dirichlet integrals.
-/

open MeasureTheory Set
open scoped Manifold ContDiff ENNReal RealInnerProductSpace

noncomputable section

namespace Published2.Links.FloerEnergy

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- The operator norm of a linear map of the plane with the maximum norm into a Euclidean space, in
terms of the images of the two unit vectors. -/
theorem norm_sq_eq (L : ℝ × ℝ →L[ℝ] W) :
    ‖L‖ ^ 2 = ‖L (1, 0)‖ ^ 2 + ‖L (0, 1)‖ ^ 2 + 2 * |⟪L (1, 0), L (0, 1)⟫| := by
  have key : ∀ s t : ℝ, ‖L (s, t)‖ ^ 2 =
      s ^ 2 * ‖L (1, 0)‖ ^ 2 + t ^ 2 * ‖L (0, 1)‖ ^ 2 + 2 * (s * t * ⟪L (1, 0), L (0, 1)⟫) := by
    intro s t
    have h : L (s, t) = s • L (1, 0) + t • L (0, 1) := by
      rw [← map_smul, ← map_smul, ← map_add]
      simp
    rw [h, norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
      mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    ring
  have hpos : 0 ≤ ‖L (1, 0)‖ ^ 2 + ‖L (0, 1)‖ ^ 2 + 2 * |⟪L (1, 0), L (0, 1)⟫| := by positivity
  refine le_antisymm ?_ ?_
  · rw [← Real.sq_sqrt hpos]
    refine pow_le_pow_left₀ (norm_nonneg _) (L.opNorm_le_bound (Real.sqrt_nonneg _) fun v => ?_) 2
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt hpos, key v.1 v.2]
    have h1 : v.1 ^ 2 ≤ ‖v‖ ^ 2 := sq_le_sq.2 (by simpa using norm_fst_le v)
    have h2 : v.2 ^ 2 ≤ ‖v‖ ^ 2 := sq_le_sq.2 (by simpa using norm_snd_le v)
    have h3 : v.1 * v.2 * ⟪L (1, 0), L (0, 1)⟫ ≤ ‖v‖ ^ 2 * |⟪L (1, 0), L (0, 1)⟫| := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_mul, sq]
      gcongr
      · simpa using norm_fst_le v
      · simpa using norm_snd_le v
    nlinarith [sq_nonneg ‖L (1, 0)‖, sq_nonneg ‖L (0, 1)‖]
  · have hle : ∀ t : ℝ, |t| = 1 → ‖L (1, t)‖ ^ 2 ≤ ‖L‖ ^ 2 := fun t ht => by
      refine pow_le_pow_left₀ (norm_nonneg _) ((L.le_opNorm _).trans ?_) 2
      simp [Prod.norm_def, ht]
    rcases abs_cases ⟪L (1, 0), L (0, 1)⟫ with h | h
    · have := hle 1 (by simp)
      rw [key] at this
      linarith
    · have := hle (-1) (by simp)
      rw [key] at this
      linarith

/-- The part of the open strip `0 < s < 1` of the complex plane, with the coordinate `s + i t`,
whose time `t` lies in `A`. -/
def stripPart (A : Set ℝ) : Set ℂ :=
  {z | z.re ∈ Ioo (0 : ℝ) 1 ∧ z.im ∈ A}

section Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {g : Bundle.ContMDiffRiemannianMetric I ∞ E fun x : M => TangentSpace I x}
  {e : M → W} {u : ℂ → M}

/-- The map `e` of a Riemannian manifold into a Euclidean space is *isometric*: it is differentiable
and the metric of the manifold is the pullback of the standard one. -/
structure IsIsometric (g : Bundle.ContMDiffRiemannianMetric I ∞ E fun x : M => TangentSpace I x)
    (e : M → W) : Prop where
  mdifferentiable : MDifferentiable I 𝓘(ℝ, W) e
  inner_eq : ∀ (x : M) (v w : TangentSpace I x), (riemannianMetricVectorSpace W).inner (e x)
    (mfderiv I 𝓘(ℝ, W) e x v) (mfderiv I 𝓘(ℝ, W) e x w) = g.inner x v w

/-- The integrand of the Dirichlet integral of a map of the strip, read in a Euclidean space, in
terms of the metric of the manifold. -/
theorem norm_fderiv_sq_eq (he : IsIsometric g e) {z : ℝ × ℝ}
    (hu : MDifferentiableAt 𝓘(ℝ, ℂ) I u (Complex.equivRealProdCLM.symm z)) :
    ‖fderiv ℝ (e ∘ u ∘ Complex.equivRealProdCLM.symm) z‖ ^ 2 =
      g.inner (u (Complex.equivRealProdCLM.symm z))
          (mfderiv 𝓘(ℝ, ℂ) I u (Complex.equivRealProdCLM.symm z) (1 : ℂ))
          (mfderiv 𝓘(ℝ, ℂ) I u (Complex.equivRealProdCLM.symm z) (1 : ℂ)) +
        g.inner (u (Complex.equivRealProdCLM.symm z))
          (mfderiv 𝓘(ℝ, ℂ) I u (Complex.equivRealProdCLM.symm z) Complex.I)
          (mfderiv 𝓘(ℝ, ℂ) I u (Complex.equivRealProdCLM.symm z) Complex.I) +
        2 * |g.inner (u (Complex.equivRealProdCLM.symm z))
          (mfderiv 𝓘(ℝ, ℂ) I u (Complex.equivRealProdCLM.symm z) (1 : ℂ))
          (mfderiv 𝓘(ℝ, ℂ) I u (Complex.equivRealProdCLM.symm z) Complex.I)| := by
  set w := Complex.equivRealProdCLM.symm z with hw
  have h : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, W) (e ∘ u) w
      ((mfderiv I 𝓘(ℝ, W) e (u w)).comp (mfderiv 𝓘(ℝ, ℂ) I u w)) :=
    (he.mdifferentiable (u w)).hasMFDerivAt.comp w hu.hasMFDerivAt
  have h' : ∀ v : ℝ × ℝ, fderiv ℝ (e ∘ u ∘ Complex.equivRealProdCLM.symm) z v =
      mfderiv I 𝓘(ℝ, W) e (u w) (mfderiv 𝓘(ℝ, ℂ) I u w (Complex.equivRealProdCLM.symm v)) :=
    fun v => by
    have := (h.hasFDerivAt.comp z (Complex.equivRealProdCLM.symm.hasFDerivAt (x := z))).fderiv
    exact DFunLike.congr_fun this v
  have h1 : Complex.equivRealProdCLM.symm ((1 : ℝ), (0 : ℝ)) = 1 := by
    apply Complex.ext <;> simp
  have h2 : Complex.equivRealProdCLM.symm ((0 : ℝ), (1 : ℝ)) = Complex.I := by
    apply Complex.ext <;> simp
  rw [norm_sq_eq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, h', h', h1, h2,
    ← he.inner_eq, ← he.inner_eq, ← he.inner_eq]
  rfl

/-- Twice the energy of a map of the strip, in the real coordinates of the strip. -/
theorem two_mul_energy_eq (g : Bundle.ContMDiffRiemannianMetric I ∞ E fun x : M => TangentSpace I x)
    (u : ℂ → M) (A : Set ℝ) :
    2 * FloerAnalysis.energy g (stripPart A) u = ∫⁻ z in Ioo (0 : ℝ) 1 ×ˢ A, ENNReal.ofReal
      (g.inner (u (Complex.equivRealProdCLM.symm z))
          (mfderiv 𝓘(ℝ, ℂ) I u (Complex.equivRealProdCLM.symm z) (1 : ℂ))
          (mfderiv 𝓘(ℝ, ℂ) I u (Complex.equivRealProdCLM.symm z) (1 : ℂ)) +
        g.inner (u (Complex.equivRealProdCLM.symm z))
          (mfderiv 𝓘(ℝ, ℂ) I u (Complex.equivRealProdCLM.symm z) Complex.I)
          (mfderiv 𝓘(ℝ, ℂ) I u (Complex.equivRealProdCLM.symm z) Complex.I)) := by
  rw [FloerAnalysis.energy, ← mul_assoc, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top,
    one_mul, ← Complex.volume_preserving_equiv_real_prod.setLIntegral_comp_preimage_emb
      Complex.measurableEquivRealProd.measurableEmbedding]
  rfl

/-- What holds on the open strip holds almost everywhere on every part of it. -/
theorem ae_strip {P : ℝ × ℝ → Prop} (h : ∀ z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ), P z) (A : Set ℝ) :
    ∀ᵐ z ∂volume.restrict (Ioo (0 : ℝ) 1 ×ˢ A), P z :=
  ae_mono (Measure.restrict_mono (prod_mono subset_rfl (subset_univ A)) le_rfl)
    (ae_restrict_of_forall_mem (measurableSet_Ioo.prod MeasurableSet.univ) h)

/-- A point of the open strip in its complex coordinate. -/
theorem symm_mem_stripPart {z : ℝ × ℝ} (hz : z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) :
    Complex.equivRealProdCLM.symm z ∈ stripPart univ :=
  ⟨by simpa using hz.1, mem_univ _⟩

/-- **Conformal maps.**  Let `u` be a differentiable map of the open strip into a Riemannian
manifold whose two partial derivatives are orthogonal everywhere.  Read in a Euclidean space, to
which the manifold is mapped isometrically, its Dirichlet integral is twice its energy, over every
set of times. -/
theorem dirichletIntegral_eq_two_mul_energy (he : IsIsometric g e)
    (hu : ∀ z ∈ stripPart univ, MDifferentiableAt 𝓘(ℝ, ℂ) I u z)
    (hc : ∀ z ∈ stripPart univ,
      g.inner (u z) (mfderiv 𝓘(ℝ, ℂ) I u z (1 : ℂ)) (mfderiv 𝓘(ℝ, ℂ) I u z Complex.I) = 0)
    (A : Set ℝ) :
    FloerAnalysis.dirichletIntegral (e ∘ u ∘ Complex.equivRealProdCLM.symm) A =
      2 * FloerAnalysis.energy g (stripPart A) u := by
  rw [two_mul_energy_eq]
  refine lintegral_congr_ae (ae_strip (fun z hz => ?_) A)
  have hz := symm_mem_stripPart hz
  dsimp only
  rw [norm_fderiv_sq_eq he (hu _ hz), hc _ hz, abs_zero, mul_zero, add_zero]

/-- **Pseudoholomorphic maps.**  For a map `u` of the open strip that satisfies the Cauchy-Riemann
equation `∂u/∂t = J ∂u/∂s`, where `J` preserves the metric and `J² = -1`, the Dirichlet integral is
twice the energy. -/
theorem dirichletIntegral_eq_two_mul_energy_of_holomorphic (he : IsIsometric g e)
    (hu : ∀ z ∈ stripPart univ, MDifferentiableAt 𝓘(ℝ, ℂ) I u z)
    {J : ∀ x : M, TangentSpace I x →L[ℝ] TangentSpace I x} (hJ : ∀ x v, J x (J x v) = -v)
    (hg : ∀ x v w, g.inner x (J x v) (J x w) = g.inner x v w)
    (hh : ∀ z ∈ stripPart univ,
      mfderiv 𝓘(ℝ, ℂ) I u z Complex.I = J (u z) (mfderiv 𝓘(ℝ, ℂ) I u z (1 : ℂ)))
    (A : Set ℝ) :
    FloerAnalysis.dirichletIntegral (e ∘ u ∘ Complex.equivRealProdCLM.symm) A =
      2 * FloerAnalysis.energy g (stripPart A) u := by
  refine dirichletIntegral_eq_two_mul_energy he hu (fun z hz => ?_) A
  rw [hh z hz]
  have h : ∀ (x : M) (v : TangentSpace I x), g.inner x v (J x v) = 0 := fun x v => by
    have := hg x v (J x v)
    rw [hJ, map_neg, g.symm x (J x v) v] at this
    linarith
  exact h _ _

/-- The Dirichlet integral of a differentiable map is at least twice its energy. -/
theorem two_mul_energy_le_dirichletIntegral (he : IsIsometric g e)
    (hu : ∀ z ∈ stripPart univ, MDifferentiableAt 𝓘(ℝ, ℂ) I u z) (A : Set ℝ) :
    2 * FloerAnalysis.energy g (stripPart A) u ≤
      FloerAnalysis.dirichletIntegral (e ∘ u ∘ Complex.equivRealProdCLM.symm) A := by
  rw [two_mul_energy_eq]
  refine lintegral_mono_ae (ae_strip (fun z hz => ENNReal.ofReal_le_ofReal ?_) A)
  rw [norm_fderiv_sq_eq he (hu _ (symm_mem_stripPart hz))]
  exact le_add_of_nonneg_right (by positivity)

/-- Twice the inner product of two tangent vectors is at most the sum of their squared lengths. -/
theorem two_mul_abs_inner_le (he : IsIsometric g e) (x : M) (v w : TangentSpace I x) :
    2 * |g.inner x v w| ≤ g.inner x v v + g.inner x w w := by
  have hn : ∀ v : TangentSpace I x, 0 ≤ g.inner x v v := fun v => by
    rw [← he.inner_eq]
    exact real_inner_self_nonneg (F := W)
  have h₁ := hn (v + w)
  have h₂ := hn (v - w)
  simp only [map_add, map_sub, add_apply, sub_apply, g.symm x w v] at h₁ h₂
  rcases abs_cases (g.inner x v w) with h | h <;> linarith

/-- The Dirichlet integral of a differentiable map is at most four times its energy. -/
theorem dirichletIntegral_le_four_mul_energy (he : IsIsometric g e)
    (hu : ∀ z ∈ stripPart univ, MDifferentiableAt 𝓘(ℝ, ℂ) I u z) (A : Set ℝ) :
    FloerAnalysis.dirichletIntegral (e ∘ u ∘ Complex.equivRealProdCLM.symm) A ≤
      4 * FloerAnalysis.energy g (stripPart A) u := by
  rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, mul_assoc, two_mul_energy_eq,
    ← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
  refine lintegral_mono_ae (ae_strip (fun z hz => ?_) A)
  rw [norm_fderiv_sq_eq he (hu _ (symm_mem_stripPart hz)), ← ENNReal.ofReal_ofNat 2,
    ← ENNReal.ofReal_mul zero_le_two]
  have h := two_mul_abs_inner_le he (u (Complex.equivRealProdCLM.symm z))
    (mfderiv 𝓘(ℝ, ℂ) I u (Complex.equivRealProdCLM.symm z) (1 : ℂ))
    (mfderiv 𝓘(ℝ, ℂ) I u (Complex.equivRealProdCLM.symm z) Complex.I)
  exact ENNReal.ofReal_le_ofReal (by linarith)

end Manifold

/-- The standard metric of a Euclidean space, as a smooth one. -/
def standardMetric (F : Type*) [NormedAddCommGroup F] [InnerProductSpace ℝ F] :
    Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, F) ∞ F fun x : F => TangentSpace 𝓘(ℝ, F) x where
  inner := (riemannianMetricVectorSpace F).inner
  symm := (riemannianMetricVectorSpace F).symm
  pos := (riemannianMetricVectorSpace F).pos
  isVonNBounded := (riemannianMetricVectorSpace F).isVonNBounded
  contMDiff := (riemannianMetricVectorSpace F).contMDiff.of_le le_top

/-- The energy of a linear map into a Euclidean space. -/
theorem energy_linear (L : ℂ →L[ℝ] W) (Ω : Set ℂ) :
    FloerAnalysis.energy (standardMetric W) Ω L =
      2⁻¹ * (ENNReal.ofReal (‖L 1‖ ^ 2 + ‖L Complex.I‖ ^ 2) * volume Ω) := by
  have h : ∀ z v : ℂ, (standardMetric W).inner (L z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, W) L z v)
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, W) L z v) = ‖L v‖ ^ 2 := by
    intro z v
    rw [mfderiv_eq_fderiv, L.fderiv]
    exact real_inner_self_eq_norm_sq (L v)
  simp only [FloerAnalysis.energy, h, setLIntegral_const]

/-- The Dirichlet integral of a linear map into a Euclidean space. -/
theorem dirichletIntegral_linear (L : ℂ →L[ℝ] W) (A : Set ℝ) :
    FloerAnalysis.dirichletIntegral (L ∘ Complex.equivRealProdCLM.symm) A =
      ENNReal.ofReal (‖L 1‖ ^ 2 + ‖L Complex.I‖ ^ 2 + 2 * |⟪L 1, L Complex.I⟫|) *
        volume (Ioo (0 : ℝ) 1 ×ˢ A) := by
  let L' : ℝ × ℝ →L[ℝ] W := L.comp (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ)
  have h1 : L' (1, 0) = L 1 := congrArg L (by apply Complex.ext <;> simp)
  have h2 : L' (0, 1) = L Complex.I := congrArg L (by apply Complex.ext <;> simp)
  have h : ∀ z, fderiv ℝ (L ∘ Complex.equivRealProdCLM.symm) z = L' := fun z => L'.fderiv
  simp only [FloerAnalysis.dirichletIntegral, h, setLIntegral_const]
  rw [norm_sq_eq, h1, h2]

/-- **The two notions differ on maps that are not conformal.**  The functions `√2 s` and `s + t` of
the strip have the same energy over every set of times, but not the same Dirichlet integral over
the unit interval. -/
theorem exists_energy_eq_dirichletIntegral_ne : ∃ u v : ℂ → ℝ,
    (∀ A : Set ℝ, FloerAnalysis.energy (standardMetric ℝ) (stripPart A) u =
      FloerAnalysis.energy (standardMetric ℝ) (stripPart A) v) ∧
    FloerAnalysis.dirichletIntegral (u ∘ Complex.equivRealProdCLM.symm) (Icc 0 1) ≠
      FloerAnalysis.dirichletIntegral (v ∘ Complex.equivRealProdCLM.symm) (Icc 0 1) := by
  refine ⟨⇑(√2 • Complex.reCLM), ⇑(Complex.reCLM + Complex.imCLM), fun A => ?_, ?_⟩
  · rw [energy_linear, energy_linear]
    norm_num
  · rw [dirichletIntegral_linear, dirichletIntegral_linear]
    norm_num [Measure.volume_eq_prod]

end Published2.Links.FloerEnergy
