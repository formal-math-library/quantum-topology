/-
Gauge equivalence of configurations on the solid torus, read on its universal cover.
-/
import Canon.Lemmas.SeibergWitten.FrameForm
import Canon.Lemmas.SeibergWitten.SolidTorus.GaugeClass
import Canon.MonopoleFloer.Configuration
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Gauge equivalence on the solid torus

The proofs read the configurations on a solid torus of infinite radius on its universal cover,
three-space, where the covering translation moves the first coordinate by `ℓ`.  Two smooth
configurations are gauge equivalent there exactly when an element of the official gauge group of
three-space that is invariant under the covering translation, that is a gauge transformation of the
solid torus, carries the one to the other.

## Main results

* `Published2.Links.SeibergWitten.torusGaugeEquivalent_iff`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter Manifold SeibergWitten SeibergWitten.SolidTorus

noncomputable section

namespace Published2.Links.SeibergWitten

/-- The coordinates of Euclidean space. -/
abbrev coords : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] (Fin 3 → ℝ) := EuclideanSpace.equiv (Fin 3) ℝ

/-- The frame of the solid torus as a frame of Euclidean space, its universal cover. -/
def coverFrame (q : ℝ → ℝ) (s : ℝ) (k : Fin 3) (y : EuclideanSpace ℝ (Fin 3)) :
    TangentSpace (𝓡 3) y :=
  coords.symm (frameField q s k (coords y))

variable {q : ℝ → ℝ} {s : ℝ}

theorem isLocalFrameOn_coverFrame (hqs : ContDiff ℝ ∞ q) (hq : ∀ σ, 0 ≤ σ → 0 < q σ) :
    IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (coverFrame q s) univ := by
  have h := isLocalFrameOn_torusFrame (s := s) hqs hq
  refine ⟨fun {y} _ => ?_, fun {y} _ => ?_, fun i => ?_⟩
  · have h1 : LinearIndependent ℝ fun i => frameField q s i (coords y) :=
      h.linearIndependent (mem_univ (coords y))
    exact h1.map' coords.symm.toLinearMap (LinearMap.ker_eq_bot.2 coords.symm.injective)
  · have h1 : ⊤ ≤ Submodule.span ℝ (range fun i => frameField q s i (coords y)) :=
      h.generating (mem_univ (coords y))
    show ⊤ ≤ Submodule.span ℝ (range fun i => coords.symm (frameField q s i (coords y)))
    rintro v -
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 (h1 (x := coords v) trivial)
    refine (Submodule.mem_span_range_iff_exists_fun ℝ).2 ⟨c, ?_⟩
    rw [← coords.symm_apply_apply v, ← hc, map_sum]
    simp
  · rw [contMDiffOn_vectorSpace_iff_contDiffOn]
    exact (coords.symm.contDiff.comp ((contDiff_frameField hqs hq i).comp
      coords.contDiff)).contDiffOn

/-- The derivative along the frame, read in the coordinates. -/
theorem frameDeriv_coverFrame {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (k : Fin 3)
    {f : (Fin 3 → ℝ) → V} (hf : Differentiable ℝ f) (y : EuclideanSpace ℝ (Fin 3)) :
    frameDeriv (coverFrame q s) k (fun y => f (coords y)) y = frameD q s k f (coords y) := by
  have h : HasFDerivAt (fun y => f (coords y)) ((fderiv ℝ f (coords y)).comp
      (coords : EuclideanSpace ℝ (Fin 3) →L[ℝ] Fin 3 → ℝ)) y :=
    (hf (coords y)).hasFDerivAt.comp y coords.hasFDerivAt
  rw [frameDeriv, mfderiv_eq_fderiv, h.fderiv]
  exact congrArg (fderiv ℝ f (coords y)) (coords.apply_symm_apply _)

/-- A smooth function of modulus one on three-space has a smooth phase. -/
theorem exists_phase {G : (Fin 3 → ℝ) → ℂ} (hG : ContDiff ℝ ∞ G) (h1 : ∀ y, ‖G y‖ = 1) :
    ∃ θ : (Fin 3 → ℝ) → ℝ, ContDiff ℝ ∞ θ ∧ ∀ y, G y = Complex.exp (θ y * Complex.I) := by
  have h0 : ∀ y, G y ≠ 0 := fun y h => by simpa [h] using h1 y
  have hsc : IsSimplyConnected (univ : Set (Fin 3 → ℝ)) :=
    have := (convex_univ (𝕜 := ℝ) (E := Fin 3 → ℝ)).contractibleSpace univ_nonempty
    (inferInstance : SimplyConnectedSpace (univ : Set (Fin 3 → ℝ)))
  obtain ⟨f, hf, hfG⟩ := Complex.exists_continuousOn_eqOn_exp_comp hsc isOpen_univ
    hG.continuous.continuousOn fun ⟨y, _, hy⟩ => h0 y hy
  have hfG' : ∀ y, Complex.exp (f y) = G y := fun y => hfG (mem_univ y)
  have hfc : Continuous f := continuousOn_univ.1 hf
  have hre : ∀ y, f y = ((f y).im : ℂ) * Complex.I := fun y => by
    have h := h1 y
    rw [← hfG', Complex.norm_exp, Real.exp_eq_one_iff] at h
    exact Complex.ext (by simp [h]) (by simp)
  have hfs : ContDiff ℝ ∞ f := contDiff_iff_contDiffAt.2 fun y₀ => by
    have hlog : ContDiffAt ℝ ∞ (fun y => f y₀ + Complex.log (G y / G y₀)) y₀ := by
      refine contDiffAt_const.add (ContDiffAt.comp y₀ (((Complex.contDiffAt_log ?_).restrict_scalars
        ℝ)) (hG.contDiffAt.div_const _))
      rw [div_self (h0 y₀)]
      exact Complex.one_mem_slitPlane
    refine hlog.congr_of_eventuallyEq ?_
    have hev : ∀ᶠ y in 𝓝 y₀, |(f y - f y₀).im| < Real.pi := by
      have h : Continuous fun y => |(f y - f y₀).im| := by fun_prop
      exact (h.tendsto y₀).eventually_lt_const (by simp [Real.pi_pos])
    filter_upwards [hev] with y hy
    rw [← hfG', ← hfG', ← Complex.exp_sub, Complex.log_exp (abs_lt.1 hy).1 (abs_lt.1 hy).2.le]
    ring
  refine ⟨fun y => (f y).im, Complex.imCLM.contDiff.comp hfs, fun y => ?_⟩
  rw [← hre, hfG']

/-- A function with smooth derivatives along the frame is smooth. -/
theorem contDiff_of_frameD (hqs : ContDiff ℝ ∞ q) (hq : ∀ σ, 0 ≤ σ → 0 < q σ)
    {θ : (Fin 3 → ℝ) → ℝ} (hθ : Differentiable ℝ θ) {B : (Fin 3 → ℝ) → Fin 3 → ℝ}
    (hB : ContDiff ℝ ∞ B) (h : ∀ y k, frameD q s k θ y = B y k) : ContDiff ℝ ∞ θ := by
  refine contDiff_infty_iff_fderiv.2 ⟨hθ, contDiff_clm_apply_iff.2 fun v => ?_⟩
  have hp : ∀ i : Fin 3, ContDiff ℝ ∞ fun y : Fin 3 → ℝ => y i := fun i => contDiff_apply ℝ ℝ i
  have hBk : ∀ k, ContDiff ℝ ∞ fun y => B y k := fun k => (contDiff_pi.1 hB) k
  have hscale := contDiff_scale hqs hq
  have heq : (fun y => fderiv ℝ θ y v) = fun y => v 0 * B y 0 +
      (v 1 - v 0 * (s * y 2)) / scale q y * B y 1 +
      (v 2 + v 0 * (s * y 1)) / scale q y * B y 2 := by
    funext y
    have hg := (scale_pos hq y).ne'
    have hv : v = ∑ k, ![v 0, (v 1 - v 0 * (s * y 2)) / scale q y,
        (v 2 + v 0 * (s * y 1)) / scale q y] k • frameField q s k y := by
      rw [sum_smul_frameField]
      funext i
      fin_cases i <;> simp [hg]
    conv_lhs => rw [hv, map_sum]
    simp only [map_smul, smul_eq_mul, Fin.sum_univ_three, ← h, frameD]
    simp
  rw [heq]
  exact ((contDiff_const.mul (hBk 0)).add (((contDiff_const.sub (contDiff_const.mul
    (contDiff_const.mul (hp 2)))).div hscale fun y => (scale_pos hq y).ne').mul (hBk 1))).add
      (((contDiff_const.add (contDiff_const.mul (contDiff_const.mul (hp 1)))).div hscale
        fun y => (scale_pos hq y).ne').mul (hBk 2))

/-- The official gauge term of the exponential of a phase. -/
theorem im_inv_mul_frameD_exp {φ : (Fin 3 → ℝ) → ℝ} (hφ : Differentiable ℝ φ) (k : Fin 3)
    (y : Fin 3 → ℝ) : ((Complex.exp (φ y * Complex.I))⁻¹ *
      frameD q s k (fun y => Complex.exp (φ y * Complex.I)) y).im = frameD q s k φ y := by
  have h : HasFDerivAt (fun y => Complex.exp (φ y * Complex.I))
      (Complex.exp (φ y * Complex.I) •
        ((Complex.ofRealCLM.comp (fderiv ℝ φ y)).smulRight Complex.I)) y := by
    refine HasFDerivAt.cexp ((((Complex.ofRealCLM.hasFDerivAt.comp y
      (hφ y).hasFDerivAt).mul_const Complex.I)).congr_fderiv ?_)
    ext v
    simp [mul_comm]
  rw [frameD, h.fderiv]
  simp [frameD]

/-- **Gauge equivalence on the solid torus.**  Let `a` and `a'` be smooth.  The lifted
configurations `(ψ, a)` and `(ψ', a')` are gauge equivalent in the sense of the proofs exactly when
an element of the official gauge group of three-space that is invariant under the covering
translation of the solid torus carries the first to the second. -/
theorem torusGaugeEquivalent_iff (hqs : ContDiff ℝ ∞ q) (hq : ∀ σ, 0 ≤ σ → 0 < q σ) (ℓ r : ℝ)
    {a a' : (Fin 3 → ℝ) → Fin 3 → ℝ} (ha : ContDiff ℝ ∞ a) (ha' : ContDiff ℝ ∞ a')
    (ψ ψ' : (Fin 3 → ℝ) → ℍ[ℝ]) :
    TorusGaugeEquivalent q s ℓ ψ a ψ' a' ↔
      ∃ g ∈ MonopoleFloer.gaugeGroup (EuclideanSpace ℝ (Fin 3)),
        (∀ y, g (y + EuclideanSpace.single 0 ℓ) = g y) ∧
          MonopoleFloer.BlownUp.gauge (isLocalFrameOn_coverFrame (s := s) hqs hq)
              (coverFrame q s 0) g ⟨fun y => a (coords y), r, fun y => ψ (coords y)⟩ =
            ⟨fun y => a' (coords y), r, fun y => ψ' (coords y)⟩ := by
  have hdir := direction_frame_eq (isLocalFrameOn_coverFrame (s := s) hqs hq) 0
  have hsingle : ∀ y : EuclideanSpace ℝ (Fin 3),
      coords (y + EuclideanSpace.single 0 ℓ) = coords y + Pi.single 0 ℓ := fun y => by
    funext i
    simp [Pi.single_apply]
  constructor
  · rintro ⟨θ, hθ, ⟨m, hm⟩, hψ, hform⟩
    have hθs : ContDiff ℝ ∞ θ := contDiff_of_frameD hqs hq (s := s) (hθ.differentiable (by simp))
      (B := fun y k => (a' y k - a y k) / 2)
      (contDiff_pi.2 fun k => ((contDiff_pi.1 ha' k).sub (contDiff_pi.1 ha k)).div_const 2)
      fun y k => by rw [hform]; ring
    have hn : ContDiff ℝ ∞ fun y => -θ y := hθs.neg
    refine ⟨fun y => Complex.exp ((-θ (coords y) : ℝ) * Complex.I), ⟨?_, fun y =>
      Complex.norm_exp_ofReal_mul_I _⟩, fun y => ?_, MonopoleFloer.BlownUp.ext ?_ rfl ?_⟩
    · exact ((Complex.ofRealCLM.contDiff.comp (hn.comp coords.contDiff)).mul
        contDiff_const).cexp.contMDiff
    · dsimp only
      rw [hsingle, hm, Complex.exp_eq_exp_iff_exists_int]
      refine ⟨-m, ?_⟩
      push_cast
      ring
    · funext y k
      have h1 := frameDeriv_coverFrame (q := q) (s := s) k
        (f := fun y => Complex.exp ((-θ y : ℝ) * Complex.I))
        (((Complex.ofRealCLM.contDiff.comp hn).mul contDiff_const).cexp.differentiable (by simp)) y
      have h2 := im_inv_mul_frameD_exp (q := q) (s := s) (hn.differentiable (by simp)) k (coords y)
      have h3 : frameD q s k (fun y => -θ y) (coords y) = -frameD q s k θ (coords y) := by
        simp [frameD]
      show a (coords y) k - 2 * (_ * frameDeriv (coverFrame q s) k
        (fun y => Complex.exp ((-θ (coords y) : ℝ) * Complex.I)) y).im = a' (coords y) k
      rw [h1, h2, h3, hform]
      ring
    · funext y
      show spinorSMul (direction _ (coverFrame q s 0) y)
        (Complex.exp ((-θ (coords y) : ℝ) * Complex.I)) (ψ (coords y)) = ψ' (coords y)
      rw [hdir, hψ]
      congr 1
      rw [← Complex.exp_neg]
      push_cast
      ring_nf
  · rintro ⟨g, ⟨hg, hg1⟩, hper, hgauge⟩
    obtain ⟨φ, hφ, hφg⟩ := exists_phase (G := fun y => g (coords.symm y))
      (hg.contDiff.comp coords.symm.contDiff) fun y => hg1 _
    have hφg' : ∀ y, g y = Complex.exp (φ (coords y) * Complex.I) := fun y => by
      rw [← hφg, coords.symm_apply_apply]
    have hint : ∀ y, ∃ n : ℤ, (n : ℝ) = (φ (y + Pi.single 0 ℓ) - φ y) / (2 * Real.pi) := fun y => by
      have h1 := hper (coords.symm y)
      rw [hφg', hφg', hsingle, coords.apply_symm_apply, Complex.exp_eq_exp_iff_exists_int] at h1
      obtain ⟨n, hn⟩ := h1
      refine ⟨n, ?_⟩
      have h2 := congrArg Complex.im hn
      simp at h2
      rw [h2]
      field_simp
      ring
    obtain ⟨m, hm⟩ := hint 0
    have hconst : ∀ y, (φ (y + Pi.single 0 ℓ) - φ y) / (2 * Real.pi) = m := fun y => by
      rw [hm]
      have hd : DiscreteTopology (range ((↑) : ℤ → ℝ)) :=
        Int.isClosedEmbedding_coe_real.isEmbedding.toHomeomorph.symm.isEmbedding.discreteTopology
      have hc : Continuous fun y => (φ (y + Pi.single 0 ℓ) - φ y) / (2 * Real.pi) :=
        ((hφ.continuous.comp (continuous_id.add continuous_const)).sub hφ.continuous).div_const _
      exact isPreconnected_univ.constant_of_mapsTo ⟨hd⟩ hc.continuousOn
        (fun y _ => hint y) (mem_univ y) (mem_univ 0)
    have hform := congrArg MonopoleFloer.BlownUp.form hgauge
    have hspin := congrArg MonopoleFloer.BlownUp.spinor hgauge
    refine ⟨fun y => -φ y, mod_cast contDiff_infty.1 hφ.neg 2, ⟨-m, fun y => ?_⟩,
      fun y => ?_, fun y k => ?_⟩
    · have h1 := hconst y
      rw [div_eq_iff (by positivity)] at h1
      push_cast
      linear_combination -h1
    · have h1 := congrFun hspin (coords.symm y)
      change spinorSMul (direction _ (coverFrame q s 0) (coords.symm y)) (g (coords.symm y))
        (ψ (coords (coords.symm y))) = ψ' (coords (coords.symm y)) at h1
      rw [hdir, coords.apply_symm_apply, hφg] at h1
      rw [← h1]
      congr 1
      rw [← Complex.exp_neg]
      push_cast
      ring_nf
    · have h1 := congrFun (congrFun hform (coords.symm y)) k
      change a (coords (coords.symm y)) k - 2 * ((g (coords.symm y))⁻¹ *
        frameDeriv (coverFrame q s) k g (coords.symm y)).im = a' (coords (coords.symm y)) k at h1
      have h2 := frameDeriv_coverFrame (q := q) (s := s) k
        (f := fun y => Complex.exp (φ y * Complex.I))
        (((Complex.ofRealCLM.contDiff.comp hφ).mul contDiff_const).cexp.differentiable (by simp))
        (coords.symm y)
      have h3 := im_inv_mul_frameD_exp (q := q) (s := s) (hφ.differentiable (by simp)) k y
      have h4 : frameD q s k (fun y => -φ y) y = -frameD q s k φ y := by
        simp [frameD]
      rw [show g = fun y => Complex.exp (φ (coords y) * Complex.I) from funext hφg', h2] at h1
      dsimp only at h1
      rw [coords.apply_symm_apply, h3] at h1
      rw [h4, ← h1]
      ring

end Published2.Links.SeibergWitten

end
