/-
Rigidity of connections with a parallel frame on open four-manifolds.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.Rigidity
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Class
import Canon.Lemmas.FurtherProofs.PropertyP.Number.LaplaceSolution
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.Unique

/-!
# Rigidity on open four-manifolds

Let the covariant derivative of the connection `A` on an open framed four-manifold bound the twisted
functions in `L⁴`.  Near `A` the slice of coclosed forms meets each class once.  So a coclosed form
`w` vanishes if `A + s w` is equivalent to `A` for all `s`.  If `A` is equivalent to its conjugates
by the quaternions of the twist, then it has a parallel frame, and it is enough to have this for the
parts of `w` along the parallel functions.

## Main results

* `FurtherProofs.PropertyP.eq_zero_of_forall_isGaugeEquivalent`: coclosed forms.
* `FurtherProofs.PropertyP.eq_zero_of_isGaugeEquivalent_partAlong`: rigidity.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal RealInnerProductSpace
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 4 → (x : M) → TangentSpace I x} (he : IsLocalFrameOn I E ∞ e univ)
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {A : Fin 4 → M → ℍ[ℝ]}

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- The divergence of a multiple of the part of a one-form along a parallel function. -/
theorem IsParallelLine.covDivergence_eq {ε : G → ℝ} {n : M → ℍ[ℝ]} (hn : IsParallelLine e A q ε n)
    {a : Fin 4 → M → ℍ[ℝ]} (ha : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (a i)) (s : ℝ) (x : M) :
    covDivergence he A (s • partAlong n a) x = (s * (covDivergence he A a x * n x).re) • n x := by
  have hp := hn.isParallelFunction
  rw [← hp.sum_frameDeriv_re_form he ha, Finset.mul_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : MDifferentiable I 𝓘(ℝ) fun y => (a i y * n y).re :=
    (realPart.contMDiff.comp (contDiff_mul.comp_contMDiff
      ((ha i).prodMk_space hp.contMDiff))).mdifferentiable (n := ∞) (by simp)
  have h2 : frameDeriv e i (partAlong n a i) x =
      (a i x * n x).re • (n x * A i x - A i x * n x) +
        frameDeriv e i (fun y => (a i y * n y).re) x • n x :=
    hp.frameDeriv_eq i x ▸ frameDeriv_fun_smul e i (h1 x) (hp.contMDiff.mdifferentiable (by simp) x)
  have h3 : frameDeriv e i ((s • partAlong n a) i) x = s • frameDeriv e i (partAlong n a i) x :=
    frameDeriv_clm_apply e i (s • ContinuousLinearMap.id ℝ ℍ[ℝ])
      ((h1 x).smul (hp.contMDiff.mdifferentiable (by simp) x))
  rw [h3, h2, Pi.smul_apply, Pi.smul_apply, partAlong, Ring.lie_def, mul_smul, _root_.add_smul,
    mul_smul]
  simp only [smul_sub, smul_add, mul_smul_comm, smul_mul_assoc, smul_comm s]
  abel

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] in
/-- The part of a one-form along a parallel function is at most as large as the form. -/
theorem IsParallelLine.norm_toForm_partAlong_le {ε : G → ℝ} {n : M → ℍ[ℝ]}
    (hn : IsParallelLine e A q ε n) (a : Fin 4 → M → ℍ[ℝ]) (x : M) :
    ‖toForm (partAlong n a) x‖ ≤ ‖toForm a x‖ := by
  rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
  rw [toForm_apply, partAlong, norm_smul, hn.norm_eq_one, mul_one, toForm_apply]
  exact (abs_re_le_norm _).trans_eq (by rw [norm_mul, hn.norm_eq_one, mul_one])

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [SigmaCompactSpace M] (ht : IsTwist e q) {χ : ℕ → M → ℝ} (hχ : IsSlowCutoff e G χ)
  {C : ℝ≥0} (hC : ∀ f, IsTwistedTest I q f →
    eLpNorm f 4 (frameVolume e) ≤ C * eLpNorm (covForm e A f) 2 (frameVolume e))
include he ht hχ hC

omit [T2Space M] [SigmaCompactSpace M] in
/-- **Coclosed forms** vanish if adding multiples of them does not change the class. -/
theorem eq_zero_of_forall_isGaugeEquivalent (hA : ∀ i, Continuous (A i)) {w : M → FormSpace}
    (hw : ∀ x, w x ∈ imaginaryForms) (hw2 : MemLp w 2 (frameVolume e))
    (hw4 : MemLp w 4 (frameVolume e)) (hwc : IsCoclosed e q A w)
    (h : ∀ s : ℝ, IsGaugeEquivalent e q A fun i x => A i x + s • w x i) : w = 0 := by
  obtain ⟨L, hL⟩ := ENNReal.canLift.prf (eLpNorm w 4 (frameVolume e)) hw4.2.ne
  set s : ℝ≥0 := (2 * C * L + 1)⁻¹
  have hs : 0 < s := by positivity
  have h1 : 0 = (s : ℝ) • w := by
    refine eq_of_isGaugeEquivalent he ht hχ hA hC (fun x => imaginaryForms.zero_mem)
      (fun x => imaginaryForms.smul_mem _ (hw x)) MemLp.zero (hw2.const_smul _)
      (fun φ _ => by simp) (fun φ hφ => ?_) ?_ ?_
    · simp only [Pi.smul_apply, real_inner_smul_left, integral_const_mul, hwc φ hφ, mul_zero]
    · rw [eLpNorm_zero, zero_add, eLpNorm_const_smul, ← hL, Real.enorm_of_nonneg s.coe_nonneg,
        ENNReal.ofReal_coe_nnreal]
      have h2 : 2 * C * (s * L) ≤ 1 := by
        rw [show 2 * C * (s * L) = 2 * C * L / (2 * C * L + 1) by
          rw [div_eq_mul_inv]
          ring]
        exact div_le_one_of_le₀ (le_add_of_nonneg_right zero_le) zero_le
      exact_mod_cast h2
    · simpa using h s
  exact ((smul_eq_zero.1 h1.symm).resolve_left (NNReal.coe_pos.2 hs).ne')

/-- **Rigidity.**  Let the connection `A` be equivalent to its conjugates by the quaternions of a
commutative group in which two of them anticommute.  A square integrable one-form without covariant
divergence vanishes, if adding multiples of its parts along the parallel functions does not change
the class of `A`. -/
theorem eq_zero_of_isGaugeEquivalent_partAlong [ConnectedSpace M] (hA : IsConnection I q A)
    (hG : ∀ k l : G, k * l = l * k) {g h : G} (hq : q g * q h = -(q h * q g))
    (h₁ : ∀ k, IsGaugeEquivalent e q A fun i x => (q k)⁻¹ * A i x * q k) {a : Fin 4 → M → ℍ[ℝ]}
    (ha : IsConnection I q a) (ha2 : MemLp (toForm a) 2 (frameVolume e))
    (ha4 : MemLp (toForm a) 4 (frameVolume e)) (hdiv : ∀ x, covDivergence he A a x = 0)
    (h₂ : ∀ (ε : G → ℝ) (n : M → ℍ[ℝ]), IsParallelLine e A q ε n →
      ∀ s : ℝ, IsGaugeEquivalent e q A (A + s • partAlong n a)) : a = 0 := by
  obtain ⟨ε, δ, n, m, hn, hm, hnm, -, -, -⟩ := exists_isUnitPair he ht hG hq h₁
  have key : ∀ {ε' : G → ℝ} {v : M → ℍ[ℝ]}, IsParallelLine e A q ε' v →
      ∀ i x, (a i x * v x).re = 0 := fun {ε' v} hv i x => by
    have h0 := hv.isConnection_partAlong ht ha
    have h1 := hv.norm_toForm_partAlong_le a
    have h2 : AEStronglyMeasurable (toForm (partAlong v a)) (frameVolume e) :=
      ((PiLp.continuous_toLp 2 _).comp
        (continuous_pi fun i => (h0 i).1.continuous)).aestronglyMeasurable
    have h3 : toForm (partAlong v a) = 0 := by
      refine eq_zero_of_forall_isGaugeEquivalent he ht hχ hC (fun i => (hA i).1.continuous)
        (fun x i => (h0 i).2.1 x) (ha2.of_le h2 (ae_of_all _ h1)) (ha4.of_le h2 (ae_of_all _ h1))
          (fun φ hφ => ?_) fun s => h₂ _ v hv s
      have h3 : ∀ x, covDivergence he A (partAlong v a) x = 0 := fun x => by
        simpa [hdiv] using hv.covDivergence_eq he (fun i => (ha i).1) 1 x
      have h4 := integral_inner_covDivergence (he := he) hA (fun i => (h0 i).1) hφ.contMDiff
        hφ.hasCompactSupport
      simp only [h3, inner_zero_left, integral_zero] at h4
      refine (integral_congr_ae (.of_forall fun x => ?_)).trans (neg_eq_zero.1 h4.symm)
      rw [PiLp.inner_apply]
      rfl
    have h4 : (a i x * v x).re • v x = 0 := congrArg (fun a : FormSpace => a i) (congrFun h3 x)
    exact (smul_eq_zero.1 h4).resolve_right fun h5 => by simpa [h5] using hv.mul_self x
  funext i x
  rw [(hnm x).eq_sum (a i x)]
  show (a i x).re • 1 - (a i x * n x).re • n x - (a i x * m x).re • m x -
    (a i x * (n x * m x)).re • (n x * m x) = 0
  rw [(ha i).2.1, key hn, key hm, key (hn.mul ht hm fun x => (hnm x).2)]
  simp

end FurtherProofs.PropertyP
