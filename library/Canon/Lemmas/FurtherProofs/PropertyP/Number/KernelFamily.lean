/-
A norm for the curvature which controls solutions of the Laplace equation by the energy only.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Number.Hessian
import Canon.Lemmas.FurtherProofs.PropertyP.Slice.CovariantProjection

/-!
# Estimates for the Laplace equation

Let `κ x` be measures with the singularity of the fundamental solution of the Laplace equation at
`x`.  The right side `f` of a Laplace equation is
measured in `L²` and in the mean for these measures, and the covariant derivative of a solution in
`L²`, in `L⁴` and in the square mean for these measures.  Products of two covariant derivatives are
then again right sides, and the constants depend on the connection only through its energy and the
bound for functions by their covariant derivatives.

## Main definitions

* `FurtherProofs.PropertyP.sourceNorm μ κ f`, `FurtherProofs.PropertyP.fieldNorm μ κ f`: the
  norms.
* `FurtherProofs.PropertyP.IsKernelFamily he κ C`: the measures `κ x` have the properties of the
  fundamental solution.

## Main results

* `FurtherProofs.PropertyP.sourceNorm_le_fieldNorm_mul`: products.
* `FurtherProofs.PropertyP.IsKernelFamily.exists_apriori`: the estimate for functions with compact
  support.
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal RealInnerProductSpace
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

section Norm

variable {M X : Type*} [MeasurableSpace M] {V W Z : Type*} [NormedAddCommGroup V]
  [NormedAddCommGroup W] [NormedAddCommGroup Z] (μ : Measure M) (κ : X → Measure M)

/-- The norm of the right side of a Laplace equation. -/
def sourceNorm (f : M → V) : ℝ≥0∞ := max (eLpNorm f 2 μ) (⨆ x, eLpNorm f 1 (κ x))

/-- The norm of the covariant derivative of a solution. -/
def fieldNorm (f : M → V) : ℝ≥0∞ :=
  max (eLpNorm f 2 μ) (max (eLpNorm f 4 μ) (⨆ x, eLpNorm f 2 (κ x)))

variable {μ κ}

theorem sourceNorm_le_iff {f : M → V} {a : ℝ≥0∞} :
    sourceNorm μ κ f ≤ a ↔ eLpNorm f 2 μ ≤ a ∧ ∀ x, eLpNorm f 1 (κ x) ≤ a := by
  rw [sourceNorm, max_le_iff, iSup_le_iff]

theorem fieldNorm_le_iff {f : M → V} {a : ℝ≥0∞} : fieldNorm μ κ f ≤ a ↔
    eLpNorm f 2 μ ≤ a ∧ eLpNorm f 4 μ ≤ a ∧ ∀ x, eLpNorm f 2 (κ x) ≤ a := by
  rw [fieldNorm, max_le_iff, max_le_iff, iSup_le_iff]

/-- A function bounded by a multiple of another one. -/
theorem sourceNorm_le_mul {f : M → V} {g : M → W} {c : ℝ≥0} (h : ∀ x, ‖f x‖ ≤ c * ‖g x‖) :
    sourceNorm μ κ f ≤ c * sourceNorm μ κ g := by
  have h1 : ∀ (p : ℝ≥0∞) (ν : Measure M), eLpNorm f p ν ≤ c * eLpNorm g p ν := fun p ν =>
    eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (ae_of_all _ h) p
  have h2 := sourceNorm_le_iff.1 (le_refl (sourceNorm μ κ g))
  exact sourceNorm_le_iff.2 ⟨(h1 _ _).trans (by gcongr; exact h2.1),
    fun x => (h1 _ _).trans (by gcongr; exact h2.2 x)⟩

variable [TopologicalSpace M] [OpensMeasurableSpace M] [SecondCountableTopology V]
  [SecondCountableTopology W]

/-- The triangle inequality. -/
theorem sourceNorm_add_le {f g : M → V} (hf : Continuous f) (hg : Continuous g) :
    sourceNorm μ κ (f + g) ≤ sourceNorm μ κ f + sourceNorm μ κ g := by
  have h1 := sourceNorm_le_iff.1 (le_refl (sourceNorm μ κ f))
  have h2 := sourceNorm_le_iff.1 (le_refl (sourceNorm μ κ g))
  exact sourceNorm_le_iff.2 ⟨(eLpNorm_add_le hf.aestronglyMeasurable hg.aestronglyMeasurable
    one_le_two).trans (add_le_add h1.1 h2.1), fun x => (eLpNorm_add_le hf.aestronglyMeasurable
      hg.aestronglyMeasurable le_rfl).trans (add_le_add (h1.2 x) (h2.2 x))⟩

/-- The triangle inequality. -/
theorem fieldNorm_add_le {f g : M → V} (hf : Continuous f) (hg : Continuous g) :
    fieldNorm μ κ (f + g) ≤ fieldNorm μ κ f + fieldNorm μ κ g := by
  have h1 := fieldNorm_le_iff.1 (le_refl (fieldNorm μ κ f))
  have h2 := fieldNorm_le_iff.1 (le_refl (fieldNorm μ κ g))
  have h3 : ∀ {p : ℝ≥0∞} (ν : Measure M), 1 ≤ p →
      eLpNorm (f + g) p ν ≤ eLpNorm f p ν + eLpNorm g p ν := fun ν hp =>
    eLpNorm_add_le hf.aestronglyMeasurable hg.aestronglyMeasurable hp
  exact fieldNorm_le_iff.2 ⟨(h3 μ one_le_two).trans (add_le_add h1.1 h2.1),
    (h3 μ (by norm_num)).trans (add_le_add h1.2.1 h2.2.1),
      fun x => (h3 (κ x) one_le_two).trans (add_le_add (h1.2.2 x) (h2.2.2 x))⟩

omit [SecondCountableTopology V] [SecondCountableTopology W] in
private theorem eLpNorm_le_sum {ι : Type*} [Fintype ι] {f : M → V} {g : ι → M → W} {c : ℝ≥0}
    (hg : ∀ i, Continuous (g i)) (h : ∀ x, ‖f x‖ ≤ c * ∑ i, ‖g i x‖) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (ν : Measure M) : eLpNorm f p ν ≤ c * ∑ i, eLpNorm (g i) p ν := by
  refine (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (c := c) (g := ∑ i, fun x => ‖g i x‖)
    (ae_of_all _ fun x => NNReal.coe_le_coe.1 ((h x).trans_eq ?_)) p).trans
      (mul_le_mul_right ((eLpNorm_sum_le (fun i _ => (hg i).norm.aestronglyMeasurable) hp).trans_eq
        (by simp)) _)
  rw [NNReal.coe_mul, coe_nnnorm, Finset.sum_apply,
    Real.norm_of_nonneg (Finset.sum_nonneg fun i _ => norm_nonneg _)]

omit [SecondCountableTopology V] [SecondCountableTopology W] in
/-- A function bounded by a sum of others. -/
theorem sourceNorm_le_sum {ι : Type*} [Fintype ι] {f : M → V} {g : ι → M → W} {c : ℝ≥0}
    (hg : ∀ i, Continuous (g i)) (h : ∀ x, ‖f x‖ ≤ c * ∑ i, ‖g i x‖) :
    sourceNorm μ κ f ≤ c * ∑ i, sourceNorm μ κ (g i) := by
  have h1 := fun i => sourceNorm_le_iff.1 (le_refl (sourceNorm μ κ (g i)))
  exact sourceNorm_le_iff.2 ⟨(eLpNorm_le_sum hg h one_le_two μ).trans
    (by gcongr with i; exact (h1 i).1), fun x => (eLpNorm_le_sum hg h le_rfl (κ x)).trans
      (by gcongr with i; exact (h1 i).2 x)⟩

omit [SecondCountableTopology V] [SecondCountableTopology W] in
/-- A function bounded by a sum of others. -/
theorem fieldNorm_le_sum {ι : Type*} [Fintype ι] {f : M → V} {g : ι → M → W} {c : ℝ≥0}
    (hg : ∀ i, Continuous (g i)) (h : ∀ x, ‖f x‖ ≤ c * ∑ i, ‖g i x‖) :
    fieldNorm μ κ f ≤ c * ∑ i, fieldNorm μ κ (g i) := by
  have h1 := fun i => fieldNorm_le_iff.1 (le_refl (fieldNorm μ κ (g i)))
  exact fieldNorm_le_iff.2 ⟨(eLpNorm_le_sum hg h one_le_two μ).trans
    (by gcongr with i; exact (h1 i).1), (eLpNorm_le_sum hg h (by norm_num) μ).trans
      (by gcongr with i; exact (h1 i).2.1), fun x => (eLpNorm_le_sum hg h one_le_two (κ x)).trans
        (by gcongr with i; exact (h1 i).2.2 x)⟩

/-- **Products of fields** are right sides. -/
theorem sourceNorm_le_fieldNorm_mul {f : M → V} {g : M → W} {h : M → Z} {c : ℝ≥0}
    (hf : Continuous f) (hg : Continuous g) (hh : ∀ x, ‖h x‖ ≤ c * (‖f x‖ * ‖g x‖)) :
    sourceNorm μ κ h ≤ c * (fieldNorm μ κ f * fieldNorm μ κ g) := by
  have : ENNReal.HolderTriple 4 4 2 := ⟨by
    rw [← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
      ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), ← mul_assoc,
      ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]⟩
  have h1 : ∀ (p r : ℝ≥0∞) (ν : Measure M) [ENNReal.HolderTriple p p r],
      eLpNorm h r ν ≤ c * (eLpNorm f p ν * eLpNorm g p ν) := fun p r ν _ => by
    refine (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (c := c) (g := fun x => ‖f x‖ * ‖g x‖)
      (ae_of_all _ fun x => NNReal.coe_le_coe.1 ((hh x).trans_eq (by simp))) r).trans ?_
    refine mul_le_mul_right ((eLpNorm_le_eLpNorm_mul_eLpNorm_of_nnnorm (p := p) (q := p)
      hf.aestronglyMeasurable hg.aestronglyMeasurable (fun v w => ‖v‖ * ‖w‖) 1
        (ae_of_all _ fun x => by simp)).trans_eq ?_) _
    rw [ENNReal.coe_one, one_mul]
  have h2 := fieldNorm_le_iff.1 (le_refl (fieldNorm μ κ f))
  have h3 := fieldNorm_le_iff.1 (le_refl (fieldNorm μ κ g))
  exact sourceNorm_le_iff.2 ⟨(h1 4 2 _).trans (by gcongr; exacts [h2.2.1, h3.2.1]),
    fun x => (h1 2 1 _).trans (by gcongr; exacts [h2.2.2 x, h3.2.2 x])⟩

end Norm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] {X : Type*} {e : Fin 4 → (x : M) → TangentSpace I x}
  {he : IsLocalFrameOn I E ∞ e univ}

/-- The measures `κ x` behave like the fundamental solution of the Laplace equation: they bound
functions and their covariant derivatives by the Laplacian, for all connections. -/
structure IsKernelFamily (he : IsLocalFrameOn I E ∞ e univ) (κ : X → Measure M) (C : ℝ≥0) :
    Prop where
  measure_univ_le (x : X) : κ x univ ≤ C
  enorm_le (A : Fin 4 → M → ℍ[ℝ]) (f : M → ℍ[ℝ]) (y : M) :
    (∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A i)) → (∀ i x, (A i x).re = 0) →
    ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ f → ‖f y‖ₑ ≤
      C * (eLpNorm f 2 (frameVolume e) + ⨆ x, eLpNorm (covLaplacian he A f) 1 (κ x))
  eLpNorm_covForm_sq_le (A : Fin 4 → M → ℍ[ℝ]) (f : M → ℍ[ℝ]) (s : ℝ≥0) (x : X) :
    (∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A i)) → (∀ i x, (A i x).re = 0) →
    ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ f → (∀ y, ‖f y‖ ≤ s) → eLpNorm (covForm e A f) 2 (κ x) ^ 2 ≤
      C * s * (s + eLpNorm (covLaplacian he A f) 1 (κ x))

variable [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] {G : Type*} [Group G]
  [MulAction G M] {q : G → ℍ[ℝ]}

/-- The square of the covariant derivative in `L²`, by parts. -/
theorem eLpNorm_covForm_two_sq_le (he : IsLocalFrameOn I E ∞ e univ) {A : Fin 4 → M → ℍ[ℝ]}
    (hA : ∀ i, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ (A i)) (hA0 : ∀ i x, (A i x).re = 0) {f : M → ℍ[ℝ]}
    (hf : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ f) (hfc : HasCompactSupport f) :
    eLpNorm (covForm e A f) 2 (frameVolume e) ^ 2 ≤
      eLpNorm f 2 (frameVolume e) * eLpNorm (covLaplacian he A f) 2 (frameVolume e) := by
  have := isLocallyFiniteMeasure_frameVolume he
  have hps := fun k => contMDiff_covDeriv he hA hf k
  have hpc := fun k => hasCompactSupport_covDeriv (e := e) A hfc k
  have hhs : ∀ i, Continuous fun x => covDeriv e A (covDeriv e A f i) i x +
      frameDivergence he i x • covDeriv e A f i x := fun i =>
    (contMDiff_covDeriv he hA (hps i) i).continuous.add
      ((continuous_frameDivergence he i).smul (hps i).continuous)
  have hLc := (contMDiff_covLaplacian he hA hf).continuous
  have m1 : MemLp f 2 (frameVolume e) := hf.continuous.memLp_of_hasCompactSupport hfc
  have m2 : MemLp (covLaplacian he A f) 2 (frameVolume e) :=
    hLc.memLp_of_hasCompactSupport (hasCompactSupport_covLaplacian he A hfc)
  have hi : ∀ {u v : M → ℍ[ℝ]}, Continuous u → Continuous v → HasCompactSupport u →
      Integrable (fun x => ⟪u x, v x⟫) (frameVolume e) := fun hu hv huc =>
    (hu.inner hv).integrable_of_hasCompactSupport (huc.mono fun x hx h0 => hx (by simp [h0]))
  have h1 : ∫ x, ‖covForm e A f x‖ ^ 2 ∂frameVolume e =
      -∫ x, ⟪f x, covLaplacian he A f x⟫ ∂frameVolume e := by
    have h2 : ∀ x, ‖covForm e A f x‖ ^ 2 = ∑ i, ⟪covDeriv e A f i x, covDeriv e A f i x⟫ :=
      fun x => by
        simp only [real_inner_self_eq_norm_sq]
        exact PiLp.norm_sq_eq_of_L2 _ _
    simp only [h2, covLaplacian_apply, inner_sum]
    rw [integral_finsetSum _ fun i _ => hi (hps i).continuous (hps i).continuous (hpc i),
      integral_finsetSum _ fun i _ => hi hf.continuous (hhs i) hfc, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => integral_inner_covDeriv he hA hA0 hf (hps i) hfc i
  have h3 : ∫ x, ‖covForm e A f x‖ ^ 2 ∂frameVolume e ≤
      √(∫ x, ‖f x‖ ^ 2 ∂frameVolume e) * √(∫ x, ‖covLaplacian he A f x‖ ^ 2 ∂frameVolume e) := by
    refine le_trans ?_ (integral_mul_le_sqrt_mul_sqrt (fun x => norm_nonneg (f x))
      (fun x => norm_nonneg _) m1.norm m2.norm)
    rw [h1, ← integral_neg]
    exact integral_mono (hi hf.continuous hLc hfc).neg (m1.norm.integrable_mul m2.norm) fun x =>
      (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
  rw [eLpNorm_two_eq_ofReal_sqrt m1, eLpNorm_two_eq_ofReal_sqrt m2, eLpNorm_two_eq_ofReal_sqrt
    (memLp_covForm he (fun i => (hA i).continuous) hf hfc 2), ← ENNReal.ofReal_pow
      (Real.sqrt_nonneg _), Real.sq_sqrt (integral_nonneg fun x => sq_nonneg _),
    ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  exact ENNReal.ofReal_le_ofReal h3

/-- The covariant derivative in `L²` is bounded by the Laplacian, if it bounds functions. -/
theorem HasGap.eLpNorm_covForm_le (he : IsLocalFrameOn I E ∞ e univ)
    {A : Fin 4 → M → ℍ[ℝ]} {C : ℝ≥0} (hC : HasGap (I := I) e q A C) (hA : IsConnection I q A)
    {f : M → ℍ[ℝ]} (hf : IsTwistedTest I q f) : eLpNorm (covForm e A f) 2 (frameVolume e) ≤
      C * eLpNorm (covLaplacian he A f) 2 (frameVolume e) := by
  have h1 := eLpNorm_covForm_two_sq_le he (fun i => (hA i).1) (fun i => (hA i).2.1) hf.contMDiff
    hf.hasCompactSupport
  rcases eq_or_ne (eLpNorm (covForm e A f) 2 (frameVolume e)) 0 with h0 | h0
  · rw [h0]; exact zero_le
  have h2 := (memLp_covForm he (fun i => (hA i).1.continuous) hf.contMDiff hf.hasCompactSupport
    2).eLpNorm_ne_top
  refine (ENNReal.mul_le_mul_iff_right h0 h2).1 ?_
  rw [← sq]
  refine h1.trans ((mul_le_mul_left (hC f hf) _).trans_eq ?_)
  ring

/-- **The a priori estimate.**  The constant depends on the connection only through its energy and
the bound for functions by their covariant derivatives. -/
theorem IsKernelFamily.exists_apriori {N : ℝ≥0}
    (hN : ∀ x i j k, |structureFunction he i j k x| ≤ N) {κ : X → Measure M} {C : ℝ≥0}
    (hκ : IsKernelFamily he κ C) (q : G → ℍ[ℝ]) (C₀ ν : ℝ≥0) :
    ∃ K : ℝ≥0, ∀ {A : Fin 4 → M → ℍ[ℝ]} {f : M → ℍ[ℝ]}, IsConnection I q A →
      HasGap (I := I) e q A C₀ → Integrable (energyDensity he A) (frameVolume e) →
      ∫ x, energyDensity he A x ∂frameVolume e ≤ ν ^ 2 → IsTwistedTest I q f →
      (∀ y, ‖f y‖ₑ ≤ K * sourceNorm (frameVolume e) κ (covLaplacian he A f)) ∧
      fieldNorm (frameVolume e) κ (covForm e A f) ≤
        K * sourceNorm (frameVolume e) κ (covLaplacian he A f) := by
  set S : ℝ≥0 := C * (C₀ ^ 2 + 1)
  refine ⟨1 + C₀ + S + S * (5 + 72 * (S * ν) + 80 * (N * C₀)) + C * S * (S + 1),
    fun {A f} hA hg hE hν hf => ?_⟩
  set K : ℝ≥0 := 1 + C₀ + S + S * (5 + 72 * (S * ν) + 80 * (N * C₀)) + C * S * (S + 1)
  set n := sourceNorm (frameVolume e) κ (covLaplacian he A f)
  have hn := sourceNorm_le_iff.1 (le_refl n)
  have h1 : eLpNorm (covForm e A f) 2 (frameVolume e) ≤ C₀ * n :=
    (hg.eLpNorm_covForm_le he hA hf).trans (mul_le_mul_right hn.1 _)
  have h2 : eLpNorm f 2 (frameVolume e) ≤ (C₀ ^ 2 : ℝ≥0) * n :=
    (hg f hf).trans ((mul_le_mul_right h1 _).trans_eq (by push_cast; ring))
  have h3 : ∀ y, ‖f y‖ₑ ≤ S * n := fun y => by
    refine (hκ.enorm_le A f y (fun i => (hA i).1) (fun i => (hA i).2.1) hf.contMDiff).trans ?_
    refine (mul_le_mul_right (add_le_add h2 (iSup_le hn.2)) _).trans_eq ?_
    simp only [S]
    push_cast
    ring
  have hK1 : 1 ≤ K := by simp only [K, add_assoc]; exact le_self_add
  rcases eq_or_ne n ⊤ with htop | htop
  · rw [htop, ENNReal.mul_top (ENNReal.coe_ne_zero.2 (one_pos.trans_le hK1).ne')]
    exact ⟨fun _ => le_top, le_top⟩
  lift n to ℝ≥0 using htop with m
  have hle : ∀ {c : ℝ≥0} {t : ℝ≥0∞}, c ≤ K → t ≤ c * m → t ≤ K * m := fun hc ht =>
    ht.trans (mul_le_mul_left (ENNReal.coe_le_coe.2 hc) _)
  have hsq : ∀ {c : ℝ≥0} {t : ℝ≥0∞}, c ≤ K → t ^ 2 ≤ c * m ^ 2 → t ≤ K * m := fun {c t} hc ht =>
    (ENNReal.pow_le_pow_left_iff two_ne_zero).1 (ht.trans (by
      rw [mul_pow]
      refine mul_le_mul_left ?_ _
      exact_mod_cast hc.trans (le_self_pow₀ hK1 two_ne_zero)))
  have hs1 : ∀ y, ‖f y‖ ≤ (S * m : ℝ≥0) := fun y => by
    have h4 := h3 y
    rw [enorm_eq_nnnorm, ← ENNReal.coe_mul, ENNReal.coe_le_coe] at h4
    exact_mod_cast h4
  refine ⟨fun y => hle ?_ (h3 y), fieldNorm_le_iff.2 ⟨hle ?_ h1,
    hsq (c := S * (5 + 72 * (S * ν) + 80 * (N * C₀))) ?_ ?_,
    fun x => hsq (c := C * S * (S + 1)) ?_ ?_⟩⟩
  · exact le_add_right (le_add_right le_add_self)
  · exact le_add_right (le_add_right (le_add_right le_add_self))
  · exact le_add_right le_add_self
  · have h4 := eLpNorm_covForm_four_sq_le he (fun i => (hA i).1) (fun i => (hA i).2.1) hf.contMDiff
      hf.hasCompactSupport hN hE hs1 hν
    refine h4.trans ((mul_le_mul_right (add_le_add (add_le_add_left (mul_le_mul_right hn.1 _) _)
      (mul_le_mul_right (mul_le_mul_right h1 _) _)) _).trans_eq ?_)
    push_cast
    ring
  · exact le_add_self
  · refine (hκ.eLpNorm_covForm_sq_le A f (S * m) x (fun i => (hA i).1) (fun i => (hA i).2.1)
      hf.contMDiff hs1).trans ((mul_le_mul_right (add_le_add_right (hn.2 x) _) _).trans_eq ?_)
    push_cast
    ring

end FurtherProofs.PropertyP
