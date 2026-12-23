/-
Norms of functions on parts of framed manifolds, with derivatives in the uniform norm.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Local.Limit

/-!
# Uniform norms on parts of a framed manifold

The uniform norm of order `k` of a function over a part of a framed manifold adds up the suprema of
its iterated derivatives along the frame.  The norm of a product is at most the product of the
norms, so limits with all derivatives are compatible with products.

## Main definition

* `FurtherProofs.MonopoleKnot.supSize e K k f`: the norm.

## Main results

* `FurtherProofs.MonopoleKnot.supSize_bilin_le`: products.
* `FurtherProofs.MonopoleKnot.sobolevSize_bilin_le`: products in square mean.
* `FurtherProofs.MonopoleKnot.exists_sobolevSize_le`,
  `FurtherProofs.MonopoleKnot.exists_supSize_le`: comparison with the norms in square mean.
* `FurtherProofs.MonopoleKnot.tendsto_supSize`: uniform limits of all derivatives.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology
open Set Manifold MeasureTheory Module Filter

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} [Fintype ι] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The suprema over `K` of the norms of the derivatives of `f` along the frame up to the order
`k`. -/
def supSize (e : ι → (x : M) → TangentSpace I x) (K : Set M) : ℕ → (M → V) → ℝ≥0∞
  | 0, f => ⨆ x ∈ K, ‖f x‖ₑ
  | k + 1, f => supSize e K k f + ∑ i, supSize e K k (frameDeriv e i f)

variable {e : ι → (x : M) → TangentSpace I x} {K L : Set M} {k : ℕ} {f g : M → V}

/-- The norm of the next order. -/
theorem supSize_succ (k : ℕ) (f : M → V) :
    supSize e K (k + 1) f = supSize e K k f + ∑ i, supSize e K k (frameDeriv e i f) := rfl

/-- The norm of zero. -/
theorem supSize_zero : supSize e K k (0 : M → V) = 0 := by
  induction k with
  | zero => simp [supSize]
  | succ k ih =>
    have h (i : ι) : frameDeriv e i (0 : M → V) = 0 := funext fun x ↦ frameDeriv_fun_const e i 0 x
    simp [supSize_succ, h, ih]

/-- The norms increase with the order. -/
theorem supSize_le_succ : supSize e K k f ≤ supSize e K (k + 1) f := le_self_add

/-- A derivative costs one order. -/
theorem supSize_frameDeriv_le (i : ι) :
    supSize e K k (frameDeriv e i f) ≤ supSize e K (k + 1) f :=
  (Finset.single_le_sum (f := fun i ↦ supSize e K k (frameDeriv e i f))
    (fun _ _ ↦ zero_le) (Finset.mem_univ i)).trans le_add_self

/-- The norms increase with the set. -/
theorem supSize_mono (h : K ⊆ L) : supSize e K k f ≤ supSize e L k f := by
  induction k generalizing f with
  | zero => exact biSup_mono h
  | succ k ih => exact add_le_add ih (Finset.sum_le_sum fun i _ ↦ ih)

/-- The values are bounded by the norms. -/
theorem enorm_le_supSize {x : M} (hx : x ∈ K) : ‖f x‖ₑ ≤ supSize e K k f := by
  induction k with
  | zero => exact le_biSup (fun x ↦ ‖f x‖ₑ) hx
  | succ k ih => exact ih.trans supSize_le_succ

/-- Iterated derivatives cost their order. -/
theorem supSize_foldr_le (k : ℕ) (l : List ι) (f : M → V) :
    supSize e K k (l.foldr (frameDeriv e) f) ≤ supSize e K (k + l.length) f := by
  induction l generalizing k with
  | nil => exact le_rfl
  | cons i l ih =>
    rw [List.foldr_cons, List.length_cons, add_comm l.length, ← add_assoc]
    exact (supSize_frameDeriv_le i).trans (ih (k + 1))

/-- The norm over `K` depends only on the function near `K`. -/
theorem supSize_congr {U : Set M} (hU : IsOpen U) (hK : K ⊆ U) (h : EqOn f g U) :
    supSize e K k f = supSize e K k g := by
  induction k generalizing f g with
  | zero => exact biSup_congr fun x hx ↦ by rw [h (hK hx)]
  | succ k ih =>
    refine congrArg₂ (· + ·) (ih h) (Finset.sum_congr rfl fun i _ ↦ ih fun x hx ↦ ?_)
    exact congrArg (fun L : TangentSpace I x →L[ℝ] V ↦ L (e i x))
      (h.eventuallyEq_of_mem (hU.mem_nhds hx)).mfderiv_eq

/-- The norm depends only on the set where the function does not vanish. -/
theorem supSize_inter_tsupport : supSize e (K ∩ tsupport f) k f = supSize e K k f := by
  refine le_antisymm (supSize_mono inter_subset_left) ?_
  suffices h : ∀ g : M → V, tsupport g ⊆ tsupport f →
      supSize e K k g ≤ supSize e (K ∩ tsupport f) k g from h f subset_rfl
  intro g hg
  induction k generalizing g with
  | zero =>
    refine iSup₂_le fun x hx ↦ ?_
    by_cases h : x ∈ tsupport f
    · exact le_biSup (fun x ↦ ‖g x‖ₑ) ⟨hx, h⟩
    · rw [image_eq_zero_of_notMem_tsupport fun h' ↦ h (hg h'), enorm_zero]
      exact zero_le
  | succ k ih =>
    refine add_le_add (ih g hg) (Finset.sum_le_sum fun i _ ↦ ih _ ?_)
    refine (closure_minimal (fun x hx ↦ ?_) (isClosed_tsupport g)).trans hg
    by_contra hx'
    exact hx (frameDeriv_eq_zero_of_notMem_tsupport e i hx')

section Smooth

variable [IsManifold I ∞ M] (he : IsLocalFrameOn I E ∞ e univ)
  {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V']
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
include he

/-- The norm of a sum. -/
theorem supSize_add_le (hf : ContMDiff I 𝓘(ℝ, V) ∞ f) (hg : ContMDiff I 𝓘(ℝ, V) ∞ g) :
    supSize e K k (fun x ↦ f x + g x) ≤ supSize e K k f + supSize e K k g := by
  induction k generalizing f g with
  | zero =>
    exact iSup₂_le fun x hx ↦ (enorm_add_le _ _).trans (add_le_add
      (le_biSup (fun x ↦ ‖f x‖ₑ) hx) (le_biSup (fun x ↦ ‖g x‖ₑ) hx))
  | succ k ih =>
    have hd {u : M → V} (hu : ContMDiff I 𝓘(ℝ, V) ∞ u) (i : ι) :=
      contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) hu
    have h (i : ι) : frameDeriv e i (fun x ↦ f x + g x) =
        fun x ↦ frameDeriv e i f x + frameDeriv e i g x := funext fun x ↦
      frameDeriv_fun_add e i (hf.mdifferentiableAt (by simp)) (hg.mdifferentiableAt (by simp))
    simp only [supSize_succ, h]
    refine (add_le_add (ih hf hg) (Finset.sum_le_sum fun i _ ↦ ih (hd hf i) (hd hg i))).trans_eq ?_
    rw [Finset.sum_add_distrib]
    exact add_add_add_comm _ _ _ _

/-- **The norm of a product** is at most the product of the norms. -/
theorem supSize_bilin_le (B : V →L[ℝ] V' →L[ℝ] W) {g : M → V'} (hf : ContMDiff I 𝓘(ℝ, V) ∞ f)
    (hg : ContMDiff I 𝓘(ℝ, V') ∞ g) :
    supSize e K k (fun x ↦ B (f x) (g x)) ≤ ‖B‖ₑ * (supSize e K k f * supSize e K k g) := by
  induction k generalizing f g with
  | zero =>
    refine iSup₂_le fun x hx ↦ ((B (f x)).le_opENorm (g x)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul' ((B.le_opENorm (f x)).trans
      (mul_le_mul' le_rfl (le_biSup (fun x ↦ ‖f x‖ₑ) hx))) (le_biSup (fun x ↦ ‖g x‖ₑ) hx)
  | succ k ih =>
    have hf' (i : ι) := contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) hf
    have hg' (i : ι) := contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) hg
    have h (i : ι) : frameDeriv e i (fun x ↦ B (f x) (g x)) =
        fun x ↦ B (frameDeriv e i f x) (g x) + B (f x) (frameDeriv e i g x) := funext fun x ↦
      frameDeriv_fun_bilin e i B (hf.mdifferentiableAt (by simp)) (hg.mdifferentiableAt (by simp))
    simp only [supSize_succ, h]
    calc _ ≤ ‖B‖ₑ * (supSize e K k f * supSize e K k g) +
          ∑ i, (‖B‖ₑ * (supSize e K k (frameDeriv e i f) * supSize e K k g) +
            ‖B‖ₑ * (supSize e K k f * supSize e K k (frameDeriv e i g))) :=
          add_le_add (ih hf hg) (Finset.sum_le_sum fun i _ ↦ (supSize_add_le he
            (contMDiff_bilin B (hf' i) hg) (contMDiff_bilin B hf (hg' i))).trans
              (add_le_add (ih (hf' i) hg) (ih hf (hg' i))))
      _ = ‖B‖ₑ * ((supSize e K k f + ∑ i, supSize e K k (frameDeriv e i f)) * supSize e K k g +
            supSize e K k f * ∑ i, supSize e K k (frameDeriv e i g)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul,
            ← Finset.mul_sum]
          ring
      _ ≤ _ := by
          rw [mul_add (supSize e K k f + _)]
          gcongr
          exact le_self_add

/-- The norm of the image under a linear map. -/
theorem supSize_clm_le (B : V →L[ℝ] W) (hf : ContMDiff I 𝓘(ℝ, V) ∞ f) :
    supSize e K k (fun x ↦ B (f x)) ≤ ‖B‖ₑ * supSize e K k f := by
  induction k generalizing f with
  | zero =>
    exact iSup₂_le fun x hx ↦ (B.le_opENorm (f x)).trans
      (mul_le_mul' le_rfl (le_biSup (fun x ↦ ‖f x‖ₑ) hx))
  | succ k ih =>
    have h (i : ι) : frameDeriv e i (fun x ↦ B (f x)) = fun x ↦ B (frameDeriv e i f x) :=
      funext fun x ↦ frameDeriv_clm_apply e i B (hf.mdifferentiableAt (by simp))
    simp only [supSize_succ, h, mul_add, Finset.mul_sum]
    exact add_le_add (ih hf) (Finset.sum_le_sum fun i _ ↦
      ih (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) hf))

/-- The norm of a function with several components. -/
theorem supSize_pi_le {κ : Type*} [Fintype κ] {f : M → κ → V}
    (hf : ContMDiff I 𝓘(ℝ, κ → V) ∞ f) :
    supSize e K k f ≤ ∑ j, supSize e K k fun x ↦ f x j := by
  classical
  induction k generalizing f with
  | zero =>
    refine iSup₂_le fun x hx ↦ ?_
    conv_lhs => rw [← Finset.univ_sum_single (f x)]
    refine (enorm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [Pi.enorm_single]
    exact le_biSup (fun x ↦ ‖f x j‖ₑ) hx
  | succ k ih =>
    have h (i : ι) (j : κ) : frameDeriv e i (fun x ↦ f x j) = fun x ↦ frameDeriv e i f x j :=
      funext fun x ↦ frameDeriv_clm_apply e i (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ V) j)
        (hf.mdifferentiableAt (by simp))
    simp only [supSize_succ, Finset.sum_add_distrib, h]
    rw [Finset.sum_comm]
    exact add_le_add (ih hf) (Finset.sum_le_sum fun i _ ↦
      ih (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) hf))

/-- The norm of a smooth function over a compact set is finite. -/
theorem supSize_lt_top (hK : IsCompact K) (hf : ContMDiff I 𝓘(ℝ, V) ∞ f) :
    supSize e K k f < ⊤ := by
  induction k generalizing f with
  | zero =>
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf.continuous.continuousOn
    exact (iSup₂_le fun x hx ↦ (enorm_le_iff_norm_le.2 ((hC x hx).trans
      (Real.le_norm_self C)) : ‖f x‖ₑ ≤ ‖C‖ₑ)).trans_lt enorm_lt_top
  | succ k ih =>
    exact ENNReal.add_lt_top.2 ⟨ih hf, ENNReal.sum_lt_top.2 fun i _ ↦
      ih (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) hf)⟩

/-- Uniform limits of all derivatives are limits in the norms. -/
theorem tendsto_supSize {f : ℕ → M → V} (hf : ∀ n, ContMDiff I 𝓘(ℝ, V) ∞ (f n))
    (hg : ContMDiff I 𝓘(ℝ, V) ∞ g) (h : ∀ l : List ι, TendstoUniformlyOn
      (fun n ↦ l.foldr (frameDeriv e) (f n)) (l.foldr (frameDeriv e) g) atTop K) (k : ℕ) :
    Tendsto (fun n ↦ supSize e K k (f n - g)) atTop (𝓝 0) := by
  induction k generalizing f g with
  | zero =>
    refine ENNReal.tendsto_nhds_zero.2 fun ε hε ↦ ?_
    rcases eq_or_ne ε ⊤ with rfl | hε'
    · exact Eventually.of_forall fun n ↦ le_top
    filter_upwards [Metric.tendstoUniformlyOn_iff.1 (h []) ε.toReal
      (ENNReal.toReal_pos hε.ne' hε')] with n hn
    refine iSup₂_le fun x hx ↦ ?_
    rw [← ofReal_norm, Pi.sub_apply, ← dist_eq_norm, dist_comm]
    exact ENNReal.ofReal_le_of_le_toReal (hn x hx).le
  | succ k ih =>
    have hd {u : M → V} (hu : ContMDiff I 𝓘(ℝ, V) ∞ u) (i : ι) :=
      contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) hu
    have h1 (n : ℕ) (i : ι) : frameDeriv e i (f n - g) = frameDeriv e i (f n) - frameDeriv e i g :=
      foldr_frameDeriv_sub he (hf n) hg [i]
    have h2 := (ih hf hg h).add (tendsto_finsetSum Finset.univ fun i _ ↦
      ih (fun n ↦ hd (hf n) i) (hd hg i) fun l ↦ by simpa [List.foldr_append] using h (l ++ [i]))
    simpa only [supSize_succ, h1, Finset.sum_const_zero, add_zero] using h2

end Smooth

section Mean

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [T2Space M] (he : IsLocalFrameOn I E ∞ e univ)
  {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V']
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
include he

/-- **Products in square mean**, with one factor in the uniform norm. -/
theorem sobolevSize_bilin_le [FiniteDimensional ℝ W] (hK : IsCompact K)
    (B : V →L[ℝ] V' →L[ℝ] W) {g : M → V'} (hf : ContMDiff I 𝓘(ℝ, V) ∞ f)
    (hg : ContMDiff I 𝓘(ℝ, V') ∞ g) :
    sobolevSize e K k (fun x ↦ B (f x) (g x)) ≤
      ‖B‖ₑ * (supSize e K k f * sobolevSize e K k g) := by
  induction k generalizing f g with
  | zero =>
    rcases eq_or_ne (supSize e K 0 f) ⊤ with h | h
    · exact absurd h (supSize_lt_top he hK hf).ne
    · have h1 : sobolevSize e K 0 (fun x ↦ B (f x) (g x)) ≤
          ((‖B‖₊ * (supSize e K 0 f).toNNReal : ℝ≥0) : ℝ≥0∞) * sobolevSize e K 0 g := by
        refine eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul
          ((ae_restrict_iff' hK.measurableSet).2 (ae_of_all _ fun x hx ↦ ?_)) 2
        refine ((B (f x)).le_opNNNorm _).trans (mul_le_mul_left ((B.le_opNNNorm _).trans
          (mul_le_mul_right ?_ _)) _)
        rw [← ENNReal.coe_le_coe, ENNReal.coe_toNNReal h]
        exact enorm_le_supSize hx
      refine h1.trans_eq ?_
      rw [ENNReal.coe_mul, ENNReal.coe_toNNReal h, mul_assoc]
      rfl
  | succ k ih =>
    have hf' (i : ι) := contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) hf
    have hg' (i : ι) := contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) hg
    have h (i : ι) : frameDeriv e i (fun x ↦ B (f x) (g x)) =
        fun x ↦ B (frameDeriv e i f x) (g x) + B (f x) (frameDeriv e i g x) := funext fun x ↦
      frameDeriv_fun_bilin e i B (hf.mdifferentiableAt (by simp)) (hg.mdifferentiableAt (by simp))
    simp only [supSize_succ, sobolevSize_succ, h]
    calc _ ≤ ‖B‖ₑ * (supSize e K k f * sobolevSize e K k g) +
          ∑ i, (‖B‖ₑ * (supSize e K k (frameDeriv e i f) * sobolevSize e K k g) +
            ‖B‖ₑ * (supSize e K k f * sobolevSize e K k (frameDeriv e i g))) :=
          add_le_add (ih hf hg) (Finset.sum_le_sum fun i _ ↦ (sobolevSize_add_le he
            (contMDiff_bilin B (hf' i) hg) (contMDiff_bilin B hf (hg' i))).trans
              (add_le_add (ih (hf' i) hg) (ih hf (hg' i))))
      _ = ‖B‖ₑ * ((supSize e K k f + ∑ i, supSize e K k (frameDeriv e i f)) *
            sobolevSize e K k g + supSize e K k f * ∑ i, sobolevSize e K k (frameDeriv e i g)) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul,
            ← Finset.mul_sum]
          ring
      _ ≤ _ := by
          rw [mul_add (supSize e K k f + _)]
          gcongr
          exact le_self_add

/-- The uniform norm bounds that in square mean. -/
theorem exists_sobolevSize_le (hK : IsCompact K) (k : ℕ) (V : Type*) [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] : ∃ C : ℝ≥0, ∀ f : M → V, ContMDiff I 𝓘(ℝ, V) ∞ f →
      sobolevSize e K k f ≤ C * supSize e K k f := by
  set B := (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] V →L[ℝ] V).flip
  have h1 : sobolevSize e K k (fun _ ↦ (1 : ℝ)) < ⊤ := sobolevSize_lt_top he hK contMDiff_const
  refine ⟨‖B‖₊ * (sobolevSize e K k fun _ ↦ (1 : ℝ)).toNNReal, fun f hf ↦ ?_⟩
  have h := sobolevSize_bilin_le (k := k) he hK B hf (contMDiff_const (c := (1 : ℝ)))
  have h2 : (fun x ↦ B (f x) 1) = f := funext fun x ↦ one_smul ℝ (f x)
  rw [h2] at h
  refine h.trans_eq ?_
  rw [ENNReal.coe_mul, ENNReal.coe_toNNReal h1.ne, mul_comm (supSize e K k f), mul_assoc]
  rfl

variable [BoundarylessManifold I M]

/-- **Sup bounds with derivatives.** -/
theorem exists_supSize_le (hK : IsCompact K) (h : K ⊆ interior L) (k : ℕ) (V : Type*)
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] :
    ∃ C : ℝ≥0, ∀ f : M → V, ContMDiff I 𝓘(ℝ, V) ∞ f →
      supSize e K k f ≤ C * sobolevSize e L (k + finrank ℝ E) f := by
  induction k with
  | zero =>
    obtain ⟨C, hC⟩ := exists_enorm_le_sobolevSize (V := V) he hK h
    exact ⟨C, fun f hf ↦ iSup₂_le fun x hx ↦ by simpa using hC f hf x hx⟩
  | succ k ih =>
    obtain ⟨C, hC⟩ := ih
    refine ⟨C + ∑ _i : ι, C, fun f hf ↦ ?_⟩
    have h1 (i : ι) := hC _ (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) hf)
    rw [supSize_succ, ENNReal.coe_add, add_mul, ENNReal.ofNNReal_finsetSum, Finset.sum_mul,
      add_right_comm]
    exact add_le_add ((hC f hf).trans (mul_le_mul' le_rfl sobolevSize_le_succ))
      (Finset.sum_le_sum fun i _ ↦ (h1 i).trans
        (mul_le_mul' le_rfl (sobolevSize_frameDeriv_le i)))

end Mean

end FurtherProofs.MonopoleKnot
