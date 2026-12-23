/-
The weighted estimate for operators of Dirac type near the levels of a function.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Sobolev.Jets
import Canon.Lemmas.FurtherProofs.InstantonKnot.UniqueContinuation.ChartWeight
import Canon.Lemmas.FurtherProofs.InstantonKnot.UniqueContinuation.ProductTime

/-!
# The weighted estimate near levels

Let `t` be a function without critical points on an open set of a Riemannian manifold.  Operators of
Dirac type are bounded below for the weights `exp (l / 2 * (t - b) ^ 2)`, by large multiples of `l`,
on sections with support in a given compact set and near the level `b`.

## Main result

* `FurtherProofs.InstantonKnot.MetricBundle.exists_integral_weight_le`
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (IsDiracSymbol contDiff_neckWeight neckWeight)

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {F : MetricBundle T V} {F' : MetricBundle T W} {γ : Fin n → V →L[ℝ] W} {v : M → V} {x : M}
  [MeasurableSpace E] [BorelSpace E] [BoundarylessManifold I M] [MeasurableSpace M] [BorelSpace M]
  [SigmaCompactSpace M] [T2Space M] {N : Set M} {t : M → ℝ}

omit [SigmaCompactSpace M] in
/-- Products of smooth sections and weights are square integrable. -/
private theorem integrable_norm_sq_weight (hN : IsOpen N) (ht : ContMDiffOn I 𝓘(ℝ) ∞ t N)
    (hv : F.IsSmooth v) (hc : HasCompactSupport v) (hvN : tsupport v ⊆ N) (l b : ℝ) :
    Integrable (fun x => ‖neckWeight l b (t x) • v x‖ ^ 2) T.volume := by
  have h0 (x : M) (hx : x ∉ tsupport v) : neckWeight l b (t x) • v x = 0 := by
    rw [image_eq_zero_of_notMem_tsupport hx, smul_zero]
  have h1 : F.IsSmooth fun x => neckWeight l b (t x) • v x := isSmooth_of_isClosed
    (isClosed_tsupport v) (fun x hx => (hv.isSmoothAt x).smul
      ((contDiff_neckWeight l b).contMDiff.contMDiffAt.comp x
        (ht.contMDiffAt (hN.mem_nhds (hvN hx))))) h0
  simpa only [real_inner_self_eq_norm_sq] using
    (h1.contMDiff_inner h1).continuous.integrable_of_hasCompactSupport
      (.intro hc fun x hx => by rw [h0 x hx, inner_zero_left])

omit [SigmaCompactSpace M] in
private theorem integrable_norm_sq_weight_sum (hF : IsParallelSymbol F F' γ) (hN : IsOpen N)
    (ht : ContMDiffOn I 𝓘(ℝ) ∞ t N) (hv : F.IsSmooth v) (hc : HasCompactSupport v)
    (hvN : tsupport v ⊆ N) (l b : ℝ) : Integrable (fun x => ‖neckWeight l b (t x) •
      ∑ i, γ i (F.deriv i v x)‖ ^ 2) T.volume := by
  have h0 (x : M) (hx : x ∉ tsupport v) : ∑ i, γ i (F.deriv i v x) = 0 := by
    simp [deriv_eq_zero_of_notMem_tsupport _ hx]
  have hs : tsupport (fun x => ∑ i, γ i (F.deriv i v x)) ⊆ tsupport v :=
    closure_minimal (Function.support_subset_iff'.2 h0) (isClosed_tsupport v)
  refine integrable_norm_sq_weight (F := F') hN ht ?_ (.intro hc h0) (hs.trans hvN) l b
  simpa [gradient_apply] using (isParallelSymbol_iff.1 hF).isSmooth (isSmooth_gradient hv)

variable [NeZero n] (hF : IsParallelSymbol F F' γ) (hγ : IsDiracSymbol γ) (hN : IsOpen N)
  (ht : ContMDiffOn I 𝓘(ℝ) ∞ t N) (hdt : ∀ x ∈ N, ∃ i, frameDeriv T.frame i t x ≠ 0)
include hF hγ hN ht hdt

omit [SigmaCompactSpace M] [T2Space M] in
/-- The estimate near a point. -/
private theorem exists_nhds_weight_le (hx : x ∈ N) :
    ∃ K ∈ 𝓝 x, IsCompact K ∧ K ⊆ N ∧ ∃ η > 0, ∃ C c : ℝ, 0 ≤ C ∧ ∀ v, F.IsSmooth v →
      tsupport v ⊆ K → ∀ l ≥ c, ∀ b, (∀ y ∈ tsupport v, |t y - b| ≤ η) →
        (l - c) * ∫ y, ‖neckWeight l b (t y) • v y‖ ^ 2 ∂T.volume ≤
          C * ∫ y, ‖neckWeight l b (t y) • ∑ i, γ i (F.deriv i v y)‖ ^ 2 ∂T.volume := by
  have := Manifold.locallyCompact_of_finiteDimensional I (M := M)
  obtain ⟨i, hi⟩ := hdt x hx
  obtain ⟨K', hK', η, hη, C, l₀, hC⟩ := hF.exists_weight_le_near hγ hN ht hx fun h => hi (by
    rw [frameDeriv, h]; rfl)
  obtain ⟨K, hKx, hKk, hK⟩ := local_compact_nhds (inter_mem hK' (hN.mem_nhds hx))
  refine ⟨K, hKx, hK, fun y hy => (hKk hy).2, η, hη, |C|, max l₀ 0, abs_nonneg C,
    fun v hv hvK l hl b hb => ?_⟩
  have e1 := hC l ((le_max_left _ _).trans hl) b v hv (fun y hy => (hKk (hvK hy)).1)
    fun y hy => hb y (subset_tsupport v hy)
  have e2 := mul_nonneg (le_max_right l₀ 0)
    (integral_nonneg (μ := T.volume) fun y => sq_nonneg ‖neckWeight l b (t y) • v y‖)
  have e3 := mul_le_mul_of_nonneg_right (le_abs_self C) (integral_nonneg (μ := T.volume)
    fun y => sq_nonneg ‖neckWeight l b (t y) • ∑ i, γ i (F.deriv i v y)‖)
  rw [sub_mul]
  linarith

/-- **The weighted estimate near levels.** -/
theorem exists_integral_weight_le {K : Set M} (hK : IsCompact K) (hKN : K ⊆ N) :
    ∃ η > 0, ∃ C c : ℝ, 0 ≤ C ∧ ∀ v, F.IsSmooth v → tsupport v ⊆ K → ∀ l ≥ c, ∀ b,
      (∀ y ∈ tsupport v, |t y - b| ≤ η) →
        (l - c) * ∫ y, ‖neckWeight l b (t y) • v y‖ ^ 2 ∂T.volume ≤
          C * ∫ y, ‖neckWeight l b (t y) • ∑ i, γ i (F.deriv i v y)‖ ^ 2 ∂T.volume := by
  choose L hL hLc hLN η hη C c hC0 hC using fun x : N =>
    exists_nhds_weight_le hF hγ hN ht hdt x.2
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover (fun x : N => interior (L x))
    (fun _ => isOpen_interior) fun x hx => mem_iUnion.2
      ⟨⟨x, hKN hx⟩, mem_interior_iff_mem_nhds.2 (hL ⟨x, hKN hx⟩)⟩
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate I hK.isClosed
    (fun i : s => interior (L i)) (fun _ => isOpen_interior) fun x hx => by
      obtain ⟨i, hi, hx⟩ := mem_iUnion₂.1 (hs hx)
      exact mem_iUnion.2 ⟨⟨i, hi⟩, hx⟩
  have hρL (i : s) : tsupport (ρ i) ⊆ L i := (hρ i).trans interior_subset
  have hρ1 (x : M) (hx : x ∈ K) : ∑ i, ρ i x = 1 := by
    rw [← finsum_eq_sum_of_fintype]
    exact ρ.sum_eq_one hx
  choose G hG using fun i : s => (isBoundedCutoff_of_hasCompactSupport T (ρ i).contMDiff
    ((hLc i).of_isClosed_subset (isClosed_tsupport _) (hρL i))).exists_bound
  obtain ⟨η₀, hη₀, hη₀0⟩ : ∃ r : ℝ, (∀ i : s, r ≤ η i) ∧ 0 < r :=
    ((eventually_all.2 fun i : s => mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (hη i))).and
      self_mem_nhdsWithin : ∀ᶠ r in 𝓝[>] (0 : ℝ), (∀ i : s, r ≤ η i) ∧ 0 < r).exists
  set m := (Fintype.card s : ℝ)
  set q : s → ℝ := fun i => 2 * C i * (n * G i) ^ 2 + |c i|
  have hq (i : s) : 0 ≤ q i := by have := hC0 i; positivity
  refine ⟨η₀, hη₀0, m * ∑ i : s, 2 * C i, m * ∑ i, q i + ∑ i : s, |c i|,
    mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun i _ => by have := hC0 i; positivity),
    fun v hv hvK l hl b hb => ?_⟩
  have hvc : HasCompactSupport v := hK.of_isClosed_subset (isClosed_tsupport v) hvK
  have hvN : tsupport v ⊆ N := hvK.trans hKN
  have i1 := integrable_norm_sq_weight hN ht hv hvc hvN l b
  have i2 := integrable_norm_sq_weight_sum hF hN ht hv hvc hvN l b
  set A := ∫ y, ‖neckWeight l b (t y) • v y‖ ^ 2 ∂T.volume
  set B := ∫ y, ‖neckWeight l b (t y) • ∑ i, γ i (F.deriv i v y)‖ ^ 2 ∂T.volume
  have hA : 0 ≤ A := integral_nonneg fun y => by positivity
  have hc1 : 0 ≤ ∑ i : s, |c i| := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hq1 : 0 ≤ m * ∑ i, q i := mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun i _ => hq i)
  have hci (i : s) : c i ≤ l := by
    have := Finset.single_le_sum (f := fun i : s => |c i|) (fun i _ => abs_nonneg _)
      (Finset.mem_univ i)
    linarith [le_abs_self (c i)]
  -- the parts of the section
  have hvs (i : s) : F.IsSmooth fun x => ρ i x • v x := hv.smul (ρ i).contMDiff
  have hvc' (i : s) : HasCompactSupport fun x => ρ i x • v x := hvc.smul_left
  have hvr (i : s) : tsupport (fun x => ρ i x • v x) ⊆ tsupport v := tsupport_smul_subset_right _ _
  have key (i : s) : l * ∫ y, ‖neckWeight l b (t y) • ρ i y • v y‖ ^ 2 ∂T.volume ≤
      2 * C i * B + q i * A := by
    have e1 := hC i _ (hvs i) ((tsupport_smul_subset_left _ _).trans (hρL i)) l (hci i) b
      fun y hy => (hb y (hvr i hy)).trans (hη₀ i)
    have e2 : ∫ y, ‖neckWeight l b (t y) • ∑ j, γ j (F.deriv j (fun x => ρ i x • v x) y)‖ ^ 2
        ∂T.volume ≤ 2 * B + 2 * (n * G i) ^ 2 * A := by
      rw [← integral_const_mul, ← integral_const_mul, ← integral_add (i2.const_mul 2)
        (i1.const_mul _)]
      refine integral_mono_of_nonneg (.of_forall fun y => by positivity)
        ((i2.const_mul 2).add (i1.const_mul _)) (.of_forall fun y => ?_)
      have h1 : ‖∑ j, γ j (F.deriv j (fun x => ρ i x • v x) y)‖ ≤
          ‖∑ j, γ j (F.deriv j v y)‖ + n * G i * ‖v y‖ := by
        simp only [deriv_smul ((ρ i).contMDiff.mdifferentiableAt (by simp)) (hv.isDiffAt y),
          map_add, Finset.sum_add_distrib]
        rw [add_comm]
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · simp only [map_smul, ← Finset.smul_sum]
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (ρ.nonneg i y)]
          exact mul_le_of_le_one_left (norm_nonneg _) (ρ.le_one i y)
        · refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (G i * ‖v y‖)
            fun j _ => ?_).trans_eq (by simp; ring))
          rw [hγ.norm_map, norm_smul]
          exact mul_le_mul_of_nonneg_right ((hG i y).2 j) (norm_nonneg _)
      have h2 := mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (norm_nonneg _) h1 2).trans
        add_sq_le) (sq_nonneg (neckWeight l b (t y)))
      simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at h2 ⊢
      linarith
    have e3 : ∫ y, ‖neckWeight l b (t y) • ρ i y • v y‖ ^ 2 ∂T.volume ≤ A := by
      refine integral_mono_of_nonneg (.of_forall fun y => by positivity) i1 (.of_forall fun y => ?_)
      beta_reduce
      rw [smul_comm, norm_smul, Real.norm_eq_abs, abs_of_nonneg (ρ.nonneg i y)]
      exact pow_le_pow_left₀ (mul_nonneg (ρ.nonneg i y) (norm_nonneg _))
        (mul_le_of_le_one_left (norm_nonneg _) (ρ.le_one i y)) 2
    have e4 : 0 ≤ ∫ y, ‖neckWeight l b (t y) • ρ i y • v y‖ ^ 2 ∂T.volume :=
      integral_nonneg fun y => by positivity
    have e5 := mul_le_mul_of_nonneg_left e2 (hC0 i)
    have e6 := mul_le_mul_of_nonneg_left e3 (abs_nonneg (c i))
    have e7 := mul_le_mul_of_nonneg_right (le_abs_self (c i)) e4
    simp only [q]
    linarith
  have e1 : A ≤ m * ∑ i, ∫ y, ‖neckWeight l b (t y) • ρ i y • v y‖ ^ 2 ∂T.volume := by
    have i3 (i : s) := integrable_norm_sq_weight hN ht (hvs i) (hvc' i) ((hvr i).trans hvN) l b
    rw [← integral_finsetSum _ fun i _ => i3 i, ← integral_const_mul]
    refine integral_mono_of_nonneg (.of_forall fun y => by positivity)
      ((integrable_finsetSum _ fun i _ => i3 i).const_mul m) (.of_forall fun y => ?_)
    by_cases hy : y ∈ K
    · have h1 := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i : s => ρ i y)
      rw [hρ1 y hy, one_pow, Finset.card_univ] at h1
      refine (le_mul_of_one_le_left (sq_nonneg _) h1).trans_eq ?_
      rw [mul_assoc, Finset.sum_mul]
      refine congrArg (m * ·) (Finset.sum_congr rfl fun i _ => ?_)
      rw [smul_comm, norm_smul (ρ i y), mul_pow, Real.norm_eq_abs, sq_abs]
    · have h1 : v y = 0 := image_eq_zero_of_notMem_tsupport fun h => hy (hvK h)
      simp [h1]
  have e2 := mul_le_mul_of_nonneg_left e1
    ((by linarith : 0 ≤ m * ∑ i, q i + ∑ i : s, |c i|).trans hl)
  have e3 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => key i
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul] at e3
  have e4 := mul_le_mul_of_nonneg_left e3 (Nat.cast_nonneg (α := ℝ) (Fintype.card s))
  have e5 := mul_nonneg hc1 hA
  linarith

end FurtherProofs.InstantonKnot.MetricBundle
