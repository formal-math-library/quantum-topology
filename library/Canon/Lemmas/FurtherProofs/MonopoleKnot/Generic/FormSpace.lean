/-
Self-dual forms with support in a compact set as elements of a Banach space.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framed.PerturbationSum
import Canon.Lemmas.FurtherProofs.InstantonKnot.Generic.PerturbationSpace
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.Series
import Canon.Lemmas.FurtherProofs.InstantonKnot.Trajectory.StripSize
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Generic.Universal
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# Spaces of self-dual forms

Countably many self-dual forms with support in a compact set are dense, in the mean, in all of them.
Their series with small factors form a separable Banach space of self-dual forms.

## Main result

* `FurtherProofs.MonopoleKnot.SpincBundle.exists_isFormFamily`: such a space.
-/

open scoped Manifold ContDiff ENNReal NNReal RealInnerProductSpace
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle

open InstantonKnot

/-- The norm of a summable sequence. -/
private theorem tsum_enorm_eq (w : lp (fun _ : ℕ => ℝ) 1) : ∑' n, ‖w n‖ₑ = ‖w‖ₑ := by
  have h1 := lp.hasSum_norm (p := 1) (by norm_num) w
  simp only [ENNReal.toReal_one, Real.rpow_one] at h1
  rw [← ofReal_norm, ← h1.tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) h1.summable]
  simp only [ofReal_norm]

/-- Factors which make countably many sequences bounded. -/
private theorem exists_pos_forall_mul_le (B : ℕ → ℕ → ℝ≥0) :
    ∃ a : ℕ → ℝ≥0, (∀ n, a n ≠ 0) ∧ ∀ m, ∃ C, ∀ n, a n * B n m ≤ C := by
  have h0 (n : ℕ) : 1 + ∑ m ∈ Finset.range (n + 1), B n m ≠ 0 := by positivity
  refine ⟨fun n => (1 + ∑ m ∈ Finset.range (n + 1), B n m)⁻¹, fun n => inv_ne_zero (h0 n), fun m =>
    ⟨1 + ∑ n ∈ Finset.range m, (1 + ∑ m ∈ Finset.range (n + 1), B n m)⁻¹ * B n m, fun n => ?_⟩⟩
  rcases lt_or_ge n m with h | h
  · exact (Finset.single_le_sum (f := fun n => (1 + ∑ m ∈ Finset.range (n + 1), B n m)⁻¹ * B n m)
      (fun _ _ => zero_le) (Finset.mem_range.2 h)).trans le_add_self
  · refine le_trans ?_ le_self_add
    rw [inv_mul_le_iff₀ (pos_iff_ne_zero.2 (h0 n)), mul_one]
    exact (Finset.single_le_sum (f := fun m => B n m) (fun _ _ => zero_le)
      (Finset.mem_range.2 (Nat.lt_succ_of_le h))).trans le_add_self

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
  {T : MetricFrame I M 4} (S : SpincBundle T) {K : Set M}

/-- **Countably many self-dual forms** with support in a set are dense in the mean. -/
theorem exists_seq_isForm (K : Set M) : ∃ q : ℕ → M → PairSpace,
    (∀ n, S.IsForm (q n) ∧ tsupport (q n) ⊆ K) ∧
      ∀ p : Lp PairSpace 2 T.volume, (∀ n, ∫ x, ⟪p x, q n x⟫ ∂T.volume = 0) →
        ∀ b, S.IsForm b → tsupport b ⊆ K → ∫ x, ⟪p x, b x⟫ ∂T.volume = 0 := by
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H M
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by simp⟩
  have h1 : SecondCountableTopology (Lp PairSpace 2 T.volume) := inferInstance
  set D : Set (Lp PairSpace 2 T.volume) :=
    {f | ∃ b, S.IsForm b ∧ tsupport b ⊆ K ∧ f =ᵐ[T.volume] b}
  have h0 : S.IsForm (0 : M → PairSpace) :=
    ⟨MetricBundle.isSmooth_zero, HasCompactSupport.zero, fun _ => ⟨rfl, rfl⟩⟩
  have : Nonempty D := ⟨0, 0, h0, by simp, Lp.coeFn_zero _ _ _⟩
  obtain ⟨f, hf⟩ := TopologicalSpace.exists_dense_seq D
  choose q hq hqK hfq using fun n => (f n).2
  have hinner (p f : Lp PairSpace 2 T.volume) {b : M → PairSpace} (hb : f =ᵐ[T.volume] b) :
      ⟪p, f⟫ = ∫ x, ⟪p x, b x⟫ ∂T.volume := by
    rw [L2.inner_def]
    exact integral_congr_ae (hb.mono fun x hx => congrArg _ hx)
  refine ⟨q, fun n => ⟨hq n, hqK n⟩, fun p hp b hb hbK => ?_⟩
  have h3 := (hb.isSmooth.memLp (p := 2) hb.hasCompactSupport).coeFn_toLp
  refine (hinner p _ h3).symm.trans ?_
  refine hf.induction_on (p := fun f : D => ⟪p, (f : Lp PairSpace 2 T.volume)⟫ = 0)
    ⟨_, b, hb, hbK, h3⟩ (isClosed_eq (continuous_const.inner continuous_subtype_val)
      continuous_const) fun n => (hinner p _ (hfq n)).trans (hp n)

/-- **A Banach space of self-dual forms** with support in a compact set. -/
theorem exists_isFormFamily (hK : IsCompact K) :
    ∃ η : lp (fun _ : ℕ => ℝ) 1 →ₗ[ℝ] M → PairSpace, S.IsFormFamily K η := by
  obtain ⟨q, hq, hqd⟩ := S.exists_seq_isForm K
  choose B hB using fun n m => (hq n).1.isSmooth.exists_orderSize_le_of_isCompact hK m
  obtain ⟨a, ha, hC⟩ := exists_pos_forall_mul_le B
  choose C hC using hC
  set u : lp (fun _ : ℕ => ℝ) 1 → ℕ → M → PairSpace := fun w n x => (w n * a n) • q n x
  have hu (w n) : S.targets.IsSmooth (u w n) := (hq n).1.isSmooth.const_smul _
  have h1 (m w n x) : S.targets.orderSize m (u w n) x ≤ C m * ‖w n‖ₑ := by
    rw [MetricBundle.orderSize_const_smul m (hq n).1.isSmooth, enorm_mul, mul_comm (C m : ℝ≥0∞),
      mul_assoc]
    refine mul_le_mul' le_rfl ?_
    by_cases hx : x ∈ K
    · refine (mul_le_mul' le_rfl (hB n m x hx)).trans ?_
      rw [← ofReal_norm, NNReal.norm_eq, ENNReal.ofReal_coe_nnreal]
      exact_mod_cast hC m n
    · rw [MetricBundle.orderSize_eq_zero_of_notMem_tsupport m fun h => hx ((hq n).2 h), mul_zero]
      exact zero_le
  have h2 (m w x) : ∑' n, S.targets.orderSize m (u w n) x ≤ C m * ‖w‖ₑ := by
    rw [← tsum_enorm_eq, ← ENNReal.tsum_mul_left]
    exact ENNReal.tsum_le_tsum fun n => h1 m w n x
  have h3 (w) (m : ℕ) (K' : Set M) (_ : IsCompact K') : ∃ c : ℕ → ℝ≥0∞, ∑' i, c i ≠ ⊤ ∧
      ∀ i, ∀ x ∈ K', S.targets.orderSize m (u w i) x ≤ c i := by
    refine ⟨fun n => C m * ‖w n‖ₑ, ?_, fun n x _ => h1 m w n x⟩
    rw [ENNReal.tsum_mul_left, tsum_enorm_eq]
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top enorm_ne_top
  have h4 (w x) : Summable fun n => u w n x := by
    refine .of_norm ?_
    have h5 := ENNReal.summable_toReal (ne_top_of_le_ne_top
      (ENNReal.mul_ne_top ENNReal.coe_ne_top enorm_ne_top) (h2 0 w x))
    simpa [MetricBundle.orderSize_zero] using h5
  have h5 (w x) (h : x ∉ K) : ∑' n, u w n x = 0 := by
    simp [u, fun n => image_eq_zero_of_notMem_tsupport fun h' => h ((hq n).2 h')]
  refine ⟨{ toFun := fun w x => ∑' n, u w n x
            map_add' := fun w w' => funext fun x => ?_
            map_smul' := fun c w => funext fun x => ?_ }, hK, fun w => ⟨?_, ?_, fun x => ?_⟩,
    fun w x hx => h5 w x hx, fun m => ⟨C m, fun w x => (MetricBundle.orderSize_tsum_le (hu w) (h3 w)
      m x).trans (h2 m w x)⟩, fun {p} hp b hb hbK => ?_⟩
  · exact (tsum_congr fun n => by simp [u, add_mul, add_smul]).trans ((h4 w x).tsum_add (h4 w' x))
  · exact (tsum_congr fun n => by simp [u, mul_smul]).trans ((h4 w x).tsum_const_smul c)
  · exact MetricBundle.isSmooth_tsum (hu w) (h3 w)
  · exact HasCompactSupport.intro hK fun x hx => h5 w x hx
  · have h6 {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (ℓ : PairSpace →L[ℝ] Y)
        (hℓ : ∀ n, ℓ (q n x) = 0) : ℓ (∑' n, u w n x) = 0 := by
      rw [ℓ.map_tsum (h4 w x)]
      simp [u, hℓ]
    exact ⟨h6 ((PiLp.proj 2 fun _ : Fin 4 => ℝ) 0 ∘L WithLp.fstL 2 ℝ _ _) fun n =>
      ((hq n).1.eq_zero x).1, h6 (WithLp.sndL 2 ℝ _ _) fun n => ((hq n).1.eq_zero x).2⟩
  · refine hqd p (fun n => ?_) b hb (hbK.trans interior_subset)
    refine Eq.trans (integral_congr_ae (ae_of_all _ fun x => congrArg (inner ℝ (p x)) ?_))
      (hp (lp.single 1 n (a n : ℝ)⁻¹))
    show q n x = ∑' m, u (lp.single 1 n (a n : ℝ)⁻¹) m x
    rw [tsum_eq_single n fun m hm => ?_]
    · simp [u, ha n]
    · simp [u, Pi.single_eq_of_ne hm]

end FurtherProofs.MonopoleKnot.SpincBundle
