/-
Products of functions of finite Sobolev class in dimension four.
-/
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.FunctionalSpaces.SobolevInequality
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Canon.Lemmas.InstantonFloer.UniformJets

/-!
# Functions of finite Sobolev class on open subsets of four-space

A continuous function is of class `m` on an open set if it is, on every compact subset, the uniform
limit of smooth functions whose derivatives of order at most `m` are bounded in the square mean.
Such functions form an algebra: in a product the derivatives of order between `1` and `m - 1` of
both factors are in `L⁴`, by the inequality of Gagliardo, Nirenberg and Sobolev.

## Main definitions

* `InstantonFloer.pd`: the iterated partial derivatives.
* `InstantonFloer.IsLocalSobolev`: the functions of class `m` on an open set.

## Main results

* `InstantonFloer.IsLocalSobolev.mul`: the product of two functions of class `m` is one.
* `InstantonFloer.IsLocalSobolev.exists_weak_bound`: the weak derivatives of order at most `m` of a
  function of class `m` are square integrable.
-/

open Filter MeasureTheory
open scoped ContDiff Topology ENNReal NNReal

noncomputable section

namespace InstantonFloer

/-! ### Iterated partial derivatives -/

/-- The iterated partial derivative along a list of directions. -/
def pd : List (Fin 4) → (Coord → ℝ) → Coord → ℝ
  | [], f => f
  | μ :: L, f => partialDeriv μ (pd L f)

theorem contDiff_pd {f : Coord → ℝ} (hf : ContDiff ℝ ∞ f) : ∀ L, ContDiff ℝ ∞ (pd L f)
  | [] => hf
  | μ :: L => contDiff_partialDeriv (contDiff_pd hf L) μ

theorem tsupport_pd_subset (f : Coord → ℝ) : ∀ L, tsupport (pd L f) ⊆ tsupport f
  | [] => subset_rfl
  | μ :: L => by
    have h : Function.support (pd (μ :: L) f) ⊆ Function.support (fderiv ℝ (pd L f)) :=
      fun x hx h => hx (by rw [pd, partialDeriv, h, _root_.zero_apply])
    exact (closure_mono h).trans ((tsupport_fderiv_subset ℝ).trans (tsupport_pd_subset f L))

/-- The sums of products of derivatives of two functions, of total order at most `n`. -/
inductive IsBilinearOp (n : ℕ) : ((Coord → ℝ) → (Coord → ℝ) → Coord → ℝ) → Prop
  | term (A B : List (Fin 4)) : A.length + B.length ≤ n →
      IsBilinearOp n fun u v x => pd A u x * pd B v x
  | add {S T : (Coord → ℝ) → (Coord → ℝ) → Coord → ℝ} :
      IsBilinearOp n S → IsBilinearOp n T → IsBilinearOp n fun u v x => S u v x + T u v x

theorem IsBilinearOp.contDiff {n : ℕ} {T : (Coord → ℝ) → (Coord → ℝ) → Coord → ℝ}
    (hT : IsBilinearOp n T) {u v : Coord → ℝ} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (T u v) := by
  induction hT with
  | term A B _ => exact (contDiff_pd hu A).mul (contDiff_pd hv B)
  | add _ _ hS hT => exact hS.add hT

theorem IsBilinearOp.exists_partialDeriv {n : ℕ} {T : (Coord → ℝ) → (Coord → ℝ) → Coord → ℝ}
    (hT : IsBilinearOp n T) (μ : Fin 4) : ∃ T', IsBilinearOp (n + 1) T' ∧
      ∀ u v, ContDiff ℝ ∞ u → ContDiff ℝ ∞ v → partialDeriv μ (T u v) = T' u v := by
  induction hT with
  | term A B h =>
    refine ⟨_, .add (.term A (μ :: B) (by simp; omega)) (.term (μ :: A) B (by simp; omega)),
      fun u v hu hv => funext fun x => ?_⟩
    rw [partialDeriv, fderiv_fun_mul (differentiableAt_of_contDiff (contDiff_pd hu A) x)
      (differentiableAt_of_contDiff (contDiff_pd hv B) x)]
    simp [pd, partialDeriv, mul_comm]
  | add hS hT ihS ihT =>
    obtain ⟨S', hS', eS⟩ := ihS
    obtain ⟨T', hT', eT⟩ := ihT
    refine ⟨_, .add hS' hT', fun u v hu hv => funext fun x => ?_⟩
    rw [← eS u v hu hv, ← eT u v hu hv, partialDeriv,
      fderiv_fun_add (differentiableAt_of_contDiff (hS.contDiff hu hv) x)
        (differentiableAt_of_contDiff (hT.contDiff hu hv) x)]
    rfl

/-- The derivatives of a product. -/
theorem exists_isBilinearOp_pd (L : List (Fin 4)) : ∃ T, IsBilinearOp L.length T ∧
    ∀ u v, ContDiff ℝ ∞ u → ContDiff ℝ ∞ v → pd L (fun x => u x * v x) = T u v := by
  induction L with
  | nil => exact ⟨_, .term [] [] le_rfl, fun _ _ _ _ => rfl⟩
  | cons μ L ih =>
    obtain ⟨T, hT, e⟩ := ih
    obtain ⟨T', hT', e'⟩ := hT.exists_partialDeriv μ
    exact ⟨T', hT', fun u v hu hv => by rw [pd, e u v hu hv, e' u v hu hv]⟩

/-! ### Families bounded in the Sobolev norm -/

variable {ι : Type*}

/-- The functions `U i` are bounded on `K`, and their derivatives of order at most `m` are bounded
there in the square mean. -/
def IsSobolevBdd (K : Set Coord) (m : ℕ) (U : ι → Coord → ℝ) : Prop :=
  (∃ M : ℝ≥0, ∀ i, ∀ x ∈ K, ‖U i x‖₊ ≤ M) ∧ ∀ L : List (Fin 4), L.length ≤ m →
    ∃ C : ℝ≥0, ∀ i, eLpNorm (pd L (U i)) 2 (volume.restrict K) ≤ C

theorem norm_fderiv_le (f : Coord → ℝ) (x : Coord) :
    ‖fderiv ℝ f x‖ ≤ ∑ μ, ‖partialDeriv μ f x‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  conv_lhs => rw [pi_eq_sum_univ' v]
  simp only [map_sum, map_smul, smul_eq_mul]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun μ _ => ?_
  rw [norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v μ) (norm_nonneg _)

/-- In dimension four a function of compact support with square integrable first derivatives is in
`L⁴`. -/
theorem exists_eLpNorm_four_le {m : ℕ} {U : ι → Coord → ℝ}
    (hU : ∀ i, ContDiff ℝ ∞ (U i) ∧ HasCompactSupport (U i)) (hb : IsSobolevBdd Set.univ m U)
    {A : List (Fin 4)} (hA : A.length + 1 ≤ m) : ∃ C : ℝ≥0, ∀ i, eLpNorm (pd A (U i)) 4 ≤ C := by
  choose C hC using fun μ : Fin 4 => hb.2 (μ :: A) hA
  simp only [Measure.restrict_univ] at hC
  refine ⟨SNormLESNormFDerivOfEqConst ℝ (volume : Measure Coord) 2 * ∑ μ, C μ, fun i => ?_⟩
  have hs := contDiff_pd (hU i).1 A
  have h := eLpNorm_le_eLpNorm_fderiv_of_eq (F := ℝ) (volume : Measure Coord) (p := 2) (p' := 4)
    (hs.of_le (by exact_mod_cast le_top))
    ((hU i).2.of_isClosed_subset (isClosed_tsupport _) (tsupport_pd_subset _ A))
    (by norm_num) (by simp) (by simp; norm_num)
  rw [ENNReal.coe_mul]
  refine h.trans (mul_le_mul_right ?_ _)
  calc eLpNorm (fderiv ℝ (pd A (U i))) 2 volume
      ≤ eLpNorm (∑ μ, fun x => ‖partialDeriv μ (pd A (U i)) x‖) 2 volume :=
        eLpNorm_mono_real fun x => by
          rw [Finset.sum_apply]; exact norm_fderiv_le _ x
    _ ≤ ∑ μ, eLpNorm (fun x => ‖partialDeriv μ (pd A (U i)) x‖) 2 volume :=
        eLpNorm_sum_le
          (fun μ _ => (contDiff_partialDeriv hs μ).continuous.norm.aestronglyMeasurable)
          (by norm_num)
    _ ≤ ∑ μ, (C μ : ℝ≥0∞) := Finset.sum_le_sum fun μ _ => by rw [eLpNorm_norm]; exact hC μ i
    _ = _ := by push_cast; rfl

theorem holderTriple_four_four_two : ENNReal.HolderTriple 4 4 2 := ⟨by
  rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.mul_inv (by simp) (by simp), ← mul_add,
    ENNReal.inv_two_add_inv_two, mul_one]⟩

/-- In dimension four the product of bounded functions with square integrable derivatives of order
at most `m` has square integrable derivatives of order at most `m`. -/
theorem IsBilinearOp.exists_eLpNorm_le {m : ℕ} {T : (Coord → ℝ) → (Coord → ℝ) → Coord → ℝ}
    (hT : IsBilinearOp m T) {U V : ι → Coord → ℝ}
    (hU : ∀ i, ContDiff ℝ ∞ (U i) ∧ HasCompactSupport (U i)) (hUb : IsSobolevBdd Set.univ m U)
    (hV : ∀ i, ContDiff ℝ ∞ (V i) ∧ HasCompactSupport (V i)) (hVb : IsSobolevBdd Set.univ m V) :
    ∃ C : ℝ≥0, ∀ i, eLpNorm (T (U i) (V i)) 2 ≤ C := by
  have hc : ∀ {W : ι → Coord → ℝ} (L : List (Fin 4)),
      (∀ i, ContDiff ℝ ∞ (W i) ∧ HasCompactSupport (W i)) →
        ∀ i, AEStronglyMeasurable (pd L (W i)) volume := fun L hW i =>
    (contDiff_pd (hW i).1 L).continuous.aestronglyMeasurable
  have key : ∀ {W Z : ι → Coord → ℝ}, IsSobolevBdd Set.univ m W → IsSobolevBdd Set.univ m Z →
      ∀ L : List (Fin 4), L.length ≤ m → ∃ C : ℝ≥0, ∀ i,
        eLpNorm (fun x => W i x * pd L (Z i) x) 2 ≤ C := fun {W Z} hW hZ L hL => by
    obtain ⟨M, hM⟩ := hW.1
    obtain ⟨C, hC⟩ := hZ.2 L hL
    refine ⟨M * C, fun i => (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (c := M)
      (g := pd L (Z i)) (Eventually.of_forall fun x => ?_) 2).trans ?_⟩
    · rw [nnnorm_mul]; exact mul_le_mul_left (hM i x trivial) _
    · rw [ENNReal.smul_def, smul_eq_mul, ENNReal.coe_mul]
      exact mul_le_mul_right (by simpa using hC i) _
  induction hT with
  | term A B h =>
    rcases A with - | ⟨μ, A⟩
    · exact key hUb hVb B (by simpa using h)
    · rcases B with - | ⟨ν, B⟩
      · obtain ⟨C, hC⟩ := key hVb hUb (μ :: A) (by simpa using h)
        exact ⟨C, fun i => (congrArg (eLpNorm · 2 volume) (funext fun x => mul_comm _ _)).trans_le
          (hC i)⟩
      · simp only [List.length_cons] at h
        obtain ⟨C, hC⟩ := exists_eLpNorm_four_le hU hUb (A := μ :: A) (by simp; omega)
        obtain ⟨D, hD⟩ := exists_eLpNorm_four_le hV hVb (A := ν :: B) (by simp; omega)
        have := holderTriple_four_four_two
        refine ⟨C * D, fun i => (eLpNorm_smul_le_mul_eLpNorm (p := 4) (q := 4) (hc _ hV i)
          (hc _ hU i)).trans ?_⟩
        rw [ENNReal.coe_mul]
        exact mul_le_mul' (hC i) (hD i)
  | add hS hT ihS ihT =>
    obtain ⟨C, hC⟩ := ihS
    obtain ⟨D, hD⟩ := ihT
    refine ⟨C + D, fun i => (eLpNorm_add_le
      (hS.contDiff (hU i).1 (hV i).1).continuous.aestronglyMeasurable
      (hT.contDiff (hU i).1 (hV i).1).continuous.aestronglyMeasurable (by norm_num)).trans ?_⟩
    rw [ENNReal.coe_add]
    exact add_le_add (hC i) (hD i)

theorem pd_add {f g : Coord → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ∀ L, pd L (fun x => f x + g x) = fun x => pd L f x + pd L g x
  | [] => rfl
  | μ :: L => funext fun x => by
    rw [pd, pd_add hf hg L, partialDeriv,
      fderiv_fun_add (differentiableAt_of_contDiff (contDiff_pd hf L) x)
        (differentiableAt_of_contDiff (contDiff_pd hg L) x)]
    rfl

theorem exists_eLpNorm_restrict_le {K : Set Coord} (hK : IsCompact K) {f : Coord → ℝ}
    (hf : Continuous f) : ∃ C : ℝ≥0, eLpNorm f 2 (volume.restrict K) ≤ C := by
  obtain ⟨D, hD⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  have h := eLpNorm_le_of_ae_bound (p := 2) (μ := volume.restrict K)
    ((ae_restrict_iff' hK.measurableSet).2 (Eventually.of_forall fun x hx => hD x hx))
  have hfin : volume.restrict K Set.univ ^ (2 : ℝ≥0∞).toReal⁻¹ * ENNReal.ofReal D ≠ ⊤ := by
    refine ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by simp) ?_) ENNReal.ofReal_ne_top
    simpa using hK.measure_ne_top
  exact ⟨_, h.trans_eq (ENNReal.coe_toNNReal hfin).symm⟩

/-- The functions cut off by `χ` are bounded on the whole space. -/
theorem IsSobolevBdd.cutoff {K : Set Coord} (hK : IsCompact K) {m : ℕ} {v : ι → Coord → ℝ}
    (hv : ∀ i, ContDiff ℝ ∞ (v i)) (hb : IsSobolevBdd K m v) {χ : Coord → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hs : tsupport χ ⊆ K) :
    IsSobolevBdd Set.univ m fun i x => χ x * v i x := by
  have hbd : ∀ L, ∃ M : ℝ≥0, ∀ x, ‖pd L χ x‖₊ ≤ M := fun L => by
    obtain ⟨M, hM⟩ := (contDiff_pd hχ L).continuous.bounded_above_of_compact_support
      (hK.of_isClosed_subset (isClosed_tsupport _) ((tsupport_pd_subset χ L).trans hs))
    exact ⟨⟨M, (norm_nonneg _).trans (hM 0)⟩, hM⟩
  refine ⟨?_, fun L hL => ?_⟩
  · obtain ⟨M, hM⟩ := hbd []
    obtain ⟨D, hD⟩ := hb.1
    refine ⟨M * D, fun i x _ => ?_⟩
    rw [nnnorm_mul]
    by_cases hx : x ∈ K
    · exact mul_le_mul' (hM x) (hD i x hx)
    · rw [image_eq_zero_of_notMem_tsupport fun h => hx (hs h), nnnorm_zero, zero_mul]
      exact zero_le
  · obtain ⟨T, hT, e⟩ := exists_isBilinearOp_pd L
    simp only [Measure.restrict_univ, fun i => e χ (v i) hχ (hv i)]
    clear e
    induction hT with
    | term A B h =>
      obtain ⟨M, hM⟩ := hbd A
      obtain ⟨C, hC⟩ := hb.2 B (by omega)
      refine ⟨M * C, fun i => ?_⟩
      rw [← eLpNorm_restrict_eq_of_support_subset (s := K) fun x hx => hs (tsupport_pd_subset χ A
        (subset_closure (left_ne_zero_of_mul hx)))]
      refine (eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (c := M) (g := pd B (v i))
        (Eventually.of_forall fun x => ?_) 2).trans ?_
      · rw [nnnorm_mul]; exact mul_le_mul_left (hM x) _
      · rw [ENNReal.smul_def, smul_eq_mul, ENNReal.coe_mul]
        exact mul_le_mul_right (hC i) _
    | add hS hT ihS ihT =>
      obtain ⟨C, hC⟩ := ihS
      obtain ⟨D, hD⟩ := ihT
      refine ⟨C + D, fun i => (eLpNorm_add_le
        (hS.contDiff hχ (hv i)).continuous.aestronglyMeasurable
        (hT.contDiff hχ (hv i)).continuous.aestronglyMeasurable (by norm_num)).trans ?_⟩
      rw [ENNReal.coe_add]
      exact add_le_add (hC i) (hD i)

/-- On compact subsets of `O` the function `u` is a uniform limit of smooth functions that are
bounded, with derivatives of order at most `m` bounded in the square mean. -/
def IsLocalSobolev (O : Set Coord) (m : ℕ) (u : Coord → ℝ) : Prop :=
  ∀ K ⊆ O, IsCompact K → ∃ v : ℕ → Coord → ℝ, (∀ n, ContDiff ℝ ∞ (v n)) ∧
    TendstoUniformlyOn v u atTop K ∧ IsSobolevBdd K m v

variable {O : Set Coord} {m : ℕ} {u w : Coord → ℝ}

theorem isLocalSobolev_of_contDiff (hu : ContDiff ℝ ∞ u) : IsLocalSobolev O m u := fun K _ hK => by
  obtain ⟨D, hD⟩ := hK.exists_bound_of_continuousOn hu.continuous.continuousOn
  refine ⟨fun _ => u, fun _ => hu, fun s hs => Eventually.of_forall fun _ x _ =>
    refl_mem_uniformity hs, ⟨D.toNNReal, fun _ x hx => ?_⟩, fun L _ => ?_⟩
  · exact NNReal.coe_le_coe.1 ((hD x hx).trans (Real.le_coe_toNNReal D))
  · obtain ⟨C, hC⟩ := exists_eLpNorm_restrict_le hK (contDiff_pd hu L).continuous
    exact ⟨C, fun _ => hC⟩

/-- A locally uniform limit of smooth functions whose differences from one of them are bounded with
their derivatives. -/
theorem isLocalSobolev_of_tendsto {c : ℕ → Coord → ℝ} (hc : ∀ n, ContDiff ℝ ∞ (c n))
    (hu : TendstoLocallyUniformly c u atTop) (N : ℕ)
    (h : ∀ K ⊆ O, IsCompact K → ∀ L : List (Fin 4), L.length ≤ m → ∃ C : ℝ≥0, ∀ n ≥ N,
      eLpNorm (pd L fun x => c n x - c N x) 2 (volume.restrict K) ≤ C) :
    IsLocalSobolev O m u := fun K hKO hK => by
  have hU := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).1
    (tendstoLocallyUniformlyOn_univ.2 hu |>.mono (Set.subset_univ K))
  obtain ⟨D, hD⟩ := hK.exists_bound_of_continuousOn
    (hu.continuous (Frequently.of_forall fun n => (hc n).continuous)).continuousOn
  obtain ⟨N', hN'⟩ := eventually_atTop.1
    ((Metric.tendstoUniformlyOn_iff.1 hU 1 one_pos).and (eventually_ge_atTop N))
  have hN : ∀ n, N' ≤ n + N' := fun n => Nat.le_add_left _ _
  refine ⟨fun n => c (n + N'), fun n => hc _, fun s hs =>
    (tendsto_add_atTop_nat N').eventually (hU s hs), ⟨(D + 1).toNNReal, fun n x hx => ?_⟩,
    fun L hL => ?_⟩
  · have h1 := (hN' _ (hN n)).1 x hx
    rw [dist_comm, dist_eq_norm] at h1
    refine NNReal.coe_le_coe.1 (le_trans ?_ (Real.le_coe_toNNReal _))
    have := norm_le_norm_add_norm_sub' (c (n + N') x) (u x)
    rw [coe_nnnorm]
    linarith [hD x hx]
  · obtain ⟨C, hC⟩ := h K hKO hK L hL
    obtain ⟨D, hD⟩ := exists_eLpNorm_restrict_le hK (contDiff_pd (hc N) L).continuous
    refine ⟨C + D, fun n => ?_⟩
    have e := pd_add ((hc (n + N')).sub (hc N)) (hc N) L
    simp only [sub_add_cancel] at e
    rw [e, ENNReal.coe_add]
    exact (eLpNorm_add_le (contDiff_pd ((hc _).sub (hc N)) L).continuous.aestronglyMeasurable
      (contDiff_pd (hc N) L).continuous.aestronglyMeasurable (by norm_num)).trans
        (add_le_add (hC _ (hN' _ (hN n)).2) hD)

theorem IsLocalSobolev.add (hu : IsLocalSobolev O m u) (hw : IsLocalSobolev O m w) :
    IsLocalSobolev O m fun x => u x + w x := fun K hKO hK => by
  obtain ⟨f, hf, hfu, ⟨M, hM⟩, hfb⟩ := hu K hKO hK
  obtain ⟨g, hg, hgw, ⟨N, hN⟩, hgb⟩ := hw K hKO hK
  refine ⟨fun n x => f n x + g n x, fun n => (hf n).add (hg n), hfu.add hgw,
    ⟨M + N, fun n x hx => (nnnorm_add_le _ _).trans (add_le_add (hM n x hx) (hN n x hx))⟩,
    fun L hL => ?_⟩
  obtain ⟨C, hC⟩ := hfb L hL
  obtain ⟨D, hD⟩ := hgb L hL
  refine ⟨C + D, fun n => ?_⟩
  rw [pd_add (hf n) (hg n), ENNReal.coe_add]
  exact (eLpNorm_add_le (contDiff_pd (hf n) L).continuous.aestronglyMeasurable
    (contDiff_pd (hg n) L).continuous.aestronglyMeasurable (by norm_num)).trans
      (add_le_add (hC n) (hD n))

theorem IsLocalSobolev.mul (hO : IsOpen O) (hu : IsLocalSobolev O m u)
    (hw : IsLocalSobolev O m w) : IsLocalSobolev O m fun x => u x * w x := fun K hKO hK => by
  obtain ⟨K', hK', hKK', hKO'⟩ := exists_compact_between hK hO hKO
  obtain ⟨f, hf, hfu, hfb⟩ := hu K' hKO' hK'
  obtain ⟨g, hg, hgw, hgb⟩ := hw K' hKO' hK'
  obtain ⟨χ, h1, h0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (n := ⊤)
    (modelWithCornersSelf ℝ Coord) hK.isClosed hKK'
  have hχ : ContDiff ℝ ∞ χ := χ.contMDiff.contDiff
  have hs : tsupport χ ⊆ K' := closure_minimal (fun x hx => by_contra fun h => hx (h0 x h))
    hK'.isClosed
  have hχK : ∀ x ∈ K, χ x = 1 := fun x hx => h1.self_of_nhdsSet x hx
  have hcut : ∀ {v : ℕ → Coord → ℝ}, (∀ n, ContDiff ℝ ∞ (v n)) → ∀ n,
      ContDiff ℝ ∞ (fun x => χ x * v n x) ∧ HasCompactSupport fun x => χ x * v n x := fun hv n =>
    ⟨hχ.mul (hv n), HasCompactSupport.mul_right
      (hK'.of_isClosed_subset (isClosed_tsupport χ) hs)⟩
  have hfb' := hfb.cutoff hK' hf hχ hs
  have hgb' := hgb.cutoff hK' hg hχ hs
  have hK'' : K ⊆ K' := hKK'.trans interior_subset
  refine ⟨fun n x => χ x * f n x * (χ x * g n x),
    fun n => (hcut hf n).1.mul (hcut hg n).1, ?_, ?_, fun L hL => ?_⟩
  · have hc : ∀ {v : ℕ → Coord → ℝ} {z : Coord → ℝ}, (∀ n, ContDiff ℝ ∞ (v n)) →
        TendstoUniformlyOn v z atTop K' → TendstoLocallyUniformlyOn v z atTop K ∧
          ContinuousOn z K := fun hv h =>
      ⟨(h.mono hK'').tendstoLocallyUniformlyOn, (h.mono hK'').continuousOn
        (Frequently.of_forall fun n => (hv n).continuous.continuousOn)⟩
    have h := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).1
      ((hc hf hfu).1.fun_mul₀ (hc hg hgw).1 (hc hf hfu).2 (hc hg hgw).2)
    exact h.congr (Eventually.of_forall fun n x hx => by simp [hχK x hx])
  · obtain ⟨M, hM⟩ := hfb'.1
    obtain ⟨N, hN⟩ := hgb'.1
    exact ⟨M * N, fun n x _ => (nnnorm_mul _ _).trans_le (mul_le_mul' (hM n x trivial)
      (hN n x trivial))⟩
  · obtain ⟨T, hT, e⟩ := exists_isBilinearOp_pd L
    obtain ⟨C, hC⟩ := hT.exists_eLpNorm_le (hcut hf) ⟨hfb'.1, fun A hA => hfb'.2 A (hA.trans hL)⟩
      (hcut hg) ⟨hgb'.1, fun A hA => hgb'.2 A (hA.trans hL)⟩
    refine ⟨C, fun n => ?_⟩
    rw [e _ _ (hcut hf n).1 (hcut hg n).1]
    exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans (hC n)

theorem IsLocalSobolev.sub (hO : IsOpen O) (hu : IsLocalSobolev O m u)
    (hw : IsLocalSobolev O m w) : IsLocalSobolev O m fun x => u x - w x := by
  have h := hu.add ((isLocalSobolev_of_contDiff (contDiff_const (c := (-1 : ℝ)))).mul hO hw)
  simpa only [neg_one_mul, ← sub_eq_add_neg] using h

theorem IsLocalSobolev.congr (hu : IsLocalSobolev O m u) (h : ∀ x, w x = u x) :
    IsLocalSobolev O m w :=
  funext h ▸ hu

/-! ### Weak derivatives -/

theorem pd_append (f : Coord → ℝ) (B : List (Fin 4)) : ∀ A, pd (A ++ B) f = pd A (pd B f)
  | [] => rfl
  | μ :: A => by rw [List.cons_append, pd, pd_append f B A, pd]

theorem integrable_mul {K : Set Coord} (hK : IsCompact K) {f g : Coord → ℝ} (hf : Continuous f)
    (hg : Continuous g) (hs : tsupport g ⊆ K) : Integrable fun x => f x * g x :=
  (hf.mul hg).integrable_of_hasCompactSupport
    (HasCompactSupport.mul_left (hK.of_isClosed_subset (isClosed_tsupport g) hs))

/-- Integration by parts. -/
theorem abs_integral_mul_pd {K : Set Coord} (hK : IsCompact K) {f g : Coord → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hs : tsupport g ⊆ K) (L : List (Fin 4)) :
    |∫ x, f x * pd L g x| = |∫ x, pd L.reverse f x * g x| := by
  induction L generalizing f with
  | nil => rfl
  | cons μ L ih =>
    have hψ := contDiff_pd hg L
    have hψs := (tsupport_pd_subset g L).trans hs
    have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (v := Pi.single μ 1)
      (integrable_mul hK (contDiff_partialDeriv hf μ).continuous hψ.continuous hψs)
      (integrable_mul hK hf.continuous (contDiff_partialDeriv hψ μ).continuous
        ((tsupport_pd_subset g (μ :: L)).trans hs))
      (integrable_mul hK hf.continuous hψ.continuous hψs)
      (fun x _ => differentiableAt_of_contDiff hf x) (fun x _ => differentiableAt_of_contDiff hψ x)
    rw [List.reverse_cons, pd_append]
    exact ((congrArg _ h).trans (abs_neg _)).trans (ih (contDiff_partialDeriv hf μ))

theorem integral_sq_le {f : Coord → ℝ} (hf : Continuous f) {ν : Measure Coord} {C : ℝ≥0}
    (h : eLpNorm f 2 ν ≤ C) : ∫ x, f x ^ 2 ∂ν ≤ C ^ 2 := by
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun x => sq_nonneg _)
    (hf.pow 2).aestronglyMeasurable]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top,
    ENNReal.toReal_ofNat] at h
  have h2 := ENNReal.rpow_le_rpow h (zero_le_two (α := ℝ))
  rw [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ two_ne_zero, ENNReal.rpow_one,
    ENNReal.rpow_two] at h2
  refine (lintegral_congr fun x => ?_).trans_le (h2.trans_eq ?_)
  · rw [ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs,
      sq_abs]
  · rw [ENNReal.ofReal_pow C.coe_nonneg, ENNReal.ofReal_coe_nnreal]

/-- The weak derivatives of order at most `m` are square integrable. -/
theorem IsLocalSobolev.exists_weak_bound (h : IsLocalSobolev O m u) {K : Set Coord} (hKO : K ⊆ O)
    (hK : IsCompact K) {L : List (Fin 4)} (hL : L.length ≤ m) :
    ∃ C : ℝ, ∀ φ : Coord → ℝ, ContDiff ℝ ∞ φ → tsupport φ ⊆ K → ∀ t > 0,
      |∫ x, u x * pd L φ x| ≤ t * C + t⁻¹ * ∫ x, φ x ^ 2 := by
  obtain ⟨v, hv, hvu, ⟨M, hM⟩, hb⟩ := h K hKO hK
  obtain ⟨C, hC⟩ := hb L.reverse (by rwa [List.length_reverse])
  refine ⟨C ^ 2, fun φ hφ hs t ht => ?_⟩
  have hψ := (contDiff_pd hφ L).continuous
  have hψs := (tsupport_pd_subset φ L).trans hs
  have hφ2 : Integrable fun x => φ x ^ 2 := by
    simpa only [sq] using integrable_mul hK hφ.continuous hφ.continuous hs
  have hsmooth : ∀ n, |∫ x, v n x * pd L φ x| ≤ t * C ^ 2 + t⁻¹ * ∫ x, φ x ^ 2 := fun n => by
    have hd := (contDiff_pd (hv n) L.reverse).continuous
    have hi : IntegrableOn (fun x => pd L.reverse (v n) x ^ 2) K :=
      (hd.pow 2).continuousOn.integrableOn_compact hK
    have hCn : ∫ x in K, pd L.reverse (v n) x ^ 2 ≤ C ^ 2 := integral_sq_le hd (hC n)
    rw [abs_integral_mul_pd hK (hv n) hφ hs, ← Real.norm_eq_abs]
    calc ‖∫ x, pd L.reverse (v n) x * φ x‖
        ≤ ∫ x, t * K.indicator (fun x => pd L.reverse (v n) x ^ 2) x + t⁻¹ * φ x ^ 2 := by
          refine norm_integral_le_of_norm_le
            (((hi.integrable_indicator hK.measurableSet).const_mul t).add (hφ2.const_mul t⁻¹))
            (Eventually.of_forall fun x => ?_)
          by_cases hx : x ∈ K
          · rw [Set.indicator_of_mem hx, norm_mul]
            have h1 := sq_nonneg (t * ‖pd L.reverse (v n) x‖ - ‖φ x‖)
            have h2 := mul_nonneg ht.le (mul_nonneg (norm_nonneg (pd L.reverse (v n) x))
              (norm_nonneg (φ x)))
            rw [← sub_nonneg, ← sq_abs (pd L.reverse (v n) x), ← sq_abs (φ x), ← Real.norm_eq_abs,
              ← Real.norm_eq_abs]
            refine nonneg_of_mul_nonneg_right (a := t) ?_ ht
            have : t * (t * ‖pd L.reverse (v n) x‖ ^ 2 + t⁻¹ * ‖φ x‖ ^ 2 -
                ‖pd L.reverse (v n) x‖ * ‖φ x‖) = t ^ 2 * ‖pd L.reverse (v n) x‖ ^ 2 + ‖φ x‖ ^ 2 -
                  t * (‖pd L.reverse (v n) x‖ * ‖φ x‖) := by field_simp
            nlinarith
          · simp [Set.indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport fun h => hx (hs h)]
      _ = t * (∫ x in K, pd L.reverse (v n) x ^ 2) + t⁻¹ * ∫ x, φ x ^ 2 := by
          rw [integral_add ((hi.integrable_indicator hK.measurableSet).const_mul t)
            (hφ2.const_mul t⁻¹), integral_const_mul, integral_const_mul,
            integral_indicator hK.measurableSet]
      _ ≤ _ := by gcongr
  have h0 : ∀ x ∉ K, pd L φ x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport fun h => hx (hψs h)
  refine le_of_tendsto' (tendsto_integral_of_dominated_convergence (fun x => M * ‖pd L φ x‖)
    (fun n => ((hv n).continuous.mul hψ).aestronglyMeasurable) ?_ (fun n =>
      Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)).abs hsmooth
  · exact (hψ.integrable_of_hasCompactSupport
      (hK.of_isClosed_subset (isClosed_tsupport _) hψs)).norm.const_mul _
  · rw [Pi.mul_apply, norm_mul]
    by_cases hx : x ∈ K
    · exact mul_le_mul_of_nonneg_right (hM n x hx) (norm_nonneg _)
    · simp [h0 x hx]
  · by_cases hx : x ∈ K
    · exact (hvu.tendsto_at hx).mul_const _
    · simp [h0 x hx]

end InstantonFloer

end
