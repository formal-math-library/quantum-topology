/-
Forms on spaces of sections are continuous.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderOrder
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.TimeWeight
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.Series
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.ConnectionForm
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.Continuity.Core

/-!
# Continuity of forms on spaces of sections

A form on a space of sections which is smooth along smooth families of sections is continuous for
sections that converge with all derivatives on compact sets.  For a subsequence of such sections
lies on a smooth family with one parameter.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.exists_isSmoothFamily_seq`: a smooth family through
  a subsequence.
* `FurtherProofs.InstantonKnot.MetricBundle.IsExtDeriv.tendsto`: forms are continuous.
-/

open scoped Manifold ContDiff Topology ENNReal NNReal
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.InstantonKnot.MetricBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n} {V : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] {F : MetricBundle T V}
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {U : Set P} {f : P → M → V}

/-- Multiples of a smooth family by a smooth function of the parameter. -/
theorem IsSmoothFamily.smul {φ : P → ℝ} (hφ : ContDiffOn ℝ ∞ φ U) (hf : F.IsSmoothFamily U f) :
    F.IsSmoothFamily U fun p x => φ p • f p x :=
  fun k => ((hφ.contMDiffOn.comp contMDiff_fst.contMDiffOn fun _ hz => hz.1).smul (hf k)).congr
    fun _ _ => map_smul _ _ _

/-- Paths of sections as sections on the cylinder. -/
theorem isSmoothFamily_univ_iff {f : ℝ → M → V} :
    F.IsSmoothFamily univ f ↔ F.cylinder.IsSmooth fun q => f q.1 q.2 :=
  forall_congr' fun k => by
    rw [univ_prod]
    rfl

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ V]

/-- Bumps at the points of a sequence that tends to zero. -/
private theorem exists_bumps : ∃ (r : ℕ → ℝ) (φ : ℕ → ℝ → ℝ), Tendsto r atTop (𝓝 0) ∧
    ∀ i, ContDiff ℝ ∞ (φ i) ∧ (∀ k, ∃ C, ∀ t, |iteratedDeriv k (φ i) t| ≤ C) ∧ φ i 0 = 0 ∧
      ∀ j, φ i (r j) = if j = i then 1 else 0 := by
  let ψ : ContDiffBump (1 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  refine ⟨fun j => 2⁻¹ ^ j, fun i t => ψ (2 ^ i * t),
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num), fun i => ?_⟩
  have h1 : ContDiff ℝ ∞ fun t : ℝ => ψ (2 ^ i * t) :=
    ψ.contDiff.comp (contDiff_const.mul contDiff_id)
  have h2 : HasCompactSupport fun t : ℝ => ψ (2 ^ i * t) :=
    ψ.hasCompactSupport.comp_homeomorph (Homeomorph.mulLeft₀ (2 ^ i) (by positivity))
  refine ⟨h1, fun k => ?_, ψ.zero_of_le_dist ?_, fun j => ?_⟩
  · obtain ⟨C, hC⟩ := (h1.continuous_iteratedFDeriv (m := k)
      (by exact_mod_cast le_top)).bounded_above_of_compact_support (h2.iteratedFDeriv k)
    refine ⟨C, fun t => ?_⟩
    rw [← Real.norm_eq_abs, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact hC t
  · norm_num [ψ, Real.dist_eq]
  · have h3 (l : ℕ) : (2 : ℝ) ^ l * 2⁻¹ ^ l = 1 := by rw [← mul_pow]; norm_num
    rcases lt_trichotomy j i with h | rfl | h
    · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_lt h
      rw [if_neg (by omega)]
      refine ψ.zero_of_le_dist (le_trans ?_ (le_abs_self _))
      have h4 : (2 : ℝ) ^ (j + l + 1) * 2⁻¹ ^ j = 2 * 2 ^ l := by
        rw [pow_succ, pow_add]
        linear_combination 2 * 2 ^ l * h3 j
      rw [h4]
      have := one_le_pow₀ (one_le_two (α := ℝ)) (n := l)
      norm_num [ψ]
      linarith
    · rw [if_pos rfl]
      exact (congrArg ψ (h3 j)).trans ψ.eventuallyEq_one.eq_of_nhds
    · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_lt h
      rw [if_neg (by omega)]
      refine ψ.zero_of_le_dist (le_trans ?_ (neg_le_abs _))
      have h4 : (2 : ℝ) ^ i * 2⁻¹ ^ (i + l + 1) = 2⁻¹ * 2⁻¹ ^ l := by
        rw [pow_succ, pow_add]
        linear_combination 2⁻¹ * 2⁻¹ ^ l * h3 i
      rw [h4]
      have := pow_le_one₀ (n := l) (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)
      norm_num [ψ]
      linarith

/-- Series of smooth sections which are small on the sets of an exhaustion. -/
private theorem isSmooth_tsum_of_le [BoundarylessManifold I M] {u : ℕ → M → V}
    (hu : ∀ j, F.IsSmooth (u j)) (K : CompactExhaustion M) {δ : ℕ → ℝ≥0∞} (hδ : ∑' j, δ j ≠ ⊤)
    (h : ∀ j, ∀ x ∈ K j, F.orderSize j (u j) x ≤ δ j) : F.IsSmooth fun x => ∑' j, u j x := by
  refine isSmooth_tsum hu fun m L hL => ?_
  obtain ⟨J, hJ⟩ := K.exists_superset_of_isCompact hL
  let c (j : ℕ) : ℝ≥0∞ := ⨆ x ∈ L, F.orderSize m (u j) x
  have h1 (j : ℕ) : c j ≠ ⊤ := by
    rcases L.eq_empty_or_nonempty with rfl | hne
    · simp [c]
    obtain ⟨x, -, hx⟩ := hL.exists_isMaxOn hne ((hu j).continuous_orderSize m).continuousOn
    exact ne_top_of_le_ne_top (F.orderSize_ne_top (u j) m x) (iSup₂_le hx)
  have h2 (j : ℕ) : c (j + max J m) ≤ δ (j + max J m) := iSup₂_le fun x hx =>
    (orderSize_le_orderSize ((le_max_right J m).trans le_add_self)).trans
      (h _ x (K.subset ((le_max_left J m).trans le_add_self) (hJ hx)))
  refine ⟨c, ?_, fun j x hx => le_iSup₂ (f := fun x _ => F.orderSize m (u j) x) x hx⟩
  rw [← ENNReal.summable.sum_add_tsum_nat_add' (k := max J m)]
  exact ENNReal.add_ne_top.2 ⟨ENNReal.sum_ne_top.2 fun j _ => h1 j, ne_top_of_le_ne_top hδ
    ((ENNReal.tsum_le_tsum h2).trans
      (ENNReal.tsum_comp_le_tsum_of_injective (add_left_injective _) δ))⟩

variable [BoundarylessManifold I M] [SigmaCompactSpace M]

/-- **A smooth family through a subsequence**, for finitely many sequences of sections which
converge with all derivatives on compact sets. -/
theorem exists_isSmoothFamily_seq {ι : Type*} [Finite ι] {A : ι → ℕ → M → V} {B : ι → M → V}
    (hA : ∀ i n, F.IsSmooth (A i n)) (hB : ∀ i, F.IsSmooth (B i))
    (h : ∀ i, F.IsSmoothLimit atTop (A i) (B i)) :
    ∃ (ν : ℕ → ℕ) (r : ℕ → ℝ) (D : ι → ℝ → M → V), Tendsto r atTop (𝓝 0) ∧
      ∀ i, F.IsSmoothFamily univ (D i) ∧ D i 0 = B i ∧ ∀ j, D i (r j) = A i (ν j) := by
  obtain ⟨r, φ, hr, hφ⟩ := exists_bumps
  have := Manifold.locallyCompact_of_finiteDimensional (M := M) I
  let K : CompactExhaustion (ℝ × M) := default
  obtain ⟨δ, hδ, hδ1⟩ := ENNReal.exists_pos_sum_of_countable' one_ne_zero ℕ
  have h1 (j : ℕ) : ∃ n, ∀ i, ∀ p ∈ K j,
      F.cylinder.orderSize j (fun q => φ j q.1 • (A i n q.2 - B i q.2)) p ≤ δ j := by
    obtain ⟨C, hC⟩ := T.exists_orderSize_smul_le j (hφ j).1 (hφ j).2.1
    obtain ⟨η, hη, hηδ⟩ := ENNReal.exists_pos_mul_lt (ENNReal.coe_ne_top (r := C)) (hδ j).ne'
    obtain ⟨n, hn⟩ := (eventually_all.2 fun i =>
      h i _ ((K.isCompact j).image continuous_snd) j η hη).exists
    refine ⟨n, fun i p hp => ?_⟩
    have hs := (hA i n).sub (hB i)
    refine (hC V F.cylinder _ hs.comp_snd p).trans ?_
    rw [F.orderSize_cylinder j hs p]
    exact (mul_le_mul' le_rfl (hn i p.2 (mem_image_of_mem _ hp))).trans (mul_comm η _ ▸ hηδ).le
  choose ν hν using h1
  refine ⟨ν, r, fun i s x => B i x + ∑' j, φ j s • (A i (ν j) x - B i x), hr, fun i =>
    ⟨(hB i).isSmoothFamily.add (isSmoothFamily_univ_iff.2 ?_), ?_, fun j => funext fun x => ?_⟩⟩
  · exact isSmooth_tsum_of_le (fun j => ((hA i (ν j)).sub (hB i)).comp_snd.smul
      ((hφ j).1.contMDiff.comp contMDiff_fst)) K hδ1.ne_top fun j => hν j i
  · exact funext fun x => by simp [(hφ _).2.2.1]
  · dsimp only
    rw [tsum_eq_single j fun k hk => by rw [(hφ k).2.2.2 j, if_neg hk.symm, zero_smul],
      (hφ j).2.2.2 j, if_pos rfl, one_smul, add_sub_cancel]

/-- **Forms which are smooth along smooth families are continuous** for smooth sections which
converge with all derivatives on compact sets. -/
theorem IsExtDeriv.tendsto {𝒟 : Set (M → V)} {k : ℕ} {Ω : SectionForm M V k}
    {Ω' : SectionForm M V (k + 1)} (h : F.IsExtDeriv 𝒟 Ω Ω') {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {A : ι → M → V} {B : M → V} {a : ι → Fin k → M → V}
    {b : Fin k → M → V} (hA : ∀ n, F.IsSmooth (A n)) (hB : F.IsSmooth B)
    (ha : ∀ n i, F.IsSmooth (a n i)) (hb : ∀ i, F.IsSmooth (b i)) (hAB : F.IsSmoothLimit l A B)
    (hab : ∀ i, F.IsSmoothLimit l (fun n => a n i) (b i))
    (h𝒟 : ∃ K, IsCompact K ∧ ∃ (m : ℕ) (ε : ℝ≥0∞), 0 < ε ∧ ∀ C, F.IsSmooth C →
      (∀ x ∈ K, F.orderSize m (C - B) x ≤ ε) → C ∈ 𝒟) :
    Tendsto (fun n => Ω (A n) (a n)) l (𝓝 (Ω B b)) := by
  refine tendsto_of_subseq_tendsto fun ns hns => ?_
  obtain ⟨ν, r, D, hr, hD⟩ := exists_isSmoothFamily_seq (F := F) (ι := Option (Fin k))
    (A := fun o n => o.elim (A (ns n)) (a (ns n))) (B := fun o => o.elim B b)
    (Option.forall.2 ⟨fun n => hA _, fun i n => ha _ i⟩) (Option.forall.2 ⟨hB, hb⟩)
    (Option.forall.2 ⟨hAB.comp hns, fun i => (hab i).comp hns⟩)
  refine ⟨ν, ?_⟩
  let C (p : ℝ × (Fin k → ℝ)) (x : M) : V := D none p.1 x + ∑ i, p.2 i • D (some i) p.1 x
  have hC : F.IsSmoothFamily univ C :=
    ((hD none).1.comp_param contDiff_fst.contDiffOn (mapsTo_univ _ _)).add
      (.sum fun i _ => ((hD (some i)).1.comp_param contDiff_fst.contDiffOn (mapsTo_univ _ _)).smul
        ((contDiff_apply ℝ ℝ i).comp contDiff_snd).contDiffOn)
  have hC0 (s : ℝ) : C (s, 0) = D none s := funext fun x => by simp [C]
  have hv (s : ℝ) (i : Fin k) : variation C (s, 0) (0, Pi.single i 1) = D (some i) s := by
    refine funext fun x => ?_
    rw [variation_apply, ← (((hC.contDiffOn x).contDiffAt univ_mem).differentiableAt
      (by simp)).lineDeriv_eq_fderiv, lineDeriv]
    have h1 : (fun t : ℝ => C ((s, 0) + t • (0, Pi.single i 1)) x) =
        fun t => D none s x + t • D (some i) s x := funext fun t => by
      simp [C, Pi.single_apply, ite_smul]
    rw [h1]
    simpa using (((hasDerivAt_id (0 : ℝ)).smul_const (D (some i) s x)).const_add (D none s x)).deriv
  have hp (s : ℝ) : Ω.pullback C (s, 0) (fun i => (0, Pi.single i 1)) =
      Ω (D none s) fun i => D (some i) s := by
    rw [SectionForm.pullback_apply, hC0]
    exact congrArg _ (funext fun i => hv s i)
  obtain ⟨K, hK, m, ε, hε, h𝒟⟩ := h𝒟
  obtain ⟨U, hU𝒟, hU, h0⟩ :=
    eventually_nhds_iff.1 (hC.isSmoothLimit isOpen_univ (mem_univ 0) K hK m ε hε)
  have hCU : MapsTo C U 𝒟 := fun p hp => h𝒟 _ (hC.isSmooth (mem_univ p)) (by
    simpa only [← Prod.mk_zero_zero, hC0, (hD none).2.1, Option.elim_none] using hU𝒟 p hp)
  have h1 := (h.contDiffOn hU (hC.mono (subset_univ U)) hCU).continuousOn.continuousAt
    (hU.mem_nhds h0)
  have h2 : Tendsto (fun j => (r j, (0 : Fin k → ℝ))) atTop (𝓝 0) :=
    hr.prodMk_nhds tendsto_const_nhds
  have h3 := (h1.tendsto.comp h2).eval_const fun i => (0, Pi.single i 1)
  simpa only [Function.comp_def, ← Prod.mk_zero_zero, hp, (hD _).2.1, (hD _).2.2, Option.elim_none,
    Option.elim_some] using h3

end FurtherProofs.InstantonKnot.MetricBundle
