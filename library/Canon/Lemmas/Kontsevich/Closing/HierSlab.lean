/-
The holonomy of the hierarchical data between the window and the caps.
-/
import Canon.Lemmas.Kontsevich.Closing.HierData
import Canon.Lemmas.Kontsevich.Closing.InsertSlab
import Canon.Lemmas.Kontsevich.Plat.BraidSlab
import Canon.Lemmas.Kontsevich.Plat.Smallness

/-!
# The holonomy of the hierarchical data

Between the window and the height `1` the holonomy of the hierarchical data is, up to a
negligible family, the regularised braid representation of the nesting times the holonomy of the
ascending strands alone between the window and the first places, which is tempered.  Below the
window it is the inverse of the holonomy above.

* `Kontsevich.Closing.clusterHol`: the holonomy of the ascending strands alone.
* `Kontsevich.Closing.asympEq_dataHol_hierClosing`: the upper half.
* `Kontsevich.Closing.dataHol_hierClosing_lower`: the lower half.
-/

open MeasureTheory Set Filter Asymptotics Topology
open KZAssociator StrandChord StrandChord.CompletedChordAlgebra

open scoped ContDiff

noncomputable section

namespace Kontsevich

namespace Closing

open Invariance Plat Braid StrandChord.Plat StrandChord.SlicedPlat StrandChord.ClosedPlat

section IteratedIntegrals

variable {Q : Type*}

/-- Iterated integrals see the functions only inside the interval. -/
theorem iterInt_congr_Ioo {g g' : Q → ℝ → ℂ} {a b : ℝ}
    (h : ∀ q, ∀ t ∈ Ioo b a, g q t = g' q t) (l : List Q) :
    ∀ s ∈ Icc b a, iterInt g l s b = iterInt g' l s b := by
  induction l with
  | nil => exact fun s _ => rfl
  | cons q l ih =>
    intro s hs
    rw [iterInt_cons, iterInt_cons, intervalIntegral.integral_of_le hs.1,
      intervalIntegral.integral_of_le hs.1, integral_Ioc_eq_integral_Ioo,
      integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    show g q t * iterInt g l t b = g' q t * iterInt g' l t b
    rw [h q t ⟨ht.1, ht.2.trans_le hs.2⟩, ih t ⟨ht.1.le, ht.2.le.trans hs.2⟩]

/-- The integral of the absolute value of the logarithmic derivative along an affine function of
a monotone parameter. -/
theorem integral_norm_affine_log {s : ℝ → ℝ} (hs : ContDiff ℝ ∞ s) (hmono : Monotone s)
    {a b : ℝ} (hba : b ≤ a) {c d : ℝ} (hpos : ∀ t ∈ Icc b a, 0 < c + s t * d) :
    ∫ t in b..a, ‖((deriv s t * d / (c + s t * d) : ℝ) : ℂ)‖ ≤
      |Real.log (c + s a * d)| + |Real.log (c + s b * d)| := by
  have hderiv : ∀ t ∈ uIcc b a, HasDerivAt (fun t => Real.log (c + s t * d))
      (deriv s t * d / (c + s t * d)) t := by
    intro t ht
    rw [uIcc_of_le hba] at ht
    exact (((hs.differentiable (by simp) t).hasDerivAt.mul_const d).const_add c).log (hpos t ht).ne'
  have hcont : ContinuousOn (fun t => deriv s t * d / (c + s t * d)) (uIcc b a) := by
    rw [uIcc_of_le hba]
    exact ((hs.continuous_deriv (by simp)).mul continuous_const).continuousOn.div
      (continuous_const.add (hs.continuous.mul continuous_const)).continuousOn
      fun t ht => (hpos t ht).ne'
  have hint := hcont.intervalIntegrable (μ := volume)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  simp only [Complex.norm_real, Real.norm_eq_abs]
  have h1 := abs_sub (Real.log (c + s a * d)) (Real.log (c + s b * d))
  rcases le_or_gt 0 d with hd | hd
  · rw [intervalIntegral.integral_congr (g := fun t => deriv s t * d / (c + s t * d))
      fun t ht => ?_, hFTC]
    · exact (le_abs_self _).trans h1
    · rw [uIcc_of_le hba] at ht
      exact abs_of_nonneg (div_nonneg (mul_nonneg hmono.deriv_nonneg hd) (hpos t ht).le)
  · rw [intervalIntegral.integral_congr (g := fun t => -(deriv s t * d / (c + s t * d)))
      fun t ht => ?_, intervalIntegral.integral_neg, hFTC]
    · exact (neg_le_abs _).trans h1
    · rw [uIcc_of_le hba] at ht
      exact abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos hmono.deriv_nonneg hd.le) (hpos t ht).le)

end IteratedIntegrals

variable {m : ℕ}

/-- The ascending strands of the data alone. -/
def clusterStrands (F : DatumFamily m) : PictureFamily :=
  ⟨m, fun _ => true, fun _ _ => -1, fun _ _ => 1, fun k u => F.Z (even k) u⟩

/-- The holonomy of the ascending strands of the data alone between the heights `1/6` and
`1/2`. -/
def clusterHol (F : DatumFamily m) (u : ℝ) :
    GradedCompletion (ChordAlgebra.degreePart ℂ (Fin m)) :=
  wordSeries (fun q => kzScalar • chordLetter m q)
    fun l => iterInt ((clusterStrands F).pic u).form l (1 / 2) (1 / 6)

variable {r : Fin m → ℝ} {π : Equiv.Perm (Fin m)} {B ε₀ : ℝ}
  (hπ : StrictMono fun k => r (π.symm k)) (hB : ∀ i, |r i| ≤ B) (hε : ε₀ ≤ 1 / 2)
  (hεB : ε₀ * B < 1) (hB0 : 0 ≤ B)

include hπ hB hε hεB hB0 in
/-- The forms of the strands of the data are continuous. -/
theorem continuous_form_hierClosing {u : ℝ} (hu : u ∈ Ioo 0 ε₀)
    (q : Fin (2 * m) × Fin (2 * m)) :
    Continuous (((dataStrands (hierClosing r π)).pic u).form q) :=
  continuous_form_strands ((isCarrier_hierClosing hπ hB hε hεB hB0).contDiff_Z hu)
    ((isCarrier_hierClosing hπ hB hε hεB hB0).plat u hu).injective q

/-- The forms of the data above the height `0` are those of the upper strands. -/
theorem form_hierClosing_of_pos (u : ℝ) (a b : Fin (2 * m)) {t : ℝ} (ht : 0 < t) :
    ((dataStrands (hierClosing r π)).pic u).form (a, b) t =
      (deriv (upperStrand r π u a) t - deriv (upperStrand r π u b) t) /
        (upperStrand r π u a t - upperStrand r π u b t) := by
  have hev : ∀ j, (hierClosing r π).Z j u =ᶠ[𝓝 t] upperStrand r π u j := fun j => by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    show upperStrand r π u j |s| = _
    rw [abs_of_pos hs]
  show (deriv ((hierClosing r π).Z a u) t - deriv ((hierClosing r π).Z b u) t) /
    ((hierClosing r π).Z a u t - (hierClosing r π).Z b u t) = _
  rw [(hev a).deriv_eq, (hev b).deriv_eq, (hev a).eq_of_nhds, (hev b).eq_of_nhds]

include hπ hB hε hεB hB0 in
/-- **The lower half is inverse to the upper half.** -/
theorem dataHol_hierClosing_lower {u : ℝ} (hu : u ∈ Ioo 0 ε₀) :
    dataHol (hierClosing r π) u (-1 / 6) (-1) =
      Ring.inverse (dataHol (hierClosing r π) u 1 (1 / 6)) := by
  have hg := fun q => (continuous_form_hierClosing hπ hB hε hεB hB0 hu q).continuousOn (s := univ)
  refine (wordSeries_iterInt_comp (fun q => kzScalar • chordLetter (2 * m) q)
      (fun q => kzScalar • chordLetter (2 * m) q) isOpen_univ convex_univ isOpen_univ convex_univ
      hg hg (φ := fun t => -t) (φ' := fun _ => -1) (fun t _ => (hasDerivAt_id t).neg)
      (fun _ _ => trivial) (fun t _ => ?_) trivial trivial).trans ?_
  · rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    refine Eq.trans ?_ (smul_smul _ _ _).symm
    refine congrArg (fun z : ℂ => z • _) ?_
    have hsymm : ∀ j, (hierClosing r π).Z j u = fun s => (hierClosing r π).Z j u (-s) := by
      intro j
      funext s
      show upperStrand r π u j |s| = upperStrand r π u j |(-s)|
      rw [abs_neg]
    show (deriv ((hierClosing r π).Z q.1 u) t - deriv ((hierClosing r π).Z q.2 u) t) /
        ((hierClosing r π).Z q.1 u t - (hierClosing r π).Z q.2 u t) =
      ((-1 : ℝ) : ℂ) * ((deriv ((hierClosing r π).Z q.1 u) (-t) -
        deriv ((hierClosing r π).Z q.2 u) (-t)) /
          ((hierClosing r π).Z q.1 u (-t) - (hierClosing r π).Z q.2 u (-t)))
    conv_lhs => rw [hsymm q.1, hsymm q.2]
    rw [deriv_comp_neg, deriv_comp_neg]
    push_cast
    ring
  · norm_num
    exact wordSeries_iterInt_swap _ isOpen_univ convex_univ hg trivial trivial

include hε in
/-- Between the heights `1/2` and `1` the data follow the word of the nesting. -/
theorem dataHol_hierClosing_word {u : ℝ} (hu : u ∈ Ioo 0 ε₀) :
    dataHol (hierClosing r π) u 1 (1 / 2) =
      CompletedChordAlgebra.pull ℂ (fun a => some ((nestTop m).symm a))
        (wordSeries (fun q => kzScalar • chordLetter (2 * m) q) fun l => iterInt
          (Picture.form ⟨2 * m, fun _ => true, fun _ => -1, fun _ => 1,
            wordPath (hierBase (2 * m) u) (hierRadius (2 * m) u) (nestWord (2 * m) m)⟩) l 1
              (-1)) := by
  set x := hierBase (2 * m) u
  set δ := hierRadius (2 * m) u
  set W := nestWord (2 * m) m
  set P : Picture := ⟨2 * m, fun _ => true, fun _ => -1, fun _ => 1, wordPath x δ W⟩ with hP
  have hadm : IsAdmissible x δ := isAdmissible_hier hu.1 (hu.2.trans_le hε)
  have hW : ∀ j, ContDiff ℝ ∞ fun t : ℝ => wordPath x δ W j t := fun j =>
    contDiff_wordPath (X := fun _ : ℝ => x) (D := fun _ : ℝ => δ) (S := fun t : ℝ => t)
      contDiff_const contDiff_const contDiff_id W j
  have hcW : ∀ q, Continuous (P.form q) := by
    intro q
    show Continuous fun t =>
      (deriv (fun t => wordPath x δ W q.1 t) t - deriv (fun t => wordPath x δ W q.2 t) t) /
        (wordPath x δ W q.1 t - wordPath x δ W q.2 t)
    by_cases hq : q.1 = q.2
    · simp only [hq, sub_self, zero_div]
      exact continuous_const
    · exact (((hW q.1).continuous_deriv (by simp)).sub ((hW q.2).continuous_deriv (by simp))).div
        ((hW q.1).continuous.sub (hW q.2).continuous)
        fun t h0 => hq (hadm.wordPath_injective W t (sub_eq_zero.1 h0))
  set g : Fin (2 * m) × Fin (2 * m) → ℝ → ℂ := fun q t =>
    4 * P.form ((nestTop m).symm q.1, (nestTop m).symm q.2) (4 * t - 3) with hg
  have hgc : ∀ q, Continuous (g q) := fun q =>
    continuous_const.mul ((hcW _).comp ((continuous_const.mul continuous_id).sub continuous_const))
  have heq : ∀ q : Fin (2 * m) × Fin (2 * m), ∀ t ∈ Ioo (1 / 2 : ℝ) 1,
      ((dataStrands (hierClosing r π)).pic u).form q t = g q t := by
    rintro ⟨a, b⟩ t ht
    refine (form_hierClosing_of_pos u a b (by linarith [ht.1])).trans ?_
    have hd : ∀ j, deriv (upperStrand r π u j) t =
        4 * deriv (wordPath x δ W ((nestTop m).symm j)) (4 * t - 3) := by
      intro j
      have hev : upperStrand r π u j =ᶠ[𝓝 t]
          fun s => wordPath x δ W ((nestTop m).symm j) (4 * s - 3) := by
        filter_upwards [Ioi_mem_nhds ht.1] with s hs
        exact upperStrand_of_half_le u j (le_of_lt hs)
      rw [hev.deriv_eq]
      have h1 := ((hW ((nestTop m).symm j)).differentiable (by simp) (4 * t - 3)).hasDerivAt.scomp
        t (((hasDerivAt_id t).const_mul 4).sub_const 3)
      refine h1.deriv.trans ?_
      simp
    rw [hd, hd, upperStrand_of_half_le u a ht.1.le, upperStrand_of_half_le u b ht.1.le]
    show _ = 4 * ((deriv (wordPath x δ W ((nestTop m).symm a)) (4 * t - 3) -
      deriv (wordPath x δ W ((nestTop m).symm b)) (4 * t - 3)) / _)
    ring
  have h1 : (fun l => iterInt ((dataStrands (hierClosing r π)).pic u).form l 1 (1 / 2)) =
      fun l => iterInt g l 1 (1 / 2) :=
    funext fun l => iterInt_congr_Ioo heq l 1 ⟨by norm_num, le_rfl⟩
  refine (congrArg (wordSeries fun q => kzScalar • chordLetter (2 * m) q) h1).trans ?_
  rw [pull_wordSeries]
  refine (wordSeries_iterInt_comp
    (pullLetter (fun a => some ((nestTop m).symm a)) fun q => kzScalar • chordLetter (2 * m) q)
    (fun q => kzScalar • chordLetter (2 * m) q) isOpen_univ convex_univ isOpen_univ convex_univ
    (fun q => (hcW q).continuousOn) (fun q => (hgc q).continuousOn) (φ := fun t => 4 * t - 3)
    (φ' := fun _ => 4) (fun t _ => by simpa using ((hasDerivAt_id t).const_mul 4).sub_const 3)
    (fun _ _ => trivial) (fun t _ => ?_) trivial trivial).trans ?_
  swap
  · norm_num
    rfl
  · rw [Finset.smul_sum]
    refine Eq.trans ?_ (Finset.sum_congr rfl fun q _ => (smul_smul _ _ _).symm)
    refine sum_smul_pullLetter_chordLetter _ (nestTop m) (fun y a => ?_) kzScalar
      (fun q => ((4 : ℝ) : ℂ) * P.form q (4 * t - 3)) (fun a b => ?_) (fun a => ?_) (fun q => g q t)
      (fun a b => ?_) fun y z hyz => ?_
    · rw [Option.some_inj, Equiv.symm_apply_eq, eq_comm]
    · rw [Picture.form_swap]
    · show _ * ((_ - _) / (_ - _)) = (0 : ℂ)
      rw [sub_self, zero_div, mul_zero]
    · simp [hg]
    · simp at hyz

/-- The logarithms of the gaps are tempered. -/
theorem gapBound_mem_tempered (K L : ℝ) :
    (fun u : ℝ => ((K + L * |Real.log u| : ℝ) : ℂ)) ∈ tempered := by
  refine mem_tempered_congr (tempered.add_mem (const_mem_tempered (K : ℂ))
    (tempered.smul_mem (-(L : ℂ)) log_mem_tempered)) ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with u hu
  rw [abs_of_neg (Real.log_neg hu.1 hu.2)]
  simp

/-- A form of the data between the heights `1/6` and `1/2`. -/
theorem form_hierClosing_adapter (u : ℝ) (a b : Fin (2 * m)) {t : ℝ}
    (ht : t ∈ Ioo (1 / 6 : ℝ) (1 / 2)) :
    ((dataStrands (hierClosing r π)).pic u).form (a, b) t =
      ((deriv (fun s => Real.smoothTransition (4 * s - 1)) t *
          -(adapterShift r π u a - adapterShift r π u b) /
        ((hierBase (2 * m) u ((nestTop m).symm a) + adapterShift r π u a -
            (hierBase (2 * m) u ((nestTop m).symm b) + adapterShift r π u b)) +
          Real.smoothTransition (4 * t - 1) *
            -(adapterShift r π u a - adapterShift r π u b)) : ℝ) : ℂ) := by
  rw [form_hierClosing_of_pos u a b (by linarith [ht.1])]
  have hd : ∀ j, deriv (upperStrand r π u j) t =
      ((-(deriv (fun s => Real.smoothTransition (4 * s - 1)) t) * adapterShift r π u j : ℝ) :
        ℂ) := by
    intro j
    have hev : upperStrand r π u j =ᶠ[𝓝 t] fun s => ((hierBase (2 * m) u ((nestTop m).symm j) +
        (1 - Real.smoothTransition (4 * s - 1)) * adapterShift r π u j : ℝ) : ℂ) := by
      filter_upwards [Iio_mem_nhds ht.2] with s hs
      exact upperStrand_of_le_half u j (le_of_lt hs)
    rw [hev.deriv_eq]
    have hψ : HasDerivAt (fun s => Real.smoothTransition (4 * s - 1))
        (deriv (fun s => Real.smoothTransition (4 * s - 1)) t) t :=
      ((Real.smoothTransition.contDiff (n := 1)).comp
        ((contDiff_const.mul contDiff_id).sub contDiff_const)).differentiable one_ne_zero t
          |>.hasDerivAt
    exact (((hψ.const_sub 1).mul_const _).const_add _).ofReal_comp.deriv
  rw [hd, hd, upperStrand_of_le_half u a ht.2.le, upperStrand_of_le_half u b ht.2.le,
    ← Complex.ofReal_sub, ← Complex.ofReal_sub, ← Complex.ofReal_div]
  congr 1
  ring

/-- The smooth transition of the adapters is monotone. -/
theorem monotone_adapter : Monotone fun s : ℝ => Real.smoothTransition (4 * s - 1) :=
  fun _ _ h => Real.smoothTransition.monotone (by linarith)

/-- The smooth transition of the adapters is smooth. -/
theorem contDiff_adapter : ContDiff ℝ ∞ fun s : ℝ => Real.smoothTransition (4 * s - 1) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

include hπ hB hB0 in
/-- **The integrals of the forms of the ascending strands are tempered, those of the other forms
negligible.** -/
theorem exists_integral_form_adapter_le :
    ∃ K L : ℝ, ∀ᶠ u in 𝓝[>] (0 : ℝ), 0 ≤ K + L * |Real.log u| ∧ ∀ a b : Fin (2 * m),
      ((isUp a = true ∧ isUp b = true) →
        ∫ t in (1 / 6 : ℝ)..(1 / 2), ‖((dataStrands (hierClosing r π)).pic u).form (a, b) t‖ ≤
          K + L * |Real.log u|) ∧
      (¬ (isUp a = true ∧ isUp b = true) →
        ∫ t in (1 / 6 : ℝ)..(1 / 2), ‖((dataStrands (hierClosing r π)).pic u).form (a, b) t‖ ≤
          2 * (B + 1) * u) := by
  classical
  set R : Fin m → ℝ := fun k => r (π.symm k)
  set K := Real.log 2 + ∑ k, ∑ l, |Real.log (R l - R k)| with hK
  refine ⟨K, 3 * m, ?_⟩
  have hlog2 := Real.log_nonneg (one_le_two (α := ℝ))
  have hsum0 : 0 ≤ ∑ k, ∑ l, |Real.log (R l - R k)| :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / (2 * (B + 1)) by positivity),
    self_mem_nhdsWithin,
    Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with u hu1 hu0 hu2
  replace hu0 : 0 < u := hu0
  have huB : u * (2 * (B + 1)) < 1 := (lt_div_iff₀ (by positivity)).1 hu1.2
  have hKL : 0 ≤ K + 3 * m * |Real.log u| := by
    have : (0 : ℝ) ≤ 3 * m * |Real.log u| := by positivity
    rw [hK]
    linarith
  refine ⟨hKL, ?_⟩
  set τ := (nestTop m).symm
  have hs16 : Real.smoothTransition (4 * (1 / 6 : ℝ) - 1) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by norm_num)
  have hs12 : Real.smoothTransition (4 * (1 / 2 : ℝ) - 1) = 1 :=
    Real.smoothTransition.one_of_one_le (by norm_num)
  have hcongr : ∀ a b : Fin (2 * m),
      ∫ t in (1 / 6 : ℝ)..(1 / 2), ‖((dataStrands (hierClosing r π)).pic u).form (a, b) t‖ =
        ∫ t in (1 / 6 : ℝ)..(1 / 2),
          ‖((deriv (fun s => Real.smoothTransition (4 * s - 1)) t *
              -(adapterShift r π u a - adapterShift r π u b) /
            ((hierBase (2 * m) u (τ a) + adapterShift r π u a -
                (hierBase (2 * m) u (τ b) + adapterShift r π u b)) +
              Real.smoothTransition (4 * t - 1) *
                -(adapterShift r π u a - adapterShift r π u b)) : ℝ) : ℂ)‖ := by
    intro a b
    rw [intervalIntegral.integral_of_le (by norm_num),
      intervalIntegral.integral_of_le (by norm_num),
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun t ht => by
      rw [form_hierClosing_adapter u a b ht]
  have hswap : ∀ a b : Fin (2 * m),
      ∫ t in (1 / 6 : ℝ)..(1 / 2), ‖((dataStrands (hierClosing r π)).pic u).form (a, b) t‖ =
        ∫ t in (1 / 6 : ℝ)..(1 / 2), ‖((dataStrands (hierClosing r π)).pic u).form (b, a) t‖ := by
    intro a b
    refine intervalIntegral.integral_congr fun t _ => congrArg norm ?_
    exact Picture.form_swap ((dataStrands (hierClosing r π)).pic u) b a t
  have hzero : ∀ a b : Fin (2 * m), adapterShift r π u a = adapterShift r π u b →
      ∫ t in (1 / 6 : ℝ)..(1 / 2), ‖((dataStrands (hierClosing r π)).pic u).form (a, b) t‖ = 0 := by
    intro a b hab
    rw [hcongr, hab]
    simp
  have hmono := strictMono_hierBase (n := 2 * m) hu0 (by linarith [hu2.2])
  -- the ascending strands
  have hup : ∀ k l : Fin m, k < l →
      ∫ t in (1 / 6 : ℝ)..(1 / 2),
        ‖((dataStrands (hierClosing r π)).pic u).form (even l, even k) t‖ ≤
          K + 3 * m * |Real.log u| := by
    intro k l hkl
    rw [hcongr]
    set X := hierBase (2 * m) u (τ (even l)) - hierBase (2 * m) u (τ (even k)) with hX
    set Y := u ^ m * (R l - R k) with hY
    have hlt : τ (even k) < τ (even l) :=
      Fin.lt_def.2 (by rw [nestTop_symm_even, nestTop_symm_even]; exact hkl)
    have hX0 : 0 < X := sub_pos.2 (hmono hlt)
    have hR : 0 < R l - R k := sub_pos.2 (hπ hkl)
    have hY0 : 0 < Y := mul_pos (pow_pos hu0 m) hR
    have hval : ∀ s : ℝ, (hierBase (2 * m) u (τ (even l)) + adapterShift r π u (even l) -
        (hierBase (2 * m) u (τ (even k)) + adapterShift r π u (even k))) +
        s * -(adapterShift r π u (even l) - adapterShift r π u (even k)) =
          (1 - s) * Y + s * X := by
      intro s
      simp only [adapterShift, isUp_even, if_true, slot_even, hX, hY, R]
      ring
    refine (integral_norm_affine_log contDiff_adapter monotone_adapter (by norm_num)
      fun t _ => ?_).trans ?_
    · rw [hval]
      have h0 := Real.smoothTransition.nonneg (4 * t - 1)
      have h1 := Real.smoothTransition.le_one (4 * t - 1)
      rcases h0.eq_or_lt with h | h
      · rw [← h]
        simpa using hY0
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) hY0.le) (mul_pos h hX0)
    rw [hval, hval, hs16, hs12]
    simp only [sub_self, zero_mul, one_mul, zero_add, sub_zero, add_zero]
    have hXlow : u ^ (2 * m) / 2 ≤ X := by
      have h1 : hierBase (2 * m) u (τ (even k)) ≤ hierBase (2 * m) u (τ (even l)) * u :=
        calc hierBase (2 * m) u (τ (even k))
            ≤ u ^ (2 * m - 1 - (τ (even l)).val + 1) :=
              pow_le_pow_of_le_one hu0.le (by linarith [hu2.2]) (by
                have := Fin.lt_def.1 hlt
                have := (τ (even l)).isLt
                omega)
          _ = hierBase (2 * m) u (τ (even l)) * u := pow_succ _ _
      have h2 : u ^ (2 * m) ≤ hierBase (2 * m) u (τ (even l)) :=
        pow_le_pow_of_le_one hu0.le (by linarith [hu2.2]) (by omega)
      have h3 := mul_le_mul_of_nonneg_left hu2.2.le (hierBase_pos hu0 (τ (even l))).le
      rw [hX]
      linarith
    have hX1 : X ≤ 1 := by
      have h1 : hierBase (2 * m) u (τ (even l)) ≤ 1 := pow_le_one₀ hu0.le (by linarith [hu2.2])
      linarith [hierBase_pos hu0 (τ (even k))]
    have hlogX : |Real.log X| ≤ 2 * m * |Real.log u| + Real.log 2 := by
      rw [abs_of_nonpos (Real.log_nonpos hX0.le hX1)]
      have h1 := Real.log_le_log (by positivity) hXlow
      rw [Real.log_div (by positivity) two_ne_zero, Real.log_pow] at h1
      push_cast at h1
      nlinarith [neg_le_abs (Real.log u), Nat.cast_nonneg (α := ℝ) m]
    have hlogY : |Real.log Y| ≤ m * |Real.log u| + |Real.log (R l - R k)| := by
      rw [hY, Real.log_mul (pow_pos hu0 m).ne' hR.ne', Real.log_pow]
      exact (abs_add_le _ _).trans (by rw [abs_mul, Nat.abs_cast])
    have hterm : |Real.log (R l - R k)| ≤ ∑ k, ∑ l, |Real.log (R l - R k)| :=
      (Finset.single_le_sum (f := fun l => |Real.log (R l - R k)|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ l)).trans (Finset.single_le_sum
          (f := fun k => ∑ l, |Real.log (R l - R k)|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ k))
    rw [hK]
    linarith
  -- an ascending and a descending strand
  have hcross : ∀ k l : Fin m,
      ∫ t in (1 / 6 : ℝ)..(1 / 2),
        ‖((dataStrands (hierClosing r π)).pic u).form (odd l, even k) t‖ ≤ 2 * (B + 1) * u := by
    intro k l
    rw [hcongr]
    set xk := hierBase (2 * m) u (τ (even k))
    set xl := hierBase (2 * m) u (τ (odd l))
    have hm : m - 1 + 1 = m := by
      have := k.isLt
      omega
    have hum : u ^ m = u ^ (m - 1) * u := by rw [← pow_succ, hm]
    have hxk0 : 0 ≤ xk := (hierBase_pos hu0 _).le
    have hxk : xk ≤ u ^ m :=
      pow_le_pow_of_le_one hu0.le (by linarith [hu2.2]) (by
        have : (τ (even k)).val = k.val := nestTop_symm_even k
        have := k.isLt
        omega)
    have hxl : u ^ (m - 1) ≤ xl :=
      pow_le_pow_of_le_one hu0.le (by linarith [hu2.2]) (by
        have : m ≤ (τ (odd l)).val := le_nestTop_symm_odd l
        omega)
    have hRk : |u ^ m * R k| ≤ u ^ m * B := by
      rw [abs_mul, abs_of_pos (pow_pos hu0 m)]
      exact mul_le_mul_of_nonneg_left (hB _) (pow_pos hu0 m).le
    have hR' := abs_le.1 hRk
    have hshift : |adapterShift r π u (even k)| ≤ u ^ m * (B + 1) := by
      simp only [adapterShift, isUp_even, if_true, slot_even]
      rw [abs_le]
      constructor <;> nlinarith [hxk, hxk0, hR'.1, hR'.2, pow_pos hu0 m]
    have hval : ∀ s, s ∈ Icc (0 : ℝ) 1 → u ^ (m - 1) / 2 ≤
        (xl + adapterShift r π u (odd l) - (xk + adapterShift r π u (even k))) +
          s * -(adapterShift r π u (odd l) - adapterShift r π u (even k)) := by
      intro s hs
      simp only [adapterShift, isUp_even, isUp_odd, Bool.false_eq_true, if_false, if_true,
        slot_even]
      have h1 : (1 - s) * (u ^ m * R k) + s * xk ≤ u ^ m * (B + 1) := by
        have e1 := mul_le_mul_of_nonneg_left hR'.2 (sub_nonneg.2 hs.2)
        have e2 := mul_le_mul_of_nonneg_left hxk hs.1
        nlinarith [pow_pos hu0 m, hs.1, hs.2, hB0]
      have h2 : u ^ m * (B + 1) ≤ u ^ (m - 1) / 2 := by
        rw [hum]
        nlinarith [pow_pos hu0 (m - 1), huB]
      show u ^ (m - 1) / 2 ≤ (xl + 0 - (xk + (u ^ m * R k - xk))) +
        s * -(0 - (u ^ m * R k - xk))
      nlinarith
    have hψd : ∀ t, 0 ≤ deriv (fun s => Real.smoothTransition (4 * s - 1)) t := fun t =>
      monotone_adapter.deriv_nonneg
    refine (le_abs_self _).trans ?_
    rw [← Real.norm_eq_abs]
    refine (intervalIntegral.norm_integral_le_of_norm_le
      (g := fun t => deriv (fun s => Real.smoothTransition (4 * s - 1)) t * (2 * (B + 1) * u))
      (by norm_num) ?_ ?_).trans ?_
    · refine Eventually.of_forall fun t _ => ?_
      rw [norm_norm, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg (hψd t),
        abs_neg, mul_div_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (hψd t)
      have hden := hval (Real.smoothTransition (4 * t - 1))
        ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
      have hpm : 0 < u ^ (m - 1) / 2 := half_pos (pow_pos hu0 _)
      have hnum : |adapterShift r π u (odd l) - adapterShift r π u (even k)| ≤ u ^ m * (B + 1) := by
        rw [show adapterShift r π u (odd l) = 0 by simp [adapterShift], zero_sub, abs_neg]
        exact hshift
      calc _ ≤ u ^ m * (B + 1) / (u ^ (m - 1) / 2) :=
            div_le_div₀ (by positivity) hnum hpm (hden.trans (le_abs_self _))
        _ = 2 * (B + 1) * u := by
            rw [hum]
            field_simp
    · exact ((contDiff_adapter.continuous_deriv (by simp)).mul continuous_const).intervalIntegrable
        _ _
    · rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_deriv_eq_sub'
        (fun s => Real.smoothTransition (4 * s - 1)) rfl
        (fun t _ => contDiff_adapter.differentiable (by simp) t)
        (contDiff_adapter.continuous_deriv (by simp)).continuousOn, hs12, hs16, sub_zero, one_mul]
  intro a b
  have hsmall : (0 : ℝ) ≤ 2 * (B + 1) * u := by positivity
  rcases Nat.mod_two_eq_zero_or_one a.val with ha | ha <;>
    rcases Nat.mod_two_eq_zero_or_one b.val with hb | hb
  · rw [← even_slot ha, ← even_slot hb]
    refine ⟨fun _ => ?_, fun h => absurd ⟨isUp_even _, isUp_even _⟩ h⟩
    rcases lt_trichotomy (slot a) (slot b) with h | h | h
    · rw [hswap]
      exact hup _ _ h
    · rw [hzero _ _ (by rw [h])]
      exact hKL
    · exact hup _ _ h
  · rw [← even_slot ha, ← odd_slot hb]
    refine ⟨fun h => by simp at h, fun _ => ?_⟩
    rw [hswap]
    exact hcross _ _
  · rw [← odd_slot ha, ← even_slot hb]
    exact ⟨fun h => by simp at h, fun _ => hcross _ _⟩
  · rw [← odd_slot ha, ← odd_slot hb]
    refine ⟨fun h => by simp at h, fun _ => ?_⟩
    rw [hzero _ _ (by simp [adapterShift])]
    exact hsmall

/-- The regularised representation of the nesting at the scale `u`, read at the places on top. -/
def nestModel (h : IsAssociator ℂ kzAssociator) (u : ℝ) : CompletedChordAlgebra ℂ (Fin (2 * m)) :=
  expS (regGen (1 : Equiv.Perm (Fin (2 * m)))) (Real.log u : ℂ) *
    (braidRep h (2 * m) (nestBraid (2 * m) m)).left.val *
    permute ℂ (nestTop m) (expS (regGen (1 : Equiv.Perm (Fin (2 * m)))) (-(Real.log u : ℂ)))

/-- The model of the nesting is tempered. -/
theorem isTempered_nestModel (h : IsAssociator ℂ kzAssociator) :
    IsTempered (ChordAlgebra.degreePart ℂ (Fin (2 * m))) (nestModel (m := m) h) :=
  ((isTempered_expS _ log_mem_tempered).mul (isTempered_const _)).mul
    (isTempered_permute _ (isTempered_expS _ (neg_mem log_mem_tempered)))

section General

variable {F : DatumFamily m} {Λ η : ℝ → ℝ}

/-- The forms of the ascending strands alone are those of the data. -/
theorem form_clusterStrands (F : DatumFamily m) (u : ℝ) (q : Fin m × Fin m) :
    ((clusterStrands F).pic u).form q = ((dataStrands F).pic u).form (even q.1, even q.2) :=
  rfl

/-- The forms of the data on the ascending strands alone. -/
def upForm (F : DatumFamily m) (q : Fin (2 * m) × Fin (2 * m)) (u t : ℝ) : ℂ :=
  if isUp q.1 = true ∧ isUp q.2 = true then ((dataStrands F).pic u).form q t else 0

/-- The holonomy of the ascending strands alone is tempered. -/
theorem isTempered_clusterHol
    (hc : ∀ᶠ u in 𝓝[>] (0 : ℝ), ∀ q, Continuous (((dataStrands F).pic u).form q))
    (hΛ : ∀ᶠ u in 𝓝[>] (0 : ℝ), ∀ k l : Fin m,
      ∫ t in (1 / 6 : ℝ)..(1 / 2), ‖((dataStrands F).pic u).form (even k, even l) t‖ ≤ Λ u)
    (hΛt : (fun u => (Λ u : ℂ)) ∈ tempered) :
    IsTempered (ChordAlgebra.degreePart ℂ (Fin m)) (clusterHol F) := by
  refine dMem_wordSeries _ fun l α hα => ?_
  refine (IsBigO.of_bound 1 ?_).trans (pow_mem_tempered hΛt l.length α hα)
  filter_upwards [hc, hΛ] with u hu hu'
  refine (norm_iterInt_le (Λ := Λ u)
    (fun q : Fin m × Fin m => (hu (even q.1, even q.2)).intervalIntegrable _ _)
    (fun q => hu' q.1 q.2) l (right_mem_Icc.2 (by norm_num))).trans ?_
  rw [one_mul, Pi.pow_apply, norm_pow, Complex.norm_real, Real.norm_eq_abs, ← abs_pow]
  exact le_abs_self _

/-- **Up to a negligible family only the ascending strands count** between the heights `1/6` and
`1/2`, when the other forms are negligible. -/
theorem asympEq_dataHol_evens
    (hc : ∀ᶠ u in 𝓝[>] (0 : ℝ), ∀ q, Continuous (((dataStrands F).pic u).form q))
    (hΛ : ∀ᶠ u in 𝓝[>] (0 : ℝ), 0 ≤ Λ u ∧ 0 ≤ η u ∧ ∀ a b : Fin (2 * m),
      (isUp a = true ∧ isUp b = true →
        ∫ t in (1 / 6 : ℝ)..(1 / 2), ‖((dataStrands F).pic u).form (a, b) t‖ ≤ Λ u) ∧
      (¬ (isUp a = true ∧ isUp b = true) →
        ∫ t in (1 / 6 : ℝ)..(1 / 2), ‖((dataStrands F).pic u).form (a, b) t‖ ≤ η u))
    (hΛt : (fun u => (Λ u : ℂ)) ∈ tempered) (hηn : (fun u => (η u : ℂ)) ∈ negligible) :
    AsympEq (ChordAlgebra.degreePart ℂ (Fin (2 * m))) (fun u => dataHol F u (1 / 2) (1 / 6))
      fun u => CompletedChordAlgebra.pull ℂ (evenPlaces m) (clusterHol F u) := by
  have hψc : ∀ᶠ u in 𝓝[>] (0 : ℝ), ∀ q, Continuous (upForm F q u) := hc.mono fun u hu q => by
    unfold upForm
    by_cases hq : isUp q.1 = true ∧ isUp q.2 = true
    · simp only [hq, and_self, if_true]
      exact hu q
    · simp only [hq, if_false]
      exact continuous_const
  have hA := asympEq_slabHol (fun q => kzScalar • chordLetter (2 * m) q)
    (φ := fun (q : Fin (2 * m) × Fin (2 * m)) u => ((dataStrands F).pic u).form q)
    (ψ := upForm F) (a := fun _ => 1 / 2) (b := fun _ => 1 / 6) (Λ := Λ) (η := η)
    (Eventually.of_forall fun _ => by norm_num)
    (hc.mono fun u hu q => (hu q).intervalIntegrable _ _)
    (hψc.mono fun u hu q => (hu q).intervalIntegrable _ _)
    (hΛ.mono fun u hu q => ?_) (hΛ.mono fun u hu q => ?_) hΛt hηn
  rotate_left
  · unfold upForm
    by_cases hq : isUp q.1 = true ∧ isUp q.2 = true
    · simp only [hq, and_self, if_true]
      exact (hu.2.2 q.1 q.2).1 hq
    · simp only [hq, if_false, norm_zero, intervalIntegral.integral_zero]
      exact hu.1
  · unfold upForm
    by_cases hq : isUp q.1 = true ∧ isUp q.2 = true
    · simp only [hq, and_self, if_true, sub_self, norm_zero, intervalIntegral.integral_zero]
      exact hu.2.1
    · simp only [hq, if_false, sub_zero]
      exact (hu.2.2 q.1 q.2).2 hq
  refine hA.trans (AsympEq.of_eventuallyEq ?_)
  filter_upwards [hc, hψc] with u hu hu'
  rw [clusterHol, pull_wordSeries]
  refine wordSeries_iterInt_congr _ _ isOpen_univ convex_univ
    (fun q => ?_) (fun q => (hu' q).continuousOn) (fun t _ => ?_) trivial trivial
  · rw [form_clusterStrands]
    exact (hu _).continuousOn
  refine sum_smul_pullLetter_chordLetter (evenPlaces m) even (fun x k => ?_) kzScalar
    (fun q => ((clusterStrands F).pic u).form q t) (fun a b => ?_) (fun a => ?_)
    (fun q => upForm F q u t) (fun a b => ?_) fun x y hxy => ?_
  · unfold evenPlaces
    constructor
    · intro hx
      split_ifs at hx with hpar
      rw [← Option.some.inj hx, even_slot hpar]
    · rintro rfl
      simp
  · exact Picture.form_swap ((clusterStrands F).pic u) a b t
  · show (_ - _) / (_ - _) = (0 : ℂ)
    rw [sub_self, sub_self, zero_div]
  · simp only [upForm, isUp_even, and_self, if_true, form_clusterStrands]
    rfl
  · refine if_neg fun hup => ?_
    obtain ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩ := And.intro (isUp_iff_even.1 hup.1) (isUp_iff_even.1 hup.2)
    simp [evenPlaces] at hxy

end General

include hε in
/-- Above the height `1/2` the holonomy of the data is the model of the nesting. -/
theorem asympEq_dataHol_word (hε0 : 0 < ε₀) (h : IsAssociator ℂ kzAssociator) :
    AsympEq (ChordAlgebra.degreePart ℂ (Fin (2 * m)))
      (fun u => dataHol (hierClosing r π) u 1 (1 / 2)) (nestModel h) := by
  have h0 := asympEq_slabHol_wordPath_braidRep (N := 2 * m) h (fun _ => true) (fun _ _ => -1)
    (fun _ _ => 1) (fun e u t => wordPath (hierBase (2 * m) u) (hierRadius (2 * m) u)
      (nestWord (2 * m) m) e t) (nestWord (2 * m) m) (Eventually.of_forall fun _ _ _ _ => rfl)
  refine (AsympEq.of_eventuallyEq ?_).trans ((h0.map (ChordAlgebra.pull ℂ
    fun a => some ((nestTop m).symm a)) (ChordAlgebra.pull_mem_degreePart ℂ _)).trans
      (AsympEq.of_eventuallyEq (Eventually.of_forall fun u => ?_)))
  · filter_upwards [Ioo_mem_nhdsGT hε0] with u hu
    exact dataHol_hierClosing_word hε hu
  · show CompletedChordAlgebra.pull ℂ _ (CompletedChordAlgebra.pull ℂ _ _) = _
    rw [CompletedChordAlgebra.pull_pull, mk_nestWord]
    have he : (fun c => (some ((nestTop m).symm c)).bind fun e => some
        (BraidGroup.toPerm (2 * m) (nestBraid (2 * m) m) e)) = some := by
      funext c
      show some (BraidGroup.toPerm (2 * m) (nestBraid (2 * m) m) ((nestTop m).symm c)) = some c
      rw [← mk_nestWord, ← nestTop, Equiv.apply_symm_apply]
    rw [he, CompletedChordAlgebra.pull_some, nestModel, nestTop, mk_nestWord]

include hπ hB hε hεB hB0 in
/-- **The holonomy of the upper half of the hierarchical data.** -/
theorem asympEq_dataHol_hierClosing (hε0 : 0 < ε₀) (h : IsAssociator ℂ kzAssociator) :
    IsTempered (ChordAlgebra.degreePart ℂ (Fin m)) (clusterHol (hierClosing r π)) ∧
      AsympEq (ChordAlgebra.degreePart ℂ (Fin (2 * m)))
        (fun u => dataHol (hierClosing r π) u 1 (1 / 6))
        fun u => nestModel h u *
          CompletedChordAlgebra.pull ℂ (evenPlaces m) (clusterHol (hierClosing r π) u) := by
  obtain ⟨K, L, hKL⟩ := exists_integral_form_adapter_le hπ hB hB0
  have hmem : ∀ᶠ u in 𝓝[>] (0 : ℝ), u ∈ Ioo 0 ε₀ := Ioo_mem_nhdsGT hε0
  have hc : ∀ᶠ u in 𝓝[>] (0 : ℝ), ∀ q,
      Continuous (((dataStrands (hierClosing r π)).pic u).form q) := hmem.mono fun u hu q =>
    continuous_form_hierClosing hπ hB hε hεB hB0 hu q
  have hsmall : (fun u : ℝ => ((2 * (B + 1) * u : ℝ) : ℂ)) ∈ negligible :=
    mem_negligible_of_le one_pos (C := 2 * (B + 1)) (by
      filter_upwards [self_mem_nhdsWithin] with u hu
      have : (0 : ℝ) < u := hu
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), Real.rpow_one])
  have hclu := isTempered_clusterHol hc (hKL.mono fun u hu k l =>
    (hu.2 (even k) (even l)).1 ⟨isUp_even _, isUp_even _⟩) (gapBound_mem_tempered K L)
  have hev := asympEq_dataHol_evens (η := fun u => 2 * (B + 1) * u) hc
    ((hKL.and self_mem_nhdsWithin).mono fun u hu =>
      ⟨hu.1.1, by have : (0 : ℝ) < u := hu.2; positivity, hu.1.2⟩)
    (gapBound_mem_tempered K L) hsmall
  refine ⟨hclu, (AsympEq.of_eventuallyEq ?_).trans
    ((asympEq_dataHol_word (r := r) (π := π) hε hε0 h).mul hev (isTempered_nestModel h)
      (isTempered_pull _ hclu))⟩
  filter_upwards [hmem] with u hu
  exact wordSeries_iterInt_mul _ (by norm_num) (by norm_num)
    fun q => (continuous_form_hierClosing hπ hB hε hεB hB0 hu q).intervalIntegrable _ _

end Closing

end Kontsevich

end
