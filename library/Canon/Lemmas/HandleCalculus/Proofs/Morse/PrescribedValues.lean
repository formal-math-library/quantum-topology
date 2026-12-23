/-
Morse functions with prescribed critical values along a pseudo-gradient.
-/
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.Existence

/-!
# Rearrangement of critical values

On a closed manifold, or wherever bounded steps exist, a pseudo-gradient of a Morse function is
one of a Morse function with any prescribed critical values which increase along its connecting orbits: a combination of steps
along the field, one for each prescribed value and one correction for each critical point, plus a
small multiple of the first function.

## Main results

* `HandleCalculus.exists_monotone_steps`: nondecreasing functions on a finite set of numbers are
  combinations of steps;
* `HandleCalculus.exists_step`: the step along a field above a set of zeros into which nothing
  connects;
* `HandleCalculus.exists_prescribed_criticalValues_of_steps`,
  `HandleCalculus.exists_prescribed_criticalValues`: the rearranged function.
-/

noncomputable section

open Set Filter Function Finset
open scoped Manifold ContDiff Topology

namespace HandleCalculus

open Canon

/-- A function nondecreasing on a finite set of real numbers is there a constant plus a
nonnegative combination of the steps at these numbers. -/
theorem exists_monotone_steps (S : Finset ℝ) (d : ℝ → ℝ) (hd : MonotoneOn d S) :
    ∃ (c : ℝ) (w : ℝ → ℝ), (∀ t, 0 ≤ w t) ∧
      ∀ x ∈ S, c + ∑ t ∈ S, (if t < x then w t else 0) = d x := by
  classical
  induction S using Finset.induction_on_max with
  | empty => exact ⟨0, fun _ => 0, fun _ => le_rfl, by simp⟩
  | insert m s hms ih =>
    have hm : m ∉ s := fun h => lt_irrefl _ (hms m h)
    obtain ⟨c, w, hw, hsum⟩ := ih (hd.mono (by simp))
    rcases s.eq_empty_or_nonempty with rfl | hs
    · exact ⟨d m, fun _ => 0, fun _ => le_rfl, by simp⟩
    · have hmem := s.max'_mem hs
      set k := s.max' hs
      -- the step at the old top is never used below it
      refine ⟨c, update (update w m 0) k (d m - d k), fun t => ?_, fun x hx => ?_⟩
      · rcases eq_or_ne t k with rfl | ht
        · simpa using hd (by simp [hmem]) (by simp) (hms _ hmem).le
        · rcases eq_or_ne t m with rfl | ht' <;> simp [*]
      rw [Finset.sum_insert hm]
      have hkm : k ≠ m := (hms _ hmem).ne
      rcases Finset.mem_insert.1 hx with rfl | hx'
      · have h1 : ∀ t ∈ s.erase k,
            (if t < x then update (update w x 0) k (d x - d k) t else 0) =
              if t < k then w t else 0 := fun t ht => by
          obtain ⟨htk, hts⟩ := Finset.mem_erase.1 ht
          have htx : t < x := hms t hts
          rw [if_pos htx, if_pos (lt_of_le_of_ne (s.le_max' t hts) htk), update_of_ne htk,
            update_of_ne htx.ne]
        rw [if_neg (lt_irrefl x), zero_add, ← Finset.sum_erase_add s _ hmem,
          Finset.sum_congr rfl h1, if_pos (hms k hmem), update_self]
        have h2 := hsum k hmem
        rw [← Finset.sum_erase_add s _ hmem, if_neg (lt_irrefl k), add_zero] at h2
        linarith
      · rw [if_neg (hms x hx').not_gt, zero_add, ← hsum x hx']
        congr 1
        refine Finset.sum_congr rfl fun t ht => ?_
        by_cases h : t < x
        · have : t ≠ k := (h.trans_le (s.le_max' x hx')).ne
          rw [if_pos h, if_pos h, update_of_ne this, update_of_ne (hms t ht).ne]
        · rw [if_neg h, if_neg h]

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]

/-- A nonzero multiple plus a constant does not change non-degenerate critical points. -/
theorem isNondegenerateCriticalPoint_const_add_mul {f g : M → ℝ} {p : M} {r ε : ℝ} (hε : ε ≠ 0)
    (hp : IsNondegenerateCriticalPoint (𝓡 n) f p) (h : g =ᶠ[𝓝 p] fun x => r + ε * f x) :
    IsNondegenerateCriticalPoint (𝓡 n) g p := by
  obtain ⟨hi, hd, ⟨hfd, hf0⟩, hn⟩ := hp
  have hg2 : ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) 2 g p :=
    ((contMDiffAt_const.add (contMDiffAt_const.mul hd)).congr_of_eventuallyEq h)
  have hev : g ∘ (extChartAt (𝓡 n) p).symm =ᶠ[𝓝 (extChartAt (𝓡 n) p p)]
      fun z => r + ε * (f ∘ (extChartAt (𝓡 n) p).symm) z := by
    have hc := (continuousAt_extChartAt_symm (I := 𝓡 n) p).tendsto
    rw [extChartAt_to_inv] at hc
    exact h.comp_tendsto hc
  have he : fderiv ℝ (fun z => r + ε * (f ∘ (extChartAt (𝓡 n) p).symm) z) =
      ε • fderiv ℝ (f ∘ (extChartAt (𝓡 n) p).symm) := funext fun z => by
    rw [fderiv_const_add, Pi.smul_apply]
    exact congrFun (fderiv_const_smul_field (𝕜 := ℝ) ε) z
  refine ⟨hi, hg2, ?_, fun u hu => hn u fun v => ?_⟩
  · rw [isCriticalPoint_iff_fderiv_eq_zero hi (hg2.mdifferentiableAt (by simp)), hev.fderiv_eq,
      he, Pi.smul_apply, (isCriticalPoint_iff_fderiv_eq_zero hi hfd).1 ⟨hfd, hf0⟩, smul_zero]
  · have h1 := hu v
    have hF : ContDiffAt ℝ 2 (f ∘ (extChartAt (𝓡 n) p).symm) (extChartAt (𝓡 n) p p) := by
      have h2 := (contMDiffAt_iff.1 hd).2
      simpa [contDiffWithinAt_univ, chartAt_self_eq, Function.comp_def] using h2
    have h3 := (((hF.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt
      |>.const_smul ε).fderiv
    rw [chartHessian, hev.fderiv.fderiv_eq, he, h3] at h1
    simpa [chartHessian, hε] using h1

variable [IsManifold (𝓡 n) ∞ M] [T2Space M] {f : M → ℝ}
  {X : M → EuclideanSpace ℝ (Fin n)} {φ : ℝ → M → M}

omit [T2Space M] in
/-- Where the sets of zeros into which nothing runs have bounded steps, any values at finitely many
critical points which increase strictly along the connecting orbits are the critical values of a
Morse function with the same pseudo-gradient, which near each critical point is a positive
multiple of the first one shifted and differs from that multiple by a bounded function. -/
theorem exists_prescribed_criticalValues_of_steps (hf : IsMorseFunction (𝓡 n) f)
    (hfin : {p | IsCriticalPoint (𝓡 n) f p}.Finite) (hX : IsPseudoGradient f X)
    (hφ : IsFlowOf φ X)
    (hstep : ∀ L : Set M, HasNoConnection X φ L → ∃ H : M → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ H ∧
      (∀ x, 0 ≤ differential (𝓡 n) 𝓘(ℝ, ℝ) H x (X x)) ∧
      (∀ p, X p = 0 → (p ∈ L → H =ᶠ[𝓝 p] fun _ => 0) ∧ (p ∉ L → H =ᶠ[𝓝 p] fun _ => 1)) ∧
      ∃ B, ∀ x, |H x| ≤ B) (v : M → ℝ)
    (hv : ∀ x a b, IsCriticalPoint (𝓡 n) f a → IsCriticalPoint (𝓡 n) f b → a ≠ b →
      Tendsto (fun t => φ t x) atBot (𝓝 a) → Tendsto (fun t => φ t x) atTop (𝓝 b) → v a < v b) :
    ∃ g : M → ℝ, IsMorseFunction (𝓡 n) g ∧ IsPseudoGradient g X ∧
      (∀ p, IsCriticalPoint (𝓡 n) g p ↔ IsCriticalPoint (𝓡 n) f p) ∧
      ∃ ε > 0, (∀ p, IsCriticalPoint (𝓡 n) f p → g p = v p ∧
        g =ᶠ[𝓝 p] fun x => v p + ε * (f x - f p)) ∧ ∃ B, ∀ x, |g x - ε * f x| ≤ B := by
  classical
  set C := hfin.toFinset
  have hC : ∀ p, p ∈ C ↔ IsCriticalPoint (𝓡 n) f p := fun p => Set.Finite.mem_toFinset _
  set S := C.image v
  have hno : ∀ L : Set M, (∀ a b, IsCriticalPoint (𝓡 n) f a → IsCriticalPoint (𝓡 n) f b →
      v a < v b → b ∈ L → a ∈ L) → HasNoConnection X φ L := fun L hL x a b ha hb haL hbL h1 h2 =>
    haL (hL a b (hX.eq_zero_iff.1 ha) (hX.eq_zero_iff.1 hb)
      (hv x a b (hX.eq_zero_iff.1 ha) (hX.eq_zero_iff.1 hb) (fun e => haL (e ▸ hbL)) h1 h2) hbL)
  choose H hHs hHd hHp BH hBH using fun t : ℝ =>
    hstep _ (hno {q | v q ≤ t} fun a b _ _ hab hb => le_trans hab.le hb)
  choose K hKs hKd hKp BK hBK using fun p : M =>
    hstep _ (hno {q | v q < v p ∨ q = p} fun a b _ _ hab hb => Or.inl <| by
      rcases hb with hb | rfl
      exacts [hab.trans hb, hab])
  -- the sizes of the corrections
  obtain ⟨δ, hδ, hδv⟩ : ∃ δ > 0, ∀ x ∈ S, ∀ y ∈ S, x < y → δ ≤ y - x := by
    set D := ((S ×ˢ S).filter fun q => q.1 < q.2).image fun q => q.2 - q.1
    rcases D.eq_empty_or_nonempty with hD | hD
    · refine ⟨1, one_pos, fun x hx y hy hxy => absurd (show y - x ∈ D from ?_) (by simp [hD])⟩
      exact mem_image.2 ⟨(x, y), by simp [hx, hy, hxy]⟩
    · refine ⟨D.min' hD, ?_, fun x hx y hy hxy => D.min'_le _ ?_⟩
      · obtain ⟨q, hq, hqe⟩ := mem_image.1 (D.min'_mem hD)
        rw [← hqe]
        exact sub_pos.2 (mem_filter.1 hq).2
      · exact mem_image.2 ⟨(x, y), by simp [hx, hy, hxy]⟩
  obtain ⟨A, hA0, hA⟩ : ∃ A > 0, ∀ p ∈ C, |f p| < A :=
    ⟨∑ p ∈ C, |f p| + 1, by positivity, fun p hp => lt_add_of_le_of_pos
      (single_le_sum (fun q _ => abs_nonneg (f q)) hp) one_pos⟩
  obtain ⟨η, hη, hηδ⟩ : ∃ η > 0, C.card * (2 * η) ≤ δ := by
    refine ⟨δ / (2 * (C.card + 1)), div_pos hδ (by positivity), ?_⟩
    rw [← mul_assoc, mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith [(Nat.cast_nonneg C.card : (0 : ℝ) ≤ C.card)]
  set ε := η / A
  have hε : 0 < ε := div_pos hη hA0
  set b : M → ℝ := fun p => η + ε * f p
  have hb : ∀ p ∈ C, 0 < b p ∧ b p ≤ 2 * η := fun p hp => by
    have h1 : |ε * f p| < η := by
      rw [abs_mul, abs_of_pos hε, ← lt_div_iff₀' hε]
      simpa [ε, div_div_cancel₀ hη.ne'] using hA p hp
    constructor <;> simp only [b] <;> linarith [abs_lt.1 h1]
  set B : ℝ → ℝ := fun x => ∑ p ∈ C, if v p ≤ x then b p else 0
  obtain ⟨c, w, hw, hsum⟩ := exists_monotone_steps S (fun x => x - B x + η) fun x hx y hy hxy => by
    rcases hxy.eq_or_lt with rfl | hxy'
    · exact le_rfl
    have h1 : B y - B x ≤ C.card * (2 * η) := by
      rw [← Finset.sum_sub_distrib, ← nsmul_eq_mul]
      refine sum_le_card_nsmul _ _ _ fun p hp => ?_
      have := hb p hp
      split_ifs <;> linarith
    linarith [hδv x hx y hy hxy']
  set g : M → ℝ := fun x =>
    c + (∑ t ∈ S, w t * H t x) + (∑ p ∈ C, b p * K p x) + ε * f x
  have hgs : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ g :=
    ((contMDiff_const.add (ContMDiff.sum fun t _ => contMDiff_const.mul (hHs t))).add
      (ContMDiff.sum fun p _ => contMDiff_const.mul (hKs p))).add (contMDiff_const.mul hf.1)
  -- near a critical point
  have hgerm : ∀ p, IsCriticalPoint (𝓡 n) f p →
      g =ᶠ[𝓝 p] fun x => v p + ε * (f x - f p) := fun p hp => by
    have hpC := (hC p).2 hp
    have hp0 := hX.eq_zero p hp
    have e1 : ∀ᶠ x in 𝓝 p, ∀ t ∈ S, H t x = if t < v p then 1 else 0 :=
      (S.eventually_all).2 fun t _ => by
        by_cases h : t < v p
        · simpa [h, Filter.EventuallyEq] using (hHp t p hp0).2 (not_le.2 h)
        · simpa [h, Filter.EventuallyEq] using (hHp t p hp0).1 (not_lt.1 h)
    have e2 : ∀ᶠ x in 𝓝 p, ∀ q ∈ C,
        K q x = if v q ≤ v p ∧ q ≠ p then 1 else 0 :=
      (C.eventually_all).2 fun q _ => by
        by_cases h : v q ≤ v p ∧ q ≠ p
        · simpa [h, Filter.EventuallyEq] using (hKp q p hp0).2 (by
            rintro (h' | h')
            exacts [h.1.not_gt h', h.2 h'.symm])
        · have hm : v p < v q ∨ p = q := by
            by_cases h' : q = p
            · exact Or.inr h'.symm
            · exact Or.inl (not_le.1 fun h'' => h ⟨h'', h'⟩)
          simpa [h, Filter.EventuallyEq] using (hKp q p hp0).1 hm
    filter_upwards [e1, e2] with x hx1 hx2
    have s1 : ∑ t ∈ S, w t * H t x = ∑ t ∈ S, if t < v p then w t else 0 :=
      Finset.sum_congr rfl fun t ht => by rw [hx1 t ht, mul_ite, mul_one, mul_zero]
    have s2 : ∑ q ∈ C, b q * K q x = B (v p) - b p := by
      rw [← Finset.sum_erase_add C _ hpC, hx2 p hpC, if_neg (fun h => h.2 rfl), mul_zero, add_zero]
      have h3 : B (v p) = (∑ q ∈ C.erase p, if v q ≤ v p then b q else 0) + b p := by
        simp only [B]
        rw [← Finset.sum_erase_add C _ hpC, if_pos le_rfl]
      rw [h3, add_sub_cancel_right]
      refine Finset.sum_congr rfl fun q hq => ?_
      rw [hx2 q (mem_of_mem_erase hq)]
      simp [ne_of_mem_erase hq, mul_ite]
    have h4 := hsum (v p) (mem_image_of_mem v hpC)
    simp only [g, b] at *
    rw [s1, s2]
    linear_combination h4
  have hcrit : ∀ p, IsCriticalPoint (𝓡 n) f p → IsNondegenerateCriticalPoint (𝓡 n) g p :=
    fun p hp => isNondegenerateCriticalPoint_const_add_mul (r := v p - ε * f p) hε.ne' (hf.2 p hp)
      ((hgerm p hp).trans (Eventually.of_forall fun x => by ring))
  have hgpos : ∀ x, ¬IsCriticalPoint (𝓡 n) f x →
      0 < differential (𝓡 n) 𝓘(ℝ, ℝ) g x (X x) := fun x hx => by
    have hd : ∀ {u : M → ℝ}, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ u →
        HasDerivAt (fun t => u (φ t x)) (differential (𝓡 n) 𝓘(ℝ, ℝ) u x (X x)) 0 := fun hu => by
      have := hφ.hasDerivAt_comp (hu.mdifferentiable (by simp)) x 0
      simpa only [hφ.map_zero] using this
    have e := hφ.differential_eq_of_hasDerivAt hgs (x := x)
      ((((HasDerivAt.fun_sum fun t (_ : t ∈ S) => (hd (hHs t)).const_mul (w t)).const_add c).add
        (HasDerivAt.fun_sum fun p (_ : p ∈ C) => (hd (hKs p)).const_mul (b p))).add
          ((hd hf.1).const_mul ε))
    rw [e]
    exact add_pos_of_nonneg_of_pos (add_nonneg
      (sum_nonneg fun t _ => mul_nonneg (hw t) (hHd t x))
      (sum_nonneg fun p hp => mul_nonneg (hb p hp).1.le (hKd p x))) (mul_pos hε (hX.pos x hx))
  have hiff : ∀ p, IsCriticalPoint (𝓡 n) g p ↔ IsCriticalPoint (𝓡 n) f p := fun p => by
    refine ⟨fun hp => by_contra fun hpf => ?_, fun hp => (hcrit p hp).2.2.1⟩
    have := hgpos p hpf
    have h0 : differential (𝓡 n) 𝓘(ℝ, ℝ) g p (X p) = 0 := by
      show mfderiv (𝓡 n) 𝓘(ℝ, ℝ) g p (X p) = 0
      rw [hp.2]; rfl
    exact lt_irrefl _ (h0 ▸ this)
  refine ⟨g, ⟨hgs, fun p hp => hcrit p ((hiff p).1 hp)⟩,
    ⟨hX.contMDiff_field, fun p hp => hX.eq_zero p ((hiff p).1 hp),
      fun x hx => hgpos x fun h => hx ((hiff x).2 h)⟩, hiff, ε, hε,
    fun p hp => ⟨by simpa using (hgerm p hp).eq_of_nhds, hgerm p hp⟩,
    |c| + ∑ t ∈ S, |w t| * BH t + ∑ p ∈ C, |b p| * BK p, fun x => ?_⟩
  simp only [g, add_sub_cancel_right]
  refine (abs_add_three _ _ _).trans (add_le_add (add_le_add le_rfl ?_) ?_)
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hBH t x) (abs_nonneg _)
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hBK p x) (abs_nonneg _)

variable [CompactSpace M]

/-- A set of zeros into which no orbit runs from outside has a step: a function which never
decreases along the field, is `0` near the zeros in the set and `1` near the others. -/
theorem exists_step (hf : IsMorseFunction (𝓡 n) f) (hX : IsPseudoGradient f X)
    (hφ : IsFlowOf φ X) {L : Set M} (hno : HasNoConnection X φ L) :
    ∃ H : M → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ H ∧
      (∀ x, 0 ≤ differential (𝓡 n) 𝓘(ℝ, ℝ) H x (X x)) ∧
      ∀ p, X p = 0 → (p ∈ L → H =ᶠ[𝓝 p] fun _ => 0) ∧ (p ∉ L → H =ᶠ[𝓝 p] fun _ => 1) := by
  have hψ := hX.isLyapunovFlow hf hφ
  obtain ⟨h, hcut, hL, hpos, hloc⟩ := hno.exists_isFlowCut hX.contMDiff_field hφ hψ.finite
    hf.1.continuous fun x hx => hψ.strictMono x hx
  refine ⟨fun x => h x + 1 / 2, hcut.contMDiff.add contMDiff_const, fun x => ?_,
    fun p hp => ⟨fun hpL => ?_, fun hpL => ?_⟩⟩
  · have e : differential (𝓡 n) 𝓘(ℝ, ℝ) (fun y => h y + 1 / 2) x (X x) =
        differential (𝓡 n) 𝓘(ℝ, ℝ) h x (X x) := by
      refine hφ.differential_eq_of_hasDerivAt (hcut.contMDiff.add contMDiff_const) ?_
      have hd := (hφ.hasDerivAt_comp (hcut.contMDiff.mdifferentiable (by simp)) x 0).add_const
        (1 / 2 : ℝ)
      rw [hφ.map_zero] at hd
      exact hd
    exact e ▸ hpos x
  · have hh : h p = -(1 / 2) := by
      have h1 := (hL p hp).2 hpL
      have h2 := (hloc p hp).1
      rw [abs_of_neg h1] at h2
      linarith
    filter_upwards [(hloc p hp).2] with x hx
    rw [hx, hh]
    norm_num
  · have hh : h p = 1 / 2 := by
      have h1 : ¬h p < 0 := fun h1 => hpL ((hL p hp).1 h1)
      rw [← (hloc p hp).1, abs_of_nonneg (not_lt.1 h1)]
    filter_upwards [(hloc p hp).2] with x hx
    rw [hx, hh]
    norm_num

/-- Any values at the critical points which increase strictly along the connecting orbits of a
pseudo-gradient are the critical values of a Morse function with the same pseudo-gradient, which
near each critical point is a positive multiple of the first one shifted. -/
theorem exists_prescribed_criticalValues (hf : IsMorseFunction (𝓡 n) f)
    (hX : IsPseudoGradient f X) (hφ : IsFlowOf φ X) (v : M → ℝ)
    (hv : ∀ x a b, IsCriticalPoint (𝓡 n) f a → IsCriticalPoint (𝓡 n) f b → a ≠ b →
      Tendsto (fun t => φ t x) atBot (𝓝 a) → Tendsto (fun t => φ t x) atTop (𝓝 b) → v a < v b) :
    ∃ g : M → ℝ, IsMorseFunction (𝓡 n) g ∧ IsPseudoGradient g X ∧
      (∀ p, IsCriticalPoint (𝓡 n) g p ↔ IsCriticalPoint (𝓡 n) f p) ∧
      ∃ ε > 0, ∀ p, IsCriticalPoint (𝓡 n) f p → g p = v p ∧
        g =ᶠ[𝓝 p] fun x => v p + ε * (f x - f p) := by
  obtain ⟨g, hg, hgX, hiff, ε, hε, hgerm, -⟩ := exists_prescribed_criticalValues_of_steps hf
    hf.finite_setOf_isCriticalPoint hX hφ (fun L hL => by
      obtain ⟨H, hHs, hHd, hHp⟩ := exists_step hf hX hφ hL
      obtain ⟨B, hB⟩ := (isCompact_range hHs.continuous.abs).bddAbove
      exact ⟨H, hHs, hHd, hHp, B, fun x => hB ⟨x, rfl⟩⟩) v hv
  exact ⟨g, hg, hgX, hiff, ε, hε, hgerm⟩

end HandleCalculus
