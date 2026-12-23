/-
Closed braids with full twists of the first slots at the end of their words.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.Braiding.LoopPush
import Canon.Lemmas.FloerLinks.GrigsbyNi.Twisting.HalfTwist
import Canon.Lemmas.Braid.ClosedBraid.Closure

/-!
# Full twists at the end of a word

The closed braid of a word followed by full twists of the first `n` slots and the loop along the
strands of the word followed by whole turns of these slots have annularly isotopic images under
the push off the puncture between the slots `n - 1` and `n`.  The configuration at angle zero
stays in place through changes of speed and through two segments of configurations.

## Main results

* `FloerLinks.GrigsbyNi.Twisting.exists_pathMove`: a family of paths gives an annular isotopy.
* `FloerLinks.GrigsbyNi.Twisting.exists_windowPush`: twisted words and turned slots.
-/

open Braid Braid.ClosedBraid Knot Set Real
open FloerLinks.GrigsbyNi.Braiding
open scoped ContDiff Manifold

noncomputable section

namespace FloerLinks.GrigsbyNi.Twisting

variable {m n l : ℕ} {σ : Equiv.Perm (Fin m)} {f : Fin l → Fin m} {a : ℝ}
  {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) l}

/-- The monodromy extension of a smooth family is smooth in the parameter and the angle. -/
theorem contDiff_monodromyExtend_family {A : Type*} {π' : Equiv.Perm A} {G : ℝ → A → ℝ → ℝ}
    (hG : ∀ k, ContDiff ℝ ∞ fun p : ℝ × ℝ => G p.1 k p.2) (i : A → ℝ)
    (h0 : ∀ u k, ∀ θ ≤ 0, G u k θ = i k) (h1 : ∀ u k θ, 2 * π ≤ θ → G u k θ = i (π' k)) (k : A) :
    ContDiff ℝ ∞ fun p : ℝ × ℝ => monodromyExtend π' (G p.1) k p.2 := by
  rw [contDiff_iff_contDiffAt]
  intro p₀
  obtain ⟨hk1, hk2⟩ := (turns_eq_iff (θ := p₀.2) (k := turns p₀.2)).1 rfl
  set j := turns p₀.2
  have hsm : ContDiff ℝ ∞ fun p : ℝ × ℝ =>
      G p.1 ((π' ^ (j - 1)) k) (p.2 - (j - 1) * (2 * π)) +
        G p.1 ((π' ^ j) k) (p.2 - j * (2 * π)) - i ((π' ^ j) k) :=
    (((hG _).comp (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const))).add
      ((hG _).comp (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const)))).sub contDiff_const
  refine hsm.contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [continuousAt_snd.preimage_mem_nhds
    (Ioo_mem_nhds (show ((j : ℝ) - 1) * (2 * π) < p₀.2 by nlinarith [two_pi_pos]) hk2)] with p hp
  exact monodromyExtend_eq_of_mem_Ioo i (h0 p.1) (h1 p.1) k j hp

/-- **A family of paths.**  Paths that never meet and keep their ends give annularly isotopic
pushed loops, when no slot sits on the puncture. -/
theorem exists_pathMove (ha : 0 < a) (hoff : ∀ k : Fin m, (m : ℝ) - k.val ≠ a)
    (hf : ∀ k, ∃! c, σ.SameCycle (f c) k) {Λ : ℝ} {P : ℝ → Fin m → ℝ → ℂ}
    (hP : ∀ k, ContDiff ℝ ∞ fun p : ℝ × ℝ => P p.1 k p.2)
    (hb : ∀ u ∈ Icc (0 : ℝ) 1, IsBraidPath σ (P u) Λ)
    (hinj : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, Function.Injective fun k => P u k t)
    (hK : IsLoopPush a 0 σ (pathLoopR σ (P 0) Λ) (pathLoopZ σ (P 0) Λ) f K) :
    ∃ K' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) l,
      IsLoopPush a 0 σ (pathLoopR σ (P 1) Λ) (pathLoopZ σ (P 1) Λ) f K' ∧ K'.IsAnnular ∧
        K.AnnularIsotopic K' := by
  have hS : ∀ u : ℝ, smoothTransition u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨smoothTransition.nonneg u, smoothTransition.le_one u⟩
  have hΛ : 0 ≤ Λ := (hb 0 (left_mem_Icc.2 zero_le_one)).nonneg
  have hsm : ∀ k, ContDiff ℝ ∞ fun p : ℝ × ℝ =>
      P (smoothTransition p.1) k (Λ * (p.2 / (2 * π))) := fun k =>
    (hP k).comp ((smoothTransition.contDiff.comp contDiff_fst).prodMk
      (contDiff_const.mul (contDiff_snd.div_const _)))
  have hR : ∀ k, ContDiff ℝ ∞ fun p : ℝ × ℝ =>
      pathLoopR σ (P (smoothTransition p.1)) Λ k p.2 := fun k => by
    refine contDiff_monodromyExtend_family
      (G := fun u k θ => (m : ℝ) - (P (smoothTransition u) k (Λ * (θ / (2 * π)))).re)
      (fun k => contDiff_const.sub (Complex.reCLM.contDiff.comp (hsm k)))
      (fun k => (m : ℝ) - k.val) (fun u k θ hθ => ?_) (fun u k θ hθ => ?_) k
    · rw [(hb _ (hS u)).of_nonpos _ _ (depth_nonpos hΛ hθ), Complex.natCast_re]
    · rw [(hb _ (hS u)).of_le _ _ (le_depth hΛ hθ), Complex.natCast_re]
  have hZ : ∀ k, ContDiff ℝ ∞ fun p : ℝ × ℝ =>
      pathLoopZ σ (P (smoothTransition p.1)) Λ k p.2 := fun k => by
    refine contDiff_monodromyExtend_family
      (G := fun u k θ => -(P (smoothTransition u) k (Λ * (θ / (2 * π)))).im)
      (fun k => (Complex.imCLM.contDiff.comp (hsm k)).neg) (fun _ => 0) (fun u k θ hθ => ?_)
      (fun u k θ hθ => ?_) k
    · rw [(hb _ (hS u)).of_nonpos _ _ (depth_nonpos hΛ hθ), Complex.natCast_im, neg_zero]
    · rw [(hb _ (hS u)).of_le _ _ (le_depth hΛ hθ), Complex.natCast_im, neg_zero]
  have h := exists_loopPush (π' := σ) (a := fun _ => a) (ε := fun _ => 0) contDiff_const
    contDiff_const (fun _ _ => ha) (fun _ _ => le_rfl)
    (R := fun u => pathLoopR σ (P (smoothTransition u)) Λ)
    (Z := fun u => pathLoopZ σ (P (smoothTransition u)) Λ) hR hZ
    (fun u _ => isConfLoop_pathLoop (hb _ (hS u)) (hinj _ (hS u)))
    (fun u _ k => by
      simp only [BaseOff, zero_mul]
      rw [pathLoopR_of_mem_Icc (hb _ (hS u)) k ⟨le_rfl, two_pi_pos.le⟩,
        (hb _ (hS u)).of_nonpos _ _ (depth_nonpos hΛ le_rfl), Complex.natCast_re]
      exact sub_ne_zero.2 (hoff k))
    hf (K := K) (by simpa only [smoothTransition.zero_of_nonpos le_rfl] using hK)
  simpa only [smoothTransition.one_of_one_le le_rfl] using h

/-- A change of speed that reaches the end in time gives paths again. -/
theorem isBraidPath_comp {p : Fin m → ℝ → ℂ} {L : ℝ} (hp : IsBraidPath σ p L) {τ : ℝ → ℝ}
    (hτ : ContDiff ℝ ∞ τ) (h0 : ∀ t ≤ 0, τ t ≤ 0) (h1 : ∀ t, 1 ≤ t → L ≤ τ t) :
    IsBraidPath σ (fun k t => p k (τ t)) 1 where
  nonneg := zero_le_one
  contDiff k := (hp.contDiff k).comp hτ
  of_nonpos k t ht := hp.of_nonpos k _ (h0 t ht)
  of_le k t ht := hp.of_le k _ (h1 t ht)
  re_lt k _ := hp.re_lt k _

/-- **A change of speed** keeps the annular class of the pushed loop. -/
theorem exists_speedMove (ha : 0 < a) (hoff : ∀ k : Fin m, (m : ℝ) - k.val ≠ a)
    (hf : ∀ k, ∃! c, σ.SameCycle (f c) k) {p : Fin m → ℝ → ℂ} {L : ℝ} (hp : IsBraidPath σ p L)
    (hinj : ∀ t, Function.Injective fun k => p k t) {τ τ' : ℝ → ℝ}
    (hτ : ContDiff ℝ ∞ τ) (h0 : ∀ t ≤ 0, τ t ≤ 0) (h1 : ∀ t, 1 ≤ t → L ≤ τ t)
    (hτ' : ContDiff ℝ ∞ τ') (h0' : ∀ t ≤ 0, τ' t ≤ 0) (h1' : ∀ t, 1 ≤ t → L ≤ τ' t)
    (hK : IsLoopPush a 0 σ (pathLoopR σ (fun k t => p k (τ t)) 1)
      (pathLoopZ σ (fun k t => p k (τ t)) 1) f K) :
    ∃ K' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) l,
      IsLoopPush a 0 σ (pathLoopR σ (fun k t => p k (τ' t)) 1)
        (pathLoopZ σ (fun k t => p k (τ' t)) 1) f K' ∧ K'.IsAnnular ∧ K.AnnularIsotopic K' := by
  have h := exists_pathMove ha hoff hf (Λ := 1)
    (P := fun u k t => p k ((1 - u) * τ t + u * τ' t))
    (fun k => (hp.contDiff k).comp (((contDiff_const.sub contDiff_fst).mul
      (hτ.comp contDiff_snd)).add (contDiff_fst.mul (hτ'.comp contDiff_snd))))
    (fun u hu => isBraidPath_comp hp
      ((contDiff_const.mul hτ).add (contDiff_const.mul hτ'))
      (fun t ht => by nlinarith [hu.1, hu.2, h0 t ht, h0' t ht])
      (fun t ht => by
        nlinarith [mul_le_mul_of_nonneg_left (h1 t ht) (sub_nonneg.2 hu.2),
          mul_le_mul_of_nonneg_left (h1' t ht) hu.1]))
    (fun _ _ _ => hinj _) (K := K)
    (by simpa only [sub_zero, one_mul, zero_mul, add_zero] using hK)
  simpa only [sub_self, zero_mul, zero_add, one_mul] using h

/-- **A segment of paths** of one pattern keeps the annular class of the pushed loop. -/
theorem exists_segmentMove (ha : 0 < a) (hoff : ∀ k : Fin m, (m : ℝ) - k.val ≠ a)
    (hf : ∀ k, ∃! c, σ.SameCycle (f c) k) {p q : Fin m → ℝ → ℂ} (hp : IsBraidPath σ p 1)
    (hq : IsBraidPath σ q 1) (hpat : ∀ t, SameOrderPattern (fun k => p k t) fun k => q k t)
    (hK : IsLoopPush a 0 σ (pathLoopR σ p 1) (pathLoopZ σ p 1) f K) :
    ∃ K' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) l,
      IsLoopPush a 0 σ (pathLoopR σ q 1) (pathLoopZ σ q 1) f K' ∧ K'.IsAnnular ∧
        K.AnnularIsotopic K' := by
  have h := exists_pathMove ha hoff hf (Λ := 1)
    (P := fun u k t => (1 - (u : ℂ)) * p k t + (u : ℂ) * q k t)
    (fun k => ((contDiff_const.sub (Complex.ofRealCLM.contDiff.comp contDiff_fst)).mul
        ((hp.contDiff k).comp contDiff_snd)).add
      ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul ((hq.contDiff k).comp contDiff_snd)))
    (fun u hu => ⟨zero_le_one,
      fun k => (contDiff_const.mul (hp.contDiff k)).add (contDiff_const.mul (hq.contDiff k)),
      fun k t ht => by rw [hp.of_nonpos k t ht, hq.of_nonpos k t ht]; ring,
      fun k t ht => by rw [hp.of_le k t ht, hq.of_le k t ht]; ring,
      fun k t => by
        have h1 := hp.re_lt k t
        have h2 := hq.re_lt k t
        simp only [Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.one_re,
          Complex.ofReal_re, Complex.sub_im, Complex.one_im, Complex.ofReal_im, sub_self,
          zero_mul, sub_zero]
        rcases hu.1.eq_or_lt with rfl | h0
        · simpa using h1
        · nlinarith [mul_le_mul_of_nonneg_left h1.le (sub_nonneg.2 hu.2),
            mul_lt_mul_of_pos_left h2 h0]⟩)
    (fun u hu t => (hpat t).segment_injective hu.1 hu.2) (K := K)
    (by simpa only [Complex.ofReal_zero, sub_zero, one_mul, zero_mul, add_zero] using hK)
  simpa only [Complex.ofReal_one, sub_self, zero_mul, zero_add, one_mul] using h

/-- The loop along paths run at a constant speed. -/
theorem pathLoop_const_mul (p : Fin m → ℝ → ℂ) (L : ℝ) :
    pathLoopR σ (fun k t => p k (L * t)) 1 = pathLoopR σ p L ∧
      pathLoopZ σ (fun k t => p k (L * t)) 1 = pathLoopZ σ p L := by
  constructor <;> simp [pathLoopR, pathLoopZ]

/-- The loop of a closed braid runs along the strands at constant speed. -/
theorem strandPos_eq_pathLoop (w : List (Fin (m - 1) × Bool)) (k : Fin m) (θ : ℝ) :
    strandPos w k θ = (pathLoopR (strandPerm w) (strand w) w.length k θ,
      pathLoopZ (strandPerm w) (strand w) w.length k θ) := by
  have h : (θ - (turns θ : ℝ) * (2 * π)) / (2 * π) = Int.fract (θ / (2 * π)) := by
    rw [sub_div, mul_div_cancel_right₀ _ two_pi_pos.ne', Int.fract, turns]
  simp only [strandPos, pagePos, pathLoopR, pathLoopZ, monodromyExtend, h]
  rfl

/-- **Twisted words and turned slots.**  The pushed closed braid of a word followed by `N` full
twists of the first `n` slots is annularly isotopic to the pushed loop along the strands of the
word followed by `N` whole turns of these slots. -/
theorem exists_windowPush (hn : n ≤ m) {w : List (Fin (m - 1) × Bool)}
    {C : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) l} (hC : IsClosedBraidFrom w f C) (N : ℤ) :
    ∃ CN KN K' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) l,
      IsClosedBraidFrom (w ++ twistWord n m N) f CN ∧
      (∀ i t, KN i t = pushMap ((m : ℝ) - n + 1 / 2) 0 (CN i t)) ∧
      IsLoopPush ((m : ℝ) - n + 1 / 2) 0 (strandPerm w)
        (pathLoopR (strandPerm w) (windowPath w n N) (windowDepth w))
        (pathLoopZ (strandPerm w) (windowPath w n N) (windowDepth w)) f K' ∧
      KN.IsAnnular ∧ K'.IsAnnular ∧ KN.AnnularIsotopic K' := by
  set v := twistWord n m N with hv
  set W := w ++ v with hW
  set σ := strandPerm w with hσdef
  have hσ : strandPerm W = σ := by rw [hW, strandPerm_append, strandPerm_twistWord hn, one_mul]
  obtain ⟨hf, -⟩ := hC
  have hf' : ∀ k, ∃! c, (strandPerm W).SameCycle (f c) k := by rw [hσ]; exact hf
  set a : ℝ := (m : ℝ) - n + 1 / 2 with ha'
  have ha : 0 < a := by
    have : (n : ℝ) ≤ m := by exact_mod_cast hn
    linarith
  have hoff : ∀ k : Fin m, (m : ℝ) - k.val ≠ a := fun k h => by
    have h2 : ((2 * n : ℕ) : ℝ) = ((2 * k.val + 1 : ℕ) : ℝ) := by push_cast; linarith
    have := Nat.cast_injective h2
    omega
  -- the two speeds: the word in the first half of the turn, the twists in the second
  set ρ : ℝ → ℝ := fun t =>
    w.length * smoothTransition (2 * t) +
      (windowDepth w - w.length) * smoothTransition (2 * t - 1) with hρ
  set τ : ℝ → ℝ := fun t => w.length * smoothTransition (2 * t) +
    v.length * smoothTransition (ρ t - windowStart w) with hτ
  have hρs : ContDiff ℝ ∞ ρ :=
    (contDiff_const.mul (smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id))).add
      (contDiff_const.mul (smoothTransition.contDiff.comp
        ((contDiff_const.mul contDiff_id).sub contDiff_const)))
  have hτs : ContDiff ℝ ∞ τ :=
    (contDiff_const.mul (smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id))).add
      (contDiff_const.mul (smoothTransition.contDiff.comp (hρs.sub contDiff_const)))
  have hstart : (w.length : ℝ) ≤ windowStart w := by
    have : (0 : ℝ) ≤ w.length := Nat.cast_nonneg _
    simp only [windowStart]
    linarith
  have hgap : 0 ≤ windowDepth w - w.length := by simp only [windowDepth]; linarith
  have hhalf : ∀ t : ℝ, t ≤ 1 / 2 → ρ t = w.length * smoothTransition (2 * t) ∧
      ρ t ≤ w.length ∧ τ t = ρ t := fun t ht => by
    have h1 : ρ t = w.length * smoothTransition (2 * t) := by
      simp only [hρ]
      rw [smoothTransition.zero_of_nonpos (show 2 * t - 1 ≤ 0 by linarith), mul_zero, add_zero]
    have h2 : ρ t ≤ w.length := h1 ▸
      mul_le_of_le_one_right (Nat.cast_nonneg _) (smoothTransition.le_one _)
    refine ⟨h1, h2, ?_⟩
    simp only [hτ]
    rw [smoothTransition.zero_of_nonpos (show ρ t - windowStart w ≤ 0 by linarith), mul_zero,
      add_zero, h1]
  have hsecond : ∀ t : ℝ, 1 / 2 ≤ t → (w.length : ℝ) ≤ ρ t ∧
      τ t = w.length + v.length * smoothTransition (ρ t - windowStart w) := fun t ht => by
    simp only [hτ, hρ]
    rw [smoothTransition.one_of_one_le (show 1 ≤ 2 * t by linarith), mul_one]
    exact ⟨le_add_of_nonneg_right (mul_nonneg hgap (smoothTransition.nonneg _)), rfl⟩
  have hρ0 : ∀ t ≤ (0 : ℝ), ρ t ≤ 0 := fun t ht => by
    rw [(hhalf t (by linarith)).1, smoothTransition.zero_of_nonpos (by linarith), mul_zero]
  have hτ0 : ∀ t ≤ (0 : ℝ), τ t ≤ 0 := fun t ht => (hhalf t (by linarith)).2.2 ▸ hρ0 t ht
  have hρ1 : ∀ t, (1 : ℝ) ≤ t → ρ t = windowDepth w := fun t ht => by
    simp only [hρ]
    rw [smoothTransition.one_of_one_le (show 1 ≤ 2 * t by linarith),
      smoothTransition.one_of_one_le (show 1 ≤ 2 * t - 1 by linarith)]
    ring
  have hτ1 : ∀ t, (1 : ℝ) ≤ t → (W.length : ℝ) ≤ τ t := fun t ht => by
    rw [(hsecond t (by linarith)).2, hρ1 t ht, windowDepth,
      smoothTransition.one_of_one_le (by linarith), mul_one, hW, List.length_append, Nat.cast_add]
  -- the three families of paths at these speeds
  have hpW : IsBraidPath σ (strand W) W.length := hσ ▸ isBraidPath_strand W le_rfl
  have hp1 := isBraidPath_comp hpW hτs hτ0 hτ1
  have hp3 := isBraidPath_comp (isBraidPath_windowPath w hn N) hρs hρ0 fun t ht => (hρ1 t ht).ge
  set P : Fin m → ℝ → ℂ := fun k t => mixPoint (strand W k (τ t)) (windowPath w n N k (ρ t))
    with hP
  have hp2 : IsBraidPath σ P 1 := by
    refine ⟨zero_le_one, fun k => ?_, fun k t ht => ?_, fun k t ht => ?_, fun k t => ?_⟩
    · exact (Complex.ofRealCLM.contDiff.comp (Complex.reCLM.contDiff.comp (hp1.contDiff k))).add
        ((Complex.ofRealCLM.contDiff.comp (Complex.imCLM.contDiff.comp (hp3.contDiff k))).mul
          contDiff_const)
    · simp only [hP]
      rw [hp1.of_nonpos k t ht, hp3.of_nonpos k t ht, mixPoint_self]
    · simp only [hP]
      rw [hp1.of_le k t ht, hp3.of_le k t ht, mixPoint_self]
    · simpa [hP] using hp1.re_lt k t
  have hpat : ∀ t, SameOrderPattern (fun k => strand W k (τ t)) (fun k => P k t) ∧
      SameOrderPattern (fun k => P k t) (fun k => windowPath w n N k (ρ t)) := fun t => by
    rcases le_total t (1 / 2) with ht | ht
    · obtain ⟨-, h2, h3⟩ := hhalf t ht
      refine sameOrderPattern_mix_self (funext fun k => ?_) (strand_injective _ _)
      rw [h3, hW, strand_append_of_le w v k h2, windowPath_of_le w n N k (by linarith)]
    · obtain ⟨h1, h2⟩ := hsecond t ht
      set c := smoothTransition (ρ t - windowStart w) with hc
      have hs : ∀ k, strand W k (τ t) = strand v (σ k) (v.length * c) := fun k => by
        rw [hW, strand_append_of_ge w v k (by
          rw [h2]
          exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (smoothTransition.nonneg _))),
          h2, add_sub_cancel_left]
      have ht' : ∀ k, windowPath w n N k (ρ t) = turnSlot n (N * c) (σ k) := fun k => by
        rw [windowPath_of_length_le w n N k h1, windowTurns]
      obtain ⟨h, h'⟩ := twistWord_pattern hn N (c := c) (smoothTransition.nonneg _)
        (smoothTransition.le_one _)
      simp only [hP, hs, ht']
      exact ⟨fun k k' hne => h _ _ (σ.injective.ne hne),
        fun k k' hne => h' _ _ (σ.injective.ne hne)⟩
  -- the closed braid and its push
  set CN := closedBraid W f hf'
  have hloop := isConfLoop_pathLoop hpW (strand_injective W)
  have hval : ∀ i t, CN i t = cyl (pathLoopR σ (strand W) W.length (f i)
        (Function.minimalPeriod σ (f i) * t),
      pathLoopZ σ (strand W) W.length (f i) (Function.minimalPeriod σ (f i) * t))
        (Function.minimalPeriod σ (f i) * t) := fun i t => by
    rw [closedBraid_apply, strandPos_eq_pathLoop, hσ]
  have hbase : ∀ k, BaseOff a 0 (pathLoopR σ (strand W) W.length k 0)
      (pathLoopZ σ (strand W) W.length k 0) := fun k => by
    simp only [BaseOff, zero_mul]
    rw [pathLoopR_of_mem_Icc hpW k ⟨le_rfl, two_pi_pos.le⟩,
      hpW.of_nonpos _ _ (depth_nonpos hpW.nonneg le_rfl), Complex.natCast_re]
    exact sub_ne_zero.2 (hoff k)
  obtain ⟨KN, hKN, hann⟩ := exists_push (a := a) (ε := 0) CN fun i t =>
    hval i t ▸ cyl_notMem_obstacle ha le_rfl hloop hbase _ _
  have hN0 : IsLoopPush a 0 σ (pathLoopR σ (fun k t => strand W k (W.length * t)) 1)
      (pathLoopZ σ (fun k t => strand W k (W.length * t)) 1) f KN := fun i t => by
    rw [(pathLoop_const_mul _ _).1, (pathLoop_const_mul _ _).2, hKN, hval]
  -- change of speed, two segments, change of speed
  obtain ⟨K₁, hK₁, -, hiso₁⟩ := exists_speedMove ha hoff hf hpW (strand_injective W)
    (contDiff_const.mul contDiff_id) (fun t ht => mul_nonpos_of_nonneg_of_nonpos hpW.nonneg ht)
    (fun t ht => le_mul_of_one_le_right hpW.nonneg ht) hτs hτ0 hτ1 hN0
  obtain ⟨K₂, hK₂, -, hiso₂⟩ := exists_segmentMove ha hoff hf hp1 hp2 (fun t => (hpat t).1) hK₁
  obtain ⟨K₃, hK₃, -, hiso₃⟩ := exists_segmentMove ha hoff hf hp2 hp3 (fun t => (hpat t).2) hK₂
  have hD : 0 ≤ windowDepth w := (isBraidPath_windowPath w hn N).nonneg
  obtain ⟨K₄, hK₄, hann₄, hiso₄⟩ := exists_speedMove ha hoff hf (isBraidPath_windowPath w hn N)
    (injective_windowPath w n N) hρs hρ0 (fun t ht => (hρ1 t ht).ge)
    (τ' := fun t => windowDepth w * t) (contDiff_const.mul contDiff_id)
    (fun t ht => mul_nonpos_of_nonneg_of_nonpos hD ht)
    (fun t ht => le_mul_of_one_le_right hD ht) hK₃
  rw [(pathLoop_const_mul _ _).1, (pathLoop_const_mul _ _).2] at hK₄
  exact ⟨CN, KN, K₄, isClosedBraidFrom_closedBraid _ _ _, hKN, hK₄, hann, hann₄,
    ((hiso₁.trans hiso₂).trans hiso₃).trans hiso₄⟩

end FloerLinks.GrigsbyNi.Twisting
