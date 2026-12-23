import Canon.Lemmas.Braid.SmoothMotion
import Canon.Published3.Braid.SmoothIsotopy

/-!
# Smooth isotopies of moving points and of smooth braids

Families of `n` points of the plane which move smoothly from the points `0, …, n - 1`, begin at the
time `0` and are at rest from some time `T > 0` on are, after a change of the time, smooth braids.
The smooth isotopies `Braid.SmoothMotionIsotopic` of such families are those of these braids in the
strip between the first and the last point.

## Main results

* `Published3.Links.smoothMotionIsotopic_iff_smoothBraidIsotopic`
-/

open Set
open scoped ContDiff

namespace Published3.Links

variable {n : ℕ} {f g : Fin n → ℝ → ℂ} {T : ℝ}

/-- Points that are at rest outside the times from `0` to `T` move at every time as at some time in
between. -/
private theorem exists_mem_Icc_forall_eq (hT : 0 < T) (h0 : ∀ k t, t ≤ 0 → f k t = (k.val : ℂ))
    (h1 : ∀ k t, T ≤ t → f k t = f k T) (t : ℝ) :
    ∃ s ∈ Icc (0 : ℝ) 1, ∀ k, f k t = f k (T * s) := by
  rcases le_total t 0 with h | h
  · exact ⟨0, by simp, fun k => by rw [mul_zero, h0 k t h, h0 k 0 le_rfl]⟩
  rcases le_total T t with h' | h'
  · exact ⟨1, by simp, fun k => by rw [mul_one, h1 k t h']⟩
  · exact ⟨t / T, ⟨by positivity, (div_le_one hT).2 h'⟩, fun k => by rw [mul_div_cancel₀ _ hT.ne']⟩

/-- Moving points may be slowed down near the times `0` and `T`. -/
private theorem smoothMotionIsotopic_smoothTransition (hT : 0 < T) (hf : ∀ k, ContDiff ℝ ∞ (f k))
    (h0 : ∀ k t, t ≤ 0 → f k t = (k.val : ℂ)) (h1 : ∀ k t, T ≤ t → f k t = f k T)
    (hinj : ∀ t, Function.Injective fun k => f k t)
    (hre : ∀ k t, 0 ≤ (f k t).re ∧ (f k t).re ≤ (n : ℝ) - 1) :
    Braid.SmoothMotionIsotopic f fun k t => f k (T * Real.smoothTransition (t / T)) := by
  refine ⟨T, fun v k t => f k ((1 - v) * t + v * (T * Real.smoothTransition (t / T))), hT.le,
    fun k => ?_, fun k t => by simp, fun k t => by simp, fun v hv hv' k t ht => ?_,
    fun v hv hv' k t ht => ?_, fun v _ _ t => hinj _, fun v _ _ k t => hre k _⟩
  · exact (hf k).comp (((contDiff_const.sub contDiff_fst).mul contDiff_snd).add (contDiff_fst.mul
      (contDiff_const.mul (Real.smoothTransition.contDiff.comp (contDiff_snd.div_const T)))))
  · beta_reduce
    rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ht hT.le)]
    exact h0 k _ (by nlinarith)
  · beta_reduce
    rw [Real.smoothTransition.one_of_one_le ((one_le_div hT).2 ht)]
    exact h1 k _ (by nlinarith)

/-- **Smooth isotopies agree**: two families of `n` points which move smoothly from `0, …, n - 1`
and are at rest before the time `0` and after the time `T` are smoothly isotopic exactly when they
are isotopic as smooth braids in the strip between the points `0` and `n - 1`, the time being
measured in units of `T`. -/
theorem smoothMotionIsotopic_iff_smoothBraidIsotopic (hT : 0 < T) (hf : ∀ k, ContDiff ℝ ∞ (f k))
    (hg : ∀ k, ContDiff ℝ ∞ (g k)) (hf0 : ∀ k t, t ≤ 0 → f k t = (k.val : ℂ))
    (hg0 : ∀ k t, t ≤ 0 → g k t = (k.val : ℂ)) (hf1 : ∀ k t, T ≤ t → f k t = f k T)
    (hg1 : ∀ k t, T ≤ t → g k t = g k T) :
    Braid.SmoothMotionIsotopic f g ↔
      SmoothBraidIsotopic {z : ℂ | 0 ≤ z.re ∧ z.re ≤ (n : ℝ) - 1} (fun k t => f k (T * t))
        fun k t => g k (T * t) := by
  have hσ : ∀ x, Real.smoothTransition x ∈ Icc (0 : ℝ) 1 := fun x =>
    ⟨Real.smoothTransition.nonneg x, Real.smoothTransition.le_one x⟩
  constructor
  · rintro ⟨T', H, hT', hH, hH0, hH1, hstart, hend, hinj, hre⟩
    have hfT : ∀ k, f k T' = f k T := fun k => by
      rw [← hf1 k _ (le_max_left T T'), ← hH0 k (max T T'),
        hend 0 le_rfl zero_le_one k _ (le_max_right T T')]
    have hgT : ∀ k, g k T = f k T := fun k => by
      rw [← hg1 k _ (le_max_left T T'), ← hH1 k, hend 1 zero_le_one le_rfl k _ (le_max_right T T'),
        hfT]
    -- the time is stretched before the isotopy, so that the points have come to rest, and then back
    set b : ℝ → ℝ := fun v => T + Real.smoothTransition (3 * v) *
      Real.smoothTransition (3 * (1 - v)) * T' with hb
    have hbT : ∀ v, T ≤ b v := fun v =>
      le_add_of_nonneg_right (mul_nonneg (mul_nonneg (hσ _).1 (hσ _).1) hT')
    refine ⟨fun v k t => H (Real.smoothTransition (3 * v - 1)) k (b v * t), fun k => ?_,
      fun v hv => ⟨fun k => ?_, fun k => ?_, fun k => ?_, fun t ht => ?_, fun t ht k => ?_⟩,
      fun k t ht => ⟨?_, ?_⟩⟩
    · have hlin : ContDiff ℝ ∞ fun v : ℝ => 3 * v := contDiff_const.mul contDiff_id
      have hσ' : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
      refine (hH k).comp (((hσ'.comp (hlin.sub contDiff_const)).comp contDiff_fst).prodMk
        (ContDiff.mul (ContDiff.comp (g := b) ?_ contDiff_fst) contDiff_snd))
      exact contDiff_const.add (((hσ'.comp hlin).mul
        (hσ'.comp (contDiff_const.mul (contDiff_const.sub contDiff_id)))).mul contDiff_const)
    · exact (hH k).comp (contDiff_const.prodMk (contDiff_const.mul contDiff_id))
    · beta_reduce
      rw [hstart _ (hσ _).1 (hσ _).2 k _ (mul_zero _).le, mul_zero, hf0 k 0 le_rfl]
    · beta_reduce
      rw [mul_one, mul_one]
      rcases le_total v (1 / 3) with h | h
      · rw [Real.smoothTransition.zero_of_nonpos (by linarith), hH0, hf1 k _ (hbT v)]
      rcases le_total (2 / 3) v with h' | h'
      · rw [Real.smoothTransition.one_of_one_le (by linarith), hH1, hg1 k _ (hbT v), hgT]
      · have e : b v = T + T' := by
          simp only [hb]
          rw [Real.smoothTransition.one_of_one_le (by linarith),
            Real.smoothTransition.one_of_one_le (by linarith), one_mul, one_mul]
        rw [e, hend _ (hσ _).1 (hσ _).2 k _ (by linarith), hfT]
    · exact hinj _ (hσ _).1 (hσ _).2 _
    · exact hre _ (hσ _).1 (hσ _).2 k _
    · beta_reduce
      rw [Real.smoothTransition.zero_of_nonpos (by norm_num), hH0, show b 0 = T by simp [hb]]
    · beta_reduce
      rw [Real.smoothTransition.one_of_one_le (by norm_num), hH1, show b 1 = T by simp [hb]]
  · rintro ⟨Γ, hΓ, hbraid, hΓfg⟩
    beta_reduce at hbraid hΓfg
    have h0 := hbraid 0 (by simp)
    have h1 := hbraid 1 (by simp)
    have hfs : Braid.SmoothMotionIsotopic f fun k t => f k (T * Real.smoothTransition (t / T)) := by
      refine smoothMotionIsotopic_smoothTransition hT hf hf0 hf1 (fun t => ?_) fun k t => ?_
      · obtain ⟨s, hs, e⟩ := exists_mem_Icc_forall_eq hT hf0 hf1 t
        simp only [e, ← (hΓfg _ s hs).1]
        exact h0.injective s hs
      · obtain ⟨s, hs, e⟩ := exists_mem_Icc_forall_eq hT hf0 hf1 t
        rw [e, ← (hΓfg k s hs).1]
        exact h0.mem s hs k
    have hgs : Braid.SmoothMotionIsotopic g fun k t => g k (T * Real.smoothTransition (t / T)) := by
      refine smoothMotionIsotopic_smoothTransition hT hg hg0 hg1 (fun t => ?_) fun k t => ?_
      · obtain ⟨s, hs, e⟩ := exists_mem_Icc_forall_eq hT hg0 hg1 t
        simp only [e, ← (hΓfg _ s hs).2]
        exact h1.injective s hs
      · obtain ⟨s, hs, e⟩ := exists_mem_Icc_forall_eq hT hg0 hg1 t
        rw [e, ← (hΓfg k s hs).2]
        exact h1.mem s hs k
    refine hfs.trans (Braid.SmoothMotionIsotopic.trans ?_ hgs.symm)
    refine ⟨T, fun v k t => Γ v k (Real.smoothTransition (t / T)), hT.le, fun k => ?_,
      fun k t => (hΓfg k _ (hσ _)).1, fun k t => (hΓfg k _ (hσ _)).2, fun v hv hv' k t ht => ?_,
      fun v hv hv' k t ht => ?_, fun v hv hv' t => (hbraid v ⟨hv, hv'⟩).injective _ (hσ _),
      fun v hv hv' k t => (hbraid v ⟨hv, hv'⟩).mem _ (hσ _) k⟩
    · exact (hΓ k).comp (contDiff_fst.prodMk
        (Real.smoothTransition.contDiff.comp (contDiff_snd.div_const T)))
    · beta_reduce
      rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ht hT.le),
        (hbraid v ⟨hv, hv'⟩).apply_zero, mul_zero, hf0 k 0 le_rfl]
    · beta_reduce
      rw [Real.smoothTransition.one_of_one_le ((one_le_div hT).2 ht),
        (hbraid v ⟨hv, hv'⟩).apply_one, div_self hT.ne', Real.smoothTransition.one]

end Published3.Links
