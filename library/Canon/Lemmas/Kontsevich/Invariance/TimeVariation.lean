/-
The boundary terms of the variation in the time of a cut-off family of pictures cancel in pairs.
-/
import Canon.Lemmas.Kontsevich.Invariance.Variation
import Canon.Lemmas.Kontsevich.Invariance.WordSlide
import Canon.Lemmas.Kontsevich.Invariance.WordBound
import Canon.Lemmas.Kontsevich.Invariance.LogBound
import Canon.Lemmas.Kontsevich.Invariance.EndCoeff
import Canon.Lemmas.ChordDiagram.Degree
/-!
# The variation in the time: the boundary terms cancel in pairs

Along the cut-off family of the pictures of a family of Morse knots, the derivative in the time
of the part of degree `m` of the integral consists of boundary terms: one for every word, every
letter of the word and each of the two ends of the common heights of the two edges of the
letter.  While the critical levels are pairwise different, such an end is the cut-off level of
one critical point `p`.  If the letter joins the two edges at `p`, its term vanishes: either a
letter between it and `p` has a foot on one of the two edges, which have no height beyond the
level, or the chord is isolated.  Otherwise the letter joins one of the two edges at `p` to an
edge `g` beyond the level of `p`, and the word in which the other edge at `p` is joined to `g`
has the same diagram, the opposite sign and the same integral with the height of the letter
fixed, so the two terms add up to a term with the difference of the two coefficients, which is
of the order of the square root of the size `η` of the cut.  The integrals grow at most like a
power of `|log η|`, and the sum of all terms is at most a multiple of `η ^ (1/4)`.

## Main results

* `PictureFamily.IsMorseLikeOn.exists_norm_termVariation_trunc_le`: the bound of the boundary
  terms of the variation in the time of the cut-off family.
-/

open scoped ContDiff Topology
open MeasureTheory ChordDiagram Set

noncomputable section

namespace Kontsevich

namespace Invariance

/-! ### Generalities -/

/-- The sign of a word is `1` or `-1`. -/
private theorem norm_wordSign {c m : ℕ} (up : Fin c → Bool) (w : Fin m → Fin c × Fin c) :
    ‖((wordSign up w : ℤ) : ℂ)‖ = 1 := by
  have h : |wordSign up w| = 1 := by
    unfold wordSign
    rw [Finset.abs_prod]
    refine Finset.prod_eq_one fun j _ => ?_
    cases up (w j).1 <;> cases up (w j).2 <;> simp
  rw [Complex.norm_intCast]
  exact_mod_cast h

/-- A power of the logarithm grows more slowly than any negative power: for small `η` the
product of `√η` and a power of `1 + |log η|` is at most a multiple of `η ^ (1/4)`. -/
private theorem exists_sqrt_mul_log_pow_le (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ η ∈ Ioo (0 : ℝ) 1,
      Real.sqrt η * (1 + |Real.log η|) ^ n ≤ C * η ^ (1 / 4 : ℝ) := by
  refine ⟨(1 + 4 * (n + 1)) ^ n, by positivity, fun η hη => ?_⟩
  obtain ⟨h0, h1⟩ := hη
  set ε : ℝ := 1 / (4 * (n + 1)) with hε
  have hε0 : 0 < ε := by positivity
  have hlog : |Real.log η| ≤ 4 * (n + 1) * η ^ (-ε) := by
    rw [abs_of_neg (Real.log_neg h0 h1), ← Real.log_inv]
    have h2 := Real.log_le_rpow_div (inv_nonneg.2 h0.le) hε0
    rw [Real.inv_rpow h0.le, ← Real.rpow_neg h0.le] at h2
    have h3 : η ^ (-ε) / ε = 4 * (n + 1) * η ^ (-ε) := by
      rw [hε]
      field_simp
    linarith
  have hone : 1 ≤ η ^ (-ε) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos h0 h1.le (by linarith)
  have hbase : 1 + |Real.log η| ≤ (1 + 4 * (n + 1)) * η ^ (-ε) := by nlinarith
  have hpow : (1 + |Real.log η|) ^ n ≤ ((1 + 4 * (n + 1)) * η ^ (-ε)) ^ n :=
    pow_le_pow_left₀ (by positivity) hbase n
  have hexp : (η ^ (-ε)) ^ n ≤ η ^ (-(1 / 4) : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h0.le]
    refine Real.rpow_le_rpow_of_exponent_ge h0 h1.le ?_
    rw [hε]
    have hn : (n : ℝ) / (4 * (n + 1)) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have : -(1 / (4 * ((n : ℝ) + 1))) * n = -((n : ℝ) / (4 * (n + 1))) := by ring
    linarith
  have hsq : Real.sqrt η = η ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow η
  have hsplit : η ^ (1 / 2 : ℝ) * η ^ (-(1 / 4) : ℝ) = η ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_add h0]
    norm_num
  calc Real.sqrt η * (1 + |Real.log η|) ^ n
      ≤ Real.sqrt η * ((1 + 4 * (n + 1)) * η ^ (-ε)) ^ n :=
        mul_le_mul_of_nonneg_left hpow (Real.sqrt_nonneg η)
    _ = (1 + 4 * (n + 1)) ^ n * (η ^ (1 / 2 : ℝ) * (η ^ (-ε)) ^ n) := by
        rw [mul_pow, hsq]
        ring
    _ ≤ (1 + 4 * (n + 1)) ^ n * (η ^ (1 / 2 : ℝ) * η ^ (-(1 / 4) : ℝ)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = (1 + 4 * (n + 1)) ^ n * η ^ (1 / 4 : ℝ) := by rw [hsplit]

/-! ### Words: a chord at a critical point, and the two chords from another edge -/

section Words

variable {c m : ℕ} (ℓ : ReducedSpace ℂ 1 →ₗ[ℂ] ℂ)

/-- A letter that joins the two edges at a critical point contributes nothing: either a letter
nearer to the critical point touches one of the two edges, and then the factor `J` vanishes, or
the chord is isolated and the class of the diagram is zero. -/
private theorem apply_of_wordDiagram_mul_eq_zero (up : Fin c → Bool)
    (w : Fin m → Fin c × Fin c) (p : Fin c) (k : Fin m) (halt : up (finRotate c p) = !up p)
    (hk : w k = (p, finRotate c p) ∨ w k = (finRotate c p, p))
    (hw : ∀ i, (w i).1 ≠ (w i).2) (J : ℂ)
    (hJ : ∀ i, (if up p then i < k else k < i) →
      ((w i).1 = p ∨ (w i).2 = p ∨ (w i).1 = finRotate c p ∨ (w i).2 = finRotate c p) → J = 0) :
    ℓ (ReducedSpace.of ℂ (wordDiagram up w)) * J = 0 := by
  by_cases h : ∃ i, (if up p then i < k else k < i) ∧
      ((w i).1 = p ∨ (w i).2 = p ∨ (w i).1 = finRotate c p ∨ (w i).2 = finRotate c p)
  · obtain ⟨i, hi, hti⟩ := h
    rw [hJ i hi hti, mul_zero]
  · have hiso : (wordDiagram up w).HasIsolatedChord := by
      refine hasIsolatedChord_wordDiagram_of_tip up w p k halt hk (fun i hi => ?_) hw
      by_contra hcon
      exact h ⟨i, hi, by tauto⟩
    rw [ReducedSpace.of_eq_zero_of_hasIsolatedChord ℂ hiso, map_zero, zero_mul]

/-- The two words that join another edge `g` to the two edges at a critical point: their terms
add up to one term with the difference of the two coefficients. -/
private theorem pair_cancel (up : Fin c → Bool) (w w' : Fin m → Fin c × Fin c) (p g : Fin c)
    (k : Fin m) (halt : up (finRotate c p) = !up p) (hg : g ≠ p) (hg' : g ≠ finRotate c p)
    (hk : w k = (p, g) ∨ w k = (g, p))
    (hk' : w' k = (finRotate c p, g) ∨ w' k = (g, finRotate c p))
    (hrest : ∀ i, i ≠ k → w' i = w i) (hw : ∀ i, (w i).1 ≠ (w i).2) (J : ℂ)
    (hJ : ∀ i, (if up p then i < k else k < i) →
      ((w i).1 = p ∨ (w i).2 = p ∨ (w i).1 = finRotate c p ∨ (w i).2 = finRotate c p) → J = 0)
    (E E' : ℂ) :
    ((wordSign up w : ℤ) : ℂ) * ℓ (ReducedSpace.of ℂ (wordDiagram up w)) * (E * J) +
        ((wordSign up w' : ℤ) : ℂ) * ℓ (ReducedSpace.of ℂ (wordDiagram up w')) * (E' * J) =
      ((wordSign up w : ℤ) : ℂ) * ℓ (ReducedSpace.of ℂ (wordDiagram up w)) * ((E - E') * J) := by
  by_cases h : ∃ i, (if up p then i < k else k < i) ∧
      ((w i).1 = p ∨ (w i).2 = p ∨ (w i).1 = finRotate c p ∨ (w i).2 = finRotate c p)
  · obtain ⟨i, hi, hti⟩ := h
    rw [hJ i hi hti]
    ring
  · obtain ⟨hD, hS⟩ := wordDiagram_slide_tip up w w' p g k halt hg hg' hk hk' hrest
      (fun i hi => by
        by_contra hcon
        exact h ⟨i, hi, by tauto⟩) hw
    rw [hD, hS]
    push_cast
    ring

/-- The norm of the sum of the terms of the two words that join another edge to the two edges
at a critical point, in either order. -/
private theorem norm_pair_le (up : Fin c → Bool) (w w' : Fin m → Fin c × Fin c) (p g : Fin c)
    (k : Fin m) (halt : up (finRotate c p) = !up p) (hg : g ≠ p) (hg' : g ≠ finRotate c p)
    (hk : w k = (p, g) ∨ w k = (g, p))
    (hk' : w' k = (finRotate c p, g) ∨ w' k = (g, finRotate c p))
    (hrest : ∀ i, i ≠ k → w' i = w i) (hw : ∀ i, (w i).1 ≠ (w i).2) (J : ℂ)
    (hJ : ∀ i, (if up p then i < k else k < i) →
      ((w i).1 = p ∨ (w i).2 = p ∨ (w i).1 = finRotate c p ∨ (w i).2 = finRotate c p) → J = 0)
    (E E' : ℂ) :
    ‖((wordSign up w : ℤ) : ℂ) * ℓ (ReducedSpace.of ℂ (wordDiagram up w)) * (E * J) +
        ((wordSign up w' : ℤ) : ℂ) * ℓ (ReducedSpace.of ℂ (wordDiagram up w')) * (E' * J)‖ ≤
      ‖ℓ (ReducedSpace.of ℂ (wordDiagram up w))‖ * (‖E - E'‖ * ‖J‖) := by
  rw [pair_cancel ℓ up w w' p g k halt hg hg' hk hk' hrest hw J hJ E E', norm_mul, norm_mul,
    norm_mul, norm_wordSign, one_mul]

end Words

/-! ### The integral with one height fixed, and the coefficient at an end -/

/-- The integral of a word with the height of one letter fixed does not depend on that
letter. -/
private theorem cutIntegral_congr (M : Picture) {m : ℕ} {w w' : Fin m → Fin M.c × Fin M.c}
    (k : Fin m) (h : ∀ i, i ≠ k → w' i = w i) (a : ℝ) :
    M.cutIntegral w' k a = M.cutIntegral w k a := by
  have h1 : wordBefore w' k = wordBefore w k := by
    funext i
    refine h _ fun h0 => ?_
    have h3 := congrArg Fin.val h0
    have h4 := i.2
    simp only [Fin.val_castLE] at h3
    omega
  have h2 : wordAfter w' k = wordAfter w k := by
    funext i
    refine h _ fun h0 => ?_
    have h3 := congrArg Fin.val h0
    simp only at h3
    omega
  unfold Picture.cutIntegral
  rw [h1, h2]

/-- The integral of a word with the height of a letter fixed at `a` vanishes when an earlier
letter has an edge that ends at or below `a` (case `s = true`), or a later letter has an edge
that begins at or above `a` (case `s = false`). -/
private theorem cutIntegral_eq_zero (M : Picture) {m : ℕ} (w : Fin m → Fin M.c × Fin M.c)
    (k i : Fin m) (a : ℝ) (s : Bool) (hi : if s then i < k else k < i) (e : Fin M.c)
    (he : (w i).1 = e ∨ (w i).2 = e) (ha : if s then M.hi e ≤ a else a ≤ M.lo e) :
    M.cutIntegral w k a = 0 := by
  unfold Picture.cutIntegral
  cases s
  · simp only [Bool.false_eq_true, if_false] at hi ha
    have hik : (k : ℕ) < i := hi
    have hlt : (i : ℕ) - (k + 1) < m - (k + 1) := by
      have := i.2
      omega
    have hwi : wordAfter w k ⟨i - (k + 1), hlt⟩ = w i := by
      unfold wordAfter
      congr 1
      apply Fin.ext
      simp only
      omega
    have h0 : (M.clipAbove a).wordIntegral (wordAfter w k) = 0 := by
      refine Picture.wordIntegral_eq_zero_of_forall_not_alive _ _ ⟨i - (k + 1), hlt⟩
        fun t ht => ?_
      rw [hwi] at ht
      have hdead : ¬ (M.clipAbove a).Alive e t := by
        intro hal
        have h1 : M.lo e < t := hal.1
        have h2 : t < min (M.hi e) a := hal.2
        have h3 := min_le_right (M.hi e) a
        linarith
      rcases he with he | he
      · exact hdead (he ▸ ht.1)
      · exact hdead (he ▸ ht.2)
    rw [h0, mul_zero]
  · simp only [if_true] at hi ha
    have hik : (i : ℕ) < k := hi
    have hwi : wordBefore w k ⟨i, hik⟩ = w i := by
      unfold wordBefore
      congr 1
    have h0 : (M.clipBelow a).wordIntegral (wordBefore w k) = 0 := by
      refine Picture.wordIntegral_eq_zero_of_forall_not_alive _ _ ⟨i, hik⟩ fun t ht => ?_
      rw [hwi] at ht
      have hdead : ¬ (M.clipBelow a).Alive e t := by
        intro hal
        have h1 : max (M.lo e) a < t := hal.1
        have h2 : t < M.hi e := hal.2
        have h3 := le_max_right (M.lo e) a
        linarith
      rcases he with he | he
      · exact hdead (he ▸ ht.1)
      · exact hdead (he ▸ ht.2)
    rw [h0, zero_mul]

/-- The coefficient at an end does not depend on the order of the two edges of the pair. -/
private theorem endCoeff_swap (Q : PictureFamily) (x y : Fin Q.c) (a : ℝ → ℝ) (ξ : ℝ) :
    Q.endCoeff (y, x) a ξ = Q.endCoeff (x, y) a ξ := by
  unfold PictureFamily.endCoeff
  have h : (fun t => Q.pos y t (a t) - Q.pos x t (a t)) =
      fun t => -(Q.pos x t (a t) - Q.pos y t (a t)) := by
    funext t
    ring
  show deriv (fun t => Q.pos y t (a t) - Q.pos x t (a t)) ξ /
      (Q.pos y ξ (a ξ) - Q.pos x ξ (a ξ)) =
    deriv (fun t => Q.pos x t (a t) - Q.pos y t (a t)) ξ / (Q.pos x ξ (a ξ) - Q.pos y ξ (a ξ))
  rw [h, deriv.fun_neg, ← neg_sub (Q.pos x ξ (a ξ)), neg_div_neg_eq]

/-- The coefficient at an end depends on the level only near the parameter. -/
private theorem endCoeff_congr (Q : PictureFamily) (q : Fin Q.c × Fin Q.c) {a a' : ℝ → ℝ}
    {ξ : ℝ} (h : a =ᶠ[𝓝 ξ] a') : Q.endCoeff q a ξ = Q.endCoeff q a' ξ := by
  unfold PictureFamily.endCoeff
  rw [h.eq_of_nhds]
  congr 1
  refine Filter.EventuallyEq.deriv_eq ?_
  filter_upwards [h] with t ht
  rw [ht]

/-! ### The critical point at an end of the common heights of two edges -/

section Tips

variable {c : ℕ}

/-- The critical point of kind `s` (a maximum if `s` is true, a minimum if not) at an end of
the edge `e`: its number is `e` or the number of the previous edge. -/
private def tipOf (up : Fin c → Bool) (s : Bool) (e : Fin c) : Fin c :=
  if up e = s then e else (finRotate c).symm e

/-- The critical point of kind `s` at an end of an edge is of kind `s`. -/
private theorem up_tipOf {up : Fin c → Bool} (halt : ∀ e, up (finRotate c e) = !up e)
    (s : Bool) (e : Fin c) : up (tipOf up s e) = s := by
  unfold tipOf
  split_ifs with h
  · exact h
  · have h1 := halt ((finRotate c).symm e)
    rw [Equiv.apply_symm_apply] at h1
    cases hs : s <;> cases h2 : up ((finRotate c).symm e) <;> simp_all

/-- An edge is one of the two edges at the critical point at its end. -/
private theorem eq_tipOf_or (up : Fin c → Bool) (s : Bool) (e : Fin c) :
    e = tipOf up s e ∨ e = finRotate c (tipOf up s e) := by
  unfold tipOf
  split_ifs with h
  · exact Or.inl rfl
  · exact Or.inr (Equiv.apply_symm_apply _ _).symm

/-- The critical point of kind `s` at the end of each of the two edges at a critical point `p`
of kind `s` is `p`. -/
private theorem tipOf_eq_of_mem {up : Fin c → Bool} (halt : ∀ e, up (finRotate c e) = !up e)
    {s : Bool} {p e : Fin c} (hp : up p = s) (he : e = p ∨ e = finRotate c p) :
    tipOf up s e = p := by
  rcases he with rfl | rfl
  · unfold tipOf
    rw [if_pos hp]
  · have h1 : up (finRotate c p) ≠ s := by
      rw [halt p, hp]
      cases s <;> simp
    unfold tipOf
    rw [if_neg h1, Equiv.symm_apply_apply]

end Tips

section Family

variable {F : PictureFamily} {Λ : Set ℝ}

/-- The two edges at a critical point end on its level: their upper ends agree at a maximum,
their lower ends at a minimum. -/
private theorem end_eq_of_mem (h : F.IsMorseLikeOn Λ) {ξ : ℝ} (hξ : ξ ∈ Λ) {p e : Fin F.c}
    (he : e = p ∨ e = finRotate F.c p) :
    (if F.up p then F.hi e ξ else F.lo e ξ) = if F.up p then F.hi p ξ else F.lo p ξ := by
  rcases he with rfl | rfl
  · rfl
  · cases hp : F.up p
    · simp only [Bool.false_eq_true, if_false]
      exact h.lo_succ ξ hξ p hp
    · simp only [if_true]
      exact h.hi_succ ξ hξ p hp

/-- The level of the critical point of kind `s` at the end of an edge is the end of kind `s` of
the interval of heights of the edge. -/
private theorem tipLevel_tipOf (h : F.IsMorseLikeOn Λ) {u : ℝ} (hu : u ∈ Λ) (s : Bool)
    (e : Fin F.c) :
    (F.pic u).tipLevel (tipOf F.up s e) = if s then F.hi e u else F.lo e u := by
  have h1 := end_eq_of_mem h hu (eq_tipOf_or F.up s e)
  have h2 := up_tipOf h.up_succ s e
  rw [h2] at h1
  show (if F.up (tipOf F.up s e) then F.hi (tipOf F.up s e) u else F.lo (tipOf F.up s e) u) = _
  rw [h2, h1]

/-- The critical point of kind `s` at the end of kind `s` of the common heights of the two edges
of a pair at the time `u`: the one at the end of the edge whose interval of heights ends
first. -/
private def endTip (F : PictureFamily) (u : ℝ) (s : Bool) (q : Fin F.c × Fin F.c) : Fin F.c :=
  if (if s then F.hi q.1 u ≤ F.hi q.2 u else F.lo q.2 u ≤ F.lo q.1 u) then tipOf F.up s q.1
  else tipOf F.up s q.2

/-- The edge `g` is not at the critical point `p` and lives beyond its level at the time `u`:
it ends above a maximum `p`, or begins below a minimum `p`. -/
private def IsOuter (F : PictureFamily) (u : ℝ) (p g : Fin F.c) : Prop :=
  g ≠ p ∧ g ≠ finRotate F.c p ∧
    if F.up p then F.hi p u < F.hi g u else F.lo g u < F.lo p u

/-- If the interval of heights of the edge `e` ends no later than that of another edge `g`, then
either `g` is the other edge at the critical point at the end of `e`, or `g` lives beyond the
level of that critical point. -/
private theorem other_or_isOuter (h : F.IsMorseLikeOn Λ) {u : ℝ} (hu : u ∈ Λ)
    (hst : F.IsStrictAt u) (s : Bool) {e g : Fin F.c} (heg : e ≠ g)
    (hle : if s then F.hi e u ≤ F.hi g u else F.lo g u ≤ F.lo e u) :
    ((e = tipOf F.up s e ∧ g = finRotate F.c (tipOf F.up s e)) ∨
        (e = finRotate F.c (tipOf F.up s e) ∧ g = tipOf F.up s e)) ∨
      IsOuter F u (tipOf F.up s e) g := by
  have hup := up_tipOf h.up_succ s e
  have he := eq_tipOf_or F.up s e
  by_cases hg : g = tipOf F.up s e ∨ g = finRotate F.c (tipOf F.up s e)
  · left
    rcases he with he | he <;> rcases hg with hg | hg
    · exact absurd (he.trans hg.symm) heg
    · exact Or.inl ⟨he, hg⟩
    · exact Or.inr ⟨he, hg⟩
    · exact absurd (he.trans hg.symm) heg
  · right
    have hne : (if s then F.hi e u else F.lo e u) ≠ if s then F.hi g u else F.lo g u := by
      intro heq
      rw [← tipLevel_tipOf h hu s e, ← tipLevel_tipOf h hu s g] at heq
      have h3 : tipOf F.up s e = tipOf F.up s g := hst heq
      have h4 := eq_tipOf_or F.up s g
      rw [← h3] at h4
      exact hg h4
    have h5 := end_eq_of_mem h hu he
    rw [hup] at h5
    refine ⟨fun h0 => hg (Or.inl h0), fun h0 => hg (Or.inr h0), ?_⟩
    rw [hup]
    cases s
    · simp only [Bool.false_eq_true, if_false] at hle hne h5 ⊢
      rw [← h5]
      exact lt_of_le_of_ne hle (Ne.symm hne)
    · simp only [if_true] at hle hne h5 ⊢
      rw [← h5]
      exact lt_of_le_of_ne hle hne

/-- The two edges of a pair either are the two edges at the critical point at the end of their
common heights, or one of them is at that critical point and the other lives beyond its
level. -/
private theorem classify (h : F.IsMorseLikeOn Λ) {u : ℝ} (hu : u ∈ Λ) (hst : F.IsStrictAt u)
    (s : Bool) {x y : Fin F.c} (hxy : x ≠ y) :
    F.up (endTip F u s (x, y)) = s ∧
      (((x = endTip F u s (x, y) ∧ y = finRotate F.c (endTip F u s (x, y))) ∨
          (x = finRotate F.c (endTip F u s (x, y)) ∧ y = endTip F u s (x, y))) ∨
        ∃ e g, (e = endTip F u s (x, y) ∨ e = finRotate F.c (endTip F u s (x, y))) ∧
          ((x = e ∧ y = g) ∨ (x = g ∧ y = e)) ∧ IsOuter F u (endTip F u s (x, y)) g) := by
  by_cases hc : if s then F.hi x u ≤ F.hi y u else F.lo y u ≤ F.lo x u
  · have hT : endTip F u s (x, y) = tipOf F.up s x := by
      unfold endTip
      rw [if_pos hc]
    rw [hT]
    refine ⟨up_tipOf h.up_succ s x, ?_⟩
    rcases other_or_isOuter h hu hst s hxy hc with h1 | h1
    · exact Or.inl h1
    · exact Or.inr ⟨x, y, eq_tipOf_or F.up s x, Or.inl ⟨rfl, rfl⟩, h1⟩
  · have hT : endTip F u s (x, y) = tipOf F.up s y := by
      unfold endTip
      rw [if_neg hc]
    rw [hT]
    refine ⟨up_tipOf h.up_succ s y, ?_⟩
    have hc' : if s then F.hi y u ≤ F.hi x u else F.lo x u ≤ F.lo y u := by
      cases s
      · simp only [Bool.false_eq_true, if_false] at hc ⊢
        exact (not_le.1 hc).le
      · simp only [if_true] at hc ⊢
        exact (not_le.1 hc).le
    rcases other_or_isOuter h hu hst s (Ne.symm hxy) hc' with h1 | h1
    · rcases h1 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl (Or.inr ⟨h2, h1⟩)
      · exact Or.inl (Or.inl ⟨h2, h1⟩)
    · exact Or.inr ⟨y, x, eq_tipOf_or F.up s y, Or.inr ⟨rfl, rfl⟩, h1⟩

/-- The end of kind `s` of the common heights of the two edges of a pair, as a function of the
parameter: the upper end if `s` is true, the lower end if not. -/
private def endLevel (Q : PictureFamily) (s : Bool) (q : Fin Q.c × Fin Q.c) : ℝ → ℝ :=
  if s then Q.pairHi q else Q.pairLo q

/-- An edge beyond the level of a critical point ends strictly later than each of the two edges
at the critical point. -/
private theorem IsOuter.lt (h : F.IsMorseLikeOn Λ) {u : ℝ} (hu : u ∈ Λ) {s : Bool}
    {p e g : Fin F.c} (hp : F.up p = s) (he : e = p ∨ e = finRotate F.c p)
    (ho : IsOuter F u p g) : if s then F.hi e u < F.hi g u else F.lo g u < F.lo e u := by
  have h1 := end_eq_of_mem h hu he
  have h2 := ho.2.2
  rw [hp] at h1 h2
  cases s
  · simp only [Bool.false_eq_true, if_false] at h1 h2 ⊢
    rw [h1]
    exact h2
  · simp only [if_true] at h1 h2 ⊢
    rw [h1]
    exact h2

/-- The critical point at the end of the common heights of an edge at a critical point and an
edge beyond its level is that critical point. -/
private theorem endTip_eq (h : F.IsMorseLikeOn Λ) {u : ℝ} (hu : u ∈ Λ) {s : Bool}
    {p e g : Fin F.c} (hp : F.up p = s) (he : e = p ∨ e = finRotate F.c p)
    (ho : IsOuter F u p g) {r : Fin F.c × Fin F.c} (hr : r = (e, g) ∨ r = (g, e)) :
    endTip F u s r = p := by
  have hlt := IsOuter.lt h hu hp he ho
  have hT := tipOf_eq_of_mem h.up_succ hp he
  rcases hr with rfl | rfl
  · have hc : if s then F.hi e u ≤ F.hi g u else F.lo g u ≤ F.lo e u := by
      cases s
      · simp only [Bool.false_eq_true, if_false] at hlt ⊢
        exact hlt.le
      · simp only [if_true] at hlt ⊢
        exact hlt.le
    unfold endTip
    rw [if_pos hc, hT]
  · have hc : ¬ (if s then F.hi g u ≤ F.hi e u else F.lo e u ≤ F.lo g u) := by
      cases s
      · simp only [Bool.false_eq_true, if_false] at hlt ⊢
        exact not_le.2 hlt
      · simp only [if_true] at hlt ⊢
        exact not_le.2 hlt
    unfold endTip
    rw [if_neg hc, hT]

/-- Near the time `u`, the end of the common heights of an edge at a critical point and an edge
beyond its level is the cut-off level of the critical point. -/
private theorem endLevel_eventuallyEq (hΛ : IsOpen Λ) (h : F.IsMorseLikeOn Λ) {u : ℝ}
    (hu : u ∈ Λ) (η : ℝ) {s : Bool} {p e g : Fin F.c} (hp : F.up p = s)
    (he : e = p ∨ e = finRotate F.c p) (ho : IsOuter F u p g) {r : Fin F.c × Fin F.c}
    (hr : r = (e, g) ∨ r = (g, e)) :
    endLevel (F.trunc η) s r =ᶠ[𝓝 u]
      fun x => if F.up p then F.hi p x - η else F.lo p x + η := by
  have hlt := IsOuter.lt h hu hp he ho
  have hchi : ∀ e', ContinuousAt (F.hi e') u := fun e' =>
    (h.smooth_hi e').continuousOn.continuousAt (hΛ.mem_nhds hu)
  have hclo : ∀ e', ContinuousAt (F.lo e') u := fun e' =>
    (h.smooth_lo e').continuousOn.continuousAt (hΛ.mem_nhds hu)
  have hev : ∀ᶠ ξ in 𝓝 u, if s then F.hi e ξ < F.hi g ξ else F.lo g ξ < F.lo e ξ := by
    cases s
    · simp only [Bool.false_eq_true, if_false] at hlt ⊢
      exact (hclo g).eventually_lt (hclo e) hlt
    · simp only [if_true] at hlt ⊢
      exact (hchi e).eventually_lt (hchi g) hlt
  filter_upwards [hΛ.mem_nhds hu, hev] with ξ hξ hξlt
  have h1 := end_eq_of_mem h hξ he
  rw [hp] at h1
  show endLevel (F.trunc η) s r ξ = if F.up p then F.hi p ξ - η else F.lo p ξ + η
  rw [hp]
  cases s
  · simp only [Bool.false_eq_true, if_false] at h1 hξlt ⊢
    rw [← h1]
    rcases hr with rfl | rfl
    · show max (F.lo e ξ + η) (F.lo g ξ + η) = F.lo e ξ + η
      exact max_eq_left (by linarith)
    · show max (F.lo g ξ + η) (F.lo e ξ + η) = F.lo e ξ + η
      exact max_eq_right (by linarith)
  · simp only [if_true] at h1 hξlt ⊢
    rw [← h1]
    rcases hr with rfl | rfl
    · show min (F.hi e ξ - η) (F.hi g ξ - η) = F.hi e ξ - η
      exact min_eq_left (by linarith)
    · show min (F.hi g ξ - η) (F.hi e ξ - η) = F.hi e ξ - η
      exact min_eq_right (by linarith)

/-- An edge at a critical point and an edge beyond its level have common heights in the cut-off
picture exactly when the outer edge reaches the cut-off level of the critical point, provided
the cut is smaller than half the length of every interval of heights. -/
private theorem pairLo_lt_pairHi_iff (h : F.IsMorseLikeOn Λ) {u : ℝ} (hu : u ∈ Λ) {η : ℝ}
    (hsmall : ∀ e' : Fin F.c, 2 * η < F.hi e' u - F.lo e' u) {s : Bool} {p e g : Fin F.c}
    (hp : F.up p = s) (he : e = p ∨ e = finRotate F.c p) (ho : IsOuter F u p g)
    {r : Fin F.c × Fin F.c} (hr : r = (e, g) ∨ r = (g, e)) :
    (F.trunc η).pairLo r u < (F.trunc η).pairHi r u ↔
      if s then F.lo g u + η < F.hi p u - η else F.lo p u + η < F.hi g u - η := by
  have hlt := IsOuter.lt h hu hp he ho
  have h1 := end_eq_of_mem h hu he
  rw [hp] at h1
  have h2 := hsmall e
  have h3 := hsmall g
  cases s
  · simp only [Bool.false_eq_true, if_false] at h1 hlt ⊢
    rw [← h1]
    rcases hr with rfl | rfl
    · show max (F.lo e u + η) (F.lo g u + η) < min (F.hi e u - η) (F.hi g u - η) ↔ _
      rw [max_lt_iff, lt_min_iff, lt_min_iff]
      exact ⟨fun h4 => h4.1.2, fun h4 => ⟨⟨by linarith, h4⟩, by linarith, by linarith⟩⟩
    · show max (F.lo g u + η) (F.lo e u + η) < min (F.hi g u - η) (F.hi e u - η) ↔ _
      rw [max_lt_iff, lt_min_iff, lt_min_iff]
      exact ⟨fun h4 => h4.2.1, fun h4 => ⟨⟨by linarith, by linarith⟩, h4, by linarith⟩⟩
  · simp only [if_true] at h1 hlt ⊢
    rw [← h1]
    rcases hr with rfl | rfl
    · show max (F.lo e u + η) (F.lo g u + η) < min (F.hi e u - η) (F.hi g u - η) ↔ _
      rw [max_lt_iff, lt_min_iff, lt_min_iff]
      exact ⟨fun h4 => h4.2.1, fun h4 => ⟨⟨by linarith, by linarith⟩, h4, by linarith⟩⟩
    · show max (F.lo g u + η) (F.lo e u + η) < min (F.hi g u - η) (F.hi e u - η) ↔ _
      rw [max_lt_iff, lt_min_iff, lt_min_iff]
      exact ⟨fun h4 => h4.1.2, fun h4 => ⟨⟨by linarith, h4⟩, by linarith, by linarith⟩⟩

/-- An outer edge that reaches the cut-off level of a critical point is alive at the level of
the critical point. -/
private theorem alive_tipLevel {u η : ℝ} (hη : 0 < η) {s : Bool} {p g : Fin F.c}
    (hp : F.up p = s) (ho : IsOuter F u p g)
    (hc : if s then F.lo g u + η < F.hi p u - η else F.lo p u + η < F.hi g u - η) :
    (F.pic u).Alive g ((F.pic u).tipLevel p) := by
  have h2 := ho.2.2
  rw [hp] at h2
  show F.lo g u < (if F.up p then F.hi p u else F.lo p u) ∧
    (if F.up p then F.hi p u else F.lo p u) < F.hi g u
  rw [hp]
  cases s
  · simp only [Bool.false_eq_true, if_false] at h2 hc ⊢
    exact ⟨h2, by linarith⟩
  · simp only [if_true] at h2 hc ⊢
    exact ⟨by linarith, h2⟩

/-! ### The partner of a pair of edges -/

/-- Two different edges written in increasing order. -/
private theorem sort_mem {c : ℕ} {a b : Fin c} (hab : a ≠ b) :
    ((min a b, max a b) = (a, b) ∨ (min a b, max a b) = (b, a)) ∧ min a b < max a b := by
  rcases lt_or_gt_of_ne hab with h | h
  · rw [min_eq_left h.le, max_eq_right h.le]
    exact ⟨Or.inl rfl, h⟩
  · rw [min_eq_right h.le, max_eq_left h.le]
    exact ⟨Or.inr rfl, h⟩

/-- An increasing pair is its two edges written in increasing order. -/
private theorem sort_eq {c : ℕ} {a b : Fin c} {q : Fin c × Fin c} (hq : q.1 < q.2)
    (h : q = (a, b) ∨ q = (b, a)) : (min a b, max a b) = q := by
  rcases h with rfl | rfl
  · rw [min_eq_left (le_of_lt hq), max_eq_right (le_of_lt hq)]
  · rw [min_eq_right (le_of_lt hq), max_eq_left (le_of_lt hq)]

/-- The partner of a pair of edges at the end of kind `s` of their common heights, at the time
`u` and for the cut of size `η`: the two edges at the critical point at that end are exchanged
and the pair is written in increasing order again.  Pairs that are not increasing or have no
common heights are their own partners. -/
private def partner (F : PictureFamily) (η u : ℝ) (s : Bool) (q : Fin F.c × Fin F.c) :
    Fin F.c × Fin F.c :=
  if q.1 < q.2 ∧ (F.trunc η).pairLo q u < (F.trunc η).pairHi q u then
    (min (Equiv.swap (endTip F u s q) (finRotate F.c (endTip F u s q)) q.1)
        (Equiv.swap (endTip F u s q) (finRotate F.c (endTip F u s q)) q.2),
      max (Equiv.swap (endTip F u s q) (finRotate F.c (endTip F u s q)) q.1)
        (Equiv.swap (endTip F u s q) (finRotate F.c (endTip F u s q)) q.2))
  else q

/-- The partner of an increasing pair with common heights: either the pair consists of the two
edges at the critical point `p` at the end, and is its own partner, or it joins an edge `e` at
`p` to an edge `g` beyond the level of `p`, and its partner joins the other edge `e'` at `p` to
`g`, is increasing, has common heights and the same critical point at the end. -/
private theorem partner_spec (h : F.IsMorseLikeOn Λ) {u : ℝ} (hu : u ∈ Λ)
    (hst : F.IsStrictAt u) {η : ℝ} (hsmall : ∀ e' : Fin F.c, 2 * η < F.hi e' u - F.lo e' u)
    (s : Bool) {q : Fin F.c × Fin F.c} (hq : q.1 < q.2)
    (hc : (F.trunc η).pairLo q u < (F.trunc η).pairHi q u) :
    F.up (endTip F u s q) = s ∧
      (((q = (endTip F u s q, finRotate F.c (endTip F u s q)) ∨
            q = (finRotate F.c (endTip F u s q), endTip F u s q)) ∧ partner F η u s q = q) ∨
        ∃ e e' g, ((e = endTip F u s q ∧ e' = finRotate F.c (endTip F u s q)) ∨
            (e = finRotate F.c (endTip F u s q) ∧ e' = endTip F u s q)) ∧
          (q = (e, g) ∨ q = (g, e)) ∧ IsOuter F u (endTip F u s q) g ∧
          (partner F η u s q = (e', g) ∨ partner F η u s q = (g, e')) ∧
          (partner F η u s q).1 < (partner F η u s q).2 ∧
          (F.trunc η).pairLo (partner F η u s q) u < (F.trunc η).pairHi (partner F η u s q) u ∧
          endTip F u s (partner F η u s q) = endTip F u s q) := by
  obtain ⟨x, y⟩ := q
  have hxy : x < y := hq
  obtain ⟨hup, hcl⟩ := classify h hu hst s (ne_of_lt hxy)
  refine ⟨hup, ?_⟩
  have hP : partner F η u s (x, y) =
      (min (Equiv.swap (endTip F u s (x, y)) (finRotate F.c (endTip F u s (x, y))) x)
          (Equiv.swap (endTip F u s (x, y)) (finRotate F.c (endTip F u s (x, y))) y),
        max (Equiv.swap (endTip F u s (x, y)) (finRotate F.c (endTip F u s (x, y))) x)
          (Equiv.swap (endTip F u s (x, y)) (finRotate F.c (endTip F u s (x, y))) y)) := by
    unfold partner
    rw [if_pos ⟨hq, hc⟩]
  generalize endTip F u s (x, y) = p at hup hcl hP ⊢
  rcases hcl with hT | ⟨e, g, he, hxy', ho⟩
  · left
    rcases hT with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨Or.inl rfl, ?_⟩
      rw [hP, Equiv.swap_apply_left, Equiv.swap_apply_right]
      exact sort_eq hq (Or.inr rfl)
    · refine ⟨Or.inr rfl, ?_⟩
      rw [hP, Equiv.swap_apply_left, Equiv.swap_apply_right]
      exact sort_eq hq (Or.inr rfl)
  · right
    have hσg : Equiv.swap p (finRotate F.c p) g = g :=
      Equiv.swap_apply_of_ne_of_ne ho.1 ho.2.1
    obtain ⟨e', hee', hσe, he'⟩ : ∃ e', ((e = p ∧ e' = finRotate F.c p) ∨
        (e = finRotate F.c p ∧ e' = p)) ∧ Equiv.swap p (finRotate F.c p) e = e' ∧
        (e' = p ∨ e' = finRotate F.c p) := by
      rcases he with rfl | rfl
      · exact ⟨_, Or.inl ⟨rfl, rfl⟩, Equiv.swap_apply_left _ _, Or.inr rfl⟩
      · exact ⟨_, Or.inr ⟨rfl, rfl⟩, Equiv.swap_apply_right _ _, Or.inl rfl⟩
    have he'g : e' ≠ g := by
      rintro rfl
      exact he'.elim ho.1 ho.2.1
    have hP' : partner F η u s (x, y) = (min e' g, max e' g) := by
      rcases hxy' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hP, hσe, hσg]
      · rw [hP, hσe, hσg, min_comm, max_comm]
    have hq' : (x, y) = (e, g) ∨ (x, y) = (g, e) := by
      rcases hxy' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
    obtain ⟨hmem, hlt⟩ := sort_mem he'g
    rw [← hP'] at hmem
    have hlt' : (partner F η u s (x, y)).1 < (partner F η u s (x, y)).2 := by
      rw [hP']
      exact hlt
    refine ⟨e, e', g, hee', hq', ho, hmem, hlt', ?_, endTip_eq h hu hup he' ho hmem⟩
    exact (pairLo_lt_pairHi_iff h hu hsmall hup he' ho hmem).2
      ((pairLo_lt_pairHi_iff h hu hsmall hup he ho hq').1 hc)

/-- The partner of an increasing pair with common heights, unfolded. -/
private theorem partner_of_pos (F : PictureFamily) (η u : ℝ) (s : Bool)
    {q : Fin F.c × Fin F.c} (hq : q.1 < q.2)
    (hc : (F.trunc η).pairLo q u < (F.trunc η).pairHi q u) :
    partner F η u s q =
      (min (Equiv.swap (endTip F u s q) (finRotate F.c (endTip F u s q)) q.1)
          (Equiv.swap (endTip F u s q) (finRotate F.c (endTip F u s q)) q.2),
        max (Equiv.swap (endTip F u s q) (finRotate F.c (endTip F u s q)) q.1)
          (Equiv.swap (endTip F u s q) (finRotate F.c (endTip F u s q)) q.2)) := by
  unfold partner
  rw [if_pos ⟨hq, hc⟩]

/-- A pair that is not increasing or has no common heights is its own partner. -/
private theorem partner_of_neg (F : PictureFamily) (η u : ℝ) (s : Bool)
    {q : Fin F.c × Fin F.c}
    (hq : ¬ (q.1 < q.2 ∧ (F.trunc η).pairLo q u < (F.trunc η).pairHi q u)) :
    partner F η u s q = q := by
  unfold partner
  rw [if_neg hq]

/-- The partner of the partner of a pair is the pair. -/
private theorem partner_partner (h : F.IsMorseLikeOn Λ) {u : ℝ} (hu : u ∈ Λ)
    (hst : F.IsStrictAt u) {η : ℝ} (hsmall : ∀ e' : Fin F.c, 2 * η < F.hi e' u - F.lo e' u)
    (s : Bool) (q : Fin F.c × Fin F.c) : partner F η u s (partner F η u s q) = q := by
  by_cases hpres : q.1 < q.2 ∧ (F.trunc η).pairLo q u < (F.trunc η).pairHi q u
  · obtain ⟨-, hT | ⟨e, e', g, hee', hq', ho, hmem, hlt, hc', hT'⟩⟩ :=
      partner_spec h hu hst hsmall s hpres.1 hpres.2
    · rw [hT.2, hT.2]
    · rw [partner_of_pos F η u s hlt hc', hT']
      have hσg : Equiv.swap (endTip F u s q) (finRotate F.c (endTip F u s q)) g = g :=
        Equiv.swap_apply_of_ne_of_ne ho.1 ho.2.1
      have hσe : Equiv.swap (endTip F u s q) (finRotate F.c (endTip F u s q)) e' = e := by
        rcases hee' with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1, h2, Equiv.swap_apply_right]
        · rw [h1, h2, Equiv.swap_apply_left]
      rcases hmem with hr | hr
      · rw [hr]
        show (min (Equiv.swap (endTip F u s q) (finRotate F.c (endTip F u s q)) e')
            (Equiv.swap (endTip F u s q) (finRotate F.c (endTip F u s q)) g),
          max (Equiv.swap (endTip F u s q) (finRotate F.c (endTip F u s q)) e')
            (Equiv.swap (endTip F u s q) (finRotate F.c (endTip F u s q)) g)) = q
        rw [hσe, hσg]
        exact sort_eq hpres.1 hq'
      · rw [hr]
        show (min (Equiv.swap (endTip F u s q) (finRotate F.c (endTip F u s q)) g)
            (Equiv.swap (endTip F u s q) (finRotate F.c (endTip F u s q)) e'),
          max (Equiv.swap (endTip F u s q) (finRotate F.c (endTip F u s q)) g)
            (Equiv.swap (endTip F u s q) (finRotate F.c (endTip F u s q)) e')) = q
        rw [hσe, hσg]
        exact sort_eq hpres.1 hq'.symm
  · rw [partner_of_neg F η u s hpres, partner_of_neg F η u s hpres]

/-! ### The terms of a word at an end of a letter -/

/-- At the time `u` the end of the common heights of the two edges at a critical point is the
cut-off level of the critical point. -/
private theorem endLevel_tie (h : F.IsMorseLikeOn Λ) {u : ℝ} (hu : u ∈ Λ) (η : ℝ) {s : Bool}
    {p : Fin F.c} (hp : F.up p = s) {r : Fin F.c × Fin F.c}
    (hr : r = (p, finRotate F.c p) ∨ r = (finRotate F.c p, p)) :
    endLevel (F.trunc η) s r u = if F.up p then F.hi p u - η else F.lo p u + η := by
  have h1 := end_eq_of_mem h hu (Or.inr rfl : finRotate F.c p = p ∨ finRotate F.c p = _)
  rw [hp] at h1 ⊢
  cases s
  · simp only [Bool.false_eq_true, if_false] at h1 ⊢
    rcases hr with rfl | rfl
    · show max (F.lo p u + η) (F.lo (finRotate F.c p) u + η) = F.lo p u + η
      rw [h1, max_self]
    · show max (F.lo (finRotate F.c p) u + η) (F.lo p u + η) = F.lo p u + η
      rw [h1, max_self]
  · simp only [if_true] at h1 ⊢
    rcases hr with rfl | rfl
    · show min (F.hi p u - η) (F.hi (finRotate F.c p) u - η) = F.hi p u - η
      rw [h1, min_self]
    · show min (F.hi (finRotate F.c p) u - η) (F.hi p u - η) = F.hi p u - η
      rw [h1, min_self]

/-- With the height of a letter fixed at the cut-off level of a critical point, the integral of
a word vanishes when a letter between that letter and the critical point has a foot on one of
the two edges at the critical point: these edges have no height beyond the level. -/
private theorem cutIntegral_tip_eq_zero (h : F.IsMorseLikeOn Λ) {u : ℝ} (hu : u ∈ Λ) (η : ℝ)
    {m : ℕ} (w : Fin m → Fin F.c × Fin F.c) (k : Fin m) (p : Fin F.c) (i : Fin m)
    (hi : if F.up p then i < k else k < i)
    (ht : (w i).1 = p ∨ (w i).2 = p ∨ (w i).1 = finRotate F.c p ∨ (w i).2 = finRotate F.c p) :
    ((F.trunc η).pic u).cutIntegral w k (if F.up p then F.hi p u - η else F.lo p u + η) = 0 := by
  obtain ⟨e, he, hwe⟩ : ∃ e, (e = p ∨ e = finRotate F.c p) ∧ ((w i).1 = e ∨ (w i).2 = e) := by
    rcases ht with h1 | h1 | h1 | h1
    · exact ⟨p, Or.inl rfl, Or.inl h1⟩
    · exact ⟨p, Or.inl rfl, Or.inr h1⟩
    · exact ⟨_, Or.inr rfl, Or.inl h1⟩
    · exact ⟨_, Or.inr rfl, Or.inr h1⟩
  have h1 := end_eq_of_mem h hu he
  refine cutIntegral_eq_zero ((F.trunc η).pic u) w k i _ (F.up p) hi e hwe ?_
  cases hp : F.up p
  · rw [hp] at h1
    simp only [Bool.false_eq_true, if_false] at h1 ⊢
    show F.lo p u + η ≤ F.lo e u + η
    rw [h1]
  · rw [hp] at h1
    simp only [if_true] at h1 ⊢
    show F.hi e u - η ≤ F.hi p u - η
    rw [h1]

/-- The term of a word at its letter `k` and at the end of kind `s` of the common heights of the
two edges of that letter: the sign of the word, the value of the functional on the class of its
diagram, the coefficient at the end and the integral with the height of the letter fixed at the
end.  It is zero unless all letters are increasing pairs and the letter has common heights. -/
private def endTerm (F : PictureFamily) (η u : ℝ) (ℓ : ReducedSpace ℂ 1 →ₗ[ℂ] ℂ) {m : ℕ}
    (s : Bool) (k : Fin m) (w : Fin m → Fin F.c × Fin F.c) : ℂ :=
  if (∀ j, (w j).1 < (w j).2) ∧ (F.trunc η).pairLo (w k) u < (F.trunc η).pairHi (w k) u then
    ((wordSign F.up w : ℤ) : ℂ) * ℓ (ReducedSpace.of ℂ (wordDiagram F.up w)) *
      ((F.trunc η).endCoeff (w k) (endLevel (F.trunc η) s (w k)) u *
        ((F.trunc η).pic u).cutIntegral w k (endLevel (F.trunc η) s (w k) u))
  else 0

/-- The term of a word and the term of its partner word, in which the letter `k` is replaced by
its partner, add up to at most the bound of the functional times the bound of the difference of
the two coefficients at a critical point times the bound of the integral with one height
fixed. -/
private theorem norm_endTerm_add_le (hΛ : IsOpen Λ) (h : F.IsMorseLikeOn Λ) {u : ℝ}
    (hu : u ∈ Λ) (hst : F.IsStrictAt u) {η : ℝ} (hη : 0 < η)
    (hsmall : ∀ e' : Fin F.c, 2 * η < F.hi e' u - F.lo e' u) (ℓ : ReducedSpace ℂ 1 →ₗ[ℂ] ℂ)
    {m : ℕ} (s : Bool) (k : Fin m) (w : Fin m → Fin F.c × Fin F.c) {C₁ B₂ L : ℝ}
    (hC₁ : 0 ≤ C₁)
    (hcoef : ∀ e g : Fin F.c, g ≠ e → g ≠ finRotate F.c e →
      (F.pic u).Alive g ((F.pic u).tipLevel e) →
      ‖(F.trunc η).endCoeff (e, g) (fun x => if F.up e then F.hi e x - η else F.lo e x + η) u -
          (F.trunc η).endCoeff (finRotate F.c e, g)
            (fun x => if F.up e then F.hi e x - η else F.lo e x + η) u‖ ≤ C₁)
    (hcut : ∀ (v : Fin m → Fin F.c × Fin F.c) (x : ℝ),
      ‖((F.trunc η).pic u).cutIntegral v k x‖ ≤ B₂)
    (hL : ∀ v : Fin m → Fin F.c × Fin F.c,
      ‖ℓ (ReducedSpace.of ℂ (wordDiagram F.up v))‖ ≤ L) :
    ‖endTerm F η u ℓ s k w +
        endTerm F η u ℓ s k (Function.update w k (partner F η u s (w k)))‖ ≤
      L * (C₁ * B₂) := by
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL w)
  have hB0 : 0 ≤ B₂ := (norm_nonneg _).trans (hcut w 0)
  have hnn : 0 ≤ L * (C₁ * B₂) := mul_nonneg hL0 (mul_nonneg hC₁ hB0)
  by_cases hw : ∀ j, (w j).1 < (w j).2
  · by_cases hc : (F.trunc η).pairLo (w k) u < (F.trunc η).pairHi (w k) u
    · obtain ⟨hup, hT | ⟨e, e', g, hee', hq', ho, hmem, hlt, hc', -⟩⟩ :=
        partner_spec h hu hst hsmall s (hw k) hc
      · -- the letter joins the two edges at a critical point: its term vanishes
        rw [hT.2, Function.update_eq_self]
        have h0 : endTerm F η u ℓ s k w = 0 := by
          unfold endTerm
          rw [if_pos ⟨hw, hc⟩, endLevel_tie h hu η hup hT.1]
          have h1 := apply_of_wordDiagram_mul_eq_zero ℓ F.up w (endTip F u s (w k)) k
            (h.up_succ _) hT.1 (fun i => ne_of_lt (hw i)) _
            (fun i hi ht => cutIntegral_tip_eq_zero h hu η w k _ i hi ht)
          rw [mul_mul_mul_comm, h1, mul_zero]
        rw [h0, add_zero, norm_zero]
        exact hnn
      · -- the letter joins an edge at a critical point to an edge beyond its level
        generalize endTip F u s (w k) = p at hup hee' ho
        have he : e = p ∨ e = finRotate F.c p := by
          rcases hee' with ⟨h1, -⟩ | ⟨h1, -⟩
          · exact Or.inl h1
          · exact Or.inr h1
        have he' : e' = p ∨ e' = finRotate F.c p := by
          rcases hee' with ⟨-, h1⟩ | ⟨-, h1⟩
          · exact Or.inr h1
          · exact Or.inl h1
        have hw'k : Function.update w k (partner F η u s (w k)) k = partner F η u s (w k) :=
          Function.update_self _ _ _
        have hrest : ∀ i, i ≠ k →
            Function.update w k (partner F η u s (w k)) i = w i :=
          fun i hi => Function.update_of_ne hi _ _
        generalize Function.update w k (partner F η u s (w k)) = w' at hw'k hrest ⊢
        have hw'inc : ∀ j, (w' j).1 < (w' j).2 := by
          intro j
          by_cases hj : j = k
          · rw [hj, hw'k]
            exact hlt
          · rw [hrest j hj]
            exact hw j
        have hev := endLevel_eventuallyEq hΛ h hu η hup he ho hq'
        have hev' := endLevel_eventuallyEq hΛ h hu η hup he' ho hmem
        have hE : (F.trunc η).endCoeff (w k) (endLevel (F.trunc η) s (w k)) u =
            (F.trunc η).endCoeff (e, g)
              (fun x => if F.up p then F.hi p x - η else F.lo p x + η) u := by
          refine (endCoeff_congr (F.trunc η) (w k) hev).trans ?_
          rcases hq' with hq' | hq'
          · rw [hq']
            rfl
          · rw [hq']
            exact endCoeff_swap (F.trunc η) e g _ u
        have hE' : (F.trunc η).endCoeff (w' k) (endLevel (F.trunc η) s (w' k)) u =
            (F.trunc η).endCoeff (e', g)
              (fun x => if F.up p then F.hi p x - η else F.lo p x + η) u := by
          rw [hw'k]
          refine (endCoeff_congr (F.trunc η) (partner F η u s (w k)) hev').trans ?_
          rcases hmem with hm | hm
          · rw [hm]
            rfl
          · rw [hm]
            exact endCoeff_swap (F.trunc η) e' g _ u
        have hJw : ((F.trunc η).pic u).cutIntegral w k (endLevel (F.trunc η) s (w k) u) =
            ((F.trunc η).pic u).cutIntegral w k
              (if F.up p then F.hi p u - η else F.lo p u + η) := by
          rw [hev.eq_of_nhds]
        have hJw' : ((F.trunc η).pic u).cutIntegral w' k (endLevel (F.trunc η) s (w' k) u) =
            ((F.trunc η).pic u).cutIntegral w k
              (if F.up p then F.hi p u - η else F.lo p u + η) := by
          rw [hw'k, hev'.eq_of_nhds]
          exact cutIntegral_congr _ k hrest _
        have hterm : endTerm F η u ℓ s k w =
            ((wordSign F.up w : ℤ) : ℂ) * ℓ (ReducedSpace.of ℂ (wordDiagram F.up w)) *
              ((F.trunc η).endCoeff (e, g)
                  (fun x => if F.up p then F.hi p x - η else F.lo p x + η) u *
                ((F.trunc η).pic u).cutIntegral w k
                  (if F.up p then F.hi p u - η else F.lo p u + η)) := by
          unfold endTerm
          rw [if_pos ⟨hw, hc⟩, hE, hJw]
        have hterm' : endTerm F η u ℓ s k w' =
            ((wordSign F.up w' : ℤ) : ℂ) * ℓ (ReducedSpace.of ℂ (wordDiagram F.up w')) *
              ((F.trunc η).endCoeff (e', g)
                  (fun x => if F.up p then F.hi p x - η else F.lo p x + η) u *
                ((F.trunc η).pic u).cutIntegral w k
                  (if F.up p then F.hi p u - η else F.lo p u + η)) := by
          have hc'' : (F.trunc η).pairLo (w' k) u < (F.trunc η).pairHi (w' k) u := by
            rw [hw'k]
            exact hc'
          unfold endTerm
          rw [if_pos ⟨hw'inc, hc''⟩, hE', hJw']
        have hJ0 : ∀ i, (if F.up p then i < k else k < i) →
            ((w i).1 = p ∨ (w i).2 = p ∨ (w i).1 = finRotate F.c p ∨
              (w i).2 = finRotate F.c p) →
            ((F.trunc η).pic u).cutIntegral w k
              (if F.up p then F.hi p u - η else F.lo p u + η) = 0 :=
          fun i hi ht => cutIntegral_tip_eq_zero h hu η w k p i hi ht
        have hside : ∀ i, (if F.up p then i < k else k < i) → i ≠ k := by
          intro i hi hik
          rw [hik] at hi
          cases hp : F.up p <;> simp [hp] at hi
        have hco := hcoef p g ho.1 ho.2.1
          (alive_tipLevel hη hup ho ((pairLo_lt_pairHi_iff h hu hsmall hup he ho hq').1 hc))
        rw [hterm, hterm']
        rcases hee' with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h1] at hq'
          rw [h2] at hmem
          rw [h1, h2]
          have hn := norm_pair_le ℓ F.up w w' p g k (h.up_succ p) ho.1 ho.2.1 hq'
            (hw'k ▸ hmem) hrest (fun i => ne_of_lt (hw i)) _ hJ0
            ((F.trunc η).endCoeff (p, g)
              (fun x => if F.up p then F.hi p x - η else F.lo p x + η) u)
            ((F.trunc η).endCoeff (finRotate F.c p, g)
              (fun x => if F.up p then F.hi p x - η else F.lo p x + η) u)
          exact hn.trans (mul_le_mul (hL w) (mul_le_mul hco (hcut w _) (norm_nonneg _) hC₁)
            (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hL0)
        · rw [h1] at hq'
          rw [h2] at hmem
          rw [h1, h2, add_comm]
          have hn := norm_pair_le ℓ F.up w' w p g k (h.up_succ p) ho.1 ho.2.1
            (hw'k ▸ hmem) hq' (fun i hi => (hrest i hi).symm)
            (fun i => ne_of_lt (hw'inc i)) _
            (fun i hi ht => hJ0 i hi (by rw [← hrest i (hside i hi)]; exact ht))
            ((F.trunc η).endCoeff (p, g)
              (fun x => if F.up p then F.hi p x - η else F.lo p x + η) u)
            ((F.trunc η).endCoeff (finRotate F.c p, g)
              (fun x => if F.up p then F.hi p x - η else F.lo p x + η) u)
          exact hn.trans (mul_le_mul (hL w') (mul_le_mul hco (hcut w _) (norm_nonneg _) hC₁)
            (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hL0)
    · rw [partner_of_neg F η u s (fun h0 => hc h0.2), Function.update_eq_self]
      have h0 : endTerm F η u ℓ s k w = 0 := by
        unfold endTerm
        rw [if_neg (fun h0 => hc h0.2)]
      rw [h0, add_zero, norm_zero]
      exact hnn
  · have h0 : endTerm F η u ℓ s k w = 0 := by
      unfold endTerm
      rw [if_neg (fun h0 => hw h0.1)]
    have h0' : endTerm F η u ℓ s k (Function.update w k (partner F η u s (w k))) = 0 := by
      obtain ⟨j, hj⟩ := not_forall.1 hw
      by_cases hjk : j = k
      · rw [hjk] at hj
        rw [partner_of_neg F η u s (fun h1 => hj h1.1), Function.update_eq_self]
        exact h0
      · unfold endTerm
        rw [if_neg]
        intro h1
        have h2 := h1.1 j
        rw [Function.update_of_ne hjk] at h2
        exact hj h2
    rw [h0, h0', add_zero, norm_zero]
    exact hnn

/-- The sum over all words of their terms at the letter `k` and the end of kind `s`: the words
are matched in pairs of partners, whose terms almost cancel. -/
private theorem norm_sum_endTerm_le (hΛ : IsOpen Λ) (h : F.IsMorseLikeOn Λ) {u : ℝ}
    (hu : u ∈ Λ) (hst : F.IsStrictAt u) {η : ℝ} (hη : 0 < η)
    (hsmall : ∀ e' : Fin F.c, 2 * η < F.hi e' u - F.lo e' u) (ℓ : ReducedSpace ℂ 1 →ₗ[ℂ] ℂ)
    {m : ℕ} (s : Bool) (k : Fin m) {C₁ B₂ L : ℝ} (hC₁ : 0 ≤ C₁)
    (hcoef : ∀ e g : Fin F.c, g ≠ e → g ≠ finRotate F.c e →
      (F.pic u).Alive g ((F.pic u).tipLevel e) →
      ‖(F.trunc η).endCoeff (e, g) (fun x => if F.up e then F.hi e x - η else F.lo e x + η) u -
          (F.trunc η).endCoeff (finRotate F.c e, g)
            (fun x => if F.up e then F.hi e x - η else F.lo e x + η) u‖ ≤ C₁)
    (hcut : ∀ (v : Fin m → Fin F.c × Fin F.c) (x : ℝ),
      ‖((F.trunc η).pic u).cutIntegral v k x‖ ≤ B₂)
    (hL : ∀ v : Fin m → Fin F.c × Fin F.c,
      ‖ℓ (ReducedSpace.of ℂ (wordDiagram F.up v))‖ ≤ L) :
    ‖∑ w : Fin m → Fin F.c × Fin F.c, endTerm F η u ℓ s k w‖ ≤
      (Fintype.card (Fin m → Fin F.c × Fin F.c) : ℝ) * (L * (C₁ * B₂)) := by
  have hinv : Function.Involutive
      fun w : Fin m → Fin F.c × Fin F.c => Function.update w k (partner F η u s (w k)) := by
    intro w
    show Function.update (Function.update w k (partner F η u s (w k))) k
      (partner F η u s (Function.update w k (partner F η u s (w k)) k)) = w
    rw [Function.update_self, partner_partner h hu hst hsmall s, Function.update_idem,
      Function.update_eq_self]
  have hsum : ∑ w : Fin m → Fin F.c × Fin F.c,
        endTerm F η u ℓ s k (Function.update w k (partner F η u s (w k))) =
      ∑ w : Fin m → Fin F.c × Fin F.c, endTerm F η u ℓ s k w :=
    Equiv.sum_comp (hinv.toPerm _) (endTerm F η u ℓ s k)
  have h2 : (2 : ℂ) * ∑ w : Fin m → Fin F.c × Fin F.c, endTerm F η u ℓ s k w =
      ∑ w : Fin m → Fin F.c × Fin F.c, (endTerm F η u ℓ s k w +
        endTerm F η u ℓ s k (Function.update w k (partner F η u s (w k)))) := by
    rw [Finset.sum_add_distrib, hsum, two_mul]
  have h3 : ‖(2 : ℂ) * ∑ w : Fin m → Fin F.c × Fin F.c, endTerm F η u ℓ s k w‖ ≤
      (Fintype.card (Fin m → Fin F.c × Fin F.c) : ℝ) * (L * (C₁ * B₂)) := by
    rw [h2]
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ _ fun w _ =>
      norm_endTerm_add_le hΛ h hu hst hη hsmall ℓ s k w hC₁ hcoef hcut hL).trans ?_
    rw [Finset.card_univ, nsmul_eq_mul]
  rw [norm_mul, Complex.norm_ofNat] at h3
  have h4 := norm_nonneg (∑ w : Fin m → Fin F.c × Fin F.c, endTerm F η u ℓ s k w)
  linarith

/-- The value of a linear functional on the boundary terms of the variation in the time of the
cut-off family, as a sum over the letters and the two ends of the terms of all words. -/
private theorem apply_termVariation_trunc (F : PictureFamily) (η u : ℝ)
    (ℓ : ReducedSpace ℂ 1 →ₗ[ℂ] ℂ) (m : ℕ) :
    ℓ ((F.trunc η).termVariation m u) = ((2 * (Real.pi : ℂ) * Complex.I)⁻¹) ^ m *
      ∑ k : Fin m, (∑ w : Fin m → Fin F.c × Fin F.c, endTerm F η u ℓ true k w -
        ∑ w : Fin m → Fin F.c × Fin F.c, endTerm F η u ℓ false k w) := by
  show ℓ (((2 * (Real.pi : ℂ) * Complex.I)⁻¹) ^ m •
    ∑ w : Fin m → Fin F.c × Fin F.c, if ∀ j, (w j).1 < (w j).2 then
      (((wordSign F.up w : ℤ) : ℂ) * (F.trunc η).wordVariation w u) •
        ReducedSpace.of ℂ (wordDiagram F.up w) else 0) = _
  rw [map_smul, smul_eq_mul, map_sum]
  congr 1
  simp_rw [← Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases hw : ∀ j, (w j).1 < (w j).2
  · rw [if_pos hw, map_smul, smul_eq_mul]
    show ((wordSign F.up w : ℤ) : ℂ) * (∑ k : Fin m,
      if (F.trunc η).pairLo (w k) u < (F.trunc η).pairHi (w k) u then
        (F.trunc η).endCoeff (w k) ((F.trunc η).pairHi (w k)) u *
            ((F.trunc η).pic u).cutIntegral w k ((F.trunc η).pairHi (w k) u) -
          (F.trunc η).endCoeff (w k) ((F.trunc η).pairLo (w k)) u *
            ((F.trunc η).pic u).cutIntegral w k ((F.trunc η).pairLo (w k) u)
      else 0) * ℓ (ReducedSpace.of ℂ (wordDiagram F.up w)) = _
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hc : (F.trunc η).pairLo (w k) u < (F.trunc η).pairHi (w k) u
    · unfold endTerm
      rw [if_pos hc, if_pos ⟨hw, hc⟩, if_pos ⟨hw, hc⟩]
      show _ = ((wordSign F.up w : ℤ) : ℂ) * ℓ (ReducedSpace.of ℂ (wordDiagram F.up w)) *
          ((F.trunc η).endCoeff (w k) ((F.trunc η).pairHi (w k)) u *
            ((F.trunc η).pic u).cutIntegral w k ((F.trunc η).pairHi (w k) u)) -
        ((wordSign F.up w : ℤ) : ℂ) * ℓ (ReducedSpace.of ℂ (wordDiagram F.up w)) *
          ((F.trunc η).endCoeff (w k) ((F.trunc η).pairLo (w k)) u *
            ((F.trunc η).pic u).cutIntegral w k ((F.trunc η).pairLo (w k) u))
      ring
    · unfold endTerm
      rw [if_neg hc, if_neg (fun h0 => hc h0.2), if_neg (fun h0 => hc h0.2), mul_zero,
        zero_mul, sub_zero]
  · rw [if_neg hw, map_zero]
    symm
    refine Finset.sum_eq_zero fun k _ => ?_
    unfold endTerm
    rw [if_neg (fun h0 => hw h0.1), if_neg (fun h0 => hw h0.1), sub_zero]

end Family

/-- **The boundary terms of the variation in the time cancel in pairs.**  Let the critical
levels of a family of pictures of Morse knots be pairwise different at the times of a compact
interval.  Then the boundary terms of the derivative in the time of the part of degree `m` of
the integral of the family cut off at the size `η` are, under any linear functional, at most a
multiple of `η ^ (1/4)`, uniformly over the interval and for all small `η`. -/
theorem PictureFamily.IsMorseLikeOn.exists_norm_termVariation_trunc_le {F : PictureFamily}
    {Λ : Set ℝ} (hΛ : IsOpen Λ) (h : F.IsMorseLikeOn Λ) {a b : ℝ} (hab : a ≤ b)
    (hΛab : Icc a b ⊆ Λ) (hs : ∀ u ∈ Icc a b, F.IsStrictAt u) (m : ℕ)
    (ℓ : ReducedSpace ℂ 1 →ₗ[ℂ] ℂ) :
    ∃ C η₀ : ℝ, 0 < η₀ ∧ ∀ η ∈ Ioo 0 η₀, ∀ u ∈ Icc a b,
      ‖ℓ ((F.trunc η).termVariation m u)‖ ≤ C * η ^ (1 / 4 : ℝ) := by
  obtain ⟨C₁, η₁, hη₁, hcoef⟩ := h.exists_endCoeff_sub_le hΛ hab hΛab hs
  obtain ⟨C₂, η₂, hC₂, hη₂, hlog⟩ := h.exists_log_bound hΛ hΛab
  obtain ⟨f, δ, hδ, hf, -, -⟩ := h.tips
  obtain ⟨C₃, hC₃, hpow⟩ := exists_sqrt_mul_log_pow_le (m - 1)
  have hL0 : 0 ≤ ∑ v : Fin m → Fin F.c × Fin F.c,
      ‖ℓ (ReducedSpace.of ℂ (wordDiagram F.up v))‖ :=
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hL : ∀ v : Fin m → Fin F.c × Fin F.c, ‖ℓ (ReducedSpace.of ℂ (wordDiagram F.up v))‖ ≤
      ∑ v : Fin m → Fin F.c × Fin F.c, ‖ℓ (ReducedSpace.of ℂ (wordDiagram F.up v))‖ :=
    fun v => Finset.single_le_sum
      (f := fun v : Fin m → Fin F.c × Fin F.c => ‖ℓ (ReducedSpace.of ℂ (wordDiagram F.up v))‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ v)
  generalize (∑ v : Fin m → Fin F.c × Fin F.c,
    ‖ℓ (ReducedSpace.of ℂ (wordDiagram F.up v))‖) = L at hL0 hL
  have hC₁ : 0 ≤ max C₁ 0 := le_max_right _ _
  refine ⟨‖((2 * (Real.pi : ℂ) * Complex.I)⁻¹) ^ m‖ * ((m : ℝ) *
      (2 * ((Fintype.card (Fin m → Fin F.c × Fin F.c) : ℝ) *
        (L * (max C₁ 0 * (C₂ ^ (m - 1) * C₃)))))),
    min (min η₁ η₂) (min (δ ^ 2 / 2) 1),
    lt_min (lt_min hη₁ hη₂) (lt_min (by positivity) one_pos), fun η hη u hu => ?_⟩
  have hη0 : 0 < η := hη.1
  have hη1 : η < η₁ := lt_of_lt_of_le hη.2 ((min_le_left _ _).trans (min_le_left _ _))
  have hη2 : η < η₂ := lt_of_lt_of_le hη.2 ((min_le_left _ _).trans (min_le_right _ _))
  have hη3 : η < δ ^ 2 / 2 := lt_of_lt_of_le hη.2 ((min_le_right _ _).trans (min_le_left _ _))
  have hη4 : η < 1 := lt_of_lt_of_le hη.2 ((min_le_right _ _).trans (min_le_right _ _))
  have huΛ : u ∈ Λ := hΛab hu
  have hsmall : ∀ e' : Fin F.c, 2 * η < F.hi e' u - F.lo e' u := fun e' => by
    have h1 := ((hf e').2 u huΛ).2.1
    linarith
  have hLg : 0 ≤ 1 + |Real.log η| := by positivity
  have hcoef' : ∀ e g : Fin F.c, g ≠ e → g ≠ finRotate F.c e →
      (F.pic u).Alive g ((F.pic u).tipLevel e) →
      ‖(F.trunc η).endCoeff (e, g) (fun x => if F.up e then F.hi e x - η else F.lo e x + η) u -
          (F.trunc η).endCoeff (finRotate F.c e, g)
            (fun x => if F.up e then F.hi e x - η else F.lo e x + η) u‖ ≤
        max C₁ 0 * Real.sqrt η :=
    fun e g h1 h2 h3 => (hcoef η ⟨hη0, hη1⟩ u hu e g h1 h2 h3).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))
  have hcut : ∀ (k : Fin m) (v : Fin m → Fin F.c × Fin F.c) (x : ℝ),
      ‖((F.trunc η).pic u).cutIntegral v k x‖ ≤ (C₂ * (1 + |Real.log η|)) ^ (m - 1) := by
    intro k v x
    have h1 := (hlog u hu η ⟨hη0, hη2⟩ k (wordBefore v k) x).2.1
    have h2 := (hlog u hu η ⟨hη0, hη2⟩ (m - (k + 1)) (wordAfter v k) x).2.2
    have h3 : (k : ℕ) + (m - (k + 1)) = m - 1 := by
      have := k.2
      omega
    unfold Picture.cutIntegral
    rw [norm_mul, ← h3, pow_add]
    exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
  have hsum : ∀ (s : Bool) (k : Fin m),
      ‖∑ w : Fin m → Fin F.c × Fin F.c, endTerm F η u ℓ s k w‖ ≤
        (Fintype.card (Fin m → Fin F.c × Fin F.c) : ℝ) *
          (L * (max C₁ 0 * Real.sqrt η * (C₂ * (1 + |Real.log η|)) ^ (m - 1))) :=
    fun s k => norm_sum_endTerm_le hΛ h huΛ (hs u hu) hη0 hsmall ℓ s k
      (mul_nonneg hC₁ (Real.sqrt_nonneg _)) hcoef' (hcut k) hL
  have hk : ‖∑ k : Fin m, (∑ w : Fin m → Fin F.c × Fin F.c, endTerm F η u ℓ true k w -
        ∑ w : Fin m → Fin F.c × Fin F.c, endTerm F η u ℓ false k w)‖ ≤
      (m : ℝ) * (2 * ((Fintype.card (Fin m → Fin F.c × Fin F.c) : ℝ) *
        (L * (max C₁ 0 * Real.sqrt η * (C₂ * (1 + |Real.log η|)) ^ (m - 1))))) := by
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ _ fun k _ =>
      (norm_sub_le _ _).trans (add_le_add (hsum true k) (hsum false k))).trans ?_
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, two_mul]
  have hfin := hpow η ⟨hη0, hη4⟩
  have hN : (0 : ℝ) ≤ (Fintype.card (Fin m → Fin F.c × Fin F.c) : ℝ) := Nat.cast_nonneg _
  rw [apply_termVariation_trunc, norm_mul]
  calc ‖((2 * (Real.pi : ℂ) * Complex.I)⁻¹) ^ m‖ *
        ‖∑ k : Fin m, (∑ w : Fin m → Fin F.c × Fin F.c, endTerm F η u ℓ true k w -
          ∑ w : Fin m → Fin F.c × Fin F.c, endTerm F η u ℓ false k w)‖
      ≤ ‖((2 * (Real.pi : ℂ) * Complex.I)⁻¹) ^ m‖ *
          ((m : ℝ) * (2 * ((Fintype.card (Fin m → Fin F.c × Fin F.c) : ℝ) *
            (L * (max C₁ 0 * Real.sqrt η * (C₂ * (1 + |Real.log η|)) ^ (m - 1)))))) :=
        mul_le_mul_of_nonneg_left hk (norm_nonneg _)
    _ = ‖((2 * (Real.pi : ℂ) * Complex.I)⁻¹) ^ m‖ *
          ((m : ℝ) * (2 * ((Fintype.card (Fin m → Fin F.c × Fin F.c) : ℝ) *
            (L * (max C₁ 0 * C₂ ^ (m - 1)))))) *
          (Real.sqrt η * (1 + |Real.log η|) ^ (m - 1)) := by
        rw [mul_pow]
        ring
    _ ≤ ‖((2 * (Real.pi : ℂ) * Complex.I)⁻¹) ^ m‖ *
          ((m : ℝ) * (2 * ((Fintype.card (Fin m → Fin F.c × Fin F.c) : ℝ) *
            (L * (max C₁ 0 * C₂ ^ (m - 1)))))) * (C₃ * η ^ (1 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left hfin (by positivity)
    _ = ‖((2 * (Real.pi : ℂ) * Complex.I)⁻¹) ^ m‖ * ((m : ℝ) *
          (2 * ((Fintype.card (Fin m → Fin F.c × Fin F.c) : ℝ) *
            (L * (max C₁ 0 * (C₂ ^ (m - 1) * C₃)))))) * η ^ (1 / 4 : ℝ) := by
        ring

end Invariance

end Kontsevich

end
