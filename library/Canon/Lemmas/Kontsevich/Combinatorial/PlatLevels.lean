/-
The positions of the edges of the picture of a word datum at each height.
-/
import Canon.Lemmas.Analysis.SmoothTransition
import Canon.Lemmas.Kontsevich.Plat.WordPathLetter
import Canon.Lemmas.Kontsevich.Plat.WordDatum

/-!
# The levels of the picture of a plat word

The picture of the datum of a word on real places is read height by height.  Above the height `1`
and below the height `-1` the edges are the legs of the caps and cups, at real points in the
order of their places.  In the window of a letter they are at the base points except for the two
strands of the letter, whose real parts agree only half way through the window, where the strand
that comes from the left passes below or above the other one.

## Main statements

* `Kontsevich.Plat.legPos_re_lt`: the order of the legs.
* `Kontsevich.Plat.wordDatum_pos_of_one_le`, `Kontsevich.Plat.wordDatum_pos_of_le_neg_one`,
  `Kontsevich.Plat.wordDatum_pos_of_abs_le`, `Kontsevich.Plat.wordDatum_pos_letter`: the
  positions of the edges.
* `Kontsevich.Plat.letterMove_re_injective`: before and after the middle of a letter the real
  parts differ.
* `Kontsevich.Plat.hasDerivAt_letterMove_half`: the velocities in the middle of a letter.
-/

open Set Filter Topology Braid StrandChord.Plat

noncomputable section

namespace Kontsevich

namespace Plat

variable {n : ℕ}

/-! ### Legs over real places -/

/-- The real part of a leg over real places. -/
theorem legPos_re (x : Fin (2 * n) → ℝ) (p : Fin (2 * n)) (s : ℝ) :
    (legPos (fun j => (x j : ℂ)) p s).re =
      (1 + capProfile s) / 2 * x p + (1 - capProfile s) / 2 * x (partner p) := by
  rw [legPos_ofReal, Complex.ofReal_re]

/-- A leg over real places is at a real point. -/
theorem legPos_im (x : Fin (2 * n) → ℝ) (p : Fin (2 * n)) (s : ℝ) :
    (legPos (fun j => (x j : ℂ)) p s).im = 0 := by
  rw [legPos_ofReal, Complex.ofReal_im]

/-- Over increasing real places a leg of an earlier pair is to the left of a leg of a later
one. -/
theorem legPos_re_lt_of_slot_lt {x : Fin (2 * n) → ℝ} (hx : StrictMono x) {p q : Fin (2 * n)}
    (hpq : slot p < slot q) (a b : ℝ) :
    (legPos (fun j => (x j : ℂ)) p a).re < (legPos (fun j => (x j : ℂ)) q b).re := by
  have hlt : (p : ℕ) / 2 < (q : ℕ) / 2 := hpq
  have hpartner : ∀ u : Fin (2 * n), ((partner u : Fin (2 * n)) : ℕ) / 2 = (u : ℕ) / 2 := by
    intro u
    simp only [partner]
    split_ifs <;> simp only [val_odd, val_even, val_slot] <;> omega
  have h1 : x p < x q := hx (Fin.lt_def.2 (by omega))
  have h2 : x p < x (partner q) := hx (Fin.lt_def.2 (by have := hpartner q; omega))
  have h3 : x (partner p) < x q := hx (Fin.lt_def.2 (by have := hpartner p; omega))
  have h4 : x (partner p) < x (partner q) :=
    hx (Fin.lt_def.2 (by have := hpartner p; have := hpartner q; omega))
  rw [legPos_re, legPos_re]
  have ha0 := capProfile_nonneg a
  have ha1 := capProfile_le_one a
  have hb0 := capProfile_nonneg b
  have hb1 := capProfile_le_one b
  calc (1 + capProfile a) / 2 * x p + (1 - capProfile a) / 2 * x (partner p)
      ≤ max (x p) (x (partner p)) := by
        nlinarith [le_max_left (x p) (x (partner p)), le_max_right (x p) (x (partner p))]
    _ < min (x q) (x (partner q)) := max_lt (lt_min h1 h2) (lt_min h3 h4)
    _ ≤ (1 + capProfile b) / 2 * x q + (1 - capProfile b) / 2 * x (partner q) := by
        nlinarith [min_le_left (x q) (x (partner q)), min_le_right (x q) (x (partner q))]

/-- Over increasing real places the legs are in the order of their places: of two places the leg
over the earlier one is to the left, provided that two legs of one pair are taken at the same
positive distance from their tip. -/
theorem legPos_re_lt {x : Fin (2 * n) → ℝ} (hx : StrictMono x) {p q : Fin (2 * n)} (hpq : p < q)
    {a b : ℝ} (hsame : slot p = slot q → a = b ∧ 0 < a) :
    (legPos (fun j => (x j : ℂ)) p a).re < (legPos (fun j => (x j : ℂ)) q b).re := by
  have hle : slot p ≤ slot q := Nat.div_le_div_right (Fin.le_def.1 hpq.le)
  rcases hle.lt_or_eq with h | h
  · exact legPos_re_lt_of_slot_lt hx h a b
  · obtain ⟨rfl, ha⟩ := hsame h
    have hdiv : (p : ℕ) / 2 = (q : ℕ) / 2 := congrArg Fin.val h
    have hlt : (p : ℕ) < q := hpq
    have hp : p = StrandChord.Plat.even (slot p) := (even_slot (by omega)).symm
    have hq : q = StrandChord.Plat.odd (slot p) := by
      rw [h]
      exact (odd_slot (by omega)).symm
    have hxlt := hx hpq
    rw [hp, hq] at hxlt
    have hP := capProfile_pos ha
    rw [legPos_re, legPos_re, hp, hq, partner_even, partner_odd]
    nlinarith

/-- The tip over a pair is the middle of its places. -/
theorem legPos_re_zero (x : Fin (2 * n) → ℝ) (p : Fin (2 * n)) :
    (legPos (fun j => (x j : ℂ)) p 0).re = (x p + x (partner p)) / 2 := by
  rw [legPos_re, capProfile_zero]
  ring

/-! ### The positions of the edges of a word datum -/

variable (x : Fin (2 * n) → ℝ) (δ : Fin (2 * n - 1) → ℝ) (W : List (Fin (2 * n - 1) × Bool))

/-- Above the height `1` an edge is a leg of its cap. -/
theorem wordDatum_pos_of_one_le (e : Fin (2 * n)) {t : ℝ} (ht : 1 ≤ t) :
    (wordDatum x δ W).pos e t =
      legPos (fun j => (x j : ℂ)) ((wordDatum x δ W).τ e)
        (2 + ((slot ((wordDatum x δ W).τ e) : Fin n) : ℕ) - t) := by
  have h1 : capProfile (t + (wordDatum x δ W).H (slot e)) = 1 := capProfile_of_one_le <| by
    show (1 : ℝ) ≤ t + (2 + ((slot e : Fin n) : ℕ))
    linarith [Nat.cast_nonneg (α := ℝ) ((slot e : Fin n) : ℕ)]
  rw [Datum.pos, h1]
  show wordPath x δ W e t + _ + _ = _
  rw [wordPath_of_one_le x δ W e ht, legPos]
  simp only [wordDatum]
  push_cast
  ring

/-- Below the height `-1` an edge is a leg of its cup. -/
theorem wordDatum_pos_of_le_neg_one (e : Fin (2 * n)) {t : ℝ} (ht : t ≤ -1) :
    (wordDatum x δ W).pos e t =
      legPos (fun j => (x j : ℂ)) e (t + (2 + ((slot e : Fin n) : ℕ))) := by
  have h1 : capProfile ((wordDatum x δ W).H (slot ((wordDatum x δ W).τ e)) - t) = 1 :=
    capProfile_of_one_le <| by
      show (1 : ℝ) ≤ 2 + ((slot ((wordDatum x δ W).τ e) : Fin n) : ℕ) - t
      linarith [Nat.cast_nonneg (α := ℝ) ((slot ((wordDatum x δ W).τ e) : Fin n) : ℕ)]
  rw [Datum.pos, h1]
  show wordPath x δ W e t + _ + _ = _
  rw [wordPath_of_le_neg_one x δ W e ht, legPos]
  simp only [wordDatum]
  push_cast
  ring

/-- Between the heights `-1` and `1` an edge follows the path of the word. -/
theorem wordDatum_pos_of_abs_le (e : Fin (2 * n)) {t : ℝ} (ht : |t| ≤ 1) :
    (wordDatum x δ W).pos e t = wordPath x δ W e t := by
  obtain ⟨h0, h1⟩ := abs_le.1 ht
  have hc : ∀ s : Fin n, (1 : ℝ) ≤ (wordDatum x δ W).H s + t ∧
      (1 : ℝ) ≤ (wordDatum x δ W).H s - t := fun s => by
    have := Nat.cast_nonneg (α := ℝ) (s : ℕ)
    constructor
    · show (1 : ℝ) ≤ 2 + (s : ℕ) + t
      linarith
    · show (1 : ℝ) ≤ 2 + (s : ℕ) - t
      linarith
  rw [Datum.pos, add_comm t, capProfile_of_one_le (hc _).1, capProfile_of_one_le (hc _).2]
  simp [wordDatum]

/-- The window of a letter lies between the heights `-1` and `1`. -/
theorem abs_le_one_of_letterDepth {ℓ i : ℕ} (hi : i < ℓ) {t : ℝ} (h0 : 0 ≤ letterDepth ℓ i t)
    (h1 : letterDepth ℓ i t ≤ 1) : |t| ≤ 1 := by
  unfold letterDepth at h0 h1
  have hi' : (i : ℝ) + 1 ≤ ℓ := by exact_mod_cast hi
  have hℓ : (0 : ℝ) < ℓ := by linarith [Nat.cast_nonneg (α := ℝ) i]
  rw [abs_le]
  constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) i]

/-- In the window of a letter the edge that is at the place `q` below the letter follows the move
of the letter. -/
theorem wordDatum_pos_letter {i : ℕ} (hi : i < W.length) (q : Fin (2 * n)) {t : ℝ}
    (h0 : 0 ≤ letterDepth W.length i t) (h1 : letterDepth W.length i t ≤ 1) :
    (wordDatum x δ W).pos (strandPerm (W.drop (i + 1)) q) t =
      letterMove x δ W[i] (BraidGroup.adjSwap (2 * n) W[i].1 q)
        (letterDepth W.length i t) := by
  rw [wordDatum_pos_of_abs_le x δ W _ (abs_le_one_of_letterDepth hi h0 h1),
    wordPath_eq_letterMove x δ W hi q h0 h1]

/-- A height strictly between `-1` and `1` lies in the window of a letter. -/
theorem exists_letterDepth_mem {ℓ : ℕ} (hℓ : 0 < ℓ) {t : ℝ} (ht : |t| < 1) :
    ∃ i < ℓ, 0 ≤ letterDepth ℓ i t ∧ letterDepth ℓ i t ≤ 1 := by
  obtain ⟨h0, h1⟩ := abs_lt.1 ht
  have hℓ' : (0 : ℝ) < ℓ := by exact_mod_cast hℓ
  have hd0 : 0 ≤ (1 - t) * ℓ / 2 := by nlinarith
  have hd1 : (1 - t) * ℓ / 2 < ℓ := by nlinarith
  refine ⟨⌊(1 - t) * ℓ / 2⌋₊, (Nat.floor_lt hd0).2 hd1, ?_, ?_⟩
  · exact sub_nonneg.2 (Nat.floor_le hd0)
  · unfold letterDepth
    linarith [Nat.lt_floor_add_one ((1 - t) * (ℓ : ℝ) / 2)]

/-! ### The real parts during a letter -/

variable {x δ}

/-- A point that stands during a letter is strictly outside the two places of the letter. -/
theorem IsAdmissible.lt_or_lt_of_other (h : IsAdmissible x δ) (a : Fin (2 * n - 1) × Bool)
    {k : Fin (2 * n)} (hk : k.val ≠ a.1.val) (hk' : k.val ≠ a.1.val + 1) :
    x k < x ⟨a.1.val, by omega⟩ ∨ x ⟨a.1.val + 1, by omega⟩ < x k := by
  rcases Nat.lt_or_gt_of_ne hk with h3 | h3
  · exact Or.inl (h.strictMono (Fin.lt_def.2 h3))
  · exact Or.inr (h.strictMono (Fin.lt_def.2 (by show a.1.val + 1 < k.val; omega)))

/-- The cosine of a fraction of the angle of a half turn, below its middle. -/
theorem cos_turnAngle_pos (b : Bool) {s : ℝ} (hs : s < 1 / 2) :
    0 < Real.cos (turnAngle b s) := by
  have h0 := Real.smoothTransition.nonneg s
  have h1 := Real.smoothTransition_lt_half hs
  have hpi := Real.pi_pos
  have key : 0 < Real.cos (Real.pi * Real.smoothTransition s) :=
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith, by nlinarith⟩
  cases b
  · simpa [turnAngle] using key
  · simpa [turnAngle, Real.cos_neg] using key

/-- The cosine of a fraction of the angle of a half turn, above its middle. -/
theorem cos_turnAngle_neg (b : Bool) {s : ℝ} (hs : 1 / 2 < s) :
    Real.cos (turnAngle b s) < 0 := by
  have h0 := Real.smoothTransition.le_one s
  have h1 := Real.half_lt_smoothTransition hs
  have hpi := Real.pi_pos
  have key : Real.cos (Real.pi * Real.smoothTransition s) < 0 :=
    Real.cos_neg_of_pi_div_two_lt_of_lt (by nlinarith) (by nlinarith)
  cases b
  · simpa [turnAngle] using key
  · simpa [turnAngle, Real.cos_neg] using key

/-- Outside the middle of a letter the two moving points have different real parts. -/
theorem IsAdmissible.letterMove_left_re_ne_right (h : IsAdmissible x δ)
    (a : Fin (2 * n - 1) × Bool)
    {k k' : Fin (2 * n)} (hk : k.val = a.1.val) (hk' : k'.val = a.1.val + 1) {s : ℝ}
    (hs : s ≠ 1 / 2) : (letterMove x δ a k s).re ≠ (letterMove x δ a k' s).re := by
  intro heq
  have hsub : (letterMove x δ a k s - letterMove x δ a k' s).re = 0 := by
    rw [Complex.sub_re, heq, sub_self]
  rw [letterMove_left_sub_right x δ a hk hk'] at hsub
  simp only [Complex.sub_re, Complex.neg_re, Complex.mul_re, Complex.one_re, Complex.ofReal_re,
    Complex.sub_im, Complex.one_im, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
    Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, sub_zero, mul_zero, zero_mul,
    add_zero, sub_self] at hsub
  have hg := h.slide_pos a.1
  have hδ := h.pos a.1
  rcases lt_or_gt_of_ne hs with hs | hs
  · have hT : Real.smoothTransition (3 * s - 2) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by linarith)
    have hT1 := Real.smoothTransition.le_one (3 * s)
    have hc := cos_turnAngle_pos a.2 (show 3 * s - 1 < 1 / 2 by linarith)
    rw [hT] at hsub
    nlinarith
  · have hT : Real.smoothTransition (3 * s) = 1 :=
      Real.smoothTransition.one_of_one_le (by linarith)
    have hT0 := Real.smoothTransition.nonneg (3 * s - 2)
    have hc := cos_turnAngle_neg a.2 (show 1 / 2 < 3 * s - 1 by linarith)
    rw [hT] at hsub
    nlinarith

/-- **Outside the middle of a letter all points have different real parts.** -/
theorem IsAdmissible.letterMove_re_injective (h : IsAdmissible x δ) (a : Fin (2 * n - 1) × Bool)
    {s : ℝ} (hs : s ≠ 1 / 2) :
    Function.Injective fun k : Fin (2 * n) => (letterMove x δ a k s).re := by
  intro k k' heq
  simp only at heq
  have hsep : ∀ u v : Fin (2 * n), (u.val = a.1.val ∨ u.val = a.1.val + 1) → v.val ≠ a.1.val →
      v.val ≠ a.1.val + 1 → (letterMove x δ a u s).re ≠ (letterMove x δ a v s).re := by
    intro u v hu h1 h2 he
    have hre := h.letterMove_re_mem a hu s
    rw [he, letterMove_other x δ a h1 h2, Complex.ofReal_re] at hre
    rcases h.lt_or_lt_of_other a h1 h2 with h3 | h3
    · exact absurd hre.1 (not_le.2 h3)
    · exact absurd hre.2 (not_le.2 h3)
  by_cases hk : k.val = a.1.val ∨ k.val = a.1.val + 1
  · by_cases hk' : k'.val = a.1.val ∨ k'.val = a.1.val + 1
    · rcases hk with hk | hk <;> rcases hk' with hk' | hk'
      · exact Fin.ext (hk.trans hk'.symm)
      · exact absurd heq (h.letterMove_left_re_ne_right a hk hk' hs)
      · exact absurd heq.symm (h.letterMove_left_re_ne_right a hk' hk hs)
      · exact Fin.ext (hk.trans hk'.symm)
    · push Not at hk'
      exact absurd heq (hsep k k' hk hk'.1 hk'.2)
  · push Not at hk
    by_cases hk' : k'.val = a.1.val ∨ k'.val = a.1.val + 1
    · exact absurd heq.symm (hsep k' k hk' hk.1 hk.2)
    · push Not at hk'
      rw [letterMove_other x δ a hk.1 hk.2, letterMove_other x δ a hk'.1 hk'.2] at heq
      exact h.strictMono.injective (by simpa using heq)

/-- In the middle of a letter the two moving points are over the point `δ p` to the left of the
right place, the one from the left at the imaginary part `δ p` for a generator and `-δ p` for an
inverse one. -/
theorem letterMove_half (a : Fin (2 * n - 1) × Bool) {k : Fin (2 * n)}
    (hk : k.val = a.1.val ∨ k.val = a.1.val + 1) :
    letterMove x δ a k (1 / 2) =
      ⟨x ⟨a.1.val + 1, by omega⟩ - δ a.1,
        (if k.val = a.1.val then 1 else -1) * (bif a.2 then δ a.1 else -δ a.1)⟩ := by
  have hexp : Complex.exp (turnAngle a.2 (3 * (1 / 2) - 1) * Complex.I) =
      bif a.2 then -Complex.I else Complex.I := by
    rw [show 3 * (1 / 2 : ℝ) - 1 = 1 / 2 by norm_num]
    cases a.2
    · rw [turnAngle_false_half, Complex.exp_mul_I]
      simp
    · rw [turnAngle_true_half, Complex.exp_mul_I]
      simp
  rcases hk with hk | hk
  · rw [letterMove_left x δ a hk, hexp, Real.smoothTransition.one_of_one_le (by norm_num),
      slideLength, show k = ⟨a.1.val, by omega⟩ from Fin.ext hk, if_pos rfl]
    cases a.2 <;> apply Complex.ext <;> simp <;> ring
  · rw [letterMove_right x δ a hk, hexp, Real.smoothTransition.zero_of_nonpos (by norm_num),
      show k = ⟨a.1.val + 1, by omega⟩ from Fin.ext hk, if_neg (Nat.succ_ne_self _)]
    cases a.2 <;> apply Complex.ext <;> simp

/-- **The velocities in the middle of a letter.** The point from the left place moves to the
right at the speed `6 π δ p` and the other one to the left at this speed. -/
theorem hasDerivAt_letterMove_half (a : Fin (2 * n - 1) × Bool) {k : Fin (2 * n)}
    (hk : k.val = a.1.val ∨ k.val = a.1.val + 1) :
    HasDerivAt (letterMove x δ a k)
      (((if k.val = a.1.val then 1 else -1) * (6 * Real.pi * δ a.1) : ℝ) : ℂ) (1 / 2) := by
  have hθ : HasDerivAt (fun s : ℝ => turnAngle a.2 (3 * s - 1))
      (bif a.2 then -(6 * Real.pi) else 6 * Real.pi) (1 / 2) := by
    have h3 : HasDerivAt (fun s : ℝ => 3 * s - 1) 3 (1 / 2) := by
      simpa using ((hasDerivAt_id (1 / 2 : ℝ)).const_mul 3).sub_const 1
    have hT : HasDerivAt Real.smoothTransition 2 (3 * (1 / 2) - 1) := by
      rw [show 3 * (1 / 2 : ℝ) - 1 = 1 / 2 by norm_num]
      exact Real.smoothTransition_hasDerivAt_half
    refine ((hT.comp (1 / 2) h3).const_mul (bif a.2 then -Real.pi else Real.pi)).congr_deriv ?_
    cases a.2 <;> simp <;> ring
  have hE := ((hθ.ofReal_comp).mul_const Complex.I).cexp
  have hval : turnAngle a.2 (3 * (1 / 2) - 1) =
      bif a.2 then -(Real.pi / 2) else Real.pi / 2 := by
    rw [show 3 * (1 / 2 : ℝ) - 1 = 1 / 2 by norm_num]
    cases a.2
    · exact turnAngle_false_half
    · exact turnAngle_true_half
  rw [hval] at hE
  rcases hk with hk | hk
  · have hev : letterMove x δ a k =ᶠ[𝓝 (1 / 2)] fun s => (x k : ℂ) +
        (slideLength x δ a.1 : ℂ) +
          (δ a.1 : ℂ) * (1 - Complex.exp (turnAngle a.2 (3 * s - 1) * Complex.I)) := by
      filter_upwards [Ioi_mem_nhds (show (1 / 3 : ℝ) < 1 / 2 by norm_num)] with s hs
      exact letterMove_left_of_third_le x δ a hk hs.le
    refine (((hE.const_sub 1).const_mul (δ a.1 : ℂ)).const_add _).congr_of_eventuallyEq hev
      |>.congr_deriv ?_
    rw [if_pos hk, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    cases a.2 <;> apply Complex.ext <;> simp <;> ring
  · have hev : letterMove x δ a k =ᶠ[𝓝 (1 / 2)] fun s => (x k : ℂ) -
        (δ a.1 : ℂ) * (1 - Complex.exp (turnAngle a.2 (3 * s - 1) * Complex.I)) := by
      filter_upwards [Iio_mem_nhds (show (1 / 2 : ℝ) < 2 / 3 by norm_num)] with s hs
      exact letterMove_right_of_le_two_thirds x δ a hk hs.le
    refine (((hE.const_sub 1).const_mul (δ a.1 : ℂ)).const_sub _).congr_of_eventuallyEq hev
      |>.congr_deriv ?_
    rw [if_neg (by omega), Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    cases a.2 <;> apply Complex.ext <;> simp <;> ring

/-- The middle of the window of the letter number `i` of a word of `ℓ` letters. -/
theorem letterDepth_middle {ℓ : ℕ} (hℓ : 0 < ℓ) (i : ℕ) :
    letterDepth ℓ i (1 - (2 * i + 1) / ℓ) = 1 / 2 := by
  have : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hℓ.ne'
  unfold letterDepth
  field_simp
  ring

/-- The velocity of an edge in the middle of the window of a letter. -/
theorem hasDerivAt_wordDatum_pos_middle {i : ℕ} (hi : i < W.length) {q : Fin (2 * n)}
    (hq : q.val = W[i].1.val ∨ q.val = W[i].1.val + 1) :
    HasDerivAt ((wordDatum x δ W).pos (strandPerm (W.drop (i + 1)) q))
      (((if q.val = W[i].1.val then 1 else -1) *
        (3 * Real.pi * δ W[i].1 * W.length) : ℝ) : ℂ) (1 - (2 * i + 1) / W.length) := by
  set t₀ : ℝ := 1 - (2 * i + 1) / W.length with ht₀
  have hmid : letterDepth W.length i t₀ = 1 / 2 := letterDepth_middle (by omega) i
  have hdepth : HasDerivAt (letterDepth W.length i) (-(W.length : ℝ) / 2) t₀ := by
    refine ((((hasDerivAt_id t₀).const_sub 1).mul_const (W.length : ℝ)).div_const 2
      |>.sub_const (i : ℝ)).congr_deriv ?_
    ring
  have hev : (wordDatum x δ W).pos (strandPerm (W.drop (i + 1)) q) =ᶠ[𝓝 t₀]
      fun t => letterMove x δ W[i] (BraidGroup.adjSwap (2 * n) W[i].1 q)
        (letterDepth W.length i t) := by
    filter_upwards [hdepth.continuousAt.preimage_mem_nhds
      (Icc_mem_nhds (a := (0 : ℝ)) (b := 1) (by rw [hmid]; norm_num)
        (by rw [hmid]; norm_num))] with t ht
    exact wordDatum_pos_letter x δ W hi q ht.1 ht.2
  have hk : (BraidGroup.adjSwap (2 * n) W[i].1 q).val = W[i].1.val ∨
      (BraidGroup.adjSwap (2 * n) W[i].1 q).val = W[i].1.val + 1 := by
    rcases hq with hq | hq
    · exact Or.inr (adjSwap_val_left _ hq)
    · exact Or.inl (adjSwap_val_right _ hq)
  have hm := hasDerivAt_letterMove_half (x := x) (δ := δ) W[i] hk
  rw [← hmid] at hm
  refine ((hm.scomp t₀ hdepth).congr_of_eventuallyEq hev).congr_deriv ?_
  rw [Complex.real_smul, ← Complex.ofReal_mul]
  congr 1
  rcases hq with hq | hq
  · rw [if_pos hq, if_neg (by rw [adjSwap_val_left _ hq]; omega)]
    ring
  · rw [if_pos (adjSwap_val_right W[i].1 hq), if_neg (by omega)]
    ring

end Plat

end Kontsevich

end
