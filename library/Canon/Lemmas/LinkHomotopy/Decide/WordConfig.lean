/-
Polygonal configurations of words in the chord generators.
-/
import Canon.Lemmas.LinkHomotopy.Decide.CircleGenerators
import Canon.Lemmas.LinkHomotopy.Decide.Planar
import Canon.Lemmas.LinkHomotopy.Relation.Algebra

/-!
# Polygonal configurations of words

A letter names a chord generator or its inverse.  Its polygon runs along the chord to a small
square around the other point, around it and back; the polygons of the letters of a word, one
after the other, give a configuration whose class is the value of the word.

## Main definitions and results

* `LinkHomotopy.Letter`, `LinkHomotopy.ValidWord`, `LinkHomotopy.wordValue`.
* `LinkHomotopy.squareVerts`, `LinkHomotopy.wordVerts`.
* `LinkHomotopy.isPlanar_wordVerts`: the class of the configuration of a word.
-/

open Set Function Metric AffineMap
open scoped unitInterval
open DiscStringLink (openDisc centres meridianCurve)
open LinkHomotopy.Plane (straightArc straightArc_apply meridianPath)

noncomputable section

namespace LinkHomotopy

variable {n : ℕ}

/-- A letter: the moving strand, the point it goes around, and `true` for the inverse. -/
abbrev Letter : Type := ℕ × ℕ × Bool

/-- The letters name chord generators of the first `n` strands. -/
def ValidWord (n : ℕ) (w : List Letter) : Prop :=
  ∀ l ∈ w, l.2.1 < l.1 ∧ l.1 < n

/-- A family indexed by `Fin n`, read at natural numbers. -/
def readAt {G : Type*} [One G] (f : Fin n → Fin n → G) (j k : ℕ) : G :=
  if h : j < n ∧ k < n then f ⟨j, h.1⟩ ⟨k, h.2⟩ else 1

/-- The value of a letter in a group. -/
def letterValue {G : Type*} [Group G] (f : Fin n → Fin n → G) (l : Letter) : G :=
  if l.2.2 then (readAt f l.1 l.2.1)⁻¹ else readAt f l.1 l.2.1

/-- The value of a word in a group. -/
def wordValue {G : Type*} [Group G] (f : Fin n → Fin n → G) (w : List Letter) : G :=
  (w.map (letterValue f)).prod

/-- A reading within the bound. -/
theorem readAt_apply {G : Type*} [One G] (f : Fin n → Fin n → G) (j k : Fin n) :
    readAt f j k = f j k := by
  simp [readAt]

variable (p : Fin n ↪ openDisc)

/-- The fineness `Q` separates the points: the squares are small. -/
def IsFine (Q : ℕ) : Prop :=
  10 ≤ Q ∧ ∀ j k l : Fin n, l ≠ k → ‖centres p k - centres p j‖ / Q < ‖centres p l - centres p k‖

/-- The vertices of the polygon of a lasso. -/
def squareVerts (Q : ℕ) (j k : Fin n) (m : ℕ) : ℂ :=
  if m = 0 ∨ 6 ≤ m then centres p j
  else centres p k + ((Q : ℝ)⁻¹ • (centres p j - centres p k)) * Complex.I ^ (m - 1)

/-- The vertices of a letter: the moving strand runs through its polygon. -/
def letterVerts (Q : ℕ) (l : Letter) (i : Fin n) (m : ℕ) : ℂ :=
  if h : l.1 < n ∧ l.2.1 < n then
    if (i : ℕ) = l.1 then squareVerts p Q ⟨l.1, h.1⟩ ⟨l.2.1, h.2⟩ (if l.2.2 then 6 - m else m)
    else centres p i
  else centres p i

/-- The number of levels of the configuration of a word. -/
def wordLength : List Letter → ℕ
  | [] => 1
  | _ :: w => 6 + wordLength w

/-- The vertices of the configuration of a word. -/
def wordVerts (Q : ℕ) : List Letter → Fin n → ℕ → ℂ
  | [] => fun i _ => centres p i
  | l :: w => glueVerts 6 (letterVerts p Q l) (wordVerts Q w)

variable {p} {Q : ℕ} {j k : Fin n}

/-- The number of levels is positive. -/
theorem wordLength_pos : ∀ w : List Letter, 0 < wordLength w
  | [] => Nat.one_pos
  | _ :: w => Nat.add_pos_left (by norm_num) (wordLength w)

/-- The parameter at which the square is reached. -/
def squareTime (Q : ℕ) : I := projIcc 0 1 zero_le_one (1 - (Q : ℝ)⁻¹)

/-- Its value. -/
theorem coe_squareTime (hQ : IsFine p Q) : (squareTime Q : ℝ) = 1 - (Q : ℝ)⁻¹ := by
  have h : (10 : ℝ) ≤ Q := by exact_mod_cast hQ.1
  have : (Q : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  rw [squareTime, projIcc_of_mem _ ⟨by linarith, by have := inv_nonneg.2 (show (0 : ℝ) ≤ Q by linarith); linarith⟩]

/-- The corner at which the square is reached. -/
theorem straightArc_squareTime (hQ : IsFine p Q) (j k : Fin n) :
    straightArc (centres p j) (centres p k) (squareTime Q) =
      centres p k + (Q : ℝ)⁻¹ • (centres p j - centres p k) := by
  rw [straightArc_apply, coe_squareTime hQ, sub_smul, one_smul, ← neg_sub (centres p k), smul_neg]
  abel

/-- The distance of the corner from the point. -/
theorem norm_squareTime_sub (hQ : IsFine p Q) (j k : Fin n) :
    ‖straightArc (centres p j) (centres p k) (squareTime Q) - centres p k‖ =
      ‖centres p k - centres p j‖ / Q := by
  rw [straightArc_squareTime hQ, add_sub_cancel_left, norm_smul, norm_inv, Real.norm_natCast,
    norm_sub_rev, inv_mul_eq_div]

/-- The corner is admissible for the lasso. -/
theorem isLassoAt_squareTime (hp : OnCircle p) (hQ : IsFine p Q) (hjk : j ≠ k) :
    IsLassoAt p j k (squareTime Q) := by
  have h : (10 : ℝ) ≤ Q := by exact_mod_cast hQ.1
  refine ⟨hjk, fun e => ?_, ?_, fun l hl => ?_⟩
  · have := congrArg Subtype.val e
    rw [coe_squareTime hQ] at this
    simp only [Icc.coe_one, sub_eq_self, inv_eq_zero] at this
    linarith
  · rw [norm_squareTime_sub hQ, div_lt_iff₀ (by linarith)]
    have := norm_sub_le (centres p k) (centres p j)
    rw [hp, hp] at this
    linarith
  · rw [norm_squareTime_sub hQ]; exact hQ.2 j k l hl

/-- A point of a quarter of the diamond or the circle, between the two. -/
theorem norm_quarter {u w : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hw : w ∈ Icc (0 : ℝ) 1) :
    ((1 - w) • ((1 - u : ℝ) + (u : ℝ) * Complex.I) + w • (Circle.exp (Real.pi * u / 2) : ℂ)) ≠ 0 ∧
      ‖(1 - w) • ((1 - u : ℝ) + (u : ℝ) * Complex.I) + w • (Circle.exp (Real.pi * u / 2) : ℂ)‖ ≤ 1 := by
  constructor
  · intro e
    have h := congrArg (fun z : ℂ => z.re + z.im) e
    simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul,
      Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
      Complex.I_im, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
      Complex.zero_re, Complex.zero_im] at h
    have hc : 0 ≤ Real.cos (Real.pi * u / 2) :=
      Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos, hu.1], by nlinarith [Real.pi_pos, hu.2]⟩
    have hs : 0 ≤ Real.sin (Real.pi * u / 2) :=
      Real.sin_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos, hu.1], by nlinarith [Real.pi_pos, hu.2]⟩
    have hsum : 1 ≤ Real.cos (Real.pi * u / 2) + Real.sin (Real.pi * u / 2) := by
      nlinarith [Real.sin_sq_add_cos_sq (Real.pi * u / 2), Real.cos_le_one (Real.pi * u / 2),
        Real.sin_le_one (Real.pi * u / 2)]
    nlinarith [mul_le_mul_of_nonneg_left hsum hw.1]
  · refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Circle.norm_coe, Real.norm_of_nonneg (sub_nonneg.2 hw.2),
      Real.norm_of_nonneg hw.1, mul_one]
    have : ‖((1 - u : ℝ) : ℂ) + (u : ℝ) * Complex.I‖ ≤ 1 := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (sub_nonneg.2 hu.2), Real.norm_of_nonneg hu.1]
      linarith
    nlinarith [mul_le_mul_of_nonneg_left this (sub_nonneg.2 hw.2)]

/-- The time of the lasso at a time of the polygon. -/
def lassoTime (t : ℝ) : ℝ := max (min (2 * t) (1 / 4 + t / 2)) (2 * t - 1)

/-- A point of the polygon or the lasso lies in the ball around the point, off the others. -/
theorem mem_otherFree_of_near (hp : OnCircle p) (hQ : IsFine p Q) (hjk : j ≠ k) {v : ℂ} (h0 : v ≠ 0)
    (h1 : ‖v‖ ≤ 1) :
    ‖centres p k + (Q : ℝ)⁻¹ • (centres p j - centres p k) * v‖ < 1 ∧
      centres p k + (Q : ℝ)⁻¹ • (centres p j - centres p k) * v ∈ otherFree p j := by
  have h : (10 : ℝ) ≤ Q := by exact_mod_cast hQ.1
  have hn : ‖(Q : ℝ)⁻¹ • (centres p j - centres p k) * v‖ ≤ ‖centres p k - centres p j‖ / Q := by
    rw [norm_mul, norm_smul, norm_inv, Real.norm_natCast, inv_mul_eq_div, norm_sub_rev]
    exact mul_le_of_le_one_right (by positivity) h1
  have hle : ‖centres p k - centres p j‖ / Q ≤ 1 / 10 := by
    rw [div_le_iff₀ (by linarith)]
    have := norm_sub_le (centres p k) (centres p j)
    rw [hp, hp] at this
    linarith
  have hlt : ‖centres p k + (Q : ℝ)⁻¹ • (centres p j - centres p k) * v‖ < 1 := by
    linarith [norm_add_le (centres p k) ((Q : ℝ)⁻¹ • (centres p j - centres p k) * v), hp k]
  refine ⟨hlt, mem_closedBall_zero_iff.2 hlt.le, ?_⟩
  rintro ⟨l, -, e⟩
  rcases eq_or_ne l k with rfl | hl
  · refine mul_ne_zero (smul_ne_zero ?_ (sub_ne_zero.2 (centres_ne p hjk))) h0
      (add_eq_left.1 e.symm)
    exact inv_ne_zero (by positivity)
  · have := hQ.2 j k l hl
    rw [e, add_sub_cancel_left] at this
    exact this.not_ge hn

/-- **The polygon of a lasso.**  It stays off the other points and has the class of the lasso. -/
theorem exists_squarePath (hp : OnCircle p) (hQ : IsFine p Q) (hjk : j ≠ k) :
    ∃ l : Path (centres p j) (centres p j),
      (∀ t, l t = planarPath 6 (squareVerts p Q j k) t) ∧ (∀ t, ‖l t‖ < 1) ∧
      ∃ hl : ∀ t, l t ∈ otherFree p j, loopConfigClass j l hl = gen p j k := by
  set c := centres p k with hc
  set d := (Q : ℝ)⁻¹ • (centres p j - centres p k) with hd
  let S : Set ℂ := {z | ‖z‖ < 1 ∧ z ∈ otherFree p j}
  have hτ := isLassoAt_squareTime hp hQ hjk
  set a := straightArc (centres p j) c with ha
  set τ := squareTime Q with hτdef
  have haτ : a τ = c + d := straightArc_squareTime hQ j k
  have ha0 : a 0 = centres p j := by simp [ha, straightArc_apply]
  have harc : ∀ s, s ≤ τ → a s ∈ S := fun s hs => by
    have hlt := lt_of_le_of_lt (hp.norm_chord_le j k s) (by norm_num : (1 / 2 : ℝ) < 1)
    refine ⟨hlt, mem_closedBall_zero_iff.2 hlt.le, ?_⟩
    rintro ⟨l, hl, e⟩
    exact hp.chord_ne_of_ne_one hjk (fun e1 => hτ.2.1 (le_antisymm le_top (e1 ▸ hs))) hl e.symm
  have hline : ∀ x : ℝ, x ∈ Icc (0 : ℝ) 1 →
      lineMap (centres p j) (c + d) x = a (projIcc 0 1 zero_le_one (x * τ)) := fun x hx => by
    rw [← haτ, ha, straightArc_apply, straightArc_apply, projIcc_of_mem _
      ⟨mul_nonneg hx.1 τ.2.1, mul_le_one₀ hx.2 τ.2.1 τ.2.2⟩, lineMap_apply_module', add_sub_cancel_left,
      smul_smul, add_comm]
  have hv0 : squareVerts p Q j k 0 = centres p j := if_pos (Or.inl rfl)
  have hvm : ∀ m, 1 ≤ m → m ≤ 5 → squareVerts p Q j k m = c + d * Complex.I ^ (m - 1) := fun m h1 h5 =>
    if_neg (by omega)
  have hv6 : squareVerts p Q j k 6 = centres p j := if_pos (Or.inr le_rfl)
  -- the straight homotopy from the polygon to the lasso at the time of the polygon
  have key : ∀ t : I, ∀ w ∈ Icc (0 : ℝ) 1, (1 - w) • planarPath 6 (squareVerts p Q j k) t +
      w • meridianCurve a c τ (lassoTime t) ∈ S := by
    intro t w hw
    have ht := t.2
    rw [planarPath_apply, Nat.cast_ofNat]
    obtain ⟨m, hm, hm₁, hm₂⟩ := exists_edge (H := 6) (by norm_num) (y := 6 * (t : ℝ))
      (by linarith [ht.1]) (by push_cast; linarith [ht.2])
    rw [polyLine_eq _ hm hm₁ hm₂]
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · push_cast at hm₁ hm₂ ⊢
      rw [hv0, hvm 1 le_rfl (by norm_num), pow_zero, mul_one, sub_zero]
      have e : lassoTime t = 2 * t := by
        rw [lassoTime, min_eq_left (by linarith), max_eq_left (by linarith)]
      rw [e, meridianCurve, if_pos (by linarith), show 3 * (2 * (t : ℝ)) * τ = 6 * t * τ by ring,
        hline _ ⟨by linarith [ht.1], by linarith⟩, ← add_smul, sub_add_cancel, one_smul]
      refine harc _ ?_
      rw [projIcc_of_mem _ ⟨mul_nonneg (by linarith [ht.1]) τ.2.1,
        mul_le_one₀ (by linarith) τ.2.1 τ.2.2⟩, ← Subtype.coe_le_coe]
      exact mul_le_of_le_one_left τ.2.1 (by linarith)
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hm) with rfl | hm5
    · push_cast at hm₁ hm₂ ⊢
      have h4 : (Complex.I : ℂ) ^ (5 - 1) = 1 := by norm_num [Complex.I_sq, pow_succ]
      rw [hv6, hvm 5 (by norm_num) le_rfl, h4, mul_one, ← haτ]
      have e : lassoTime t = 2 * t - 1 := by
        rw [lassoTime, min_eq_right (by linarith), max_eq_right (by linarith)]
      have el : lineMap (a τ) (centres p j) (6 * (t : ℝ) - 5) =
          lineMap (centres p j) (c + d) (6 - 6 * (t : ℝ)) := by
        rw [haτ, ← lineMap_apply_one_sub]; ring_nf
      rw [el, hline _ ⟨by linarith [ht.2], by linarith⟩, e, meridianCurve]
      have hmem : a (projIcc 0 1 zero_le_one ((6 - 6 * (t : ℝ)) * τ)) ∈ S := by
        refine harc _ ?_
        rw [projIcc_of_mem _ ⟨mul_nonneg (by linarith [ht.2]) τ.2.1,
          mul_le_one₀ (by linarith) τ.2.1 τ.2.2⟩, ← Subtype.coe_le_coe]
        exact mul_le_of_le_one_left τ.2.1 (by linarith)
      have e2 : (2 * (t : ℝ) - 1 : ℝ) = 2 / 3 ∨ 2 / 3 < 2 * (t : ℝ) - 1 := (eq_or_lt_of_le (by linarith : (2 / 3 : ℝ) ≤ _)).imp_left Eq.symm
      rcases e2 with e2 | e2
      · have e6 : (6 - 6 * (t : ℝ)) = 1 := by linarith
        rw [if_neg (by linarith), if_pos e2.le, e2, e6, one_mul, projIcc_val] at *
        rw [show (2 * Real.pi * (3 * (2 / 3) - 1) : ℝ) = 2 * Real.pi by ring, Circle.exp_two_pi, Circle.coe_one,
          mul_one, add_sub_cancel, ← add_smul, sub_add_cancel, one_smul]
        exact harc τ le_rfl
      · rw [if_neg (by linarith), if_neg (by linarith),
          show 3 * (1 - (2 * (t : ℝ) - 1)) * τ = (6 - 6 * t) * τ by ring, ← add_smul,
          sub_add_cancel, one_smul]
        exact hmem
    · have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm0
      have hm4 : (m : ℝ) ≤ 4 := by exact_mod_cast Nat.le_of_lt_succ hm5
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      push_cast at hm₁ hm₂ hm1 hm4 ⊢
      rw [hvm _ (by omega) (by omega), hvm _ (by omega) (by omega), Nat.add_sub_cancel,
        Nat.add_sub_cancel, pow_succ]
      set u := 6 * (t : ℝ) - ((m' : ℝ) + 1) with hu
      have hu01 : u ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      have ecirc : meridianCurve a c τ (lassoTime t) =
          c + d * (Complex.I ^ m' * (Circle.exp (Real.pi * u / 2) : ℂ)) := by
        have e : lassoTime t = 1 / 4 + t / 2 := by
          rw [lassoTime, min_eq_right (by linarith), max_eq_left (by linarith)]
        have earg : 2 * Real.pi * (3 * (1 / 4 + (t : ℝ) / 2) - 1) =
            (m' : ℕ) * (Real.pi / 2) + Real.pi * u / 2 := by rw [hu]; ring
        have eI : (Complex.I : ℂ) ^ m' = (Circle.exp ((m' : ℕ) * (Real.pi / 2)) : ℂ) := by
          rw [Circle.coe_exp, Complex.ofReal_mul, Complex.ofReal_natCast, mul_assoc,
            Complex.exp_nat_mul]
          push_cast
          rw [Complex.exp_pi_div_two_mul_I]
        rw [e, meridianCurve]
        split_ifs with h1 h2
        · have hm0' : (m' : ℝ) = 0 := by linarith [(Nat.cast_nonneg m' : (0 : ℝ) ≤ _)]
          have hu0 : u = 0 := by rw [hu]; linarith [(Nat.cast_nonneg m' : (0 : ℝ) ≤ _)]
          have h3 : 3 * (1 / 4 + (t : ℝ) / 2) * τ = τ := by
            rw [show 3 * (1 / 4 + (t : ℝ) / 2) = 1 by linarith, one_mul]
          rw [h3, projIcc_val, haτ, hu0, show m' = 0 from by exact_mod_cast hm0']
          simp
        · rw [haτ, add_sub_cancel_left, eI, ← Circle.coe_mul, ← Circle.exp_add, earg]
        · linarith
      rw [ecirc]
      have hN := norm_quarter hu01 hw
      set v := (1 - w) • (((1 - u : ℝ) : ℂ) + (u : ℝ) * Complex.I) +
        w • (Circle.exp (Real.pi * u / 2) : ℂ) with hv
      have : (1 - w) • lineMap (c + d * Complex.I ^ m') (c + d * (Complex.I ^ m' * Complex.I)) u +
          w • (c + d * (Complex.I ^ m' * (Circle.exp (Real.pi * u / 2) : ℂ))) = c + d * (Complex.I ^ m' * v) := by
        simp only [hv, lineMap_apply_module, Complex.real_smul]
        push_cast
        ring
      rw [this]
      exact mem_otherFree_of_near hp hQ hjk (mul_ne_zero (pow_ne_zero _ Complex.I_ne_zero) hN.1)
        (by rw [norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul]; exact hN.2)
  -- the two loops
  have hpl0 : planarPath 6 (squareVerts p Q j k) 0 = centres p j := by
    rw [planarPath_apply, Icc.coe_zero, mul_zero, polyLine_zero, hv0]
  have hpl1 : planarPath 6 (squareVerts p Q j k) 1 = centres p j := by
    rw [planarPath_apply, Icc.coe_one, mul_one, polyLine_last, hv6]
  have hlt0 : lassoTime 0 = 0 := by norm_num [lassoTime]
  have hlt1 : lassoTime 1 = 1 := by norm_num [lassoTime]
  let T : I → I := fun t => projIcc 0 1 zero_le_one (lassoTime t)
  have hT : ∀ t : I, (T t : ℝ) = lassoTime t := fun t => by
    show (projIcc (0 : ℝ) 1 zero_le_one (lassoTime t) : ℝ) = _
    rw [projIcc_of_mem _ ⟨?_, ?_⟩]
    · exact le_max_of_le_left (le_min (by linarith [t.2.1]) (by linarith [t.2.1]))
    · exact max_le (min_le_iff.2 (Or.inr (by linarith [t.2.2]))) (by linarith [t.2.2])
  let lp : Path (centres p j) (centres p j) :=
    { toContinuousMap := planarPath 6 (squareVerts p Q j k), source' := hpl0, target' := hpl1 }
  let L := lassoPath p j k τ
  have hLT : ∀ t, L (T t) = meridianCurve a c τ (lassoTime t) := fun t => by
    show meridianCurve a c τ (T t : ℝ) = _
    rw [hT]
  have hTc : Continuous T := continuous_projIcc.comp (by unfold lassoTime; fun_prop)
  let L' : Path (centres p j) (centres p j) :=
    { toFun := fun t => L (T t)
      continuous_toFun := L.continuous.comp hTc
      source' := by simp [T, hlt0]
      target' := by simp [T, hlt1] }
  have hmem := hτ.lassoPath_mem hp
  have h1 : lp.HomotopicIn S L' := by
    refine Path.HomotopicIn.of_homotopy
      { toFun := fun w => (1 - (w.1 : ℝ)) • lp w.2 + (w.1 : ℝ) • L' w.2
        continuous_toFun := by fun_prop
        map_zero_left := fun t => by simp
        map_one_left := fun t => by simp
        prop' := fun u t ht => ?_ } fun w => ?_
    · rcases ht with rfl | rfl <;> simp <;> ring
    · show (1 - (w.1 : ℝ)) • planarPath 6 (squareVerts p Q j k) w.2 + (w.1 : ℝ) • L (T w.2) ∈ S
      rw [hLT]
      exact key w.2 w.1 w.1.2
  have h2 : L'.HomotopicIn S L := by
    refine Path.HomotopicIn.of_homotopy
      { toFun := fun w => L (Icc.convexComb (T w.2) w.2 w.1)
        continuous_toFun := L.continuous.comp (by fun_prop)
        map_zero_left := fun t => by simp [L']
        map_one_left := fun t => by simp
        prop' := fun u t ht => ?_ } fun w => hmem _
    rcases ht with rfl | rfl
    · have e : Icc.convexComb (T 0) 0 u = 0 := Subtype.ext (by simp [hT, hlt0])
      simp [e]
    · have e : Icc.convexComb (T 1) 1 u = 1 := Subtype.ext (by simp [hT, hlt1])
      simp [e]
  have h12 := h1.trans h2
  refine ⟨lp, fun t => rfl, fun t => (h12.mem_left t).1, fun t => (h12.mem_left t).2, ?_⟩
  rw [gen_eq hp hτ]
  exact loopConfigClass_congr (h12.mono fun z hz => hz.2)

/-- The configuration of a letter. -/
theorem isPlanar_letterVerts (hp : OnCircle p) (hQ : IsFine p Q) {l : Letter}
    (hl : l.2.1 < l.1 ∧ l.1 < n) :
    ∃ h : IsPlanar p 6 (letterVerts p Q l), planarClass h = letterValue (gen p) l := by
  obtain ⟨a, b, r⟩ := l
  simp only at hl
  let j : Fin n := ⟨a, hl.2⟩
  let k : Fin n := ⟨b, hl.1.trans hl.2⟩
  have hjk : j ≠ k := fun e => hl.1.ne' (congrArg Fin.val e)
  obtain ⟨q, hq, hq1, hqm, hqc⟩ := exists_squarePath hp hQ hjk
  obtain ⟨q', hq', hq1', hqc'⟩ : ∃ (q' : Path (centres p j) (centres p j))
      (hq' : ∀ t, q' t ∈ otherFree p j), (∀ t, q' t = planarPath 6 (letterVerts p Q (a, b, r) j) t) ∧
        loopConfigClass j q' hq' = letterValue (gen p) (a, b, r) := by
    have hv : letterValue (gen p) (a, b, r) = if r then (gen p j k)⁻¹ else gen p j k := by
      simp [letterValue, readAt, hl.2, hl.1.trans hl.2, j, k]
    rw [hv]
    have hfun : ∀ m, letterVerts p Q (a, b, r) j m =
        squareVerts p Q j k (if r then 6 - m else m) := fun m => by
      simp [letterVerts, hl.2, hl.1.trans hl.2, j, k]
    cases r with
    | false =>
      refine ⟨q, hqm, fun t => ?_, by simpa using hqc⟩
      rw [hq, funext hfun]
      rfl
    | true =>
      refine ⟨q.symm, Path.symm_mem hqm, fun t => ?_, ?_⟩
      · rw [funext hfun]
        show q (unitInterval.symm t) = _
        rw [hq, planarPath_apply, planarPath_apply]
        simp only [if_true]
        have h0 : (0 : ℝ) ≤ ((6 : ℕ) : ℝ) * t := mul_nonneg (Nat.cast_nonneg _) t.2.1
        have h6 : ((6 : ℕ) : ℝ) * t ≤ ((6 : ℕ) : ℝ) :=
          mul_le_of_le_one_right (Nat.cast_nonneg _) t.2.2
        rw [polyLine_reverse _ (by norm_num) h0 h6, unitInterval.coe_symm_eq, mul_sub, mul_one]
      · rw [if_pos rfl, ← hqc]
        refine eq_inv_of_mul_eq_one_left ?_
        rw [← loopConfigClass_trans]
        refine (loopConfigClass_congr (l' := Path.refl _) ?_).trans (loopConfigClass_refl j
          fun t => by simpa using hqm 0)
        exact Path.HomotopicIn.symm_trans hqm
  have hoth : ∀ i, i ≠ j → letterVerts p Q (a, b, r) i = fun _ => centres p i := fun i hi => by
    funext m
    have : (i : ℕ) ≠ a := fun e => hi (Fin.ext e)
    simp [letterVerts, this]
  have hval : ∀ i t, planarPath 6 (letterVerts p Q (a, b, r) i) t =
      if i = j then q' t else centres p i := fun i t => by
    rcases eq_or_ne i j with rfl | hi
    · rw [if_pos rfl, hq1']
    · rw [if_neg hi, planarPath_apply, hoth i hi, polyLine_const]
  have hP : IsPlanar p 6 (letterVerts p Q (a, b, r)) := by
    refine ⟨fun i => ?_, fun i => ?_, fun i t => ?_, fun i i' hii t => ?_⟩
    · rcases eq_or_ne i j with rfl | hi
      · cases r <;> simp [letterVerts, hl.2, hl.1.trans hl.2, j, squareVerts]
      · rw [hoth i hi]
    · rcases eq_or_ne i j with rfl | hi
      · cases r <;> simp [letterVerts, hl.2, hl.1.trans hl.2, j, squareVerts]
      · rw [hoth i hi]
    · rw [hval]
      split_ifs with hi
      · exact (hq' t).1
      · exact ball_subset_closedBall (centres_mem_ball p i)
    · rw [hval, hval]
      split_ifs with h1 h2 h2
      · exact absurd (h1.trans h2.symm) hii
      · exact fun e => (hq' t).2 ⟨i', h2, e.symm⟩
      · exact fun e => (hq' t).2 ⟨i, h1, e⟩
      · exact centres_ne p hii
  refine ⟨hP, ?_⟩
  rw [← hqc']
  refine congrArg ConfigClass.mk (Config.ext fun i t => ?_)
  show ((planarPath 6 (letterVerts p Q (a, b, r) i) t : ℂ), (t : ℝ)) = _
  rw [hval]
  rcases eq_or_ne i j with rfl | hi
  · rw [if_pos rfl, loopConfig_path_self]
  · rw [if_neg hi, loopConfig_path_of_ne _ _ hi]

/-- **The configuration of a word has its value as class.** -/
theorem isPlanar_wordVerts (hp : OnCircle p) (hQ : IsFine p Q) :
    ∀ w : List Letter, ValidWord n w →
      ∃ h : IsPlanar p (wordLength w) (wordVerts p Q w), planarClass h = wordValue (gen p) w
  | [], _ => by
    have hval : ∀ i t, planarPath 1 (fun _ => centres p i) t = centres p i := fun i t => by
      rw [planarPath_apply, polyLine_const]
    refine ⟨⟨fun i => rfl, fun i => rfl, fun i t => ?_, fun i i' h t => ?_⟩, ?_⟩
    · show planarPath 1 (fun _ => centres p i) t ∈ _
      rw [hval]
      exact ball_subset_closedBall (centres_mem_ball p i)
    · show planarPath 1 (fun _ => centres p i) t ≠ planarPath 1 (fun _ => centres p i') t
      rw [hval, hval]
      exact centres_ne p h
    · show ConfigClass.mk _ = (1 : ConfigClass p)
      exact congrArg ConfigClass.mk (Config.ext fun i t => Prod.ext (hval i t) rfl)
  | l :: w, hw => by
    obtain ⟨h1, e1⟩ := isPlanar_letterVerts hp hQ (hw l (List.mem_cons_self ..))
    obtain ⟨h2, e2⟩ := isPlanar_wordVerts hp hQ w fun x hx => hw x (List.mem_cons_of_mem _ hx)
    obtain ⟨h, e⟩ := isPlanar_glue h1 h2 (by norm_num) (wordLength_pos w).ne'
    exact ⟨h, (e.trans (by rw [e1, e2]) :)⟩

end LinkHomotopy

end
