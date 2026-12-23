/-
The strip of a saddle in the coordinates of its region is a square.
-/
import Canon.Lemmas.FurtherTheory.HandleCycles.Columns
import Canon.Lemmas.FurtherProofs.DiscPair.Proofs.SquareFace

/-!
# The strip of a saddle is a square

The part of the square `[-1, 1]²` between the two arcs of the curve `p ^ 2 = g q` is itself a
square, two opposite sides of which are the arcs.  If the curve runs through, one stretches the
rows.  If it is cut, its arcs are two caps, and one opens two slits of the square, which a map that
turns the corners of a rectangle makes out of two of its sides.

## Main results

* `FurtherProofs.DiscPair.exists_strip_square`: the square.
-/

noncomputable section

open Set Knot FurtherTheory.HandleCycles

namespace FurtherProofs.DiscPair

/-- The first coordinate of the map that turns the corners. -/
def cornerFst (s b : ℝ) : ℝ := min b (2 - 2 * |s|)

/-- The second coordinate of the map that turns the corners. -/
def cornerSnd (s b : ℝ) : ℝ :=
  max (-((1 + b) / 2))
    (min ((1 + b) / 2) (max (s / 2 - 3 * b / 4) (min (s / 2 + 3 * b / 4) (2 * s))))

/-- The map that turns the corners is affine on five pieces of the rectangle. -/
theorem corner_cases {s b : ℝ} (hs : |s| ≤ 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    (-b ≤ 2 * s ∧ 2 * s ≤ b ∧ cornerFst s b = b ∧ cornerSnd s b = 2 * s) ∨
    (b ≤ 2 * s ∧ 2 * s ≤ 2 - b ∧ cornerFst s b = b ∧ cornerSnd s b = s / 2 + 3 * b / 4) ∨
    (b ≤ -(2 * s) ∧ -(2 * s) ≤ 2 - b ∧ cornerFst s b = b ∧
      cornerSnd s b = s / 2 - 3 * b / 4) ∨
    (2 - b ≤ 2 * s ∧ cornerFst s b = 2 - 2 * s ∧ cornerSnd s b = (1 + b) / 2) ∨
    (2 - b ≤ -(2 * s) ∧ cornerFst s b = 2 + 2 * s ∧ cornerSnd s b = -((1 + b) / 2)) := by
  obtain ⟨h1, h2⟩ := abs_le.1 hs
  obtain ⟨hb, hb1⟩ := hb
  unfold cornerFst cornerSnd
  rcases le_total 0 s with h0 | h0
  · have e : max (-((1 + b) / 2)) (min ((1 + b) / 2)
        (max (s / 2 - 3 * b / 4) (min (s / 2 + 3 * b / 4) (2 * s)))) =
        min ((1 + b) / 2) (min (s / 2 + 3 * b / 4) (2 * s)) := by
      rw [max_eq_right (le_min (by linarith) (by linarith) :
        s / 2 - 3 * b / 4 ≤ min (s / 2 + 3 * b / 4) (2 * s)),
        max_eq_right (le_min (by linarith) (le_min (by linarith) (by linarith)))]
    rw [e, abs_of_nonneg h0]
    rcases le_total (2 * s) b with h | h
    · exact .inl ⟨by linarith, h, min_eq_left (by linarith), by
        rw [min_eq_right (by linarith : 2 * s ≤ s / 2 + 3 * b / 4), min_eq_right (by linarith)]⟩
    · rw [min_eq_left (by linarith : s / 2 + 3 * b / 4 ≤ 2 * s)]
      rcases le_total (2 * s) (2 - b) with h' | h'
      · exact .inr (.inl ⟨h, h', min_eq_left (by linarith), min_eq_right (by linarith)⟩)
      · exact .inr (.inr (.inr (.inl ⟨h', min_eq_right (by linarith), min_eq_left (by linarith)⟩)))
  · have e : max (-((1 + b) / 2)) (min ((1 + b) / 2)
        (max (s / 2 - 3 * b / 4) (min (s / 2 + 3 * b / 4) (2 * s)))) =
        max (-((1 + b) / 2)) (max (s / 2 - 3 * b / 4) (2 * s)) := by
      rw [min_eq_right (by linarith : 2 * s ≤ s / 2 + 3 * b / 4),
        min_eq_right (max_le (by linarith) (by linarith))]
    rw [e, abs_of_nonpos h0]
    rcases le_total (-(2 * s)) b with h | h
    · exact .inl ⟨by linarith, by linarith, min_eq_left (by linarith), by
        rw [max_eq_right (by linarith : s / 2 - 3 * b / 4 ≤ 2 * s), max_eq_right (by linarith)]⟩
    · rw [max_eq_left (by linarith : 2 * s ≤ s / 2 - 3 * b / 4)]
      rcases le_total (-(2 * s)) (2 - b) with h' | h'
      · exact .inr (.inr (.inl ⟨h, h', min_eq_left (by linarith), max_eq_right (by linarith)⟩))
      · refine .inr (.inr (.inr (.inr ⟨h', ?_, max_eq_left (by linarith)⟩)))
        rw [min_eq_right (by linarith)]
        ring

/-- The map that turns the corners is injective. -/
theorem corner_injective {s b s' b' : ℝ} (hs : |s| ≤ 1) (hb : b ∈ Icc (0 : ℝ) 1) (hs' : |s'| ≤ 1)
    (hb' : b' ∈ Icc (0 : ℝ) 1) (h1 : cornerFst s b = cornerFst s' b')
    (h2 : cornerSnd s b = cornerSnd s' b') : s = s' ∧ b = b' := by
  obtain ⟨h0, h0'⟩ := hb
  obtain ⟨k0, k0'⟩ := hb'
  rcases corner_cases hs ⟨h0, h0'⟩ with h | h | h | h | h <;>
  rcases corner_cases hs' ⟨k0, k0'⟩ with h' | h' | h' | h' | h' <;>
  constructor <;> linarith

/-- The map that turns the corners maps the rectangle into the other one. -/
theorem corner_mem {s b : ℝ} (hs : |s| ≤ 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    cornerFst s b ∈ Icc (0 : ℝ) 1 ∧ |cornerSnd s b| ≤ 1 := by
  obtain ⟨h1, h2⟩ := abs_le.1 hs
  obtain ⟨h0, h0'⟩ := hb
  rw [abs_le]
  rcases corner_cases hs ⟨h0, h0'⟩ with h | h | h | h | h <;>
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- The map that turns the corners is onto. -/
theorem exists_corner_eq {p x : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (hx : |x| ≤ 1) :
    ∃ s b, |s| ≤ 1 ∧ b ∈ Icc (0 : ℝ) 1 ∧ cornerFst s b = p ∧ cornerSnd s b = x := by
  obtain ⟨h1, h2⟩ := abs_le.1 hx
  obtain ⟨h0, h0'⟩ := hp
  obtain ⟨s, b, h⟩ : ∃ s b : ℝ, (-p ≤ x ∧ x ≤ p ∧ s = x / 2 ∧ b = p) ∨
      (p ≤ x ∧ 2 * x ≤ 1 + p ∧ s = 2 * x - 3 * p / 2 ∧ b = p) ∨
      (p ≤ -x ∧ -(2 * x) ≤ 1 + p ∧ s = 2 * x + 3 * p / 2 ∧ b = p) ∨
      (1 + p ≤ 2 * x ∧ s = 1 - p / 2 ∧ b = 2 * x - 1) ∨
      (1 + p ≤ -(2 * x) ∧ s = -(1 - p / 2) ∧ b = -(2 * x) - 1) := by
    rcases le_total (-p) x with h | h
    · rcases le_total x p with h' | h'
      · exact ⟨_, _, .inl ⟨h, h', rfl, rfl⟩⟩
      · rcases le_total (2 * x) (1 + p) with k | k
        · exact ⟨_, _, .inr (.inl ⟨h', k, rfl, rfl⟩)⟩
        · exact ⟨_, _, .inr (.inr (.inr (.inl ⟨k, rfl, rfl⟩)))⟩
    · rcases le_total (-(2 * x)) (1 + p) with k | k
      · exact ⟨_, _, .inr (.inr (.inl ⟨by linarith, k, rfl, rfl⟩))⟩
      · exact ⟨_, _, .inr (.inr (.inr (.inr ⟨k, rfl, rfl⟩)))⟩
  have hs : |s| ≤ 1 := by
    rw [abs_le]
    rcases h with h | h | h | h | h <;> constructor <;> linarith
  have hb : b ∈ Icc (0 : ℝ) 1 := by
    rcases h with h | h | h | h | h <;> constructor <;> linarith
  refine ⟨s, b, hs, hb, ?_⟩
  rcases corner_cases hs hb with h' | h' | h' | h' | h' <;>
  rcases h with h | h | h | h | h <;>
  constructor <;> linarith

/-- The two upright sides of the rectangle are what goes to the ends of the upright side. -/
theorem corner_eq_zero_iff {s b : ℝ} (hs : |s| ≤ 1) (hb : b ∈ Icc (0 : ℝ) 1) :
    cornerFst s b = 0 ∧ 1 / 2 ≤ |cornerSnd s b| ↔ |s| = 1 := by
  obtain ⟨h1, h2⟩ := abs_le.1 hs
  obtain ⟨h0, h0'⟩ := hb
  rw [le_abs, abs_eq zero_le_one]
  constructor
  · rintro ⟨h, h' | h'⟩
    · left
      rcases corner_cases hs ⟨h0, h0'⟩ with k | k | k | k | k <;> linarith
    · right
      rcases corner_cases hs ⟨h0, h0'⟩ with k | k | k | k | k <;> linarith
  · rintro (rfl | rfl)
    · refine ⟨?_, .inl ?_⟩ <;>
      rcases corner_cases hs ⟨h0, h0'⟩ with k | k | k | k | k <;> linarith
    · refine ⟨?_, .inr ?_⟩ <;>
      rcases corner_cases hs ⟨h0, h0'⟩ with k | k | k | k | k <;> linarith

/-- A square with two caps cut out of it is a square, two opposite sides of which are the arcs of
the caps. -/
theorem exists_square_of_caps {w : ℝ → ℝ} (hw : Continuous w) (h0 : ∀ q, 0 ≤ w q)
    (h1 : ∀ q, w q < 1) {q₁ q₂ : ℝ} (hq₁ : -1 < q₁) (hq : q₁ < q₂) (hq₂ : q₂ < 1)
    (hz : ∀ q ∈ Icc (-1 : ℝ) 1, w q = 0 ↔ q ∈ Icc q₁ q₂) :
    ∃ ρ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      ContinuousOn ρ unitSquare ∧ InjOn ρ unitSquare ∧
      ρ '' unitSquare = {z ∈ unitSquare | w (z 1) ≤ |z 0|} ∧
      ∀ z ∈ unitSquare, |ρ z 0| = w (ρ z 1) ∧ ρ z 1 ∉ Ioo q₁ q₂ ↔ |z 0| = 1 := by
  obtain ⟨β, hβ⟩ := exists_orderIso (p := ![-1, -(1 / 2), 1 / 2, 1]) (q := ![-1, q₁, q₂, 1])
    (Fin.strictMono_iff_lt_succ.2 fun i => by fin_cases i <;> simp <;> norm_num)
    (Fin.strictMono_iff_lt_succ.2 fun i => by fin_cases i <;> simp [hq₁, hq, hq₂])
  have hβ0 : β (-1) = -1 := hβ 0
  have hβ1 : β (-(1 / 2)) = q₁ := hβ 1
  have hβ2 : β (1 / 2) = q₂ := hβ 2
  have hβ3 : β 1 = 1 := hβ 3
  have hβm : ∀ x, |x| ≤ 1 ↔ |β x| ≤ 1 := fun x => by
    rw [abs_le, abs_le, ← β.le_iff_le, ← β.le_iff_le (y := 1), hβ0, hβ3]
  have hβi : ∀ x, β x ∈ Icc q₁ q₂ ↔ |x| ≤ 1 / 2 := fun x => by
    rw [abs_le, ← β.le_iff_le, ← β.le_iff_le (y := 1 / 2), hβ1, hβ2, mem_Icc]
  have hβo : ∀ x, β x ∈ Ioo q₁ q₂ ↔ |x| < 1 / 2 := fun x => by
    rw [abs_lt, ← β.lt_iff_lt, ← β.lt_iff_lt (y := 1 / 2), hβ1, hβ2, mem_Ioo]
  have hβI : ∀ x, |x| ≤ 1 → β x ∈ Icc (-1 : ℝ) 1 := fun x hx => abs_le.1 ((hβm x).1 hx)
  set f : ℝ → ℝ → ℝ := fun s b =>
    w (β (cornerSnd s b)) + (1 - w (β (cornerSnd s b))) * cornerFst s b with hf
  have hf0 : ∀ s, |s| ≤ 1 → f s 0 = 0 := fun s hs => by
    have h0I : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have hX : cornerFst s 0 = 0 ∧ |cornerSnd s 0| ≤ 1 / 2 := by
      obtain ⟨k1, k2⟩ := abs_le.1 hs
      rw [abs_le]
      rcases corner_cases hs h0I with h | h | h | h | h <;> refine ⟨?_, ?_, ?_⟩ <;> linarith
    simp only [hf]
    rw [hX.1, (hz _ (hβI _ (corner_mem hs h0I).2)).2 ((hβi _).2 hX.2)]
    simp
  have hfpos : ∀ s b, |s| ≤ 1 → b ∈ Ioc (0 : ℝ) 1 → 0 < f s b := fun s b hs hb => by
    have hbI : b ∈ Icc (0 : ℝ) 1 := ⟨hb.1.le, hb.2⟩
    have hP := (corner_mem hs hbI).1.1
    rcases hP.eq_or_lt with hP | hP
    · have hX : 1 / 2 < |cornerSnd s b| := by
        obtain ⟨k1, k2⟩ := abs_le.1 hs
        obtain ⟨k3, k4⟩ := hb
        rw [lt_abs]
        rcases corner_cases hs hbI with h | h | h | h | h
        · linarith
        · linarith
        · linarith
        · left; linarith
        · right; linarith
      have hne : w (β (cornerSnd s b)) ≠ 0 := fun h => hX.not_ge
        ((hβi _).1 ((hz _ (hβI _ (corner_mem hs hbI).2)).1 h))
      simp only [hf]
      rw [← hP, mul_zero, add_zero]
      exact (h0 _).lt_of_ne' hne
    · exact add_pos_of_nonneg_of_pos (h0 _) (mul_pos (sub_pos.2 (h1 _)) hP)
  set ρ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun z =>
    !₂[f (z 0) (max (z 1) 0) - f (z 0) (max (-z 1) 0), β (cornerSnd (z 0) |z 1|)] with hρ
  have hup : ∀ z ∈ unitSquare, 0 ≤ z 1 → ρ z 0 = f (z 0) |z 1| := fun z hz h => by
    simp only [hρ]
    rw [max_eq_left h, max_eq_right (neg_nonpos.2 h), hf0 _ hz.1, abs_of_nonneg h]
    simp
  have hdown : ∀ z ∈ unitSquare, z 1 ≤ 0 → ρ z 0 = -f (z 0) |z 1| := fun z hz h => by
    simp only [hρ]
    rw [max_eq_right h, max_eq_left (neg_nonneg.2 h), hf0 _ hz.1, abs_of_nonpos h]
    simp
  have hI : ∀ z ∈ unitSquare, |z 1| ∈ Icc (0 : ℝ) 1 := fun z hz => ⟨abs_nonneg _, hz.2⟩
  have hnn : ∀ z ∈ unitSquare, 0 ≤ f (z 0) |z 1| := fun z hz => by
    rcases (abs_nonneg (z 1)).eq_or_lt with h | h
    · rw [← h, hf0 _ hz.1]
    · exact (hfpos _ _ hz.1 ⟨h, hz.2⟩).le
  have habs : ∀ z ∈ unitSquare, |ρ z 0| = f (z 0) |z 1| := fun z hz => by
    rcases le_total 0 (z 1) with h | h
    · rw [hup z hz h, abs_of_nonneg (hnn z hz)]
    · rw [hdown z hz h, abs_neg, abs_of_nonneg (hnn z hz)]
  have hsnd : ∀ z, ρ z 1 = β (cornerSnd (z 0) |z 1|) := fun z => rfl
  have hmul : ∀ s b, f s b = w (β (cornerSnd s b)) ↔ cornerFst s b = 0 := fun s b => by
    simp [hf, (sub_pos.2 (h1 (β (cornerSnd s b)))).ne']
  refine ⟨ρ, ?_, ?_, ?_, ?_⟩
  · have hfc : Continuous fun x : ℝ × ℝ => f x.1 x.2 := by
      simp only [hf, cornerFst, cornerSnd]
      have := β.continuous
      fun_prop
    have hX : Continuous fun z : EuclideanSpace ℝ (Fin 2) => β (cornerSnd (z 0) |z 1|) := by
      simp only [cornerSnd]
      have := β.continuous
      fun_prop
    refine Continuous.continuousOn ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_))
    fin_cases i
    · exact (hfc.comp (f := fun z : EuclideanSpace ℝ (Fin 2) => (z 0, max (z 1) 0))
        (by fun_prop)).sub (hfc.comp (f := fun z : EuclideanSpace ℝ (Fin 2) =>
          (z 0, max (-z 1) 0)) (by fun_prop))
    · exact hX
  · intro z hz z' hz' he
    have e1 : cornerSnd (z 0) |z 1| = cornerSnd (z' 0) |z' 1| := β.injective (congrFun
      (congrArg (fun u : EuclideanSpace ℝ (Fin 2) => (u : Fin 2 → ℝ)) he) 1)
    have e0 : f (z 0) |z 1| = f (z' 0) |z' 1| := by rw [← habs z hz, ← habs z' hz', he]
    simp only [hf, e1] at e0
    obtain ⟨hs, hb⟩ := corner_injective hz.1 (hI z hz) hz'.1 (hI z' hz')
      (mul_left_cancel₀ (sub_pos.2 (h1 _)).ne' (add_left_cancel e0)) e1
    have hb' : z 1 = z' 1 := by
      rcases eq_or_ne (z 1) 0 with h | h
      · rw [h, abs_zero] at hb
        rw [h, abs_eq_zero.1 hb.symm]
      have hpos := hfpos _ _ hz.1 ⟨abs_pos.2 h, hz.2⟩
      rcases abs_eq_abs.1 hb with h' | h'
      · exact h'
      · exfalso
        rcases le_total 0 (z 1) with k | k
        · have := (hup z hz k).symm.trans ((congrArg (fun u => u 0) he).trans
            (hdown z' hz' (by linarith)))
          rw [← hs, ← hb] at this
          linarith
        · have := (hdown z hz k).symm.trans ((congrArg (fun u => u 0) he).trans
            (hup z' hz' (by linarith)))
          rw [← hs, ← hb] at this
          linarith
    ext i
    fin_cases i
    exacts [hs, hb']
  · ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨hP, hX⟩ := corner_mem hz.1 (hI z hz)
      have hw1 := h1 (β (cornerSnd (z 0) |z 1|))
      refine ⟨⟨?_, (hβm _).1 hX⟩, ?_⟩
      · rw [habs z hz]
        simp only [hf]
        nlinarith [hP.2]
      · rw [habs z hz, hsnd]
        simp only [hf]
        nlinarith [hP.1]
    · rintro ⟨hy, hwy⟩
      have hw1 := sub_pos.2 (h1 (y 1))
      obtain ⟨s, b, hs, hb, hP, hX⟩ := exists_corner_eq (p := (|y 0| - w (y 1)) / (1 - w (y 1)))
        (x := β.symm (y 1))
        ⟨div_nonneg (by linarith) hw1.le, (div_le_one hw1).2 (by linarith [hy.1])⟩
        ((hβm _).2 (by rw [β.apply_symm_apply]; exact hy.2))
      have hfy : f s b = |y 0| := by
        simp only [hf]
        rw [hP, hX, β.apply_symm_apply, mul_div_cancel₀ _ hw1.ne']
        ring
      have hz : ∀ t, |t| = b → !₂[s, t] ∈ unitSquare := fun t ht => ⟨hs, ht.trans_le hb.2⟩
      obtain ⟨t, ht, hy0⟩ : ∃ t, |t| = b ∧ ρ !₂[s, t] 0 = y 0 := by
        rcases le_total 0 (y 0) with h | h
        · refine ⟨b, abs_of_nonneg hb.1, (hup _ (hz b (abs_of_nonneg hb.1)) hb.1).trans ?_⟩
          exact (congrArg (f s) (abs_of_nonneg hb.1)).trans (hfy.trans (abs_of_nonneg h))
        · have hb' : |-b| = b := (abs_neg b).trans (abs_of_nonneg hb.1)
          refine ⟨-b, hb', (hdown _ (hz (-b) hb') (neg_nonpos.2 hb.1)).trans ?_⟩
          rw [neg_eq_iff_eq_neg, ← abs_of_nonpos h, ← hfy]
          exact congrArg (f s) hb'
      refine ⟨_, hz t ht, ?_⟩
      ext i
      fin_cases i
      · exact hy0
      · have : β (cornerSnd s |t|) = y 1 := by rw [ht, hX, β.apply_symm_apply]
        exact this
  · intro z hz
    rw [habs z hz, hsnd, hmul, hβo, not_lt]
    exact corner_eq_zero_iff hz.1 (hI z hz)

/-- The closed square is compact. -/
theorem isCompact_unitSquare : IsCompact unitSquare := by
  have h : unitSquare = (fun p : ℝ × ℝ => !₂[p.1, p.2]) '' (Icc (-1) 1 ×ˢ Icc (-1) 1) := by
    ext z
    constructor
    · rintro ⟨h0, h1⟩
      exact ⟨(z 0, z 1), ⟨abs_le.1 h0, abs_le.1 h1⟩, by ext i; fin_cases i <;> rfl⟩
    · rintro ⟨p, ⟨h0, h1⟩, rfl⟩
      exact ⟨abs_le.2 h0, abs_le.2 h1⟩
  rw [h]
  refine (isCompact_Icc.prod isCompact_Icc).image
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_))
  fin_cases i
  exacts [continuous_fst, continuous_snd]

/-- If the curve `p ^ 2 = g q` in the square is closed, the root of `g` is continuous. -/
theorem continuousOn_sqrt_profile {g : ℝ → ℝ} (hg : IsThroughProfile g ∨ IsCutProfile g)
    (h1 : ∀ q ∈ Icc (-1 : ℝ) 1, g q < 1) (hC : IsClosed {z ∈ unitSquare | z 0 ^ 2 = g (z 1)}) :
    ContinuousOn (fun q => √(g q)) (Icc (-1) 1) := by
  have hN : IsClosed {q ∈ Icc (-1 : ℝ) 1 | g q ≤ 0} := by
    rcases hg with hg | ⟨q₁, q₂, hq₁, hq, hq₂, hg⟩
    · convert isClosed_empty
      exact eq_empty_of_forall_notMem fun q hq => (hg q hq.1).not_ge hq.2
    · convert (isClosed_Icc : IsClosed (Icc q₁ q₂))
      ext q
      constructor
      · rintro ⟨hqI, h⟩
        rcases h.lt_or_eq with h | h
        · exact ⟨((hg q hqI).1.1 h).1.le, ((hg q hqI).1.1 h).2.le⟩
        · rcases (hg q hqI).2.1 h with rfl | rfl
          exacts [⟨le_rfl, hq.le⟩, ⟨hq.le, le_rfl⟩]
      · intro h
        have hqI : q ∈ Icc (-1 : ℝ) 1 := ⟨hq₁.le.trans h.1, h.2.trans hq₂.le⟩
        refine ⟨hqI, ?_⟩
        rcases h.1.eq_or_lt with h' | h'
        · exact ((hg q hqI).2.2 (.inl h'.symm)).le
        rcases h.2.eq_or_lt with h'' | h''
        · exact ((hg q hqI).2.2 (.inr h'')).le
        · exact ((hg q hqI).1.2 ⟨h', h''⟩).le
  have hCc := isCompact_unitSquare.of_isClosed_subset hC (sep_subset _ _)
  refine continuousOn_iff_isClosed.2 fun s hs => ?_
  set u := (fun z : EuclideanSpace ℝ (Fin 2) => z 1) ''
    ({z ∈ unitSquare | z 0 ^ 2 = g (z 1)} ∩ {z | 0 ≤ z 0 ∧ z 0 ∈ s}) ∪
    {q | q ∈ {q ∈ Icc (-1 : ℝ) 1 | g q ≤ 0} ∧ (0 : ℝ) ∈ s}
  refine ⟨u, ?_, ?_⟩
  · refine IsClosed.union ((hCc.inter_right ?_).image
      (f := fun z : EuclideanSpace ℝ (Fin 2) => z 1) (by fun_prop)).isClosed ?_
    · have h0 : Continuous fun z : EuclideanSpace ℝ (Fin 2) => z 0 := by fun_prop
      exact (isClosed_le continuous_const h0).inter (hs.preimage h0)
    · by_cases h : (0 : ℝ) ∈ s
      · simpa [h] using hN
      · simp [h]
  · ext q
    constructor
    · rintro ⟨hqs, hqI⟩
      refine ⟨?_, hqI⟩
      rcases le_total (g q) 0 with h | h
      · refine .inr ⟨⟨hqI, h⟩, ?_⟩
        simpa [Real.sqrt_eq_zero_of_nonpos h] using hqs
      · refine .inl ⟨!₂[√(g q), q],
          ⟨⟨⟨?_, abs_le.2 hqI⟩, Real.sq_sqrt h⟩, Real.sqrt_nonneg _, hqs⟩, rfl⟩
        exact (abs_of_nonneg (Real.sqrt_nonneg _)).trans_le (Real.sqrt_le_one.2 (h1 q hqI).le)
    · rintro ⟨⟨z, ⟨⟨hz, hzg⟩, hz0, hzs⟩, rfl⟩ | ⟨⟨hqI, h⟩, hs0⟩, hqI'⟩
      · refine ⟨?_, hqI'⟩
        show √(g (z 1)) ∈ s
        rwa [← hzg, Real.sqrt_sq hz0]
      · refine ⟨?_, hqI'⟩
        show √(g q) ∈ s
        rwa [Real.sqrt_eq_zero_of_nonpos h]

/-- **The strip of a saddle is a square**: the part of the square between the two arcs of the curve
`p ^ 2 = g q` is the image of a square, two opposite sides of which go to the arcs. -/
theorem exists_strip_square {g : ℝ → ℝ} (hg : IsThroughProfile g ∨ IsCutProfile g)
    (h1 : ∀ q ∈ Icc (-1 : ℝ) 1, g q < 1) (hC : IsClosed {z ∈ unitSquare | z 0 ^ 2 = g (z 1)}) :
    ∃ ρ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      ContinuousOn ρ unitSquare ∧ InjOn ρ unitSquare ∧ ρ '' unitSquare = stripShape g ∧
      ∀ z ∈ unitSquare, ρ z 0 ^ 2 = g (ρ z 1) ↔ |z 0| = 1 := by
  set w : ℝ → ℝ := fun q => √(g (projIcc (-1) 1 (by norm_num) q))
  have hw : Continuous w := (continuousOn_sqrt_profile hg h1 hC).comp_continuous
    (continuous_subtype_val.comp continuous_projIcc) fun q => (projIcc _ _ _ q).2
  have hwq : ∀ q ∈ Icc (-1 : ℝ) 1, w q = √(g q) := fun q hq => by simp [w, projIcc_of_mem _ hq]
  have hw0 : ∀ q, 0 ≤ w q := fun q => Real.sqrt_nonneg _
  have hw1 : ∀ q, w q < 1 := fun q =>
    (Real.sqrt_lt' one_pos).2 (by rw [one_pow]; exact h1 _ (projIcc _ _ _ q).2)
  rcases hg with hg | hg
  · have hgI : ∀ q ∈ Icc (-1 : ℝ) 1, 0 < w q ∧ w q ^ 2 = g q := fun q hq => by
      rw [hwq q hq, Real.sq_sqrt (hg q hq).le]
      exact ⟨Real.sqrt_pos.2 (hg q hq), rfl⟩
    refine ⟨fun z => !₂[z 0 * w (z 1), z 1], ?_, ?_, ?_, ?_⟩
    · refine Continuous.continuousOn ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_))
      fin_cases i
      · exact Continuous.mul (by fun_prop) (hw.comp (by fun_prop))
      · exact (by fun_prop : Continuous fun z : EuclideanSpace ℝ (Fin 2) => z 1)
    · intro z hz z' hz' he
      have e1 : z 1 = z' 1 := (congrArg (fun u : EuclideanSpace ℝ (Fin 2) => u 1) he :)
      have e0 : z 0 * w (z 1) = z' 0 * w (z' 1) :=
        (congrArg (fun u : EuclideanSpace ℝ (Fin 2) => u 0) he :)
      rw [← e1] at e0
      ext i
      fin_cases i
      exacts [mul_right_cancel₀ (hgI _ (abs_le.1 hz.2)).1.ne' e0, e1]
    · ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        obtain ⟨hpos, hsq⟩ := hgI _ (abs_le.1 hz.2)
        refine ⟨⟨?_, hz.2⟩, .inl ⟨hg, ?_⟩⟩
        · show |z 0 * w (z 1)| ≤ 1
          rw [abs_mul, abs_of_pos hpos]
          exact mul_le_one₀ hz.1 hpos.le (hw1 _).le
        · show (z 0 * w (z 1)) ^ 2 ≤ g (z 1)
          rw [mul_pow, hsq]
          exact mul_le_of_le_one_left (hg _ (abs_le.1 hz.2)).le
            ((sq_le_one_iff_abs_le_one _).2 hz.1)
      · rintro ⟨hy, ⟨-, h⟩ | ⟨⟨q, hq, h⟩, -⟩⟩
        · obtain ⟨hpos, hsq⟩ := hgI _ (abs_le.1 hy.2)
          refine ⟨!₂[y 0 / w (y 1), y 1], ⟨?_, hy.2⟩, ?_⟩
          · show |y 0 / w (y 1)| ≤ 1
            rw [abs_div, abs_of_pos hpos, div_le_one hpos]
            exact abs_le_of_sq_le_sq (h.trans_eq hsq.symm) hpos.le
          · ext i
            fin_cases i
            · exact div_mul_cancel₀ _ hpos.ne'
            · rfl
        · exact absurd (hg q hq) h.not_gt
    · intro z hz
      obtain ⟨hpos, hsq⟩ := hgI _ (abs_le.1 hz.2)
      show (z 0 * w (z 1)) ^ 2 = g (z 1) ↔ _
      rw [mul_pow, hsq, mul_eq_right₀ (hg _ (abs_le.1 hz.2)).ne']
      simpa using sq_eq_sq_iff_abs_eq_abs (z 0) 1
  · obtain ⟨q₁, q₂, hq₁, hq, hq₂, hgq⟩ := hg
    have hnn : ∀ q ∈ Icc (-1 : ℝ) 1, q ∉ Ioo q₁ q₂ ↔ 0 ≤ g q := fun q hqI => by
      rw [← not_lt, not_iff_not]
      exact (hgq q hqI).1.symm
    have hle : ∀ q ∈ Icc (-1 : ℝ) 1, g q ≤ 0 ↔ q ∈ Icc q₁ q₂ := fun q hqI => by
      rw [le_iff_lt_or_eq, (hgq q hqI).1, (hgq q hqI).2]
      constructor
      · rintro (h | rfl | rfl)
        exacts [⟨h.1.le, h.2.le⟩, ⟨le_rfl, hq.le⟩, ⟨hq.le, le_rfl⟩]
      · rintro ⟨h, h'⟩
        rcases h.eq_or_lt with rfl | h
        · exact .inr (.inl rfl)
        rcases h'.eq_or_lt with rfl | h'
        exacts [.inr (.inr rfl), .inl ⟨h, h'⟩]
    obtain ⟨ρ, hρ, hinj, himg, hends⟩ := exists_square_of_caps hw hw0 hw1 hq₁ hq hq₂ fun q hqI => by
      rw [hwq q hqI, Real.sqrt_eq_zero', hle q hqI]
    refine ⟨ρ, hρ, hinj, himg.trans ?_, fun z hz => ?_⟩
    · ext z
      refine and_congr_right fun hz => ?_
      rw [hwq _ (abs_le.1 hz.2), Real.sqrt_le_iff, sq_abs]
      have hq₁I : q₁ ∈ Icc (-1 : ℝ) 1 := ⟨hq₁.le, (hq.trans hq₂).le⟩
      have hg₁ : g q₁ ≤ 0 := (hle q₁ hq₁I).2 ⟨le_rfl, hq.le⟩
      constructor
      · exact fun h => .inr ⟨⟨q₁, hq₁I, hg₁⟩, h.2⟩
      · rintro (h | h)
        · exact absurd (h.1 q₁ hq₁I) hg₁.not_gt
        · exact ⟨abs_nonneg _, h.2⟩
    · have hI : ρ z 1 ∈ Icc (-1 : ℝ) 1 :=
        abs_le.1 (himg.subset (mem_image_of_mem ρ hz)).1.2
      rw [← hends z hz, hnn _ hI, hwq _ hI]
      constructor
      · exact fun h => ⟨by rw [← h, Real.sqrt_sq_eq_abs], h ▸ sq_nonneg _⟩
      · rintro ⟨h, h'⟩
        rw [← sq_abs, h, Real.sq_sqrt h']

end FurtherProofs.DiscPair

end
