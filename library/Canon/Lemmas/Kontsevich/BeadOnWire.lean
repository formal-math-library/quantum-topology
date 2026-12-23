import Canon.Kontsevich.FinalFramedTangle
import Canon.Lemmas.Kontsevich.StringLinkTerms
import Canon.Lemmas.Kontsevich.HumpDegreeTwo
import Canon.Lemmas.Tangle.BeadOnWire
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# The chords of the bead on a wire

The horizontal chords of the bead on a wire, the maxima of the height on it, and the term of
degree one of its Kontsevich integral: the chord from the wire to the bead, whose coefficient is
the winding number of the bead around the wire.

## Main results

* `Kontsevich.BeadOnWire.numMaxima_wire`, `Kontsevich.BeadOnWire.numMaxima_bead`: the maxima.
* `Kontsevich.BeadOnWire.exists_adjacent_feet_of_isFeetOf`: a diagram of chords of the bead alone has
  an isolated chord.
* `Kontsevich.BeadOnWire.coefficient_strutWord`: the coefficient of the chord from the wire to
  the bead is `1`.
* `Kontsevich.BeadOnWire.unframedTerm_one`, `Kontsevich.BeadOnWire.term_zero_framing_one`: the
  term of degree one.
-/

noncomputable section

namespace Kontsevich.BeadOnWire

open Jacobi Jacobi.TangleSpace Set MeasureTheory
open finalFramedTangleIntegral (unframedTerm numMaxima height innerParameters IsChord coefficient
  deframed)
open stringLinkIntegral (IsFeetOf IsFeetCode feetDiagram selfChords foot)

theorem height_wire : height TangleB.beadOnWire 0 = fun s => s := rfl

theorem height_bead :
    height TangleB.beadOnWire 1 = fun s => 1 / 2 + Real.cos (2 * Real.pi * s) / 4 := rfl

/-- The wire has no maximum of the height. -/
theorem numMaxima_wire : numMaxima TangleB.beadOnWire 0 = 0 := by
  unfold numMaxima
  rw [height_wire]
  have h : {s : ℝ | s ∈ innerParameters 1 1 0 ∧ IsLocalMax (fun s : ℝ => s) s} = ∅ := by
    ext s
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro _ hmax
    exact one_ne_zero (hmax.hasDerivAt_eq_zero (hasDerivAt_id s))
  rw [h, Set.ncard_empty]

private theorem cos_injOn_half {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) (1 / 2))
    (ht : t ∈ Icc (0 : ℝ) (1 / 2))
    (h : Real.cos (2 * Real.pi * s) = Real.cos (2 * Real.pi * t)) : s = t := by
  have hp := Real.pi_pos
  have := Real.injOn_cos (x₁ := 2 * Real.pi * s) ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩
    (x₂ := 2 * Real.pi * t) ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩ h
  exact mul_left_cancel₀ (by positivity) this

/-- The bead has exactly one maximum of the height. -/
theorem numMaxima_bead : numMaxima TangleB.beadOnWire 1 = 1 := by
  have hpi := Real.pi_pos
  have hinner : innerParameters 1 1 1 = Ico (0 : ℝ) 1 := rfl
  unfold numMaxima
  rw [height_bead, hinner]
  have h : {s : ℝ | s ∈ Ico (0 : ℝ) 1 ∧
      IsLocalMax (fun s => 1 / 2 + Real.cos (2 * Real.pi * s) / 4) s} = {0} := by
    ext s
    rw [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨h0, h1⟩, hmax⟩
      have hd : HasDerivAt (fun s => 1 / 2 + Real.cos (2 * Real.pi * s) / 4)
          (-Real.sin (2 * Real.pi * s) * (2 * Real.pi) / 4) s := by
        have hθ : HasDerivAt (fun s : ℝ => 2 * Real.pi * s) (2 * Real.pi) s := by
          simpa using (hasDerivAt_id s).const_mul (2 * Real.pi)
        exact ((hθ.cos.div_const 4).const_add (1 / 2))
      have hsin : Real.sin (2 * Real.pi * s) = 0 := by
        have := hmax.hasDerivAt_eq_zero hd
        simpa [hpi.ne'] using this
      obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 hsin
      have e : (n : ℝ) = 2 * s := mul_right_cancel₀ hpi.ne' (by linarith)
      have hn0 : (0 : ℤ) ≤ n := by exact_mod_cast (by linarith : (0 : ℝ) ≤ n)
      have hn2 : n < 2 := by exact_mod_cast (by linarith : (n : ℝ) < 2)
      obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
      · simpa using e.symm
      · have hs : s = 1 / 2 := by push_cast at e; linarith
        subst hs
        exfalso
        obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hmax
        obtain ⟨t, ht0, htε, ht1⟩ : ∃ t : ℝ, 0 < t ∧ t < ε ∧ t < 1 / 2 := by
          refine ⟨min (ε / 2) (1 / 4), by positivity, ?_, ?_⟩
          · linarith [min_le_left (ε / 2) (1 / 4)]
          · linarith [min_le_right (ε / 2) (1 / 4)]
        have h2 := hball (y := 1 / 2 - t) (by
          rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
        simp only [show 2 * Real.pi * (1 / 2) = Real.pi by ring, Real.cos_pi] at h2
        have h3 : Real.cos (2 * Real.pi * (1 / 2 - t)) = Real.cos (2 * Real.pi * (1 / 2)) := by
          rw [show 2 * Real.pi * (1 / 2) = Real.pi by ring, Real.cos_pi]
          linarith [Real.neg_one_le_cos (2 * Real.pi * (1 / 2 - t))]
        have := cos_injOn_half ⟨by linarith, by linarith⟩ ⟨by norm_num, le_rfl⟩ h3
        linarith
    · rintro rfl
      refine ⟨⟨le_rfl, one_pos⟩, Filter.Eventually.of_forall fun t => ?_⟩
      change 1 / 2 + Real.cos (2 * Real.pi * t) / 4 ≤ 1 / 2 + Real.cos (2 * Real.pi * 0) / 4
      rw [mul_zero, Real.cos_zero]
      linarith [Real.cos_le_one (2 * Real.pi * t)]
  rw [h, Set.ncard_singleton]

/-- Two points of the bead at one height: their parameters `s < s'` add up to one, on either side
of `1/2`. -/
theorem eq_one_sub_of_height_eq {s s' : ℝ} (hs : s ∈ Ico (0 : ℝ) 1) (hs' : s' ∈ Ico (0 : ℝ) 1)
    (hlt : s < s') (h : height TangleB.beadOnWire 1 s = height TangleB.beadOnWire 1 s') :
    s < 1 / 2 ∧ s' = 1 - s := by
  rw [height_bead] at h
  have hc : Real.cos (2 * Real.pi * s) = Real.cos (2 * Real.pi * s') := by linarith
  have hflip : ∀ t : ℝ, Real.cos (2 * Real.pi * (1 - t)) = Real.cos (2 * Real.pi * t) := fun t => by
    rw [mul_sub, mul_one, Real.cos_two_pi_sub]
  rcases le_or_gt s' (1 / 2) with h1 | h1
  · exact absurd (cos_injOn_half ⟨hs.1, by linarith⟩ ⟨hs'.1, h1⟩ hc) hlt.ne
  · rcases le_or_gt s (1 / 2) with h2 | h2
    · have e := cos_injOn_half ⟨hs.1, h2⟩ ⟨by linarith [hs'.2], by linarith⟩
        (hc.trans (hflip s').symm)
      exact ⟨by linarith, by linarith⟩
    · have e := cos_injOn_half (s := 1 - s) (t := 1 - s') ⟨by linarith [hs.2], by linarith⟩
        ⟨by linarith [hs'.2], by linarith⟩ ((hflip s).trans (hc.trans (hflip s').symm))
      exact absurd (by linarith : s = s') hlt.ne

/-- A chord diagram of horizontal chords of the bead alone has an isolated chord: of the chord
nearest to the bottom of the bead the two feet are neighbours. -/
theorem exists_adjacent_feet_of_isFeetOf {d : ℕ} {τ : Fin (d + 1) → ℝ}
    {P : Fin (d + 1) → (Fin (1 + 1) × ℝ) × (Fin (1 + 1) × ℝ)}
    (hP : ∀ j, IsChord TangleB.beadOnWire (τ j) (P j))
    {W : Fin (1 + 1) → List (Fin (d + 1) × Bool)} (hW : IsFeetOf P W) (h : W 0 = []) :
    ∃ j l₁ l₂, W 1 = l₁ ++ (j, false) :: (j, true) :: l₂ := by
  have hfoot : ∀ f : Fin (d + 1) × Bool, (foot P f).1 = 1 := fun f => by
    rcases Fin.exists_fin_two.1 ⟨(foot P f).1, rfl⟩ with h0 | h1
    · have := ((hW 0).2 f).2 h0
      rw [h] at this
      exact absurd this List.not_mem_nil
    · exact h1
  have hc : ∀ j, (P j).1.2 < 1 / 2 ∧ (P j).2.2 = 1 - (P j).1.2 := fun j => by
    obtain ⟨h1, h2, h3, h4, h5⟩ := hP j
    have e1 : (P j).1.1 = 1 := hfoot (j, false)
    have e2 : (P j).2.1 = 1 := hfoot (j, true)
    rw [e1] at h1 h3
    rw [e2] at h2 h4
    have h6 : (P j).1.2 < (P j).2.2 := by
      have h7 : toLex (P j).1 < toLex (P j).2 := h5
      rw [Prod.Lex.toLex_lt_toLex] at h7
      rcases h7 with h7 | ⟨-, h7⟩
      · rw [e1, e2] at h7
        exact absurd h7 (lt_irrefl _)
      · exact h7
    exact eq_one_sub_of_height_eq h1 h2 h6 (h3.trans h4.symm)
  obtain ⟨j, -, hmax⟩ := Finset.exists_max_image Finset.univ (fun j => (P j).1.2)
    ⟨0, Finset.mem_univ _⟩
  have hmem : ∀ f, f ∈ W 1 := fun f => ((hW 1).2 f).2 (hfoot f)
  obtain ⟨l₁, t, ht⟩ := List.append_of_mem (hmem (j, false))
  have hpw := (hW 1).1
  rw [ht] at hpw
  obtain ⟨-, hpw2, hpw3⟩ := List.pairwise_append.1 hpw
  obtain ⟨hpw4, hpw5⟩ := List.pairwise_cons.1 hpw2
  have hin : ∀ f : Fin (d + 1) × Bool,
      ¬ ((P j).1.2 < (foot P f).2 ∧ (foot P f).2 < (P j).2.2) := by
    rintro ⟨j', b⟩ ⟨hb1, hb2⟩
    have h1 := hmax j' (Finset.mem_univ _)
    cases b
    · change (P j).1.2 < (P j').1.2 at hb1
      linarith
    · change (P j').2.2 < (P j).2.2 at hb2
      rw [(hc j).2, (hc j').2] at hb2
      linarith
  have hjlt : (P j).1.2 < (P j).2.2 := by linarith [(hc j).1, (hc j).2]
  have hjt : (j, true) ∈ t := by
    have h1 := hmem (j, true)
    rw [ht, List.mem_append, List.mem_cons] at h1
    rcases h1 with h1 | h1 | h1
    · exact absurd (hpw3 _ h1 (j, false) List.mem_cons_self) (not_lt.2 hjlt.le)
    · exact absurd h1 (by simp)
    · exact h1
  rcases t with _ | ⟨x, l₂⟩
  · exact absurd hjt List.not_mem_nil
  · have hx : x = (j, true) := by
      by_contra hx
      have hx2 : (j, true) ∈ l₂ := (List.mem_cons.1 hjt).resolve_left (Ne.symm hx)
      exact hin x ⟨hpw4 x List.mem_cons_self, (List.pairwise_cons.1 hpw5).1 _ hx2⟩
    exact ⟨j, l₁, l₂, hx ▸ ht⟩

/-- The word of the chord from the wire to the bead. -/
def strutWord : Fin (1 + 1) → List (Fin 1 × Bool) := ![[(0, false)], [(0, true)]]

theorem isFeetCode_strutWord : IsFeetCode strutWord := by
  unfold stringLinkIntegral.IsFeetCode strutWord
  refine ⟨fun i => ?_, fun i i' h => ?_, fun ⟨j, b⟩ => ?_⟩
  · fin_cases i <;> simp
  · fin_cases i <;> fin_cases i' <;> simp_all
  · obtain rfl : j = 0 := Subsingleton.elim _ _
    cases b
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩

private theorem eq_singleton {α : Type} {l : List α} {a : α} (hnd : l.Nodup)
    (h : ∀ b, b ∈ l ↔ b = a) : l = [a] :=
  List.perm_singleton.1 ((List.perm_ext_iff_of_nodup hnd (List.nodup_singleton a)).2
    (by simpa using h))

/-- A pairing with one chord has the diagram of the strut exactly when the chord goes from the
wire to the bead. -/
private theorem isFeetOf_strutWord_iff (P : Fin 1 → (Fin (1 + 1) × ℝ) × (Fin (1 + 1) × ℝ))
    (W : Fin (1 + 1) → List (Fin 1 × Bool)) (h0 : (P 0).1.1 = 0) (h1 : (P 0).2.1 = 1) :
    IsFeetOf P W ↔ W = strutWord := by
  have hmem : ∀ (i : Fin (1 + 1)) (f : Fin 1 × Bool),
      (foot P f).1 = i ↔ f ∈ strutWord i := by
    rintro i ⟨j, b⟩
    obtain rfl : j = 0 := Subsingleton.elim _ _
    fin_cases i <;> cases b <;> simp [stringLinkIntegral.foot, strutWord, h0, h1]
  constructor
  · intro h
    funext i
    have hnd : (W i).Nodup := (h i).1.imp fun hlt he => by
      rw [he] at hlt
      exact lt_irrefl _ hlt
    have hm : ∀ f, f ∈ W i ↔ f ∈ strutWord i := fun f => ((h i).2 f).trans (hmem i f)
    fin_cases i
    · exact eq_singleton hnd fun f => (hm f).trans (by simp [strutWord])
    · exact eq_singleton hnd fun f => (hm f).trans (by simp [strutWord])
  · rintro rfl i
    refine ⟨?_, fun f => (hmem i f).symm⟩
    fin_cases i <;> simp [strutWord]

/-- The velocity of the height along the bead. -/
private theorem deriv_height_bead (s : ℝ) : deriv (height TangleB.beadOnWire 1) s
    = -(Real.pi * Real.sin (2 * Real.pi * s) / 2) := by
  have hθ : HasDerivAt (fun s : ℝ => 2 * Real.pi * s) (2 * Real.pi) s := by
    simpa using (hasDerivAt_id s).const_mul (2 * Real.pi)
  rw [height_bead, ((hθ.cos.div_const 4).const_add (1 / 2)).deriv]
  ring

/-- The complex coordinate along the bead, which goes anticlockwise around the wire at `1`. -/
private theorem planar_bead (s : ℝ) : finalFramedTangleIntegral.planar TangleB.beadOnWire 1 s
    = ((1 + Real.cos (2 * Real.pi * s) / 2 : ℝ) : ℂ)
      + ((Real.sin (2 * Real.pi * s) / 2 : ℝ) : ℂ) * Complex.I :=
  (Complex.re_add_im _).symm

/-- The form of the chord from the wire to the point of parameter `s` of the bead, with its
sign. -/
private theorem sign_mul_chordForm {a s : ℝ} (hs : Real.sin (2 * Real.pi * s) ≠ 0) :
    finalFramedTangleIntegral.sign TangleB.beadOnWire (0, a)
        * finalFramedTangleIntegral.sign TangleB.beadOnWire (1, s)
        * finalFramedTangleIntegral.chordForm TangleB.beadOnWire ((0, a), (1, s))
      = (4 * Complex.I) * ((|Real.sin (2 * Real.pi * s)|⁻¹ : ℝ) : ℂ) := by
  have hpi := Real.pi_pos
  have hw : deriv (height TangleB.beadOnWire 0) a = 1 := by rw [height_wire]; simp
  have hp0 : finalFramedTangleIntegral.planar TangleB.beadOnWire 0 = fun _ => (1 : ℂ) :=
    funext fun t => Complex.ext rfl rfl
  have hθ : HasDerivAt (fun s : ℝ => 2 * Real.pi * s) (2 * Real.pi) s := by
    simpa using (hasDerivAt_id s).const_mul (2 * Real.pi)
  have hd : HasDerivAt (fun s => finalFramedTangleIntegral.planar TangleB.beadOnWire 1 s)
      (((-Real.sin (2 * Real.pi * s) * (2 * Real.pi) / 2 : ℝ) : ℂ)
        + ((Real.cos (2 * Real.pi * s) * (2 * Real.pi) / 2 : ℝ) : ℂ) * Complex.I) s := by
    simp only [planar_bead]
    exact ((hθ.cos.div_const 2).const_add 1).ofReal_comp.add
      ((hθ.sin.div_const 2).ofReal_comp.mul_const Complex.I)
  have hunit : (Real.cos (2 * Real.pi * s) : ℂ) + Real.sin (2 * Real.pi * s) * Complex.I ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    simp [-Complex.ofReal_cos, -Complex.ofReal_sin] at this
    exact hs this
  have hsC : (Real.sin (2 * Real.pi * s) : ℂ) ≠ 0 := by exact_mod_cast hs
  have hπC : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
  have key : finalFramedTangleIntegral.chordForm TangleB.beadOnWire ((0, a), (1, s))
      = -(4 * Complex.I) / (Real.sin (2 * Real.pi * s) : ℂ) := by
    unfold finalFramedTangleIntegral.chordForm finalFramedTangleIntegral.slope
    rw [hp0, deriv_const, hw, hd.deriv, deriv_height_bead, planar_bead]
    generalize Real.cos (2 * Real.pi * s) = c at hunit ⊢
    generalize Real.sin (2 * Real.pi * s) = n at hunit hsC ⊢
    have e1 : (1 : ℂ) - (((1 + c / 2 : ℝ) : ℂ) + ((n / 2 : ℝ) : ℂ) * Complex.I)
        = -((c : ℂ) + n * Complex.I) / 2 := by
      push_cast
      ring
    have e2 : ((-n * (2 * Real.pi) / 2 : ℝ) : ℂ) + ((c * (2 * Real.pi) / 2 : ℝ) : ℂ) * Complex.I
        = Real.pi * Complex.I * ((c : ℂ) + n * Complex.I) := by
      push_cast
      linear_combination (-(Real.pi : ℂ) * (n : ℂ)) * Complex.I_sq
    rw [e1, e2]
    generalize (c : ℂ) + n * Complex.I = A at hunit ⊢
    push_cast
    field_simp
    ring
  rw [key]
  unfold finalFramedTangleIntegral.sign
  rw [hw, if_neg (by norm_num), deriv_height_bead]
  rcases lt_or_gt_of_ne hs with h | h
  · rw [if_neg (by nlinarith), abs_of_neg h]
    push_cast
    field_simp
  · rw [if_pos (by nlinarith), abs_of_pos h]
    push_cast
    field_simp

private theorem isRegularLevel_iff (t : ℝ) :
    finalFramedTangleIntegral.IsRegularLevel TangleB.beadOnWire t
      ↔ t ∈ Ioo (0 : ℝ) 1 ∧ t ≠ 1 / 4 ∧ t ≠ 3 / 4 := by
  have hpi := Real.pi_pos
  constructor
  · rintro ⟨h0, h1, h⟩
    refine ⟨⟨h0, h1⟩, ?_, ?_⟩
    · intro e
      refine h 1 (1 / 2) ⟨by norm_num, by norm_num⟩ ?_ ?_
      · rw [height_bead]
        dsimp only
        rw [show 2 * Real.pi * (1 / 2) = Real.pi by ring, Real.cos_pi, e]
        norm_num
      · rw [deriv_height_bead, show 2 * Real.pi * (1 / 2) = Real.pi by ring, Real.sin_pi]
        ring
    · intro e
      refine h 1 0 ⟨le_rfl, one_pos⟩ ?_ ?_
      · rw [height_bead]
        dsimp only
        rw [mul_zero, Real.cos_zero, e]
        norm_num
      · rw [deriv_height_bead, mul_zero, Real.sin_zero]
        ring
  · rintro ⟨⟨h0, h1⟩, h4, h34⟩
    refine ⟨h0, h1, fun i s _ hh => ?_⟩
    fin_cases i
    · change deriv (height TangleB.beadOnWire 0) s ≠ 0
      rw [height_wire]
      simp
    · change deriv (height TangleB.beadOnWire 1) s ≠ 0
      rw [deriv_height_bead]
      intro hd
      have hsin : Real.sin (2 * Real.pi * s) = 0 := by
        have : Real.pi * Real.sin (2 * Real.pi * s) = 0 := by linarith
        exact (mul_eq_zero.1 this).resolve_left hpi.ne'
      change height TangleB.beadOnWire 1 s = t at hh
      rw [height_bead] at hh
      rcases Real.sin_eq_zero_iff_cos_eq.1 hsin with hc | hc <;> simp only [hc] at hh
      · exact h34 (by linarith)
      · exact h4 (by linarith)

private theorem sum_pairings {t : ℝ} (ht : t ∈ Ioo (1 / 4 : ℝ) (3 / 4)) :
    ∑ᶠ P ∈ {P : Fin 1 → (Fin (1 + 1) × ℝ) × (Fin (1 + 1) × ℝ) |
        (∀ j, IsChord TangleB.beadOnWire t (P j)) ∧ IsFeetOf P strutWord},
      ∏ j, (finalFramedTangleIntegral.sign TangleB.beadOnWire (P j).1
        * finalFramedTangleIntegral.sign TangleB.beadOnWire (P j).2
        * finalFramedTangleIntegral.chordForm TangleB.beadOnWire (P j))
      = 8 * Complex.I * (((√(1 - (4 * t - 2) ^ 2))⁻¹ : ℝ) : ℂ) := by
  have hpi := Real.pi_pos
  set s₀ := Real.arccos (4 * t - 2) / (2 * Real.pi) with hs₀
  have hθ : 2 * Real.pi * s₀ = Real.arccos (4 * t - 2) := by rw [hs₀]; field_simp
  have hu1 : -1 < 4 * t - 2 := by linarith [ht.1]
  have hu2 : 4 * t - 2 < 1 := by linarith [ht.2]
  have hcos : Real.cos (2 * Real.pi * s₀) = 4 * t - 2 := by
    rw [hθ, Real.cos_arccos hu1.le hu2.le]
  have hsin : Real.sin (2 * Real.pi * s₀) = √(1 - (4 * t - 2) ^ 2) := by
    rw [hθ, Real.sin_arccos]
  have hsin0 : 0 < Real.sin (2 * Real.pi * s₀) := by
    rw [hsin]
    exact Real.sqrt_pos.2 (by nlinarith)
  have h0 : 0 < s₀ := div_pos (Real.arccos_pos.2 hu2) (by positivity)
  have h12 : s₀ < 1 / 2 := by
    have h2 : Real.arccos (4 * t - 2) < Real.pi := (Real.arccos_le_pi _).lt_of_ne fun e => by
      rw [hθ, e, Real.cos_pi] at hcos
      linarith
    rw [hs₀, div_lt_iff₀ (by positivity)]
    linarith
  have hflip : 2 * Real.pi * (1 - s₀) = 2 * Real.pi - 2 * Real.pi * s₀ := by ring
  let P₀ : Fin 1 → (Fin (1 + 1) × ℝ) × (Fin (1 + 1) × ℝ) := fun _ => ((0, t), (1, s₀))
  let P₁ : Fin 1 → (Fin (1 + 1) × ℝ) × (Fin (1 + 1) × ℝ) := fun _ => ((0, t), (1, 1 - s₀))
  have hne : P₀ ≠ P₁ := fun e => by
    have : s₀ = 1 - s₀ := congrArg (fun q => (q (0 : Fin 1)).2.2) e
    linarith
  have hchord : ∀ s ∈ Ico (0 : ℝ) 1, Real.cos (2 * Real.pi * s) = 4 * t - 2 →
      IsChord TangleB.beadOnWire t ((0, t), (1, s)) := by
    intro s hs hc
    refine ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, hs, rfl, ?_, ?_⟩
    · rw [height_bead]
      dsimp only
      rw [hc]
      ring
    · exact Prod.Lex.toLex_lt_toLex.2 (Or.inl (by simp))
  have hset : {P : Fin 1 → (Fin (1 + 1) × ℝ) × (Fin (1 + 1) × ℝ) |
      (∀ j, IsChord TangleB.beadOnWire t (P j)) ∧ IsFeetOf P strutWord} = {P₀, P₁} := by
    ext P
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hc, hf⟩
      have e1 : (P 0).1.1 = 0 := ((hf 0).2 (0, false)).1 (by simp [strutWord])
      have e2 : (P 0).2.1 = 1 := ((hf 1).2 (0, true)).1 (by simp [strutWord])
      obtain ⟨-, h2, h3, h4, -⟩ := hc 0
      rw [e1] at h3
      rw [e2] at h2 h4
      rw [height_wire] at h3
      have hP : P 0 = ((0, t), (1, (P 0).2.2)) :=
        Prod.ext (Prod.ext e1 h3) (Prod.ext e2 rfl)
      change (P 0).2.2 ∈ Ico (0 : ℝ) 1 at h2
      rw [height_bead] at h4
      dsimp only at h4
      have hc : Real.cos (2 * Real.pi * (P 0).2.2) = Real.cos (2 * Real.pi * s₀) := by linarith
      rcases le_or_gt (P 0).2.2 (1 / 2) with h | h
      · left
        funext j
        obtain rfl : j = 0 := Subsingleton.elim _ _
        rw [hP, cos_injOn_half ⟨h2.1, h⟩ ⟨h0.le, h12.le⟩ hc]
      · right
        funext j
        obtain rfl : j = 0 := Subsingleton.elim _ _
        have e := cos_injOn_half (s := 1 - (P 0).2.2) (t := s₀)
          ⟨by linarith [h2.2], by linarith⟩ ⟨h0.le, h12.le⟩
          (by rw [mul_sub, mul_one, Real.cos_two_pi_sub]; exact hc)
        rw [hP, show (P 0).2.2 = 1 - s₀ by linarith]
    · rintro (rfl | rfl)
      · exact ⟨fun j => hchord s₀ ⟨h0.le, by linarith⟩ hcos,
          (isFeetOf_strutWord_iff P₀ strutWord rfl rfl).2 rfl⟩
      · exact ⟨fun j => hchord (1 - s₀) ⟨by linarith, by linarith⟩
            (by rw [hflip, Real.cos_two_pi_sub, hcos]),
          (isFeetOf_strutWord_iff P₁ strutWord rfl rfl).2 rfl⟩
  rw [hset, finsum_mem_pair hne, Fin.prod_univ_one, Fin.prod_univ_one]
  change finalFramedTangleIntegral.sign TangleB.beadOnWire (0, t)
        * finalFramedTangleIntegral.sign TangleB.beadOnWire (1, s₀)
        * finalFramedTangleIntegral.chordForm TangleB.beadOnWire ((0, t), (1, s₀))
      + finalFramedTangleIntegral.sign TangleB.beadOnWire (0, t)
        * finalFramedTangleIntegral.sign TangleB.beadOnWire (1, 1 - s₀)
        * finalFramedTangleIntegral.chordForm TangleB.beadOnWire ((0, t), (1, 1 - s₀)) = _
  have hs1 : Real.sin (2 * Real.pi * (1 - s₀)) = -Real.sin (2 * Real.pi * s₀) := by
    rw [hflip, Real.sin_two_pi_sub]
  rw [sign_mul_chordForm hsin0.ne', sign_mul_chordForm (by rw [hs1]; linarith), hs1, abs_neg,
    abs_of_pos hsin0, hsin]
  ring

/-- The integral of the sum of the pairings over the heights: the winding number of the bead
around the wire, times `2πi`. -/
theorem coefficient_strutWord : coefficient TangleB.beadOnWire 1 strutWord = 1 := by
  unfold finalFramedTangleIntegral.coefficient
  let g : ℝ → ℂ := fun t => ∑ᶠ P ∈ {P : Fin 1 → (Fin (1 + 1) × ℝ) × (Fin (1 + 1) × ℝ) |
      (∀ j, IsChord TangleB.beadOnWire t (P j)) ∧ IsFeetOf P strutWord},
    ∏ j, (finalFramedTangleIntegral.sign TangleB.beadOnWire (P j).1
      * finalFramedTangleIntegral.sign TangleB.beadOnWire (P j).2
      * finalFramedTangleIntegral.chordForm TangleB.beadOnWire (P j))
  let A : Set ℝ := {t | finalFramedTangleIntegral.IsRegularLevel TangleB.beadOnWire t}
  have hfun : ∀ τ : Fin 1 → ℝ,
      (∑ᶠ P ∈ {P : Fin 1 → (Fin (1 + 1) × ℝ) × (Fin (1 + 1) × ℝ) |
          (∀ j, IsChord TangleB.beadOnWire (τ j) (P j)) ∧ IsFeetOf P strutWord},
        ∏ j, (finalFramedTangleIntegral.sign TangleB.beadOnWire (P j).1
          * finalFramedTangleIntegral.sign TangleB.beadOnWire (P j).2
          * finalFramedTangleIntegral.chordForm TangleB.beadOnWire (P j))) = g (τ 0) := by
    intro τ
    have : ∀ j, τ j = τ 0 := fun j => congrArg τ (Subsingleton.elim j 0)
    simp only [g, this]
  have hset : {τ : Fin 1 → ℝ | StrictAnti τ ∧
      ∀ j, finalFramedTangleIntegral.IsRegularLevel TangleB.beadOnWire (τ j)} =
      (MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' A := by
    ext τ
    refine ⟨fun h => h.2 _, fun h => ⟨Subsingleton.strictAnti τ, fun j => ?_⟩⟩
    rw [Subsingleton.elim j default]
    exact h
  have hint : ∫ t in A, g t = 2 * (Real.pi : ℂ) * Complex.I := by
    have hsub : Ioo (1 / 4 : ℝ) (3 / 4) ⊆ A := fun t ht =>
      (isRegularLevel_iff t).2 ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, ht.1.ne', ht.2.ne⟩
    rw [MeasureTheory.setIntegral_eq_of_subset_of_forall_sdiff_eq_zero ?_ hsub ?_]
    · have hd : ∀ x ∈ Ioo (1 / 4 : ℝ) (3 / 4), HasDerivAt (fun x => Real.arcsin (4 * x - 2) / 4)
          ((√(1 - (4 * x - 2) ^ 2))⁻¹) x := fun x hx => by
        have h1 : HasDerivAt (fun x : ℝ => 4 * x - 2) 4 x := by
          simpa using ((hasDerivAt_id x).const_mul 4).sub_const 2
        have h2 := ((Real.hasDerivAt_arcsin (x := 4 * x - 2) (by linarith [hx.1])
          (by linarith [hx.2])).comp x h1).div_const 4
        convert h2 using 1 <;> first | rfl | ring
      have hc : ContinuousOn (fun x : ℝ => Real.arcsin (4 * x - 2) / 4)
          (Icc (1 / 4) (3 / 4)) := by fun_prop
      have hi : IntervalIntegrable (fun x : ℝ => (√(1 - (4 * x - 2) ^ 2))⁻¹) volume
          (1 / 4) (3 / 4) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).2
          (intervalIntegral.integrableOn_deriv_of_nonneg hc hd fun x _ => by positivity)
      have hval := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num) hc hd hi
      rw [intervalIntegral.integral_of_le (by norm_num),
        MeasureTheory.integral_Ioc_eq_integral_Ioo] at hval
      rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioo fun t ht => sum_pairings ht,
        MeasureTheory.integral_const_mul, integral_complex_ofReal, hval,
        show (4 : ℝ) * (3 / 4) - 2 = 1 by norm_num, show (4 : ℝ) * (1 / 4) - 2 = -1 by norm_num,
        Real.arcsin_neg, Real.arcsin_one]
      push_cast
      ring
    · have hA : A = Ioo (0 : ℝ) 1 \ {1 / 4, 3 / 4} := by
        ext t
        simp [A, isRegularLevel_iff]
      rw [hA]
      exact measurableSet_Ioo.diff ((measurableSet_singleton _).insert _)
    · rintro t ⟨htA, htI⟩
      obtain ⟨-, hne1, hne2⟩ := (isRegularLevel_iff t).1 htA
      refine finsum_mem_eq_zero_of_forall_eq_zero fun P hP => ?_
      exfalso
      obtain ⟨hc, hf⟩ := hP
      have e2 : (P 0).2.1 = 1 := ((hf 1).2 (0, true)).1 (by simp [strutWord])
      obtain ⟨-, -, -, h4, -⟩ := hc 0
      rw [e2, height_bead] at h4
      dsimp only at h4
      have h5 := Real.neg_one_le_cos (2 * Real.pi * (P 0).2.2)
      have h6 := Real.cos_le_one (2 * Real.pi * (P 0).2.2)
      exact htI ⟨lt_of_le_of_ne (by linarith) (Ne.symm hne1), lt_of_le_of_ne (by linarith) hne2⟩
  simp only [hfun]
  rw [hset]
  have hmp := (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).setIntegral_preimage_emb
    (MeasurableEquiv.funUnique (Fin 1) ℝ).measurableEmbedding g A
  refine (congrArg (fun x => ((2 * (Real.pi : ℂ) * Complex.I)⁻¹) ^ 1 * x)
    (hmp.trans hint)).trans ?_
  rw [pow_one, inv_mul_cancel₀]
  simp [Real.pi_ne_zero]

/-- Before the framing and the normalisation, the term of degree one is the chord from the wire to
the bead, with the coefficient `1`. -/
theorem unframedTerm_one : unframedTerm TangleB.beadOnWire 1 =
    of ℂ (finalFramedTangleIntegral.kind 1 1) (feetDiagram strutWord isFeetCode_strutWord) := by
  unfold finalFramedTangleIntegral.unframedTerm
  rw [finsum_eq_single _ strutWord, coefficient_strutWord, one_smul]
  · have hself : selfChords strutWord = ∅ := by decide
    unfold finalFramedTangleIntegral.deframed
    rw [hself, Finset.powerset_empty, Finset.sum_singleton, Finset.card_empty, pow_zero, one_smul,
      stringLinkIntegral.isolated_empty]
    unfold finalFramedTangleIntegral.ofFeet
    rw [dif_pos isFeetCode_strutWord]
  · intro W hW
    by_cases hex : ∃ (τ : Fin 1 → ℝ) (P : Fin 1 → (Fin (1 + 1) × ℝ) × (Fin (1 + 1) × ℝ)),
        (∀ j, IsChord TangleB.beadOnWire (τ j) (P j)) ∧ IsFeetOf P W
    · obtain ⟨τ, P, hP, hF⟩ := hex
      by_cases h : W 0 = []
      · obtain ⟨j, l₁, l₂, hl⟩ := exists_adjacent_feet_of_isFeetOf hP hF h
        obtain rfl : j = 0 := Fin.fin_one_eq_zero _
        have hl1 : W 1 = [(0, false), (0, true)] := by
          have hnd : (W 1).Nodup := (hF 1).1.imp fun hlt he => by
            rw [he] at hlt
            exact lt_irrefl _ hlt
          rw [hl] at hnd ⊢
          have e1 : l₁ = [] := List.eq_nil_iff_forall_not_mem.2 fun x hx => by
            rcases x with ⟨k, b⟩
            obtain rfl : k = 0 := Fin.fin_one_eq_zero _
            cases b <;> exact (List.nodup_append.1 hnd).2.2 _ hx _ (by simp) rfl
          have e2 : l₂ = [] := List.eq_nil_iff_forall_not_mem.2 fun x hx => by
            subst e1
            rcases x with ⟨k, b⟩
            obtain rfl : k = 0 := Fin.fin_one_eq_zero _
            cases b <;> simp_all
          rw [e1, e2]
          rfl
        have hW2 : W = ![[], [(0, false), (0, true)]] := by
          funext i
          fin_cases i
          · exact h
          · exact hl1
        subst hW2
        have hs : selfChords (![[], [(0, false), (0, true)]] :
            Fin (1 + 1) → List (Fin 1 × Bool)) = {0} := by decide
        have hi : stringLinkIntegral.isolated (![[], [(0, false), (0, true)]] :
            Fin (1 + 1) → List (Fin 1 × Bool)) {0} = ![[], [(0, false), (0, true)]] := by decide
        have hp : ({0} : Finset (Fin 1)).powerset = {∅, {0}} := by decide
        unfold finalFramedTangleIntegral.deframed
        rw [hs, hp, Finset.sum_insert (by decide), Finset.sum_singleton, hi,
          stringLinkIntegral.isolated_empty]
        simp
      · exfalso
        obtain ⟨-, -, h3, h4, h5⟩ := hP 0
        have h7 : toLex (P 0).1 < toLex (P 0).2 := h5
        rw [Prod.Lex.toLex_lt_toLex] at h7
        rcases Fin.exists_fin_two.1 ⟨(P 0).1.1, rfl⟩ with e1 | e1 <;>
          rcases Fin.exists_fin_two.1 ⟨(P 0).2.1, rfl⟩ with e2 | e2
        · rw [e1, height_wire] at h3
          rw [e2, height_wire] at h4
          rcases h7 with h7 | ⟨-, h7⟩
          · rw [e1, e2] at h7
            exact absurd h7 (lt_irrefl _)
          · dsimp only at h3 h4
            linarith
        · exact hW ((isFeetOf_strutWord_iff P W e1 e2).1 hF)
        · rcases h7 with h7 | ⟨h7, -⟩
          · rw [e1, e2] at h7
            exact absurd h7 (by decide)
          · rw [e1, e2] at h7
            exact absurd h7 (by decide)
        · obtain ⟨f, hf⟩ := List.exists_mem_of_ne_nil _ h
          have := ((hF 0).2 f).1 hf
          rcases f with ⟨j, b⟩
          obtain rfl : j = 0 := Subsingleton.elim _ _
          cases b <;> simp [stringLinkIntegral.foot, e1, e2] at this
    · have h0 : coefficient TangleB.beadOnWire 1 W = 0 := by
        unfold finalFramedTangleIntegral.coefficient
        rw [MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero, mul_zero]
        intro τ _
        exact finsum_mem_eq_zero_of_forall_eq_zero fun P hP => (hex ⟨τ, P, hP⟩).elim
      rw [h0, zero_smul]

private theorem act_one_apply_one {κ : Fin (1 + 1) → SiteKind} (i : Fin (1 + 1))
    (hi : κ i = SiteKind.interval ∨ κ i = SiteKind.circle) {x : ℕ → ClosedSpace ℂ} (h0 : x 0 = 1)
    (h1 : x 1 = 0) (y : ℕ → TangleSpace ℂ κ) :
    finalFramedTangleIntegral.act κ i hi x y 1 = y 1 := by
  unfold finalFramedTangleIntegral.act
  have h : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := by decide
  rw [h, Finset.sum_insert (by decide), Finset.sum_singleton, h0, h1, map_zero,
    LinearMap.zero_apply, add_zero]
  exact connSum_empty_left ℂ _ i _ _

/-- With the framings zero the term of degree one is not changed by framing and normalisation. -/
theorem term_zero_framing_one :
    (finalFramedTangleIntegral TangleB.beadOnWire 0).1 1
      = unframedTerm TangleB.beadOnWire 1 := by
  change finalFramedTangleIntegral.term TangleB.beadOnWire 0 1 = _
  have hfin : List.finRange (1 + 1) = [(0 : Fin (1 + 1)), 1] := rfl
  have hw : ∀ w : ℤ, w = 0 → stringLinkIntegral.framingFactor w 1 = 0 := by
    rintro w rfl
    rw [stringLinkIntegral.framingFactor_zero, if_neg one_ne_zero]
  unfold finalFramedTangleIntegral.term
  rw [hfin, List.foldr_cons, List.foldr_cons, List.foldr_nil,
    act_one_apply_one _ _ (stringLinkIntegral.humpPower_apply_zero _)
      (stringLinkIntegral.humpPower_apply_one _),
    act_one_apply_one _ _ (stringLinkIntegral.humpPower_apply_zero _)
      (stringLinkIntegral.humpPower_apply_one _)]
  unfold finalFramedTangleIntegral.framedTerm
  simp only [hfin, List.foldr_cons, List.foldr_nil, Pi.zero_apply]
  rw [
    act_one_apply_one _ _ (stringLinkIntegral.framingFactor_apply_zero _) (hw _ rfl),
    act_one_apply_one _ _ (stringLinkIntegral.framingFactor_apply_zero _) (hw _ rfl)]

end Kontsevich.BeadOnWire

end
