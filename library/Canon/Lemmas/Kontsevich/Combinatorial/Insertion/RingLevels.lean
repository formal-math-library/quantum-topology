/-
The levels of a closed tangle with a small ring round a descending strand.
-/
import Canon.Lemmas.Kontsevich.Combinatorial.Insertion.LevelLists
import Canon.Lemmas.Knot.DiscCircle
import Canon.Lemmas.Tangle.MorseWordWindow
import Canon.Lemmas.Tangle.WordBranches
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# The levels of a ring round a descending strand

A ring with one highest and one lowest point on the right of a descending strand, at the heights
of the parameters `-b` and `b` of the strand, crosses it in the projection at the heights of the
parameters `-q` and `q`, over it at the upper one and under it at the lower one.

## Main definitions

* `Kontsevich.Insertion.ringCurve`: the ring.
* `Kontsevich.Insertion.IsRingPicture`: a tangle, and the same with a ring added inside a band.

## Main results

* `IsRingPicture.exists_levelLists`: the points of a level of the band.
* `IsRingPicture.isLevelWord_out`, `isLevelWord_in`: the regular levels.
-/

open Set TangleB Autonomous.WordCat
open scoped Real ContDiff

noncomputable section

namespace Kontsevich.Insertion

/-- The ring with the semi-axes `a` and `b`, moved to the right by `c`, round the curve `γ` at
its parameter `0`, with the period `1`. -/
def ringCurve (γ : ℝ → ℝ × ℝ × ℝ) (a b c u : ℝ) : ℝ × ℝ × ℝ :=
  γ (-(b * Real.sin (2 * π * u))) +
    (c + a * Real.cos (2 * π * u), -(a * Real.sin (2 * π * u)), 0)

variable {k : ℕ}

/-- The tangle `T'` is the tangle `T` with a ring round the component `i` at the parameter `τ₀`,
where it descends, inside a window and a band of heights in which `T` has only this strand,
between the words `L` and `R`. -/
structure IsRingPicture (T : TangleB 0 k) (T' : TangleB 0 (k + 1)) (i : Fin k)
    (τ₀ a b c ρ u v : ℝ) (L R : List Bool) : Prop where
  /-- The old components. -/
  circle_castSucc : ∀ d, T'.circle (Fin.castSucc d) = T.circle d
  /-- The ring. -/
  circle_last : T'.circle (Fin.last k) = ringCurve (fun s => T.circle i (τ₀ + s)) a b c
  /-- The same width. -/
  width_eq : T'.width = T.width
  /-- The same height. -/
  height_eq : T'.height = T.height
  /-- The ring spans a range of parameters. -/
  b_pos : 0 < b
  /-- The ring is inside the band. -/
  b_lt : b < ρ
  /-- The ring is moved to the right. -/
  c_pos : 0 < c
  /-- The ring still meets the strand in the projection. -/
  c_lt : c < a
  /-- The window lies in the box. -/
  u_pos : 0 < u
  /-- The window lies in the box. -/
  v_lt : v < T.width
  /-- In the band the strand descends and stays well inside the window. -/
  strand : ∀ s, |s| ≤ ρ → (deriv (T.circle i) (τ₀ + s)).2.2 < 0 ∧
    ∀ e, |e| ≤ 2 * a → u < (T.circle i (τ₀ + s)).1 + e ∧ (T.circle i (τ₀ + s)).1 + e < v
  /-- In the band the tangle has the words `L` and `R` beside the window and only the strand in
  it. -/
  band : ∀ z ∈ Icc (T.circle i (τ₀ + ρ)).2.2 (T.circle i (τ₀ - ρ)).2.2,
    T.IsLevelWord 0 u z L ∧ T.IsLevelWord v T.width z R ∧
      ∀ j ∈ T.levelJets u v z, ∃ s, |s| ≤ ρ ∧
        j = (T.circle i (τ₀ + s), deriv (T.circle i) (τ₀ + s))

/-- The parameter at which the strand crosses the ring. -/
def crossParam (a b c : ℝ) : ℝ := b * √(1 - (c / a) ^ 2)

namespace IsRingPicture

variable {T : TangleB 0 k} {T' : TangleB 0 (k + 1)} {i : Fin k} {τ₀ a b c ρ u v : ℝ}
  {L R : List Bool} (h : IsRingPicture T T' i τ₀ a b c ρ u v L R)

/-- The strand at a parameter, with its velocity. -/
def strandJet (T : TangleB 0 k) (i : Fin k) (τ₀ s : ℝ) : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) :=
  (T.circle i (τ₀ + s), deriv (T.circle i) (τ₀ + s))

/-- The point of the ring at the height of the parameter `s` of the strand with the cosine `C`,
with its velocity. -/
def ringJet (T : TangleB 0 k) (i : Fin k) (τ₀ a b c s C : ℝ) :
    (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) :=
  (T.circle i (τ₀ + s) + (c + a * C, a * (s / b), 0),
    (-(2 * π * (b * C))) • deriv (T.circle i) (τ₀ + s) +
      (2 * π * (a * (s / b)), -(2 * π * (a * C)), 0))

include h

/-- The parameters of the ring stay in the band. -/
theorem abs_param_le (u' : ℝ) : |-(b * Real.sin u')| ≤ b := by
  rw [abs_neg, abs_mul, abs_of_pos h.b_pos]
  exact mul_le_of_le_one_right h.b_pos.le (Real.abs_sin_le_one u')

/-- The height falls along the band. -/
theorem strictAntiOn_height : StrictAntiOn (fun s => (T.circle i (τ₀ + s)).2.2) (Icc (-ρ) ρ) := by
  have hd : ∀ s, HasDerivAt (fun s => (T.circle i (τ₀ + s)).2.2)
      (deriv (T.circle i) (τ₀ + s)).2.2 s := fun s =>
    HasDerivAt.comp_const_add τ₀ s (hasStrictDerivAt_height T i (τ₀ + s)).hasDerivAt
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (fun s _ => (hd s).continuousAt.continuousWithinAt) fun s hs => ?_
  rw [(hd s).deriv]
  rw [interior_Icc] at hs
  exact (h.strand s (abs_le.2 ⟨hs.1.le, hs.2.le⟩)).1

/-- Equal heights in the band have equal parameters. -/
theorem eq_of_height_eq {s s' : ℝ} (hs : |s| ≤ ρ) (hs' : |s'| ≤ ρ)
    (he : (T.circle i (τ₀ + s)).2.2 = (T.circle i (τ₀ + s')).2.2) : s = s' :=
  h.strictAntiOn_height.injOn (abs_le.1 hs) (abs_le.1 hs') he

/-- The height of a parameter of the band lies in the band. -/
theorem height_mem {s : ℝ} (hs : |s| ≤ ρ) : (T.circle i (τ₀ + s)).2.2 ∈
    Icc (T.circle i (τ₀ + ρ)).2.2 (T.circle i (τ₀ - ρ)).2.2 := by
  have hρ : 0 ≤ ρ := (abs_nonneg s).trans hs
  obtain ⟨h0, h1⟩ := abs_le.1 hs
  exact ⟨h.strictAntiOn_height.antitoneOn ⟨h0, h1⟩ ⟨by linarith, le_rfl⟩ h1, by
    simpa [sub_eq_add_neg] using
      h.strictAntiOn_height.antitoneOn ⟨le_rfl, by linarith⟩ ⟨h0, h1⟩ h0⟩

/-- The velocity along the ring. -/
theorem hasDerivAt_ringCurve (u' : ℝ) :
    HasDerivAt (ringCurve (fun s => T.circle i (τ₀ + s)) a b c)
      ((-(2 * π * (b * Real.cos (2 * π * u')))) •
          deriv (T.circle i) (τ₀ + -(b * Real.sin (2 * π * u'))) +
        (2 * π * (a * -Real.sin (2 * π * u')), -(2 * π * (a * Real.cos (2 * π * u'))), 0)) u' := by
  have _ := h
  have hlin : HasDerivAt (fun x : ℝ => 2 * π * x) (2 * π) u' := by
    simpa using (hasDerivAt_id u').const_mul (2 * π)
  have hsin : HasDerivAt (fun x : ℝ => Real.sin (2 * π * x))
      (Real.cos (2 * π * u') * (2 * π)) u' :=
    (Real.hasDerivAt_sin _).comp u' hlin
  have hcos : HasDerivAt (fun x : ℝ => Real.cos (2 * π * x))
      (-Real.sin (2 * π * u') * (2 * π)) u' :=
    (Real.hasDerivAt_cos _).comp u' hlin
  have hg : HasDerivAt (T.circle i)
      (deriv (T.circle i) (τ₀ + -(b * Real.sin (2 * π * u'))))
      (τ₀ + -(b * Real.sin (2 * π * u'))) :=
    ((T.circle_contDiff i).differentiable (by simp) _).hasDerivAt
  have h1 := hg.scomp u' (((hsin.const_mul b).neg).const_add τ₀)
  have h2 : HasDerivAt (fun x : ℝ => ((c + a * Real.cos (2 * π * x),
      -(a * Real.sin (2 * π * x)), (0 : ℝ)) : ℝ × ℝ × ℝ))
      (a * (-Real.sin (2 * π * u') * (2 * π)),
        (-(a * (Real.cos (2 * π * u') * (2 * π))), (0 : ℝ))) u' :=
    ((hcos.const_mul a).const_add c).prodMk
      ((hsin.const_mul a).neg.prodMk (hasDerivAt_const u' 0))
  refine (h1.add h2).congr_deriv ?_
  rw [show b * (Real.cos (2 * π * u') * (2 * π)) = 2 * π * (b * Real.cos (2 * π * u')) by ring,
    show a * (-Real.sin (2 * π * u') * (2 * π)) = 2 * π * (a * -Real.sin (2 * π * u')) by ring,
    show a * (Real.cos (2 * π * u') * (2 * π)) = 2 * π * (a * Real.cos (2 * π * u')) by ring]

/-- A point of the ring, with its velocity, is the one of a height and a cosine. -/
theorem ring_eq_ringJet (u' : ℝ) :
    (T'.circle (Fin.last k) u', deriv (T'.circle (Fin.last k)) u') =
      ringJet T i τ₀ a b c (-(b * Real.sin (2 * π * u'))) (Real.cos (2 * π * u')) := by
  rw [h.circle_last, (h.hasDerivAt_ringCurve u').deriv]
  have hb := h.b_pos.ne'
  have e : -(b * Real.sin (2 * π * u')) / b = -Real.sin (2 * π * u') := by field_simp
  simp [ringJet, ringCurve, e]

/-- The points of the tangle with the ring. -/
theorem mem_jets_iff {j : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} :
    j ∈ T'.jets ↔ j ∈ T.jets ∨
      ∃ u', j = (T'.circle (Fin.last k) u', deriv (T'.circle (Fin.last k)) u') := by
  constructor
  · rintro (⟨m, -⟩ | ⟨d, t, rfl⟩)
    · exact m.elim0
    · induction d using Fin.lastCases with
      | last => exact Or.inr ⟨t, rfl⟩
      | cast d => exact Or.inl (Or.inr ⟨d, t, by rw [h.circle_castSucc]⟩)
  · rintro ((⟨m, -⟩ | ⟨d, t, rfl⟩) | ⟨t, rfl⟩)
    · exact m.elim0
    · exact Or.inr ⟨Fin.castSucc d, t, by rw [h.circle_castSucc]⟩
    · exact Or.inr ⟨Fin.last k, t, rfl⟩

/-- The old points are points of the tangle with the ring. -/
theorem mem_jets_of_mem {j : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hj : j ∈ T.jets) : j ∈ T'.jets :=
  h.mem_jets_iff.2 (Or.inl hj)

/-- The points of the ring lie in the band. -/
theorem height_ring_mem (u' : ℝ) : (T'.circle (Fin.last k) u').2.2 ∈
    Ioo (T.circle i (τ₀ + ρ)).2.2 (T.circle i (τ₀ - ρ)).2.2 := by
  have he := congrArg (fun j => j.1.2.2) (h.ring_eq_ringJet u')
  simp only [ringJet, Prod.snd_add, add_zero] at he
  rw [he]
  obtain ⟨h0, h1⟩ := abs_le.1 (h.abs_param_le (2 * π * u'))
  have hρ := h.b_lt
  have hb := h.b_pos
  exact ⟨h.strictAntiOn_height ⟨by linarith, by linarith⟩ ⟨by linarith, le_rfl⟩ (by linarith), by
    simpa [sub_eq_add_neg] using h.strictAntiOn_height ⟨le_rfl, by linarith⟩
      ⟨by linarith, by linarith⟩ (show -ρ < -(b * Real.sin (2 * π * u')) by linarith)⟩

/-- The points of the ring at the height of a parameter of the band. -/
theorem exists_ring_iff {s : ℝ} (hs : |s| ≤ ρ) {j : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} :
    ((∃ u', j = (T'.circle (Fin.last k) u', deriv (T'.circle (Fin.last k)) u')) ∧
        j.1.2.2 = (T.circle i (τ₀ + s)).2.2) ↔
      ∃ C, C ^ 2 = 1 - (s / b) ^ 2 ∧ j = ringJet T i τ₀ a b c s C := by
  have hb := h.b_pos.ne'
  constructor
  · rintro ⟨⟨u', rfl⟩, he⟩
    rw [h.ring_eq_ringJet] at he ⊢
    simp only [ringJet, Prod.snd_add, add_zero] at he
    obtain rfl := h.eq_of_height_eq ((h.abs_param_le _).trans h.b_lt.le) hs he
    refine ⟨_, ?_, rfl⟩
    rw [neg_div, mul_div_assoc, neg_sq]
    field_simp
    linarith [Real.sin_sq_add_cos_sq (2 * π * u')]
  · rintro ⟨C, hC, rfl⟩
    obtain ⟨θ, hθ⟩ := Knot.exists_eq_cos_add_sin_mul_I (u := (⟨C, -(s / b)⟩ : ℂ)) (by
      rw [Complex.norm_eq_sqrt_sq_add_sq]
      simp [hC])
    have hc : C = Real.cos θ := by
      simpa [← Complex.ofReal_cos, ← Complex.ofReal_sin] using congrArg Complex.re hθ
    have hsn : -(s / b) = Real.sin θ := by
      simpa [← Complex.ofReal_cos, ← Complex.ofReal_sin] using congrArg Complex.im hθ
    refine ⟨⟨θ / (2 * π), ?_⟩, by simp [ringJet]⟩
    rw [h.ring_eq_ringJet, show 2 * π * (θ / (2 * π)) = θ by field_simp, ← hsn, ← hc]
    congr 1
    field_simp

/-- **The points of a level of the band.** They are those of `T` beside the window and, in it, the
strand and the points of the ring. -/
theorem exists_levelLists {s : ℝ} (hs : |s| ≤ ρ) :
    ∃ jL jR, jetSigns jL = L ∧ jetSigns jR = R ∧
      (∀ A, (jL ++ A ++ jR).Pairwise (fun j j' => j.1.1 < j'.1.1) ↔
        A.Pairwise (fun j j' => j.1.1 < j'.1.1) ∧
          (∀ j ∈ A, ∀ j' ∈ jL, j'.1.1 < j.1.1) ∧ ∀ j ∈ A, ∀ j' ∈ jR, j.1.1 < j'.1.1) ∧
      (∀ j ∈ jL, j.1.1 < u ∧ j.2.2.2 ≠ 0) ∧ (∀ j ∈ jR, v < j.1.1 ∧ j.2.2.2 ≠ 0) ∧
      (jL.Pairwise fun j j' => j.1.1 < j'.1.1) ∧ (jR.Pairwise fun j j' => j.1.1 < j'.1.1) ∧
      IsLevelList T (T.circle i (τ₀ + s)).2.2 (jL ++ [strandJet T i τ₀ s] ++ jR) ∧
      ∀ mid, (∀ j, j ∈ mid ↔ j = strandJet T i τ₀ s ∨
          ∃ C, C ^ 2 = 1 - (s / b) ^ 2 ∧ j = ringJet T i τ₀ a b c s C) →
        IsLevelList T' (T.circle i (τ₀ + s)).2.2 (jL ++ mid ++ jR) := by
  obtain ⟨hwL, hwR, hmid⟩ := h.band _ (h.height_mem hs)
  obtain ⟨jL, mL, pL, rL, eL⟩ := hwL.2
  obtain ⟨jR, mR, pR, rR, eR⟩ := hwR.2
  have hL : ∀ j ∈ jL, j.1.1 < u := fun j hj => ((mL j).1 hj).2.2.2
  have hR : ∀ j ∈ jR, v < j.1.1 := fun j hj => ((mR j).1 hj).2.2.1
  have hT : IsLevelList T (T.circle i (τ₀ + s)).2.2 (jL ++ [strandJet T i τ₀ s] ++ jR) := by
    intro j
    simp only [List.mem_append, List.mem_singleton]
    constructor
    · rintro ((hj | rfl) | hj)
      · exact ⟨((mL j).1 hj).1, ((mL j).1 hj).2.1⟩
      · exact ⟨Or.inr ⟨i, _, rfl⟩, rfl⟩
      · exact ⟨((mR j).1 hj).1, ((mR j).1 hj).2.1⟩
    · rintro ⟨hj, hz⟩
      obtain ⟨h0, h1⟩ := T.fst_mem_Ioo_of_mem_jets hj
      rcases lt_or_gt_of_ne (hwL.1 j hj hz).2 with hu | hu
      · exact Or.inl (Or.inl ((mL j).2 ⟨hj, hz, h0, hu⟩))
      rcases lt_or_gt_of_ne (hwR.1 j hj hz).1 with hv | hv
      · obtain ⟨s', hs', rfl⟩ := hmid j ⟨hj, hz, hu, hv⟩
        obtain rfl := h.eq_of_height_eq hs' hs hz
        exact Or.inl (Or.inr rfl)
      · exact Or.inr ((mR j).2 ⟨hj, hz, hv, h1⟩)
  refine ⟨jL, jR, eL.symm, eR.symm, fun A => ?_, fun j hj => ⟨hL j hj, rL j hj⟩,
    fun j hj => ⟨hR j hj, rR j hj⟩, pL, pR, hT, fun mid hm j => ?_⟩
  · simp only [List.pairwise_append, List.mem_append]
    refine ⟨fun ⟨⟨_, hA, hLA⟩, _, hAR⟩ => ⟨hA, fun j hj j' hj' => hLA j' hj' j hj,
      fun j hj j' hj' => hAR j (Or.inr hj) j' hj'⟩, fun ⟨hA, hLA, hAR⟩ => ⟨⟨pL, hA,
      fun j hj j' hj' => hLA j' hj' j hj⟩, pR, ?_⟩⟩
    rintro j (hj | hj) j' hj'
    · have := h.strand s hs
      have hx := this.2 0 (by simp only [abs_zero]; linarith [h.c_pos, h.c_lt])
      linarith [hL j hj, hR j' hj', hx.1, hx.2]
    · exact hAR j hj j' hj'
  · simp only [List.mem_append, hm]
    rw [h.mem_jets_iff, or_and_right, h.exists_ring_iff hs, ← hT j]
    simp only [List.mem_append, List.mem_singleton, or_assoc, or_comm, or_left_comm]

/-- The strand descends. -/
theorem strandJet_down {s : ℝ} (hs : |s| ≤ ρ) : (strandJet T i τ₀ s).2.2.2 < 0 :=
  (h.strand s hs).1

/-- The vertical direction of a point of the ring is that of its cosine. -/
theorem ringJet_vert {s : ℝ} (hs : |s| ≤ ρ) (C : ℝ) :
    ((ringJet T i τ₀ a b c s C).2.2.2 < 0 ↔ C < 0) ∧
      ((ringJet T i τ₀ a b c s C).2.2.2 = 0 ↔ C = 0) := by
  have hd := (h.strand s hs).1
  have hk : 0 < 2 * π * b * -(deriv (T.circle i) (τ₀ + s)).2.2 := by
    have := h.b_pos
    have := Real.pi_pos
    have := neg_pos.2 hd
    positivity
  have e : (ringJet T i τ₀ a b c s C).2.2.2 =
      2 * π * b * -(deriv (T.circle i) (τ₀ + s)).2.2 * C := by
    simp [ringJet]
    ring
  rw [e]
  refine ⟨⟨fun hlt => ?_, fun hlt => mul_neg_of_pos_of_neg hk hlt⟩, ?_⟩
  · by_contra hle
    exact absurd hlt (not_lt.2 (mul_nonneg hk.le (not_lt.1 hle)))
  · rw [mul_eq_zero]
    exact ⟨fun h0 => h0.resolve_left hk.ne', Or.inr⟩

/-- The points of the window stay in it. -/
theorem mid_window {s C : ℝ} (hs : |s| ≤ ρ) (hC : C ^ 2 ≤ 1) :
    (u < (strandJet T i τ₀ s).1.1 ∧ (strandJet T i τ₀ s).1.1 < v) ∧
      u < (ringJet T i τ₀ a b c s C).1.1 ∧ (ringJet T i τ₀ a b c s C).1.1 < v := by
  have hc := h.c_pos
  have hca := h.c_lt
  have hC' : |C| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith)
  have e1 : |c + a * C| ≤ 2 * a := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos hc, abs_of_pos (hc.trans hca)]
    nlinarith [abs_nonneg C]
  refine ⟨by simpa [strandJet] using (h.strand s hs).2 0 (by simp; linarith), ?_⟩
  simpa [ringJet] using (h.strand s hs).2 _ e1

/-- A level of the band outside the ring. -/
theorem isLevelWord_out {s : ℝ} (hs : |s| ≤ ρ) (hb : b < |s|) :
    T'.IsLevelWord 0 T'.width (T.circle i (τ₀ + s)).2.2 (L ++ true :: R) := by
  obtain ⟨jL, jR, eL, eR, hpw, hL, hR, -, -, -, hT'⟩ := h.exists_levelLists hs
  have hnone : ∀ C, ¬ C ^ 2 = 1 - (s / b) ^ 2 := fun C hC => by
    have h1 : 1 < (s / b) ^ 2 := by
      rw [one_lt_sq_iff_one_lt_abs, abs_div, abs_of_pos h.b_pos, lt_div_iff₀ h.b_pos, one_mul]
      exact hb
    nlinarith [sq_nonneg C]
  have hl := hT' [strandJet T i τ₀ s] (fun j => by simp [hnone])
  obtain ⟨h1, h2⟩ := (h.mid_window hs (C := 0) (by norm_num)).1
  have := hl.isLevelWord ((hpw _).2 ⟨List.pairwise_singleton _ _,
    fun j hj j' hj' => by rw [List.mem_singleton.1 hj]; linarith [(hL j' hj').1],
    fun j hj j' hj' => by rw [List.mem_singleton.1 hj]; linarith [(hR j' hj').1]⟩) ?_
  · simpa [jetSigns, eL, eR, h.strandJet_down hs, ← eL, ← eR] using this
  · simp only [List.mem_append, List.mem_singleton]
    rintro j ((hj | rfl) | hj)
    · exact (hL j hj).2
    · exact (h.strandJet_down hs).ne
    · exact (hR j hj).2

/-- The half width of the ring at a parameter is less than its shift exactly outside the crossing
parameters. -/
theorem half_width_lt_iff {s : ℝ} (hs : |s| ≤ b) :
    (a * √(1 - (s / b) ^ 2) < c ↔ crossParam a b c < |s|) ∧
      (a * √(1 - (s / b) ^ 2) = c ↔ |s| = crossParam a b c) := by
  have ha : 0 < a := h.c_pos.trans h.c_lt
  have hb := h.b_pos
  have hc := h.c_pos
  have hs1 : 0 ≤ 1 - (s / b) ^ 2 := by
    rw [sub_nonneg, sq_le_one_iff_abs_le_one, abs_div, abs_of_pos hb, div_le_one hb]
    exact hs
  have hc1 : 0 ≤ 1 - (c / a) ^ 2 := by
    rw [sub_nonneg, sq_le_one_iff_abs_le_one, abs_of_pos (div_pos hc ha), div_le_one ha]
    exact h.c_lt.le
  have e1 : (s / b) ^ 2 = (|s| / b) ^ 2 := by rw [div_pow, div_pow, sq_abs]
  have k1 : a * √(1 - (s / b) ^ 2) < c ↔ 1 - (s / b) ^ 2 < (c / a) ^ 2 := by
    rw [← lt_div_iff₀' ha, Real.sqrt_lt' (div_pos hc ha)]
  have k2 : a * √(1 - (s / b) ^ 2) = c ↔ 1 - (s / b) ^ 2 = (c / a) ^ 2 := by
    rw [mul_comm, ← eq_div_iff ha.ne', Real.sqrt_eq_iff_eq_sq hs1 (div_nonneg hc.le ha.le)]
  have k3 : crossParam a b c < |s| ↔ 1 - (c / a) ^ 2 < (|s| / b) ^ 2 := by
    rw [crossParam, ← lt_div_iff₀' hb, Real.sqrt_lt hc1 (div_nonneg (abs_nonneg s) hb.le)]
  have k4 : |s| = crossParam a b c ↔ 1 - (c / a) ^ 2 = (|s| / b) ^ 2 := by
    rw [crossParam, eq_comm, mul_comm, ← eq_div_iff hb.ne',
      Real.sqrt_eq_iff_eq_sq hc1 (div_nonneg (abs_nonneg s) hb.le)]
  rw [k1, k2, k3, k4, e1]
  constructor <;> constructor <;> intro <;> linarith

/-- The two points of the ring at a parameter inside it, and their order with the strand. -/
theorem ringJet_pair {s : ℝ} (hs : |s| < b) :
    0 < √(1 - (s / b) ^ 2) ∧
      (∀ C, C ^ 2 = 1 - (s / b) ^ 2 ↔ C = -√(1 - (s / b) ^ 2) ∨ C = √(1 - (s / b) ^ 2)) ∧
      (ringJet T i τ₀ a b c s (-√(1 - (s / b) ^ 2))).1.1 <
        (ringJet T i τ₀ a b c s √(1 - (s / b) ^ 2)).1.1 ∧
      (strandJet T i τ₀ s).1.1 < (ringJet T i τ₀ a b c s √(1 - (s / b) ^ 2)).1.1 ∧
      ((ringJet T i τ₀ a b c s (-√(1 - (s / b) ^ 2))).1.1 < (strandJet T i τ₀ s).1.1 ↔
        |s| < crossParam a b c) ∧
      ((strandJet T i τ₀ s).1.1 < (ringJet T i τ₀ a b c s (-√(1 - (s / b) ^ 2))).1.1 ↔
        crossParam a b c < |s|) ∧
      ((ringJet T i τ₀ a b c s (-√(1 - (s / b) ^ 2))).1.1 = (strandJet T i τ₀ s).1.1 ↔
        |s| = crossParam a b c) := by
  have ha : 0 < a := h.c_pos.trans h.c_lt
  have hc := h.c_pos
  obtain ⟨hiff, heq⟩ := h.half_width_lt_iff hs.le
  have h1 : 0 < 1 - (s / b) ^ 2 := by
    rw [sub_pos, sq_lt_one_iff_abs_lt_one, abs_div, abs_of_pos h.b_pos, div_lt_one h.b_pos]
    exact hs
  have hr := Real.sqrt_pos.2 h1
  set r := √(1 - (s / b) ^ 2) with hr'
  have hC : ∀ C, C ^ 2 = 1 - (s / b) ^ 2 ↔ C = -r ∨ C = r := fun C => by
    rw [← Real.sq_sqrt h1.le, sq_eq_sq_iff_eq_or_eq_neg]
    exact or_comm
  have har : 0 < a * r := mul_pos ha hr
  have e : ∀ C, (ringJet T i τ₀ a b c s C).1.1 = (strandJet T i τ₀ s).1.1 + (c + a * C) :=
    fun C => by simp [ringJet, strandJet]
  simp only [e, mul_neg]
  refine ⟨hr, hC, by linarith, by linarith, ?_, ?_, ?_⟩
  · constructor <;> intro hlt
    · rcases lt_trichotomy |s| (crossParam a b c) with h2 | h2 | h2
      · exact h2
      · linarith [heq.2 h2]
      · linarith [hiff.2 h2]
    · have h2 : ¬ a * r < c := fun h3 => lt_asymm hlt (hiff.1 h3)
      have h3 : a * r ≠ c := fun h4 => hlt.ne (heq.1 h4)
      have := lt_of_le_of_ne (not_lt.1 h2) h3.symm
      linarith
  · rw [← hiff]
    constructor <;> intro <;> linarith
  · rw [← heq]
    constructor <;> intro <;> linarith

/-- The place of an old point among the points with the ring, when `m₁` new points come before
the strand and `m₂` after it. -/
def shiftPlace (n m₁ m₂ b' : ℕ) : ℕ :=
  if b' < n then b' else if b' = n then n + m₁ else b' + (m₁ + m₂)

/-- **A regular level of the band, sorted.** The points of the ring before and after the strand. -/
theorem exists_sorted {s : ℝ} (hs : |s| ≤ ρ) (hb : |s| ≠ b) (hq : |s| ≠ crossParam a b c) :
    ∃ jL jR M₁ M₂, jetSigns jL = L ∧ jetSigns jR = R ∧
      IsLevelList T (T.circle i (τ₀ + s)).2.2 (jL ++ strandJet T i τ₀ s :: jR) ∧
      ((jL ++ strandJet T i τ₀ s :: jR).Pairwise fun j j' => j.1.1 < j'.1.1) ∧
      IsLevelList T' (T.circle i (τ₀ + s)).2.2
        (jL ++ (M₁ ++ strandJet T i τ₀ s :: M₂) ++ jR) ∧
      ((jL ++ (M₁ ++ strandJet T i τ₀ s :: M₂) ++ jR).Pairwise fun j j' => j.1.1 < j'.1.1) ∧
      (∀ j ∈ jL ++ (M₁ ++ strandJet T i τ₀ s :: M₂) ++ jR, j.2.2.2 ≠ 0) ∧
      (b < |s| → M₁ = [] ∧ M₂ = []) ∧
      (|s| < b → ∃ jl jr, jl.1 ∈ range (T'.circle (Fin.last k)) ∧
        jr.1 ∈ range (T'.circle (Fin.last k)) ∧ jl.2.2.2 < 0 ∧ 0 < jr.2.2.2 ∧
        (|s| < crossParam a b c → M₁ = [jl] ∧ M₂ = [jr]) ∧
        (crossParam a b c < |s| → M₁ = [] ∧ M₂ = [jl, jr])) := by
  obtain ⟨jL, jR, eL, eR, hpw, hL, hR, -, -, hT, hT'⟩ := h.exists_levelLists hs
  obtain ⟨hu, hv⟩ := (h.mid_window hs (C := 0) (by norm_num)).1
  have hTp := (hpw [strandJet T i τ₀ s]).2 ⟨List.pairwise_singleton _ _,
    fun j hj j' hj' => by rw [List.mem_singleton.1 hj]; linarith [(hL j' hj').1],
    fun j hj j' hj' => by rw [List.mem_singleton.1 hj]; linarith [(hR j' hj').1]⟩
  have e0 : jL ++ [strandJet T i τ₀ s] ++ jR = jL ++ strandJet T i τ₀ s :: jR := by simp
  have hTp' := hTp
  rw [e0] at hT hTp
  have hreg : ∀ M, (∀ j ∈ M, j.2.2.2 ≠ 0) → ∀ j ∈ jL ++ M ++ jR, j.2.2.2 ≠ 0 := by
    intro M hM j hj
    rcases List.mem_append.1 hj with hj | hj
    · rcases List.mem_append.1 hj with hj | hj
      · exact (hL j hj).2
      · exact hM j hj
    · exact (hR j hj).2
  rcases lt_or_gt_of_ne hb with hlt | hgt
  · obtain ⟨hr, hC, hlr, h0r, hl0, h0l, -⟩ := h.ringJet_pair hlt
    have hC2 : ∀ C, C ^ 2 = 1 - (s / b) ^ 2 → C ^ 2 ≤ 1 := fun C hC => by
      rw [hC]; linarith [sq_nonneg (s / b)]
    obtain ⟨-, hlu, hlv⟩ := h.mid_window hs (hC2 _ ((hC _).2 (Or.inl rfl)))
    obtain ⟨-, hru, hrv⟩ := h.mid_window hs (hC2 _ ((hC _).2 (Or.inr rfl)))
    have hmem : ∀ j, (∃ C, C ^ 2 = 1 - (s / b) ^ 2 ∧ j = ringJet T i τ₀ a b c s C) ↔
        j = ringJet T i τ₀ a b c s (-√(1 - (s / b) ^ 2)) ∨
          j = ringJet T i τ₀ a b c s √(1 - (s / b) ^ 2) := fun j => by
      simp [hC, or_and_right, exists_or]
    have hring : ∀ C, C ^ 2 = 1 - (s / b) ^ 2 →
        (ringJet T i τ₀ a b c s C).1 ∈ range (T'.circle (Fin.last k)) := fun C hC => by
      obtain ⟨⟨u', e⟩, -⟩ := (h.exists_ring_iff hs).2 ⟨C, hC, rfl⟩
      exact ⟨u', (congrArg Prod.fst e).symm⟩
    have hnl : (ringJet T i τ₀ a b c s (-√(1 - (s / b) ^ 2))).2.2.2 < 0 :=
      (h.ringJet_vert hs _).1.2 (neg_neg_of_pos hr)
    have hnr : 0 < (ringJet T i τ₀ a b c s √(1 - (s / b) ^ 2)).2.2.2 := by
      refine lt_of_le_of_ne (not_lt.1 fun e => hr.not_gt ((h.ringJet_vert hs _).1.1 e)) ?_
      exact fun e => hr.ne' ((h.ringJet_vert hs _).2.1 e.symm)
    set jl := ringJet T i τ₀ a b c s (-√(1 - (s / b) ^ 2))
    set jr := ringJet T i τ₀ a b c s √(1 - (s / b) ^ 2)
    have h0 := h.strandJet_down hs
    set j₀ := strandJet T i τ₀ s
    rcases lt_or_gt_of_ne hq with hq' | hq'
    · have := hl0.2 hq'
      refine ⟨jL, jR, [jl], [jr], eL, eR, hT, hTp,
        hT' _ (fun j => by simp [hmem]; tauto), (hpw _).2 ⟨?_, ?_, ?_⟩,
        hreg _ (by simp [hnl.ne, hnr.ne', h0.ne]), fun e => absurd hlt e.not_gt,
        fun _ => ⟨jl, jr, hring _ ((hC _).2 (Or.inl rfl)), hring _ ((hC _).2 (Or.inr rfl)), hnl,
          hnr, fun _ => ⟨rfl, rfl⟩, fun e => absurd e hq'.not_gt⟩⟩
      · simp [hlr, h0r, this]
      · simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false]
        rintro j (rfl | rfl | rfl) j' hj' <;> linarith [(hL j' hj').1]
      · simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false]
        rintro j (rfl | rfl | rfl) j' hj' <;> linarith [(hR j' hj').1]
    · have := h0l.2 hq'
      refine ⟨jL, jR, [], [jl, jr], eL, eR, hT, hTp,
        hT' _ (fun j => by simp [hmem]), (hpw _).2 ⟨?_, ?_, ?_⟩,
        hreg _ (by simp [hnl.ne, hnr.ne', h0.ne]), fun e => absurd hlt e.not_gt,
        fun _ => ⟨jl, jr, hring _ ((hC _).2 (Or.inl rfl)), hring _ ((hC _).2 (Or.inr rfl)), hnl,
          hnr, fun e => absurd e hq'.not_gt, fun _ => ⟨rfl, rfl⟩⟩⟩
      · simp [hlr, h0r, this]
      · simp only [List.nil_append, List.mem_cons, List.not_mem_nil, or_false]
        rintro j (rfl | rfl | rfl) j' hj' <;> linarith [(hL j' hj').1]
      · simp only [List.nil_append, List.mem_cons, List.not_mem_nil, or_false]
        rintro j (rfl | rfl | rfl) j' hj' <;> linarith [(hR j' hj').1]
  · have hnone : ∀ C, ¬ C ^ 2 = 1 - (s / b) ^ 2 := fun C hC => by
      have h1 : 1 < (s / b) ^ 2 := by
        rw [one_lt_sq_iff_one_lt_abs, abs_div, abs_of_pos h.b_pos, lt_div_iff₀ h.b_pos, one_mul]
        exact hgt
      nlinarith [sq_nonneg C]
    exact ⟨jL, jR, [], [], eL, eR, hT, hTp, hT' _ (fun j => by simp [hnone]), hTp',
      hreg _ (by simp [(h.strandJet_down hs).ne]), fun _ => ⟨rfl, rfl⟩,
      fun e => absurd e hgt.not_gt⟩

/-- A regular level of the band inside the ring. -/
theorem isLevelWord_in {s : ℝ} (hs : |s| < b) (hq : |s| ≠ crossParam a b c) :
    T'.IsLevelWord 0 T'.width (T.circle i (τ₀ + s)).2.2 (L ++ [true, true, false] ++ R) := by
  obtain ⟨jL, jR, M₁, M₂, eL, eR, -, -, hl, hp, hr, -, hin⟩ :=
    h.exists_sorted (hs.le.trans h.b_lt.le) hs.ne hq
  obtain ⟨jl, jr, -, -, hnl, hnr, h1, h2⟩ := hin hs
  have h0 := h.strandJet_down (hs.le.trans h.b_lt.le)
  rcases lt_or_gt_of_ne hq with hq | hq
  · obtain ⟨rfl, rfl⟩ := h1 hq
    simpa [jetSigns, ← eL, ← eR, hnl, h0, hnr.not_gt] using hl.isLevelWord hp hr
  · obtain ⟨rfl, rfl⟩ := h2 hq
    simpa [jetSigns, ← eL, ← eR, hnl, h0, hnr.not_gt] using hl.isLevelWord hp hr

/-- **The place of an old point on a regular level of the band.** -/
theorem exists_place {s : ℝ} (hs : |s| ≤ ρ) (hb : |s| ≠ b) (hq : |s| ≠ crossParam a b c)
    {d : Fin k} {n : ℕ} (hp : ∃ p ∈ range (T.circle d), p.2.2 = (T.circle i (τ₀ + s)).2.2 ∧
      {q ∈ T.carrier | q.2.2 = (T.circle i (τ₀ + s)).2.2 ∧ q.1 < p.1}.ncard = n) :
    ∃ p ∈ range (T'.circle (Fin.castSucc d)), p.2.2 = (T.circle i (τ₀ + s)).2.2 ∧
      {q ∈ T'.carrier | q.2.2 = (T.circle i (τ₀ + s)).2.2 ∧ q.1 < p.1}.ncard =
        shiftPlace L.length (if |s| < crossParam a b c then 1 else 0)
          (if b < |s| then 0 else if |s| < crossParam a b c then 1 else 2) n := by
  obtain ⟨jL, jR, M₁, M₂, eL, -, hT, hTp, hT', hTp', -, hout, hin⟩ := h.exists_sorted hs hb hq
  obtain ⟨p, ⟨τ, rfl⟩, hpz, hn⟩ := hp
  have hpc : T.circle d τ ∈ T.carrier := Or.inr (mem_iUnion.2 ⟨d, τ, rfl⟩)
  obtain ⟨A, j, B, he, hA, hj⟩ := hT.exists_split_of_ncard hTp hpc hpz hn
  refine ⟨T.circle d τ, ⟨τ, by rw [h.circle_castSucc]⟩, hpz, ?_⟩
  rw [← hj]
  have hqb : crossParam a b c ≤ b := by
    have := h.b_pos
    exact mul_le_of_le_one_right this.le (Real.sqrt_le_one.2 (sub_le_self _ (sq_nonneg _)))
  have hlen : M₁.length = (if |s| < crossParam a b c then 1 else 0) ∧
      M₂.length = (if b < |s| then 0 else if |s| < crossParam a b c then 1 else 2) := by
    rcases lt_or_gt_of_ne hb with hlt | hgt
    · obtain ⟨jl, jr, -, -, -, -, h1, h2⟩ := hin hlt
      rcases lt_or_gt_of_ne hq with hq' | hq'
      · obtain ⟨rfl, rfl⟩ := h1 hq'
        simp [hq', hlt.not_gt]
      · obtain ⟨rfl, rfl⟩ := h2 hq'
        simp [hq'.not_gt, hlt.not_gt]
    · obtain ⟨rfl, rfl⟩ := hout hgt
      simp [hgt, (hqb.trans hgt.le)]
  rw [← hlen.1, ← hlen.2]
  have eLl : jL.length = L.length := by rw [← eL, jetSigns, List.length_map]
  rcases List.append_eq_append_iff.1 he with ⟨X, hAe, hBe⟩ | ⟨X, hAe, hBe⟩
  · rcases X with _ | ⟨x, X⟩
    · simp only [List.nil_append, List.cons.injEq] at hBe
      obtain ⟨rfl, rfl⟩ := hBe
      rw [hT'.ncard_left hTp' (A := jL ++ M₁) (B := M₂ ++ jR) (by simp [List.append_assoc])]
      simp only [List.append_nil] at hAe
      subst hAe
      rw [shiftPlace, if_neg (by omega), if_pos (by omega)]
      simp [eLl]
    · simp only [List.cons_append, List.cons.injEq] at hBe
      obtain ⟨rfl, rfl⟩ := hBe
      rw [hT'.ncard_left hTp' (A := jL ++ (M₁ ++ strandJet T i τ₀ s :: M₂) ++ X) (B := B)
        (by simp [List.append_assoc])]
      subst hAe
      simp only [List.length_append, List.length_cons] at hA ⊢
      rw [shiftPlace, if_neg (by omega), if_neg (by omega)]
      omega
  · rcases X with _ | ⟨x, X⟩
    · simp only [List.nil_append, List.cons.injEq] at hBe
      obtain ⟨rfl, rfl⟩ := hBe
      rw [hT'.ncard_left hTp' (A := jL ++ M₁) (B := M₂ ++ B) (by simp [List.append_assoc])]
      simp only [List.append_nil] at hAe
      subst hAe
      rw [shiftPlace, if_neg (by omega), if_pos (by omega)]
      simp [eLl]
    · simp only [List.cons_append, List.cons.injEq] at hBe
      obtain ⟨rfl, rfl⟩ := hBe
      rw [hT'.ncard_left hTp' (A := A)
        (B := X ++ (M₁ ++ strandJet T i τ₀ s :: M₂) ++ jR) (by simp [hAe, List.append_assoc])]
      have : A.length < jL.length := by rw [hAe]; simp
      rw [shiftPlace, if_pos (by omega)]
      omega

/-- **The places of the ring on a regular level inside it.** -/
theorem exists_place_ring {s : ℝ} (hs : |s| < b) (hq : |s| ≠ crossParam a b c) {n : ℕ}
    (hn : n = L.length + 2 ∨ n = L.length + (if |s| < crossParam a b c then 0 else 1)) :
    ∃ p ∈ range (T'.circle (Fin.last k)), p.2.2 = (T.circle i (τ₀ + s)).2.2 ∧
      {q ∈ T'.carrier | q.2.2 = (T.circle i (τ₀ + s)).2.2 ∧ q.1 < p.1}.ncard = n := by
  obtain ⟨jL, jR, M₁, M₂, eL, -, -, -, hT', hTp', -, -, hin⟩ :=
    h.exists_sorted (hs.le.trans h.b_lt.le) hs.ne hq
  obtain ⟨jl, jr, hl, hr, -, -, h1, h2⟩ := hin hs
  have eLl : jL.length = L.length := by rw [← eL, jetSigns, List.length_map]
  have key : ∀ A B j, jL ++ (M₁ ++ strandJet T i τ₀ s :: M₂) ++ jR = A ++ j :: B →
      j.1 ∈ range (T'.circle (Fin.last k)) → A.length = n →
      ∃ p ∈ range (T'.circle (Fin.last k)), p.2.2 = (T.circle i (τ₀ + s)).2.2 ∧
        {q ∈ T'.carrier | q.2.2 = (T.circle i (τ₀ + s)).2.2 ∧ q.1 < p.1}.ncard = n :=
    fun A B j e hj hA => ⟨j.1, hj, ((hT' j).1 (by simp [e])).2, by rw [hT'.ncard_left hTp' e, hA]⟩
  rcases lt_or_gt_of_ne hq with hq' | hq'
  · obtain ⟨rfl, rfl⟩ := h1 hq'
    rw [if_pos hq'] at hn
    rcases hn with rfl | rfl
    · exact key (jL ++ [jl, strandJet T i τ₀ s]) jR jr (by simp) hr (by simp [eLl])
    · exact key jL ([strandJet T i τ₀ s, jr] ++ jR) jl (by simp) hl (by simp [eLl])
  · obtain ⟨rfl, rfl⟩ := h2 hq'
    rw [if_neg hq'.not_gt] at hn
    rcases hn with rfl | rfl
    · exact key (jL ++ [strandJet T i τ₀ s, jl]) jR jr (by simp) hr (by simp [eLl])
    · exact key (jL ++ [strandJet T i τ₀ s]) (jr :: jR) jl (by simp) hl (by simp [eLl])

end IsRingPicture

end Kontsevich.Insertion
