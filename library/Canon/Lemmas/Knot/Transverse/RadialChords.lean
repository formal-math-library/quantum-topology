/-
Horizontal radial chords of transverse polygonal paths.
-/
import Canon.Lemmas.Knot.Transverse.ContactPath

/-!
# Horizontal radial chords

`Knot.Coincides U X σ` says that the point `X` has the height of `U` and that its horizontal
projection is `σ` times that of `U`: for `σ ∈ [0, 1)` it lies on the horizontal segment from the
axis to `U`.  Such chords lie in the contact plane at `U`, so along a transverse path their end
points never have nearby parameters.

An edge is *clockwise* when `cross2` is negative on it.  `Knot.IsClear B q` says that no
horizontal segment from the axis to a point of a clockwise edge meets the paths.

* `Knot.IsTransPath.exists_le_one_sub`: the factor `σ` of such a chord stays away from `1`.
* `Knot.IsTransPath.exists_defect`: a uniform bound where there are no such chords.
* `Knot.IsTransPath.exists_isClear_of_close`: a small displacement of a clear family is clear.
* `Knot.IsTransPath.exists_height_gap`: in a clear family radially aligned points differ in
  height proportionally to their horizontal distance.
* `Knot.sub_mul_cross2_eq`: the identity between two radial coincidences of a pair of lines.
-/

open scoped InnerProductSpace

open PolyLink

noncomputable section

namespace Knot

/-- `X` has the height of `U`, and its horizontal projection is `σ` times that of `U`. -/
def Coincides (U X : R3) (σ : ℝ) : Prop := X 2 = U 2 ∧ X 0 = σ * U 0 ∧ X 1 = σ * U 1

/-- The absolute value of a coordinate is at most the norm. -/
theorem abs_apply_le_norm (v : R3) (k : Fin 3) : |v k| ≤ ‖v‖ := by
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v k

/-- The norm is at most the sum of the absolute values of the coordinates. -/
theorem norm_le_abs_add_abs_add_abs (v : R3) : ‖v‖ ≤ |v 0| + |v 1| + |v 2| := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_iff]
  simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  refine ⟨by positivity, ?_⟩
  nlinarith [sq_abs (v 0), sq_abs (v 1), sq_abs (v 2), abs_nonneg (v 0), abs_nonneg (v 1),
    abs_nonneg (v 2), mul_nonneg (abs_nonneg (v 0)) (abs_nonneg (v 1)),
    mul_nonneg (abs_nonneg (v 0)) (abs_nonneg (v 2)),
    mul_nonneg (abs_nonneg (v 1)) (abs_nonneg (v 2))]

/-- A radial chord pairs with the contact direction at its end only through its height. -/
theorem inner_sub_contactDir_radial {U X : R3} {σ : ℝ} (h0 : X 0 = σ * U 0)
    (h1 : X 1 = σ * U 1) : ⟪X - U, contactDir U⟫_ℝ = X 2 - U 2 := by
  rw [inner_contactDir]
  simp only [PiLp.sub_apply, h0, h1]
  ring

/-- How far `U` and `X` are from a coincidence with factor `σ`. -/
def coincidenceDefect (U X : R3) (σ : ℝ) : ℝ :=
  |X 2 - U 2| + (|X 0 - σ * U 0| + |X 1 - σ * U 1|)

/-- The defect vanishes at coincidences. -/
theorem coincidenceDefect_eq_zero {U X : R3} {σ : ℝ} :
    coincidenceDefect U X σ = 0 ↔ Coincides U X σ := by
  rw [coincidenceDefect, add_eq_zero_iff_of_nonneg (abs_nonneg _) (by positivity),
    add_eq_zero_iff_of_nonneg (abs_nonneg _) (abs_nonneg _)]
  simp [Coincides, sub_eq_zero]

/-- The defect of nearby points. -/
theorem coincidenceDefect_le {U U' X X' : R3} {σ δ : ℝ} (hσ : σ ∈ Set.Icc (0 : ℝ) 1)
    (hU : ‖U' - U‖ ≤ δ) (hX : ‖X' - X‖ ≤ δ) :
    coincidenceDefect U X σ ≤ coincidenceDefect U' X' σ + 6 * δ := by
  have key : ∀ (k : Fin 3) (ν : ℝ), ν ∈ Set.Icc (0 : ℝ) 1 →
      |X k - ν * U k| ≤ |X' k - ν * U' k| + 2 * δ := by
    intro k ν hν
    have e1 := (abs_apply_le_norm (X' - X) k).trans hX
    have e2 := (abs_apply_le_norm (U' - U) k).trans hU
    simp only [PiLp.sub_apply] at e1 e2
    have e3 : |ν * (U' k - U k)| ≤ δ := by
      rw [abs_mul, abs_of_nonneg hν.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) hν.2).trans e2
    have e4 : X k - ν * U k = (X' k - ν * U' k) - (X' k - X k) + ν * (U' k - U k) := by ring
    rw [e4]
    exact (abs_add_le _ _).trans (by linarith [abs_sub (X' k - ν * U' k) (X' k - X k)])
  have h2 := key 2 1 ⟨zero_le_one, le_rfl⟩
  rw [one_mul, one_mul] at h2
  have h0 := key 0 σ hσ
  have h1 := key 1 σ hσ
  rw [coincidenceDefect, coincidenceDefect]
  linarith

/-- Two continuous curves without coincidences over compact intervals, for factors up to `S`,
have a positive defect there. -/
theorem exists_pos_le_coincidenceDefect {u x : ℝ → R3} (hu : Continuous u) (hx : Continuous x)
    {a b c d S : ℝ} (h : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc c d, ∀ σ ∈ Set.Icc (0 : ℝ) S,
      ¬Coincides (u s) (x t) σ) :
    ∃ θ, 0 < θ ∧ ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc c d, ∀ σ ∈ Set.Icc (0 : ℝ) S,
      θ ≤ coincidenceDefect (u s) (x t) σ := by
  set K : Set (ℝ × ℝ × ℝ) := Set.Icc a b ×ˢ (Set.Icc c d ×ˢ Set.Icc (0 : ℝ) S) with hK
  have hKc : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hcont : Continuous fun p : ℝ × ℝ × ℝ => coincidenceDefect (u p.1) (x p.2.1) p.2.2 := by
    unfold coincidenceDefect
    fun_prop
  rcases K.eq_empty_or_nonempty with he | hne
  · refine ⟨1, one_pos, fun s hs t ht σ hσ => ?_⟩
    have : (s, t, σ) ∈ K := ⟨hs, ht, hσ⟩
    simp [he] at this
  · obtain ⟨p, hp, hmin⟩ := hKc.exists_isMinOn hne hcont.continuousOn
    refine ⟨coincidenceDefect (u p.1) (x p.2.1) p.2.2, ?_,
      fun s hs t ht σ hσ => hmin (show (s, t, σ) ∈ K from ⟨hs, ht, hσ⟩)⟩
    refine lt_of_le_of_ne (by unfold coincidenceDefect; positivity) fun h0 => ?_
    exact h p.1 hp.1 p.2.1 hp.2.1 p.2.2 hp.2.2 (coincidenceDefect_eq_zero.1 h0.symm)

/-- **Two radial coincidences of a pair of lines.**  If the points at `κ` and `κ₀` of the line
through `P` and `Q` project to `σ` and `σ₀` times the projections of the points at `t` and `t₀` of
the line through `A` and `E`, then `(κ - κ₀) cross2 P Q = σ σ₀ (t - t₀) cross2 A E`. -/
theorem sub_mul_cross2_eq {A E P Q : R3} {t t₀ κ κ₀ σ σ₀ : ℝ}
    (h0 : P 0 + κ * (Q 0 - P 0) = σ * (A 0 + t * (E 0 - A 0)))
    (h1 : P 1 + κ * (Q 1 - P 1) = σ * (A 1 + t * (E 1 - A 1)))
    (h0' : P 0 + κ₀ * (Q 0 - P 0) = σ₀ * (A 0 + t₀ * (E 0 - A 0)))
    (h1' : P 1 + κ₀ * (Q 1 - P 1) = σ₀ * (A 1 + t₀ * (E 1 - A 1))) :
    (κ - κ₀) * cross2 P Q = σ * σ₀ * (t - t₀) * cross2 A E := by
  simp only [cross2]
  linear_combination (P 0 + κ₀ * (Q 0 - P 0)) * h1 - (P 1 + κ₀ * (Q 1 - P 1)) * h0 +
    σ * (A 1 + t * (E 1 - A 1)) * h0' - σ * (A 0 + t * (E 0 - A 0)) * h1'

/-- A point of a segment that is not radial is off the axis, with a lower bound. -/
theorem abs_cross2_le (A E : R3) (t : ℝ) :
    |cross2 A E| ≤ (|A 0 + t * (E 0 - A 0)| + |A 1 + t * (E 1 - A 1)|) * ‖E - A‖ := by
  have e : cross2 A E = (A 0 + t * (E 0 - A 0)) * (E - A) 1 -
      (A 1 + t * (E 1 - A 1)) * (E - A) 0 := by
    simp only [cross2, PiLp.sub_apply]
    ring
  rw [e]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (abs_apply_le_norm _ _) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (abs_apply_le_norm _ _) (abs_nonneg _))

variable {n : ℕ}

/-- No horizontal segment from the axis to a point of a clockwise edge meets the paths, except
at this point. -/
def IsClear (B : Fin n → Set ℝ) (q : Fin n → ℝ → R3) : Prop :=
  ∀ i a b, IsGap (B i) a b → cross2 (q i a) (q i b) < 0 → ∀ s ∈ Set.Icc a b, ∀ j t,
    ∀ σ ∈ Set.Ico (0 : ℝ) 1, ¬Coincides (q i s) (q j t) σ

namespace IsTransPath

variable {B B' : Fin n → Set ℝ} {γ γ' μ C c : ℝ} {q q' : Fin n → ℝ → R3}

/-- The path between two consecutive break points, in coordinates. -/
theorem apply_of_gap' (h : IsTransPath B γ μ C q) {i : Fin n} {a b : ℝ}
    (hg : IsGap (B i) a b) {s : ℝ} (hs : s ∈ Set.Icc a b) (k : Fin 3) :
    q i s k = q i a k + (s - a) / (b - a) * (q i b k - q i a k) := by
  rw [h.apply_of_gap hg hs]
  simp

/-- A point of an edge that is not radial is off the axis. -/
theorem abs_add_abs_pos (h : IsTransPath B γ μ C q) {i : Fin n} {a b : ℝ}
    (hg : IsGap (B i) a b) (hc : cross2 (q i a) (q i b) ≠ 0) {s : ℝ} (hs : s ∈ Set.Icc a b) :
    0 < |q i s 0| + |q i s 1| := by
  rcases (add_nonneg (abs_nonneg (q i s 0)) (abs_nonneg (q i s 1))).eq_or_lt with h0 | h0
  · exfalso
    have h1 := abs_cross2_le (q i a) (q i b) ((s - a) / (b - a))
    rw [← h.apply_of_gap' hg hs, ← h.apply_of_gap' hg hs, ← h0, zero_mul, abs_nonpos_iff] at h1
    exact hc h1
  · exact h0

/-- The family is bounded. -/
theorem exists_norm_le (h : IsTransPath B γ μ C q) : ∃ R, 1 ≤ R ∧ ∀ i t, ‖q i t‖ ≤ R := by
  have hD : ∀ i, ∃ D, ∀ t, ‖q i t‖ ≤ D := fun i => by
    obtain ⟨D, hD⟩ := ((h.periodic i).comp (fun v : R3 => ‖v‖)).compact_of_continuous
      Real.two_pi_pos.ne' (h.continuous i).norm |>.bddAbove
    exact ⟨D, fun t => hD ⟨t, rfl⟩⟩
  choose D hD using hD
  obtain ⟨D₀, hD₀⟩ := (Set.finite_range D).bddAbove
  exact ⟨max D₀ 1, le_max_right _ _, fun i t =>
    ((hD i t).trans (hD₀ ⟨i, rfl⟩)).trans (le_max_left _ _)⟩

/-- Along a transverse path no horizontal radial chord joins points with nearby parameters. -/
theorem not_coincides_of_abs_lt (h : IsTransPath B γ μ C q) (i : Fin n) {s t σ : ℝ}
    (hs : 0 < |q i s 0| + |q i s 1|) (hσ : σ < 1) (hst : |t - s| < μ / (4 * C ^ 2)) :
    ¬Coincides (q i s) (q i t) σ := by
  intro hco
  have hμ := h.rate_pos
  have hC := h.speed_pos
  rw [abs_lt] at hst
  have hzero : ⟪q i t - q i s, contactDir (q i s)⟫_ℝ = 0 := by
    rw [inner_sub_contactDir_radial hco.2.1 hco.2.2, hco.1, sub_self]
  have hmono := h.monoRate i (x := s) (X := q i s) (by rw [sub_self, norm_zero]; positivity)
  rcases lt_trichotomy s t with hlt | heq | hgt
  · have h1 := hmono s t (by linarith) hlt.le (by linarith)
    have h2 := mul_pos (half_pos hμ) (sub_pos.2 hlt)
    linarith
  · subst heq
    obtain ⟨-, h0, h1⟩ := hco
    have h0' : q i s 0 = 0 := by
      rcases mul_eq_zero.1 (show (1 - σ) * q i s 0 = 0 by linarith) with h' | h'
      · linarith
      · exact h'
    have h1' : q i s 1 = 0 := by
      rcases mul_eq_zero.1 (show (1 - σ) * q i s 1 = 0 by linarith) with h' | h'
      · linarith
      · exact h'
    simp [h0', h1'] at hs
  · have h1 := hmono t s (by linarith) hgt.le (by linarith)
    rw [show q i s - q i t = -(q i t - q i s) by abel, inner_neg_left, hzero] at h1
    have h2 := mul_pos (half_pos hμ) (sub_pos.2 hgt)
    linarith

/-- Over a short interval that is not too short, nearby paths have no horizontal radial chord. -/
theorem not_coincides_of_close (h : IsTransPath B γ μ C q) (i : Fin n) {s t σ δ R r : ℝ}
    (hR : ‖q i s‖ ≤ R ∧ ‖q i t‖ ≤ R) {U X : R3} (hU : ‖U - q i s‖ ≤ δ) (hX : ‖X - q i t‖ ≤ δ)
    (hst : |t - s| < μ / (4 * C ^ 2)) (hr : r ≤ |t - s|)
    (hsmall : δ * (2 + 8 * R + 4 * δ) < μ / 2 * r) :
    ¬Coincides U X σ := by
  intro hco
  have hμ := h.rate_pos
  have hC := h.speed_pos
  rw [abs_lt] at hst
  have hmono := h.monoRate i (x := s) (X := q i s) (by rw [sub_self, norm_zero]; positivity)
  have key : μ / 2 * |t - s| ≤ |⟪q i t - q i s, contactDir (q i s)⟫_ℝ| := by
    rcases le_total s t with hle | hle
    · rw [abs_of_nonneg (sub_nonneg.2 hle)]
      exact (hmono s t (by linarith) hle (by linarith)).trans (le_abs_self _)
    · rw [abs_of_nonpos (sub_nonpos.2 hle), ← abs_neg, ← inner_neg_left, neg_sub, neg_sub]
      exact (hmono t s (by linarith) hle (by linarith)).trans (le_abs_self _)
  have hzero := inner_sub_contactDir_radial hco.2.1 hco.2.2
  rw [hco.1, sub_self, inner_contactDir] at hzero
  rw [inner_contactDir] at key
  simp only [PiLp.sub_apply] at hzero key
  have du := fun k => (abs_apply_le_norm (U - q i s) k).trans hU
  have dx := fun k => (abs_apply_le_norm (X - q i t) k).trans hX
  have bs := fun k => (abs_apply_le_norm (q i s) k).trans hR.1
  have bt := fun k => (abs_apply_le_norm (q i t) k).trans hR.2
  simp only [PiLp.sub_apply] at du dx
  have hδ : 0 ≤ δ := (norm_nonneg _).trans hU
  have hR0 : 0 ≤ R := (norm_nonneg _).trans hR.1
  -- one mixed term
  have mix : ∀ k l : Fin 3, |q i s k * (q i t l - q i s l) - U k * (X l - U l)| ≤
      δ * (4 * R + 2 * δ) := by
    intro k l
    have h1 : |(X l - q i t l) - (U l - q i s l)| ≤ 2 * δ :=
      (abs_sub _ _).trans (by linarith [du l, dx l])
    have h2 : |U k| ≤ R + δ := by
      have := abs_sub_abs_le_abs_sub (U k) (q i s k)
      linarith [bs k, du k]
    have h3 : |q i t l - q i s l| ≤ 2 * R := (abs_sub _ _).trans (by linarith [bs l, bt l])
    have e : q i s k * (q i t l - q i s l) - U k * (X l - U l) =
        -((U k - q i s k) * (q i t l - q i s l)) - U k * ((X l - q i t l) - (U l - q i s l)) := by
      ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_neg, abs_mul, abs_mul]
    have h4 := mul_le_mul (du k) h3 (abs_nonneg _) hδ
    have h5 := mul_le_mul h2 h1 (abs_nonneg _) (by linarith)
    linarith
  have m01 := mix 0 1
  have m10 := mix 1 0
  have hz : |q i t 2 - q i s 2 - (X 2 - U 2)| ≤ 2 * δ := by
    rw [show q i t 2 - q i s 2 - (X 2 - U 2) = (U 2 - q i s 2) - (X 2 - q i t 2) by ring]
    exact (abs_sub _ _).trans (by linarith [du 2, dx 2])
  have e : q i t 2 - q i s 2 + q i s 0 * (q i t 1 - q i s 1) - q i s 1 * (q i t 0 - q i s 0) =
      (q i t 2 - q i s 2 - (X 2 - U 2)) + (q i s 0 * (q i t 1 - q i s 1) - U 0 * (X 1 - U 1)) -
        (q i s 1 * (q i t 0 - q i s 0) - U 1 * (X 0 - U 0)) := by linarith
  rw [e] at key
  have h6 := (abs_sub _ _).trans' key
  have h7 := abs_add_le (q i t 2 - q i s 2 - (X 2 - U 2))
    (q i s 0 * (q i t 1 - q i s 1) - U 0 * (X 1 - U 1))
  have h8 := mul_le_mul_of_nonneg_left hr (half_pos hμ).le
  linarith

/-- **Radial chords are long.**  For an injective family there is `κ > 0` such that, whatever the
bounds for increments and speed, all nearby families with these bounds only have horizontal
radial chords with factor `σ ≤ 1 - κ`, if the outer end is off the axis. -/
theorem exists_le_one_sub (h : IsTransPath B γ μ C q)
    (hinj : ∀ i j s t, q i s = q j t → i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi)) :
    ∃ κ, 0 < κ ∧ κ < 1 ∧ ∀ μ' C' : ℝ, 0 < μ' → 0 < C' →
      ∃ η, 0 < η ∧ ∀ (B' : Fin n → Set ℝ) (γ' : ℝ) (q' : Fin n → ℝ → R3),
        IsTransPath B' γ' μ' C' q' → (∀ i t, ‖q' i t - q i t‖ ≤ η) →
          ∀ i s, 0 < |q' i s 0| + |q' i s 1| → ∀ j t, ∀ σ ∈ Set.Ico (0 : ℝ) 1,
            Coincides (q' i s) (q' j t) σ → σ ≤ 1 - κ := by
  have hμ := h.rate_pos
  have hC := h.speed_pos
  obtain ⟨c, hc, hfar⟩ := exists_farSep (K := Unit) (fun _ => q)
    (fun i => (h.continuous i).comp continuous_snd) (fun _ => h.periodic) (fun _ => hinj)
    (show 0 < μ / (4 * C ^ 2) by positivity)
  obtain ⟨R, hR, hRle⟩ := h.exists_norm_le
  refine ⟨min (c / (4 * (R + c))) (1 / 2), lt_min (by positivity) (by norm_num),
    (min_le_right _ _).trans_lt (by norm_num), fun μ' C' hμ' hC' => ?_⟩
  set r := μ' / (4 * C' ^ 2) with hrdef
  have hr : 0 < r := by positivity
  refine ⟨min (c / 4) (min 1 (μ / 2 * r / (7 + 8 * R))),
    lt_min (by linarith) (lt_min one_pos (by positivity)),
    fun B' γ' q' h' hclose i s hs j t σ hσ hco => ?_⟩
  set η := min (c / 4) (min 1 (μ / 2 * r / (7 + 8 * R))) with hηdef
  have hη1 : η ≤ c / 4 := min_le_left _ _
  by_cases hsep : i ≠ j ∨ ∀ k : ℤ, μ / (4 * C ^ 2) ≤ |s - t - k * (2 * Real.pi)|
  · -- the chord has length at least `c / 2`
    have h1 := hfar () i j s t hsep
    have h2 := hclose i s
    have h3 := hclose j t
    have h4 : ‖q i s - q j t‖ ≤ c / 2 + ‖q' i s - q' j t‖ := by
      have e : q i s - q j t = (q' j t - q j t) - (q' i s - q i s) + (q' i s - q' j t) := by abel
      rw [e]
      have h6 := norm_add_le ((q' j t - q j t) - (q' i s - q i s)) (q' i s - q' j t)
      have h7 := norm_sub_le (q' j t - q j t) (q' i s - q i s)
      linarith
    have h5 : ‖q' i s - q' j t‖ ≤ 2 * ((1 - σ) * (R + c)) := by
      refine (norm_le_abs_add_abs_add_abs _).trans ?_
      have e0 := abs_apply_le_norm (q' i s) 0
      have e1 := abs_apply_le_norm (q' i s) 1
      have e2 : ‖q' i s‖ ≤ R + c := by
        have := norm_le_norm_add_norm_sub' (q' i s) (q i s)
        linarith [hRle i s]
      obtain ⟨hz, hx, hy⟩ := hco
      simp only [PiLp.sub_apply, hz, hx, hy, sub_self, abs_zero, add_zero]
      have hσ' : 0 ≤ 1 - σ := by linarith [hσ.2]
      rw [show q' i s 0 - σ * q' i s 0 = (1 - σ) * q' i s 0 by ring,
        show q' i s 1 - σ * q' i s 1 = (1 - σ) * q' i s 1 by ring, abs_mul, abs_mul,
        abs_of_nonneg hσ']
      have := mul_le_mul_of_nonneg_left (e0.trans e2) hσ'
      have := mul_le_mul_of_nonneg_left (e1.trans e2) hσ'
      linarith
    have h6 : c / (4 * (R + c)) ≤ 1 - σ := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    linarith [min_le_left (c / (4 * (R + c))) (1 / 2)]
  · push Not at hsep
    obtain ⟨rfl, k, hk⟩ := hsep
    exfalso
    set t' := t + k * (2 * Real.pi) with ht'
    have hper : q' i t' = q' i t := (h'.periodic i).int_mul k t
    have hk' : |t' - s| < μ / (4 * C ^ 2) := by
      rwa [abs_sub_comm, show s - t' = s - t - k * (2 * Real.pi) by rw [ht']; ring]
    rw [← hper] at hco
    by_cases hnear : |t' - s| < r
    · exact h'.not_coincides_of_abs_lt i hs hσ.2 hnear hco
    · refine h.not_coincides_of_close i ⟨hRle i s, hRle i t'⟩ (hclose i s) (hclose i t') hk'
        (not_lt.1 hnear) ?_ hco
      have hη : 0 ≤ η := le_trans (norm_nonneg _) (hclose i s)
      have hη2 : η ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
      have hη3 : η ≤ μ / 2 * r / (7 + 8 * R) := (min_le_right _ _).trans (min_le_right _ _)
      rw [le_div_iff₀ (by positivity)] at hη3
      nlinarith [mul_pos (half_pos hμ) hr]

/-- **A uniform defect.**  If no point of a clockwise edge coincides with a point of the paths
with factor at most `S`, the defect is bounded below for these pairs. -/
theorem exists_defect (h : IsTransPath B γ μ C q) {S : ℝ}
    (hno : ∀ i a b, IsGap (B i) a b → cross2 (q i a) (q i b) < 0 → ∀ s ∈ Set.Icc a b, ∀ j t,
      ∀ σ ∈ Set.Icc (0 : ℝ) S, ¬Coincides (q i s) (q j t) σ) :
    ∃ θ, 0 < θ ∧ ∀ i a b, IsGap (B i) a b → cross2 (q i a) (q i b) < 0 → ∀ s ∈ Set.Icc a b,
      ∀ j t, ∀ σ ∈ Set.Icc (0 : ℝ) S, θ ≤ coincidenceDefect (q i s) (q j t) σ := by
  classical
  -- the representatives of clockwise gaps
  have hfin : ∀ i, {p : ℝ × ℝ | IsGap (B i) p.1 p.2 ∧ p.1 ∈ Set.Icc (0 : ℝ) (2 * Real.pi)}.Finite :=
    fun i => (h.breaks i).finite_gaps
  let I := Σ i : Fin n, {p : ℝ × ℝ //
    (IsGap (B i) p.1 p.2 ∧ p.1 ∈ Set.Icc (0 : ℝ) (2 * Real.pi)) ∧
      cross2 (q i p.1) (q i p.2) < 0}
  have : ∀ i : Fin n, Finite {p : ℝ × ℝ //
      (IsGap (B i) p.1 p.2 ∧ p.1 ∈ Set.Icc (0 : ℝ) (2 * Real.pi)) ∧
        cross2 (q i p.1) (q i p.2) < 0} :=
    fun i => ((hfin i).subset fun p hp => hp.1).to_subtype
  have key : ∀ x : I × Fin n, ∃ θ, 0 < θ ∧ ∀ s ∈ Set.Icc x.1.2.1.1 x.1.2.1.2,
      ∀ t ∈ Set.Icc (0 : ℝ) (2 * Real.pi), ∀ σ ∈ Set.Icc (0 : ℝ) S,
        θ ≤ coincidenceDefect (q x.1.1 s) (q x.2 t) σ := fun x =>
    exists_pos_le_coincidenceDefect (h.continuous _) (h.continuous _) fun s hs t _ σ hσ =>
      hno _ _ _ x.1.2.2.1.1 x.1.2.2.2 s hs x.2 t σ hσ
  choose θ hθ0 hθ using key
  obtain ⟨θ₀, hθ₀, hθ₀le⟩ := exists_pos_forall_le_of_finite θ hθ0
  refine ⟨θ₀, hθ₀, fun i a b hg hc s hs j t σ hσ => ?_⟩
  obtain ⟨k, hk, hk'⟩ := (h.breaks i).exists_shift_mem hg
  have hper : ∀ y, q i (y + k * (2 * Real.pi)) = q i y := fun y => (h.periodic i).int_mul k y
  let x : I := ⟨i, ⟨(a + k * (2 * Real.pi), b + k * (2 * Real.pi)), ⟨hk, hk'⟩,
    by simpa [hper] using hc⟩⟩
  have ht₀ := toIcoMod_mem_Ico Real.two_pi_pos 0 t
  rw [zero_add] at ht₀
  have h1 := hθ (x, j) (s + k * (2 * Real.pi))
    ⟨by linarith [hs.1], by linarith [hs.2]⟩ _ ⟨ht₀.1, ht₀.2.le⟩ σ hσ
  rw [periodic_toIcoMod (h.periodic j) t] at h1
  exact (hθ₀le (x, j)).trans (by simpa [x, hper] using h1)

/-- **A small displacement of a clear family is clear.** -/
theorem exists_isClear_of_close (h : IsTransPath B γ μ C q)
    (hinj : ∀ i j s t, q i s = q j t → i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi))
    (hclear : IsClear B q) :
    ∃ η, 0 < η ∧ ∀ q', IsTransPath B γ μ C q' → (∀ i t, ‖q' i t - q i t‖ ≤ η) →
      (∀ i a b, IsGap (B i) a b → cross2 (q' i a) (q' i b) < 0 → cross2 (q i a) (q i b) < 0) →
      IsClear B q' := by
  obtain ⟨κ, hκ, hκ1, hsep'⟩ := h.exists_le_one_sub hinj
  obtain ⟨η, hη, hsep⟩ := hsep' μ C h.rate_pos h.speed_pos
  obtain ⟨θ, hθ, hθle⟩ := h.exists_defect (S := 1 - κ) fun i a b hg hc s hs j t σ hσ =>
    hclear i a b hg hc s hs j t σ ⟨hσ.1, hσ.2.trans_lt (by linarith)⟩
  refine ⟨min η (θ / 7), lt_min hη (by positivity), fun q' h' hclose hbad i a b hg hc s hs j t σ
    hσ hco => ?_⟩
  have hσ1 := hsep B γ q' h' (fun i t => (hclose i t).trans (min_le_left _ _)) i s
    (h'.abs_add_abs_pos hg hc.ne hs) j t σ hσ hco
  have h1 := hθle i a b hg (hbad i a b hg hc) s hs j t σ ⟨hσ.1, hσ1⟩
  have h2 := coincidenceDefect_le (σ := σ) ⟨hσ.1, hσ.2.le⟩
    ((hclose i s).trans (min_le_right _ _)) ((hclose j t).trans (min_le_right _ _))
  rw [coincidenceDefect_eq_zero.2 hco] at h2
  linarith

/-- **The height gap.**  In a clear family two points, the first on a clockwise edge, whose
horizontal projections are radially aligned with factor `σ ≤ 1` differ in height by at least a
fixed multiple of `1 - σ`. -/
theorem exists_height_gap (h : IsTransPath B γ μ C q)
    (hinj : ∀ i j s t, q i s = q j t → i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi))
    (hclear : IsClear B q) :
    ∃ g, 0 < g ∧ ∀ i a b, IsGap (B i) a b → cross2 (q i a) (q i b) < 0 → ∀ s ∈ Set.Icc a b,
      ∀ j t, ∀ σ ∈ Set.Icc (0 : ℝ) 1, q j t 0 = σ * q i s 0 → q j t 1 = σ * q i s 1 →
        g * (1 - σ) ≤ |q j t 2 - q i s 2| := by
  have hμ := h.rate_pos
  have hC := h.speed_pos
  obtain ⟨c, hc, hfar⟩ := exists_farSep (K := Unit) (fun _ => q)
    (fun i => (h.continuous i).comp continuous_snd) (fun _ => h.periodic) (fun _ => hinj)
    (show 0 < μ / (4 * C ^ 2) by positivity)
  obtain ⟨R, hR, hRle⟩ := h.exists_norm_le
  -- the distance of clockwise edges from the axis
  have hri : ∀ i, ∃ r, 0 < r ∧ ∀ a b, IsGap (B i) a b → cross2 (q i a) (q i b) < 0 →
      r ≤ -cross2 (q i a) (q i b) / ‖q i b - q i a‖ := fun i =>
    (h.breaks i).exists_pos_forall_le_gap
      (fun a b k hab => by rwa [(h.periodic i).int_mul k, (h.periodic i).int_mul k])
      (fun a b k => by rw [(h.periodic i).int_mul k, (h.periodic i).int_mul k])
      fun a b _ hab => div_pos (by linarith) (norm_pos_iff.2 fun h0 => by
        rw [sub_eq_zero] at h0
        simp [h0, cross2] at hab
        linarith)
  choose r hr0 hr using hri
  obtain ⟨r₀, hr₀, hr₀le⟩ := exists_pos_forall_le_of_finite r hr0
  set κ := min (c / (8 * R)) (1 / 2) with hκdef
  have hκ : 0 < κ := lt_min (by positivity) (by norm_num)
  obtain ⟨θ, hθ, hθle⟩ := h.exists_defect (S := 1 - κ) fun i a b hg hcr s hs j t σ hσ =>
    hclear i a b hg hcr s hs j t σ ⟨hσ.1, hσ.2.trans_lt (by linarith)⟩
  refine ⟨min θ (min (c / 2) (μ * r₀ / (4 * C))),
    lt_min hθ (lt_min (by positivity) (by positivity)), fun i a b hg hcr s hs j t σ hσ h0 h1 => ?_⟩
  set g := min θ (min (c / 2) (μ * r₀ / (4 * C))) with hgdef
  have hgθ : g ≤ θ := min_le_left _ _
  have hgc : g ≤ c / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hgr : g ≤ μ * r₀ / (4 * C) := (min_le_right _ _).trans (min_le_right _ _)
  have hgpos : 0 < g := lt_min hθ (lt_min (by positivity) (by positivity))
  have hσ' : 0 ≤ 1 - σ := by linarith [hσ.2]
  have hg1 : g * (1 - σ) ≤ g := mul_le_of_le_one_right hgpos.le (by linarith [hσ.1])
  by_cases hσκ : σ ≤ 1 - κ
  · have h2 := hθle i a b hg hcr s hs j t σ ⟨hσ.1, hσκ⟩
    rw [coincidenceDefect, h0, h1, sub_self, sub_self, abs_zero, add_zero, add_zero] at h2
    linarith
  push Not at hσκ
  have hU0 := (abs_apply_le_norm (q i s) 0).trans (hRle i s)
  have hU1 := (abs_apply_le_norm (q i s) 1).trans (hRle i s)
  by_cases hsep : i ≠ j ∨ ∀ k : ℤ, μ / (4 * C ^ 2) ≤ |s - t - k * (2 * Real.pi)|
  · have h2 := (hfar () i j s t hsep).trans (norm_le_abs_add_abs_add_abs _)
    simp only [PiLp.sub_apply, h0, h1] at h2
    rw [show q i s 0 - σ * q i s 0 = (1 - σ) * q i s 0 by ring,
      show q i s 1 - σ * q i s 1 = (1 - σ) * q i s 1 by ring, abs_mul, abs_mul,
      abs_of_nonneg hσ', abs_sub_comm (q i s 2)] at h2
    have h3 := mul_le_mul_of_nonneg_left hU0 hσ'
    have h4 := mul_le_mul_of_nonneg_left hU1 hσ'
    have h5 : κ * (4 * R) ≤ c / 2 := by
      have h6 := min_le_left (c / (8 * R)) (1 / 2)
      rw [← hκdef, le_div_iff₀ (by positivity)] at h6
      linarith
    have h7 : (1 - σ) * R ≤ κ * R := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have h8 : 0 ≤ κ * R := by positivity
    linarith
  · push Not at hsep
    obtain ⟨rfl, k, hk⟩ := hsep
    rw [abs_lt] at hk
    have hper : q i (t + k * (2 * Real.pi)) = q i t := (h.periodic i).int_mul k t
    rw [← hper] at h0 h1 ⊢
    set t' := t + k * (2 * Real.pi)
    have hmono := h.monoRate i (x := s) (X := q i s) (by rw [sub_self, norm_zero]; positivity)
    have key : μ / 2 * |t' - s| ≤ |q i t' 2 - q i s 2| := by
      rw [← inner_sub_contactDir_radial h0 h1]
      rcases le_total s t' with hle | hle
      · rw [abs_of_nonneg (sub_nonneg.2 hle)]
        exact (hmono s t' (by linarith) hle (by linarith)).trans (le_abs_self _)
      · rw [abs_of_nonpos (sub_nonpos.2 hle), ← abs_neg, ← inner_neg_left, neg_sub, neg_sub]
        exact (hmono t' s (by linarith) hle (by linarith)).trans (le_abs_self _)
    have hd := h.norm_sub_le_mul i (s := s) (t := t')
    have hd0 := (abs_apply_le_norm (q i t' - q i s) 0).trans hd
    have hd1 := (abs_apply_le_norm (q i t' - q i s) 1).trans hd
    simp only [PiLp.sub_apply, h0, h1] at hd0 hd1
    rw [show σ * q i s 0 - q i s 0 = -((1 - σ) * q i s 0) by ring, abs_neg, abs_mul,
      abs_of_nonneg hσ'] at hd0
    rw [show σ * q i s 1 - q i s 1 = -((1 - σ) * q i s 1) by ring, abs_neg, abs_mul,
      abs_of_nonneg hσ'] at hd1
    have hrU : r₀ ≤ |q i s 0| + |q i s 1| := by
      refine (hr₀le i).trans ((hr i a b hg hcr).trans (div_le_of_le_mul₀ (norm_nonneg _)
        (by positivity) ?_))
      have h4 := abs_cross2_le (q i a) (q i b) ((s - a) / (b - a))
      rw [← h.apply_of_gap' hg hs, ← h.apply_of_gap' hg hs, abs_of_neg hcr] at h4
      exact h4
    have h3 : (1 - σ) * r₀ ≤ 2 * C * |t' - s| := by
      have := mul_le_mul_of_nonneg_left hrU hσ'
      linarith
    calc g * (1 - σ) ≤ μ * r₀ / (4 * C) * (1 - σ) := mul_le_mul_of_nonneg_right hgr hσ'
      _ = μ / (4 * C) * ((1 - σ) * r₀) := by ring
      _ ≤ μ / (4 * C) * (2 * C * |t' - s|) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = μ / 2 * |t' - s| := by field_simp; ring
      _ ≤ _ := key

end IsTransPath

end Knot
