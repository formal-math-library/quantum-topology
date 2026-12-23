/-
Polygonal paths transverse to the standard contact planes.
-/
import Canon.Knot.Transverse
import Canon.Lemmas.Knot.PolyPath
import Canon.Lemmas.Knot.Polygon.BreakReps
import Canon.Lemmas.PLAlexander.Plane

/-!
# Transverse polygonal paths

The value of the contact form `dz + x dy - y dx` at `X` on a vector `v` is the inner product of
`v` with `contactDir X`.  On a straight edge from `p` to `q` it is the constant
`contactIncrement p q = q₂ - p₂ + cross2 p q`.  So a closed polygonal path is transverse when
these increments are positive, and then, near every point `X` close to the path, it advances in
the direction `contactDir X` at a rate and at a scale that only depend on a lower bound `μ` of
the increments and on an upper bound `C` of the speed.

* `Knot.IsTransPath B γ μ C q`: the closed paths `q i` are piecewise linear with these bounds.
* `Knot.IsTransPath.monoRate`: the uniform rate of advance.
* `Knot.exists_isTransPath`: the bounds exist when all increments are positive.
-/

open scoped InnerProductSpace

open PolyLink

noncomputable section

namespace Knot

/-- The vector whose inner products are the values at `X` of `dz + x dy - y dx`. -/
def contactDir (X : R3) : R3 := quarterTurn X + EuclideanSpace.single 2 1

/-- The inner product with `contactDir X`, in coordinates. -/
theorem inner_contactDir (X v : R3) :
    ⟪v, contactDir X⟫_ℝ = v 2 + X 0 * v 1 - X 1 * v 0 := by
  rw [contactDir, inner_add_right, inner_quarterTurn, EuclideanSpace.inner_single_right]
  simp
  ring

/-- The contact form is the inner product with `contactDir`. -/
theorem standardContactForm_eq_inner (X v : R3) :
    standardContactForm X v = ⟪v, contactDir X⟫_ℝ := by
  rw [inner_contactDir]
  simp [standardContactForm]

/-- The integral of `dz + x dy - y dx` over the straight segment from `p` to `q`. -/
def contactIncrement (p q : R3) : ℝ := q 2 - p 2 + cross2 p q

/-- A chord and the contact direction at its first point. -/
theorem inner_sub_contactDir (p q : R3) : ⟪q - p, contactDir p⟫_ℝ = contactIncrement p q := by
  rw [inner_contactDir, contactIncrement, cross2]
  simp only [PiLp.sub_apply]
  ring

/-- A bound for the speed of a piecewise linear path on the gaps between consecutive break
points is a bound on every interval. -/
theorem IsPLPath.norm_sub_le_of_gaps {B : Set ℝ} {γ : ℝ} {q : ℝ → R3} (h : IsPLPath B γ q)
    (hB : IsBreakSet B γ) {C : ℝ} (hC : 0 ≤ C)
    (hlip : ∀ a b, IsGap B a b → ‖q b - q a‖ ≤ C * (b - a)) {s t : ℝ} (hst : s ≤ t) :
    ‖q t - q s‖ ≤ C * (t - s) := by
  rcases (norm_nonneg (q t - q s)).eq_or_lt with h0 | h0
  · rw [← h0]
    exact mul_nonneg hC (sub_nonneg.2 hst)
  have key : MonoRate q (-(q t - q s)) (-(C * ‖q t - q s‖)) s t := by
    refine monoRate_of_local (h.continuous hB.pos) fun y _ _ => ?_
    obtain ⟨a, b, hg, hay, hyb⟩ := hB.exists_gap y
    refine ⟨b - y, by linarith, fun z hyz hzb => ?_⟩
    rw [h.chord hg.2.2.1 hg.2.2.2 hay hyz (by linarith), real_inner_smul_left, inner_neg_right]
    have hd : 0 < b - a := sub_pos.2 hg.2.2.1
    have h1 := (real_inner_le_norm (q b - q a) (q t - q s)).trans
      (mul_le_mul_of_nonneg_right (hlip a b hg) h0.le)
    have h3 := mul_le_mul_of_nonneg_left h1 (div_nonneg (by linarith : 0 ≤ z - y) hd.le)
    have e1 : (z - y) / (b - a) * (C * (b - a) * ‖q t - q s‖) = C * (z - y) * ‖q t - q s‖ := by
      field_simp
    nlinarith
  have h1 := key s t le_rfl hst le_rfl
  rw [inner_neg_right, real_inner_self_eq_norm_sq] at h1
  by_contra hcon
  push Not at hcon
  nlinarith [mul_lt_mul_of_pos_right hcon h0]

/-- **A bound for the rate of advance.**  A closed piecewise linear path whose edges have
increments at least `μ` per unit of the parameter in the direction `quarterTurn X + e` at their
own points `X`, and speed at most `C`, advances at the rate `μ / 2` in this direction on every
interval of radius `μ / (4 C²)` about a parameter where the path is within `μ / (4 C)` of `X`. -/
theorem IsPLPath.monoRate_quarterTurn_add {B : Set ℝ} {γ : ℝ} {q : ℝ → R3}
    (h : IsPLPath B γ q) (hB : IsBreakSet B γ) (e : R3) {μ C : ℝ} (hμ : 0 < μ) (hC : 0 < C)
    (hinc : ∀ a b, IsGap B a b → μ * (b - a) ≤ ⟪q b - q a, quarterTurn (q a) + e⟫_ℝ)
    (hlip : ∀ a b, IsGap B a b → ‖q b - q a‖ ≤ C * (b - a))
    {x : ℝ} {X : R3} (hX : ‖X - q x‖ ≤ μ / (4 * C)) :
    MonoRate q (quarterTurn X + e) (μ / 2) (x - μ / (4 * C ^ 2)) (x + μ / (4 * C ^ 2)) := by
  have hc := h.continuous hB.pos
  have hspeed : ∀ s t, s ≤ t → ‖q t - q s‖ ≤ C * (t - s) := fun s t hst =>
    h.norm_sub_le_of_gaps hB hC.le hlip hst
  refine monoRate_of_local hc fun y hlo hhi => ?_
  obtain ⟨a, b, hg, hay, hyb⟩ := hB.exists_gap y
  refine ⟨b - y, by linarith, fun z hyz hzb => ?_⟩
  rw [h.chord hg.2.2.1 hg.2.2.2 hay hyz (by linarith), real_inner_smul_left]
  have hd : 0 < b - a := sub_pos.2 hg.2.2.1
  -- the edge, seen from `X`
  have hyx : ‖q x - q y‖ ≤ C * (μ / (4 * C ^ 2)) := by
    rcases le_total y x with hle | hle
    · exact (hspeed y x hle).trans (mul_le_mul_of_nonneg_left (by linarith) hC.le)
    · rw [norm_sub_rev]
      exact (hspeed x y hle).trans (mul_le_mul_of_nonneg_left (by linarith) hC.le)
  have hXy : ‖X - q y‖ ≤ μ / (2 * C) := by
    have e1 : X - q y = (X - q x) + (q x - q y) := by abel
    have e2 : μ / (4 * C) + C * (μ / (4 * C ^ 2)) = μ / (2 * C) := by
      field_simp
      ring
    rw [e1]
    exact (norm_add_le _ _).trans ((add_le_add hX hyx).trans_eq e2)
  have hline : q y = q a + ((y - a) / (b - a)) • (q b - q a) := by
    exact h.2 a b hg.2.2.1 hg.2.2.2 y ⟨hay, hyb.le⟩
  have hedge : ⟪q b - q a, quarterTurn X + e⟫_ℝ = ⟪q b - q a, quarterTurn (q a) + e⟫_ℝ +
      ((X - q y) 0 * (q b - q a) 1 - (X - q y) 1 * (q b - q a) 0) := by
    rw [hline]
    simp only [inner_add_right, inner_quarterTurn, PiLp.sub_apply, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul]
    ring
  have herr := neg_le_of_abs_le (abs_angular_le (X - q y) (q b - q a))
  have hprod : ‖X - q y‖ * ‖q b - q a‖ ≤ μ / (2 * C) * (C * (b - a)) :=
    mul_le_mul hXy (hlip a b hg) (norm_nonneg _) (by positivity)
  have e3 : μ / (2 * C) * (C * (b - a)) = μ / 2 * (b - a) := by
    field_simp
  have hmain := hinc a b hg
  have hfin : μ / 2 * (b - a) ≤ ⟪q b - q a, quarterTurn X + e⟫_ℝ := by
    rw [hedge]
    linarith
  have h2 : 0 ≤ (z - y) / (b - a) := div_nonneg (by linarith) hd.le
  calc μ / 2 * (z - y) = (z - y) / (b - a) * (μ / 2 * (b - a)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hfin h2

variable {n : ℕ}

/-- The families of closed piecewise linear paths whose edges have contact increment at least
`μ` and length at most `C` per unit of the parameter. -/
structure IsTransPath (B : Fin n → Set ℝ) (γ μ C : ℝ) (q : Fin n → ℝ → R3) : Prop where
  /-- The bound for the increments is positive. -/
  rate_pos : 0 < μ
  /-- The bound for the speed is positive. -/
  speed_pos : 0 < C
  /-- The break points of each path form a periodic discrete set. -/
  breaks : ∀ i, IsBreakSet (B i) γ
  /-- Each path is piecewise linear with the given break points. -/
  pl : ∀ i, IsPLPath (B i) γ (q i)
  /-- Each path is closed. -/
  periodic : ∀ i, Function.Periodic (q i) (2 * Real.pi)
  /-- The contact increments are bounded below. -/
  rate : ∀ i a b, IsGap (B i) a b → μ * (b - a) ≤ contactIncrement (q i a) (q i b)
  /-- The speed is bounded above. -/
  speed : ∀ i a b, IsGap (B i) a b → ‖q i b - q i a‖ ≤ C * (b - a)

namespace IsTransPath

variable {B : Fin n → Set ℝ} {γ μ C : ℝ} {q : Fin n → ℝ → R3}

/-- A family of transverse polygonal paths is continuous. -/
theorem continuous (h : IsTransPath B γ μ C q) (i : Fin n) : Continuous (q i) :=
  (h.pl i).continuous (h.breaks i).pos

/-- The bounds of a family of transverse polygonal paths may be weakened. -/
theorem mono (h : IsTransPath B γ μ C q) {μ' C' : ℝ} (hμ : 0 < μ') (hμle : μ' ≤ μ) (hC : C ≤ C') :
    IsTransPath B γ μ' C' q :=
  ⟨hμ, h.speed_pos.trans_le hC, h.breaks, h.pl, h.periodic,
    fun i a b hg => (mul_le_mul_of_nonneg_right hμle (sub_pos.2 hg.2.2.1).le).trans
      (h.rate i a b hg),
    fun i a b hg => (h.speed i a b hg).trans
      (mul_le_mul_of_nonneg_right hC (sub_pos.2 hg.2.2.1).le)⟩

/-- **Uniform advance in the contact directions.**  A family of transverse polygonal paths
advances at the rate `μ / 2` in the direction `contactDir X` on every interval of radius
`μ / (4 C²)` about a parameter where it is within `μ / (4 C)` of `X`. -/
theorem monoRate (h : IsTransPath B γ μ C q) (i : Fin n) {x : ℝ} {X : R3}
    (hX : ‖X - q i x‖ ≤ μ / (4 * C)) :
    MonoRate (q i) (contactDir X) (μ / 2) (x - μ / (4 * C ^ 2)) (x + μ / (4 * C ^ 2)) :=
  (h.pl i).monoRate_quarterTurn_add (h.breaks i) _ h.rate_pos h.speed_pos
    (fun a b hg => (h.rate i a b hg).trans_eq (inner_sub_contactDir _ _).symm) (h.speed i) hX

/-- A family of transverse polygonal paths advances in some direction on every short interval. -/
theorem locDir (h : IsTransPath B γ μ C q) (i : Fin n) : LocDir (q i) (μ / (4 * C ^ 2)) := by
  intro s
  have := h.rate_pos
  have := h.speed_pos
  have hr : 0 < μ / (4 * C ^ 2) := by positivity
  exact ⟨_, μ / 2, by positivity, (h.monoRate i (x := s) (X := q i s)
    (by rw [sub_self, norm_zero]; positivity)).mono (by linarith) le_rfl⟩

/-- The path between two consecutive break points. -/
theorem apply_of_gap (h : IsTransPath B γ μ C q) {i : Fin n} {a b : ℝ} (hg : IsGap (B i) a b)
    {s : ℝ} (hs : s ∈ Set.Icc a b) :
    q i s = q i a + ((s - a) / (b - a)) • (q i b - q i a) :=
  (h.pl i).2 a b hg.2.2.1 hg.2.2.2 s hs

/-- The speed of a transverse polygonal path is bounded on every interval. -/
theorem norm_sub_le_mul (h : IsTransPath B γ μ C q) (i : Fin n) {s t : ℝ} :
    ‖q i t - q i s‖ ≤ C * |t - s| := by
  wlog hst : s ≤ t generalizing s t
  · rw [norm_sub_rev, abs_sub_comm]
    exact this (le_of_not_ge hst)
  rw [abs_of_nonneg (sub_nonneg.2 hst)]
  exact (h.pl i).norm_sub_le_of_gaps (h.breaks i) h.speed_pos.le (h.speed i) hst

end IsTransPath

/-- A family of closed polygonal paths whose edges all have positive contact increment has
positive bounds for the increments and the speed. -/
theorem exists_isTransPath {B : Fin n → Set ℝ} {γ : ℝ} {q : Fin n → ℝ → R3}
    (hB : ∀ i, IsBreakSet (B i) γ) (hpl : ∀ i, IsPLPath (B i) γ (q i))
    (hper : ∀ i, Function.Periodic (q i) (2 * Real.pi))
    (hpos : ∀ i a b, IsGap (B i) a b → 0 < contactIncrement (q i a) (q i b)) :
    ∃ μ C, IsTransPath B γ μ C q := by
  have hinv : ∀ (f : R3 → R3 → ℝ → ℝ) i a b (k : ℤ),
      f (q i (a + k * (2 * Real.pi))) (q i (b + k * (2 * Real.pi)))
        (b + k * (2 * Real.pi) - (a + k * (2 * Real.pi))) = f (q i a) (q i b) (b - a) := by
    intro f i a b k
    rw [(hper i).int_mul k, (hper i).int_mul k, show b + k * (2 * Real.pi) -
      (a + k * (2 * Real.pi)) = b - a by ring]
  have h1 : ∀ i, ∃ c, 0 < c ∧ ∀ a b, IsGap (B i) a b → True →
      c ≤ contactIncrement (q i a) (q i b) / (b - a) := fun i =>
    (hB i).exists_pos_forall_le_gap (fun _ _ _ _ => trivial)
      (hinv (fun p p' l => contactIncrement p p' / l) i)
      fun a b hg _ => div_pos (hpos i a b hg) (sub_pos.2 hg.2.2.1)
  have h2 : ∀ i, ∃ C, 1 ≤ C ∧ ∀ a b, IsGap (B i) a b → ‖q i b - q i a‖ / (b - a) ≤ C :=
    fun i => (hB i).exists_forall_gap_le (hinv (fun p p' l => ‖p' - p‖ / l) i)
  choose c hc0 hc using h1
  choose C hC1 hC using h2
  obtain ⟨μ, hμ, hμle⟩ := exists_pos_forall_le_of_finite c hc0
  obtain ⟨C₀, hC₀⟩ := (Set.finite_range C).bddAbove
  refine ⟨μ, max C₀ 1, hμ, lt_max_of_lt_right one_pos, hB, hpl, hper,
    fun i a b hg => ?_, fun i a b hg => ?_⟩
  · have h3 := (hμle i).trans (hc i a b hg trivial)
    rwa [le_div_iff₀ (sub_pos.2 hg.2.2.1)] at h3
  · have h3 := (hC i a b hg).trans ((hC₀ ⟨i, rfl⟩).trans (le_max_left C₀ 1))
    rwa [div_le_iff₀ (sub_pos.2 hg.2.2.1)] at h3

end Knot
