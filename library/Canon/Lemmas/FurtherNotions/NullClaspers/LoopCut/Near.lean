/-
A leaf in a node squeezed into a neighbourhood of a parallel of its core and of the axis beyond.
-/
import Canon.Lemmas.FurtherNotions.NullClaspers.LoopCut.Squeeze

/-!
# The squeezed leaf

## Main definitions

* `FurtherNotions.NullClaspers.LoopCut.nearRing`: the points close to a parallel of the core.

## Main results

* `FurtherNotions.NullClaspers.LoopCut.exists_squeeze`: an isotopy in the room brings the ring of a
  leaf, stretched along the axis, into an open set around a parallel of the core and the axis
  beyond it.
-/

open Set Clasper Clasper.TreeSurgery
open SmoothReparam (step step_of_le step_of_ge)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.NullClaspers.LoopCut

variable {ρ τ θ ε η : ℝ} {e : ℝ → ℝ}

/-- The points close to the parallel of the core over the circle of radius `ρ`. -/
def nearRing (ρ η : ℝ) : Set (ℝ × ℂ) :=
  {p | |(p.2.re - 1) ^ 2 + p.2.im ^ 2 - ρ ^ 2| < η ∧ |p.1 - ringHeight ρ p.2.im| < η}

/-- Pulled all the way, the points of a bounded set come close to a number. -/
theorem abs_combo_sub_le_mul {a b s : ℝ} (hs : s ≤ 1) {M : ℝ} (h : |a - b| ≤ M) :
    |(1 - s) * a + s * b - b| ≤ (1 - s) * M := by
  rw [show (1 - s) * a + s * b - b = (1 - s) * (a - b) by ring, abs_mul,
    abs_of_nonneg (sub_nonneg.2 hs)]
  exact mul_le_mul_of_nonneg_left h (sub_nonneg.2 hs)

/-- The vertical motions bring the points close to the parallel, and beyond it to the axis. -/
theorem vertical_near {h y x : ℝ} (hε : ε = 1 ∨ ε = -1) (hρ : 2 ≤ ρ) (hρ' : ρ ≤ 2001 / 1000)
    (hη : 0 < η) (hη' : η ≤ 1 / 10) (hh : |h| ≤ 1 / 2) (hy : |y| ≤ 208 / 100) (hx : -(1 / 2) ≤ x) :
    (|(x - 1) ^ 2 + ((η / 100) * y + (1 - η / 100) * (ε * arcRoot ρ (η ^ 2 / 100) (x - 1))) ^ 2 -
        ρ ^ 2| < η ∧
      |(η / 100) * h + (1 - η / 100) * ringHeight ρ (ε * arcRoot ρ (η ^ 2 / 100) (x - 1)) -
        ringHeight ρ ((η / 100) * y + (1 - η / 100) * (ε * arcRoot ρ (η ^ 2 / 100) (x - 1)))| < η) ∨
    |(η / 100) * h + (1 - η / 100) * ringHeight ρ (ε * arcRoot ρ (η ^ 2 / 100) (x - 1))| < η ∧
      |(η / 100) * y + (1 - η / 100) * (ε * arcRoot ρ (η ^ 2 / 100) (x - 1))| < η ∧
        1 + ρ - η < x := by
  have hτ : 0 < η ^ 2 / 100 := by positivity
  have hτ' : η ^ 2 / 100 ≤ 1 / 100 := by nlinarith
  have hY0 : 0 < arcRoot ρ (η ^ 2 / 100) (x - 1) := arcRoot_pos hτ
  have hYρ := arcRoot_le (x := x - 1) hρ hτ hτ'
  set Y := arcRoot ρ (η ^ 2 / 100) (x - 1) with hY
  have hεY : |ε * Y| = Y := by rcases hε with rfl | rfl <;> simp [abs_of_pos hY0]
  have hεY2 : (ε * Y) ^ 2 = Y ^ 2 := by rw [← sq_abs, hεY]
  set b := ε * Y with hb
  set δ := η / 100 with hδ
  have hδ0 : 0 < δ := by positivity
  have hr0 : |ringHeight ρ b| ≤ 1 / 4 := abs_ringHeight_le (by linarith) (by rwa [hεY])
  have h1 := abs_combo_sub_le_mul (s := 1 - δ) (by linarith) (M := 41 / 10)
    ((abs_sub y b).trans (by rw [hεY]; linarith))
  have h2 := abs_combo_sub_le_mul (s := 1 - δ) (by linarith) (M := 3 / 4)
    ((abs_sub h (ringHeight ρ b)).trans (by linarith))
  simp only [sub_sub_cancel] at h1 h2
  set z := δ * y + (1 - δ) * b with hz
  set k := δ * h + (1 - δ) * ringHeight ρ b with hk
  have hzb : |z| ≤ Y + δ * (41 / 10) := by
    have := abs_add_le (z - b) b
    rw [sub_add_cancel, hεY] at this
    linarith
  rcases le_or_gt (2 * (η ^ 2 / 100)) (ρ ^ 2 - (x - 1) ^ 2) with h3 | h3
  · left
    have h4 : (x - 1) ^ 2 + z ^ 2 - ρ ^ 2 = (z - b) * (z + b) := by
      have := arcRoot_sq hτ h3
      rw [← hY, ← hεY2] at this
      linarith
    have h5 : |z + b| ≤ 42 / 10 := (abs_add_le _ _).trans (by rw [hεY]; linarith)
    have h6 := abs_ringHeight_sub_ringHeight_le (a := b) (b := z) hρ (by rw [hεY]; linarith)
      (by linarith)
    have h7 := abs_add_le (k - ringHeight ρ b) (ringHeight ρ b - ringHeight ρ z)
    rw [sub_add_sub_cancel] at h7
    rw [abs_sub_comm b z] at h6
    refine ⟨?_, by linarith⟩
    rw [h4, abs_mul]
    nlinarith [abs_nonneg (z - b), abs_nonneg (z + b)]
  · right
    have h4 : Y ≤ η / 7 := by
      refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
      have := arcRoot_sq_le hτ h3.le
      rw [← hY] at this
      nlinarith
    have h5 := abs_ringHeight_sub_ringHeight_le (a := b) (b := 0) hρ (by rw [hεY]; linarith)
      (by norm_num)
    rw [show ringHeight ρ 0 = 0 by simp [ringHeight], sub_zero, sub_zero, hεY] at h5
    have h6 := abs_add_le (k - ringHeight ρ b) (ringHeight ρ b)
    rw [sub_add_cancel] at h6
    refine ⟨by linarith, by linarith, ?_⟩
    by_contra h7
    nlinarith

/-- The horizontal motion keeps the points which are close to the parallel close to it, and brings
the others close to it where it pulls them all the way. -/
theorem horizontal_near {h u v y s : ℝ} (hρ : 2 ≤ ρ) (hρ' : ρ ≤ 2001 / 1000) (hη : 0 < η)
    (hη' : η ≤ 1 / 10) (hu : u ≤ -1) (hN : u ^ 2 + y ^ 2 ≤ (208 / 100) ^ 2) (hh : |h| ≤ 57 / 100)
    (hv : 0 ≤ v) (hv' : v ^ 2 + y ^ 2 = ρ ^ 2) (hs : s ∈ Icc (0 : ℝ) 1)
    (hq : |u ^ 2 + y ^ 2 - ρ ^ 2| < η ∧ |h - ringHeight ρ y| < η ∨ 1 - s ≤ η / 100) :
    |((1 - s) * u - s * v) ^ 2 + y ^ 2 - ρ ^ 2| < η ∧
      |(1 - s) * h + s * ringHeight ρ y - ringHeight ρ y| < η := by
  have e1 : ((1 - s) * u - s * v) ^ 2 + y ^ 2 - ρ ^ 2 = ((1 - s) * u - s * v) ^ 2 - v ^ 2 := by
    rw [← hv']; ring
  rw [e1]
  rcases hq with ⟨h1, h2⟩ | h1
  · have e2 : u ^ 2 + y ^ 2 - ρ ^ 2 = u ^ 2 - v ^ 2 := by rw [← hv']; ring
    rw [e2] at h1
    have h3 := abs_le.1 (le_refl |u ^ 2 - v ^ 2|)
    have h4 := sq_mem_of_segment (a := -u) (b := v) (N₀ := v ^ 2 - |u ^ 2 - v ^ 2|)
      (N₁ := v ^ 2 + |u ^ 2 - v ^ 2|) (by linarith) hv hs
      (by rw [neg_sq]; exact ⟨by linarith, by linarith⟩)
      ⟨by linarith [abs_nonneg (u ^ 2 - v ^ 2)], by linarith [abs_nonneg (u ^ 2 - v ^ 2)]⟩
    rw [show (1 - s) * -u + s * v = -((1 - s) * u - s * v) by ring, neg_sq] at h4
    refine ⟨(abs_le.2 ⟨by linarith [h4.1], by linarith [h4.2]⟩).trans_lt h1, ?_⟩
    exact ((abs_combo_sub_le_mul hs.2 le_rfl).trans
      (mul_le_of_le_one_left (abs_nonneg _) (by linarith [hs.1]))).trans_lt h2
  · have hvρ : v ≤ ρ := le_of_pow_le_pow_left₀ two_ne_zero (by linarith) (by nlinarith)
    have huv : -(208 / 100) ≤ u := (abs_le_of_sq_le_sq' (b := 208 / 100) (by nlinarith)
      (by norm_num)).1
    have h2 : |u + v| ≤ 41 / 10 := abs_le.2 ⟨by linarith, by linarith⟩
    have h3 : |(1 - s) * u - s * v - v| ≤ 41 / 10 := by
      rw [abs_le]
      constructor <;> nlinarith [hs.1, hs.2]
    have h4 : |ringHeight ρ y| ≤ 1 / 4 := abs_ringHeight_le (by linarith)
      (abs_le_of_sq_le_sq (by nlinarith) (by linarith))
    constructor
    · rw [show ((1 - s) * u - s * v) ^ 2 - v ^ 2 =
        (1 - s) * ((u + v) * ((1 - s) * u - s * v - v)) by ring, abs_mul, abs_mul,
        abs_of_nonneg (sub_nonneg.2 hs.2)]
      have h5 : |u + v| * |(1 - s) * u - s * v - v| ≤ 41 / 10 * (41 / 10) :=
        mul_le_mul h2 h3 (abs_nonneg _) (by norm_num)
      nlinarith [hs.2]
    · have h5 := abs_combo_sub_le_mul hs.2 (M := 82 / 100)
        ((abs_sub h (ringHeight ρ y)).trans (by linarith))
      nlinarith [hs.2]

/-- The horizontal motion brings the left half of the ring close to the parallel. -/
theorem horizontal_mem_nearRing {ψ : ℝ × ℂ → ℝ × ℂ} {q : ℝ × ℂ} (hρ : 2 ≤ ρ)
    (hρ' : ρ ≤ 2001 / 1000) (hη : 0 < η) (hη' : η ≤ 1 / 10)
    (hfix : capWeight q.2.im = 0 → ψ q = q)
    (hψ : |q.2.im| ≤ 8 / 5 → ψ q = q + ((1 - η / 100) * capWeight q.2.im) •
      (capCurve ρ (η ^ 2 / 100) q.2.im - q))
    (hq : q ∈ closedRing (27 / 100)) (hq0 : q.2.re ≤ 0)
    (hq1 : q ∈ nearRing ρ η ∨ |q.2.im| ≤ 3 / 2) : ψ q ∈ nearRing ρ η := by
  obtain ⟨d1, d2, d3⟩ := mem_closedRing_iff.1 hq
  have d4 := (abs_le_of_mem_closedRing hq).1
  rcases le_or_gt |q.2.im| (8 / 5) with h | h
  · have hτ : 0 < η ^ 2 / 100 := by positivity
    have hy2 : q.2.im ^ 2 ≤ (8 / 5) ^ 2 := sq_le_sq' (by linarith [abs_le.1 h]) (abs_le.1 h).2
    have hv : arcRoot ρ (η ^ 2 / 100) q.2.im ^ 2 + q.2.im ^ 2 = ρ ^ 2 := by
      rw [arcRoot_sq hτ (by nlinarith)]; ring
    have hw := capWeight_mem q.2.im
    have hs : (1 - η / 100) * capWeight q.2.im ∈ Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg (by linarith) hw.1, mul_le_one₀ (by linarith) hw.1 hw.2⟩
    obtain ⟨f1, f2⟩ := horizontal_near (h := q.1) (u := q.2.re - 1) hρ hρ' hη hη' (by linarith) d2
      (by linarith) (arcRoot_pos hτ).le hv hs (hq1.imp id fun h6 => by
        rw [capWeight, step_of_le (by norm_num) (sq_le_sq' (by linarith [abs_le.1 h6])
          (abs_le.1 h6).2)]
        linarith)
    rw [hψ h]
    set s := (1 - η / 100) * capWeight q.2.im with hsdef
    set v := arcRoot ρ (η ^ 2 / 100) q.2.im with hvdef
    have e1 : (q + s • (capCurve ρ (η ^ 2 / 100) q.2.im - q)).1 =
        (1 - s) * q.1 + s * ringHeight ρ q.2.im := by simp [capCurve]; ring
    have e2 : (q + s • (capCurve ρ (η ^ 2 / 100) q.2.im - q)).2.re - 1 =
        (1 - s) * (q.2.re - 1) - s * v := by simp [capCurve, hvdef]; ring
    have e3 : (q + s • (capCurve ρ (η ^ 2 / 100) q.2.im - q)).2.im = q.2.im := by simp [capCurve]
    exact ⟨by rwa [e2, e3], by rwa [e1, e3]⟩
  · rw [hfix (by
      rw [capWeight, step_of_ge (by norm_num) (by
        rw [← sq_abs q.2.im]; exact pow_le_pow_left₀ (by norm_num) h.le 2), sub_self])]
    exact hq1.resolve_right fun h6 => by linarith

/-- Where the vertical motions leave the points of the stretched ring. -/
theorem vertical_mem_nearRing {p q : ℝ × ℂ} (hρ : 2 ≤ ρ) (hρ' : ρ ≤ 2001 / 1000) (hη : 0 < η)
    (hη' : η ≤ 1 / 10) (hem : Monotone e) (he0 : ∀ x ≤ 311 / 200, e x = x)
    (hp : p ∈ closedRing (1 / 5)) (hε : ε = 1 ∨ ε = -1) (hp0 : 0 ≤ ε * p.2.im)
    (hp1 : -(3 / 5) ≤ p.2.re)
    (hq : q = updRe (fun p => e p.2.re) p + ((1 - η / 100) * barWeight (e p.2.re)) •
      (barCurve ρ (η ^ 2 / 100) ε (e p.2.re) - updRe (fun p => e p.2.re) p)) :
    q.2.re = e p.2.re ∧ (q.2.re ≤ 1553 / 1000 → q ∈ closedRing (27 / 100)) ∧
      (-(1 / 2) ≤ q.2.re → q.2.re ≤ 7 →
        q ∈ nearRing ρ η ∨ |q.1| < η ∧ |q.2.im| < η ∧ 1 + ρ - η < q.2.re) := by
  obtain ⟨d1, d2, d3⟩ := mem_closedRing_iff.1 hp
  obtain ⟨d4, d5⟩ := abs_le_of_mem_closedRing hp
  have hτ : 0 < η ^ 2 / 100 := by positivity
  have hw := barWeight_mem (e p.2.re)
  have hw1 : -(1 / 2) ≤ e p.2.re → e p.2.re ≤ 7 → barWeight (e p.2.re) = 1 := fun h h' => by
    rw [barWeight, step_of_ge (by norm_num) h, step_of_le (by norm_num) (by linarith), sub_zero,
      mul_one]
  have hs : (1 - η / 100) * barWeight (e p.2.re) ∈ Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg (by linarith) hw.1, mul_le_one₀ (by linarith) hw.1 hw.2⟩
  have hX0 : e p.2.re ≤ 1553 / 1000 → e p.2.re = p.2.re := fun h => he0 _ (by
    by_contra h6
    have h7 := hem (not_le.1 h6).le
    rw [he0 _ le_rfl] at h7
    linarith)
  set X := e p.2.re with hX
  set s := (1 - η / 100) * barWeight X with hsdef
  have e1 : q.1 = (1 - s) * p.1 + s * ringHeight ρ (ε * arcRoot ρ (η ^ 2 / 100) (X - 1)) := by
    simp [hq, barCurve, updRe]; ring
  have e2 : q.2.re = X := by simp [hq, barCurve, updRe, hX]
  have e3 : q.2.im = (1 - s) * p.2.im + s * (ε * arcRoot ρ (η ^ 2 / 100) (X - 1)) := by
    simp [hq, barCurve, updRe]; ring
  rw [e2]
  refine ⟨rfl, fun h => ?_, fun h h' => ?_⟩
  · have hXp := hX0 h
    have hu : (p.2.re - 1) ^ 2 ≤ 64 / 25 := by nlinarith
    have hY : (p.2.re - 1) ^ 2 + arcRoot ρ (η ^ 2 / 100) (p.2.re - 1) ^ 2 = ρ ^ 2 := by
      rw [arcRoot_sq hτ (by nlinarith)]; ring
    rw [mem_closedRing_iff, e1, e2, e3, hXp]
    exact vertical_mem' hε hρ hρ' hu d1 d2 hp0 d3 (arcRoot_pos hτ).le hY hs
  · have hs1 : s = 1 - η / 100 := by rw [hsdef, hw1 h h', mul_one]
    rw [nearRing, mem_ofPred_eq, e1, e2, e3, hs1, sub_sub_cancel]
    exact vertical_near hε hρ hρ' hη hη' (by linarith) d5 h

/-- After the vertical motions, the horizontal one ends in a set which contains all points near the
parallel and near the axis beyond it, and all far points. -/
theorem mem_of_vertical {W : Set (ℝ × ℂ)} {ψ : ℝ × ℂ → ℝ × ℂ} {q : ℝ × ℂ} (hρ : 2 ≤ ρ)
    (hη' : η ≤ 1 / 10) (hfar : 7 < q.2.re → q ∈ W) (hring : nearRing ρ η ⊆ W)
    (haxis : |q.1| < η → |q.2.im| < η → q.2.re ∈ Ioc (1 + ρ - η) 8 → q ∈ W)
    (hfix : 1 / 4 ≤ q.2.re → ψ q = q) (hfix' : capWeight q.2.im = 0 → ψ q = q)
    (hψ : q ∈ closedRing (27 / 100) → q.2.re ≤ 0 → (q ∈ nearRing ρ η ∨ |q.2.im| ≤ 3 / 2) → ψ q ∈ W)
    (hQ : q.2.re ≤ 1553 / 1000 → q ∈ closedRing (27 / 100))
    (hN : -(1 / 2) ≤ q.2.re → q.2.re ≤ 7 →
      q ∈ nearRing ρ η ∨ |q.1| < η ∧ |q.2.im| < η ∧ 1 + ρ - η < q.2.re) : ψ q ∈ W := by
  rcases lt_or_ge 7 q.2.re with h7 | h7
  · rw [hfix (by linarith)]
    exact hfar h7
  rcases lt_or_ge q.2.re (-(1 / 2)) with h8 | h8
  · have h9 := hQ (by linarith)
    obtain ⟨-, g2, -⟩ := mem_closedRing_iff.1 h9
    exact hψ h9 (by linarith) (.inr (abs_le_of_sq_le_sq (by nlinarith) (by norm_num)))
  rcases le_or_gt q.2.re 0 with h10 | h10
  · exact hψ (hQ (by linarith)) h10 (.inl ((hN h8 h7).resolve_right fun h => by linarith [h.2.2]))
  · have h11 : ψ q = q := by
      rcases le_or_gt (1 / 4) q.2.re with h12 | h12
      · exact hfix h12
      · obtain ⟨g1, -, -⟩ := mem_closedRing_iff.1 (hQ (by linarith))
        exact hfix' (by rw [capWeight, step_of_ge (by norm_num) (by nlinarith), sub_self])
    rw [h11]
    exact (hN h8 h7).elim (fun h => hring h) fun h => haxis h.1 h.2.1 ⟨h.2.2, by linarith⟩

/-- **The squeezed leaf.**  Let an open set contain the parallel over the circle of radius `ρ`, the
axis beyond it and all far points.  An isotopy in the room brings the stretched ring into it. -/
theorem exists_squeeze {W : Set (ℝ × ℂ)} (hW : IsOpen W) (hρ : 2 ≤ ρ) (hρ' : ρ ≤ 2001 / 1000)
    (hP : ∀ t : ℝ, stdTube (t, ((20 * (ρ - 2) : ℝ) : ℂ)) ∈ W)
    (hJ : ∀ x ∈ Icc (1 + ρ) 8, ((0 : ℝ), (x : ℂ)) ∈ W) (hfar : ∀ p : ℝ × ℂ, 7 < p.2.re → p ∈ W)
    (he : Continuous e) (hem : Monotone e) (he0 : ∀ x ≤ 311 / 200, e x = x)
    (he1 : e (63 / 40) = 303 / 40) :
    ∃ ψ : SupportedIsotopy 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ), ψ.support ⊆ room ∧
      ∀ p ∈ closedRing (1 / 5), ψ.toFun 1 (updRe (fun p => e p.2.re) p) ∈ W := by
  obtain ⟨ε₁, hε₁, hring⟩ := exists_near_ring hW (by linarith) hP
  obtain ⟨ε₂, hε₂, haxis⟩ := exists_near_axis hW (by linarith) hJ
  obtain ⟨η, hη, h1, h2, hη'⟩ : ∃ η > 0, η ≤ ε₁ ∧ η ≤ ε₂ ∧ η ≤ 1 / 10 :=
    ⟨min (min ε₁ ε₂) (1 / 10), by positivity, (min_le_left _ _).trans (min_le_left _ _),
      (min_le_left _ _).trans (min_le_right _ _), min_le_right _ _⟩
  have hτ : 0 < η ^ 2 / 100 := by positivity
  have hτ' : η ^ 2 / 100 ≤ 1 / 100 := by nlinarith
  have hθ : 1 - η / 100 ∈ Ico (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hnear : ∀ p ∈ nearRing ρ η, p ∈ W := fun p hp => hring p
    (by
      rw [Complex.sq_norm, Complex.normSq_apply]
      refine lt_of_eq_of_lt ?_ (hp.1.trans_le h1)
      simp [sq]) (hp.2.trans_le h1)
  obtain ⟨ψ₁, a1, b1, c1⟩ := exists_vertical (ε := 1) (.inl rfl) hρ hρ' hτ hτ' hθ he hem he0 he1
  obtain ⟨ψ₂, a2, b2, c2⟩ := exists_vertical (ε := -1) (.inr rfl) hρ hρ' hτ hτ' hθ he hem he0 he1
  obtain ⟨ψ₃, a3, b3, c3⟩ := exists_horizontal hρ hρ' hτ hτ' hθ
  refine ⟨(ψ₁.trans ψ₂).trans ψ₃, union_subset (union_subset (a1.trans inter_subset_left)
    (a2.trans inter_subset_left)) (a3.trans inter_subset_left), fun p hp => ?_⟩
  rw [SupportedIsotopy.trans_toFun, SupportedIsotopy.trans_toFun]
  have hfix3 : ∀ q : ℝ × ℂ, 1 / 4 ≤ q.2.re → ψ₃.toFun 1 q = q := fun q hq =>
    ψ₃.fixed 1 q fun h => (a3 h).2.not_ge hq
  have hH : ∀ q ∈ closedRing (27 / 100), q.2.re ≤ 0 → (q ∈ nearRing ρ η ∨ |q.2.im| ≤ 3 / 2) →
      ψ₃.toFun 1 q ∈ W := fun q hq hq0 hq1 => hnear _
    (horizontal_mem_nearRing hρ hρ' hη hη' (b3 1 q) (c3 q hq hq0) hq hq0 hq1)
  have hV : ∀ ε : ℝ, ε = 1 ∨ ε = -1 → 0 ≤ ε * p.2.im → p.2.re ∈ Icc (-(3 / 5)) (63 / 40) →
      ∀ q, q = updRe (fun p => e p.2.re) p + ((1 - η / 100) * barWeight (e p.2.re)) •
        (barCurve ρ (η ^ 2 / 100) ε (e p.2.re) - updRe (fun p => e p.2.re) p) →
      ψ₃.toFun 1 q ∈ W := by
    intro ε hε hp0 hp1 q hq
    obtain ⟨-, hQ, hN⟩ := vertical_mem_nearRing hρ hρ' hη hη' hem he0 hp hε hp0 hp1.1 hq
    exact mem_of_vertical hρ hη' (hfar q) hnear (fun g1 g2 g3 => haxis q (g1.trans_le h2)
      (g2.trans_le h2) ⟨by linarith [g3.1], g3.2⟩) (hfix3 q) (b3 1 q) (hH q) hQ hN
  have hx : (updRe (fun p => e p.2.re) p).2.re = e p.2.re := updRe_snd_re _ _
  have hy : (updRe (fun p => e p.2.re) p).2.im = p.2.im := updRe_snd_im _ _
  rcases lt_or_ge (63 / 40) p.2.re with h3 | h3
  · have h4 := hem h3.le
    have h5 : barWeight (updRe (fun p => e p.2.re) p).2.re = 0 := by
      rw [hx, barWeight, step_of_ge (a := 37 / 5) (by norm_num) (by linarith), sub_self, mul_zero]
    rw [b1 1 _ h5, b2 1 _ h5, hfix3 _ (by rw [hx]; linarith)]
    exact hfar _ (by rw [hx]; linarith)
  rcases lt_or_ge p.2.re (-(3 / 5)) with h4 | h4
  · have h5 : e p.2.re = p.2.re := he0 _ (by linarith)
    have h6 : updRe (fun p => e p.2.re) p = p := prod_complex_ext rfl (hx.trans h5) hy
    have h7 : barWeight p.2.re = 0 := by
      rw [barWeight, step_of_le (by norm_num) h4.le, zero_mul]
    rw [h6, b1 1 _ h7, b2 1 _ h7]
    obtain ⟨d1, d2, d3⟩ := mem_closedRing_iff.1 hp
    exact hH p (mem_closedRing_iff.2 ⟨d1, d2, d3.trans (by norm_num)⟩) (by linarith)
      (.inr (abs_le_of_sq_le_sq (by nlinarith) (by norm_num)))
  rcases le_or_gt 0 p.2.im with h5 | h5
  · have h6 : 0 ≤ 1 * p.2.im := by rwa [one_mul]
    have h7 := hV 1 (.inl rfl) h6 ⟨h4, h3⟩ _ (c1 p hp h6 ⟨h4, h3⟩)
    rwa [ψ₂.fixed 1 _ fun h => ?_]
    have h8 : 0 < -1 * (ψ₁.toFun 1 (updRe (fun p => e p.2.re) p)).2.im := (a2 h).2
    by_cases h9 : updRe (fun p => e p.2.re) p ∈ ψ₁.support
    · have h10 : 0 < 1 * (ψ₁.toFun 1 (updRe (fun p => e p.2.re) p)).2.im :=
        (a1 (ψ₁.mapsTo_support 1 h9)).2
      linarith
    · rw [ψ₁.fixed 1 _ h9, hy] at h8
      linarith
  · have h6 : 0 ≤ -1 * p.2.im := by linarith
    have h7 := hV (-1) (.inr rfl) h6 ⟨h4, h3⟩ _ (c2 p hp h6 ⟨h4, h3⟩)
    rwa [ψ₁.fixed 1 _ fun h => ?_]
    have h8 : 0 < 1 * (updRe (fun p => e p.2.re) p).2.im := (a1 h).2
    rw [hy] at h8
    linarith

end FurtherNotions.NullClaspers.LoopCut

end
