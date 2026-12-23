/-
The crossings of a curve of fractional slope with the lower circles, by levels, strands and places.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.FractionalLift

/-!
# Crossings along a curve of fractional slope

A parameter of a curve of band strands lies over the middle of a window, where it is given by a
strand and a height, or between two windows, where it is given by a residue and a position.  When
the lower circles meet the parallels near the longitude in finitely many graphs over the height,
the places, a crossing of the curve with a lower circle is either a strand at a level of the
meridian in one period or a place with a residue, in exactly one way.

## Main definitions

* `KnotFloer.SurgeryFormula.strandWindow`, `strandTurns`: a window of a strand.
* `KnotFloer.SurgeryFormula.strandParam`, `gapParam`: the parameters.
* `KnotFloer.SurgeryFormula.IsGapPlaces`: the places.
* `KnotFloer.SurgeryFormula.Crossing`: the crossings of strands and places.

## Main results

* `KnotFloer.SurgeryFormula.IsFractionalSystem.exists_window_or_gap`.
* `KnotFloer.SurgeryFormula.IsFractionalSystem.crossingParam_bijective`: the parametrisation.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Manifold3 Manifold3.TunnelFilling FloerAnalysis FloerAnalysis.Surgery
  FurtherProofs.RationalSurgery.FloerAnalysis.Surgery

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer.SurgeryFormula
open FurtherProofs.RationalSurgery

/-- A window over which the strand `j` runs, up to whole turns. -/
def strandWindow (q : ℕ) (N : ℤ) (j : ℤ) : ℤ :=
  j * Int.gcdB q N

/-- The whole turns by which the strand differs from that of its window. -/
def strandTurns (q : ℕ) (N : ℤ) (j : ℤ) : ℤ :=
  j * Int.gcdA q N

/-- A strand is that of its window moved by its turns. -/
theorem strandWindow_spec {q : ℕ} {N : ℤ} (h : IsCoprime (q : ℤ) N) (j : ℤ) :
    N * strandWindow q N j + strandTurns q N j * q = j := by
  have e := Int.gcd_eq_gcd_ab (q : ℤ) N
  rw [Int.isCoprime_iff_gcd_eq_one.1 h] at e
  simp only [strandWindow, strandTurns]
  push_cast at e
  linear_combination (-j) * e

/-- The parameter over the strand `j` at the height `θ`. -/
def strandParam (a₀ δ₀ : ℝ) (q : ℕ) (N j : ℤ) (θ : ℝ) : Circle :=
  Circle.exp ((a₀ + strandWindow q N j * (2 * π) - δ₀ * θ) / q)

/-- The parameter at the position `x` after the window of the residue `r`. -/
def gapParam (q : ℕ) (N : ℤ) (r : Fin q) (x : ℝ) : Circle :=
  Circle.exp ((x + strandWindow q N (r : ℕ) * (2 * π)) / q)

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y] {K : Knot.Link (𝓡 3) Y 1}
  {t : ℕ} {T : Knot.Tube K} {φ : Fin t → E3 → Y} {S : Type} [TopologicalSpace S]
  [ChartedSpace ℂ S] {ι : S → Y} {F : WindingFrame S (t + 1)} {a₀ δ₀ : ℝ}
  {σ : ℝ × ℝ → ℝ} {q : ℕ} {N : ℤ} {ε b η : ℝ} {L : ℤ → ℝ → ℝ} {γ : Circle → S}

/-- *The places*: between the windows the lower circles meet the parallels within `η / 2` of the
longitude in the graphs of the functions `X p`, which are disjoint, and the graph `p` lies on the
circle `c p`. -/
structure IsGapPlaces (T : Knot.Tube K) (ι : S → Y) (F : WindingFrame S (t + 1)) (a₀ δ₀ : ℝ)
    (σ : ℝ × ℝ → ℝ) (η : ℝ) {P : Type*} (c : P → Fin (t + 1)) (X : P → ℝ → ℝ) : Prop where
  continuous : ∀ p, ContinuousOn (X p) (Icc (-(η / 2)) (η / 2))
  mem : ∀ p u, |u| ≤ η / 2 → X p u ∈ gapInterval a₀ δ₀
  lower : ∀ p u y, |u| ≤ η / 2 →
    ι y = torusPoint T (X p u) (gapAngle a₀ δ₀ σ (F.s₀ + u) (X p u)) → y ∈ range (F.lower (c p))
  exhaust : ∀ x u y i, x ∈ gapInterval a₀ δ₀ → |u| ≤ η / 2 →
    ι y = torusPoint T x (gapAngle a₀ δ₀ σ (F.s₀ + u) x) → y ∈ range (F.lower i) →
    ∃ p, X p u = x
  injective : ∀ p p' u, |u| ≤ η / 2 → X p u = X p' u → p = p'

/-- The crossings of strands `L` and places `P`: a point of the meridian on a lower circle with a
strand that takes its level at a height, or a place with a residue. -/
@[reducible] def Crossing (F : WindingFrame S (t + 1)) (L : ℤ → ℝ → ℝ) (q : ℕ) (P :
    Type*) : Type _ :=
  {z : Circle × ℤ × ℝ // |z.2.2| < 3 / 4 ∧ (∃ i, coreLevel F.s₀ z.1 ∈ F.level F.μ i) ∧
    L z.2.1 z.2.2 = coreLevel F.s₀ z.1} ⊕ P × Fin q

/-- The parameter of a crossing of strands and places. -/
def crossingParam (F : WindingFrame S (t + 1)) (a₀ δ₀ : ℝ) (q : ℕ) (N : ℤ) (ε b : ℝ)
    (L : ℤ → ℝ → ℝ) {P : Type*} (X : P → ℝ → ℝ) : Crossing F L q P → Circle
  | .inl z => strandParam a₀ δ₀ q N z.1.2.1 z.1.2.2
  | .inr z => gapParam q N z.2 (X z.1 (b - F.s₀ + ε * (z.2 : ℕ)))

namespace IsFractionalSystem

variable (D : IsFractionalSystem T φ ι F a₀ δ₀ σ q N ε b η L γ)

include D

/-- Every parameter is over the middle of a window or between two windows. -/
theorem exists_window_or_gap (u : Circle) :
    (∃ (n : ℤ) (θ : ℝ), |θ| < 3 / 4 ∧ u = Circle.exp ((a₀ + n * (2 * π) - δ₀ * θ) / q)) ∨
      ∃ (n : ℤ) (x : ℝ), x ∈ gapInterval a₀ δ₀ ∧ u = Circle.exp ((x + n * (2 * π)) / q) := by
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast D.strands.pos.ne'
  have hδ := D.frame.pos
  obtain ⟨y, rfl⟩ := Circle.exp_surjective u
  set n := toIcoDiv Real.two_pi_pos a₀ ((q : ℝ) * y)
  set x := toIcoMod Real.two_pi_pos a₀ ((q : ℝ) * y)
  have hx : x + n * (2 * π) = q * y := by
    rw [← zsmul_eq_mul]
    exact toIcoMod_add_toIcoDiv_zsmul _ _ _
  have hmem := toIcoMod_mem_Ico Real.two_pi_pos a₀ ((q : ℝ) * y)
  have hy : ∀ z : ℝ, z = q * y → Circle.exp (z / q) = Circle.exp y := fun z hz => by
    rw [hz, mul_div_cancel_left₀ _ hq]
  rcases lt_or_ge x (a₀ + δ₀ * (3 / 4)) with h1 | h1
  · refine Or.inl ⟨n, -(x - a₀) / δ₀, ?_, (hy _ ?_).symm⟩
    · rw [abs_div, abs_of_pos hδ, div_lt_iff₀ hδ, abs_neg, abs_of_nonneg (by linarith [hmem.1])]
      linarith
    · rw [mul_div_cancel₀ _ hδ.ne']
      linarith
  rcases lt_or_ge (a₀ + 2 * π - δ₀ * (3 / 4)) x with h2 | h2
  · refine Or.inl ⟨n + 1, -(x - a₀ - 2 * π) / δ₀, ?_, (hy _ ?_).symm⟩
    · rw [abs_div, abs_of_pos hδ, div_lt_iff₀ hδ, abs_neg, abs_of_nonpos (by linarith [hmem.2])]
      linarith
    · rw [mul_div_cancel₀ _ hδ.ne']
      push_cast
      linarith
  exact Or.inr ⟨n, x, ⟨h1, h2⟩, (hy _ hx).symm⟩

/-- The window of a strand is determined up to a multiple of `q`. -/
theorem exp_window_eq {n l j : ℤ} (h : j = N * n + l * q) (z : ℝ) :
    Circle.exp ((z + n * (2 * π)) / q) =
      Circle.exp ((z + strandWindow q N j * (2 * π)) / q) := by
  have hs := strandWindow_spec D.strands.coprime j
  obtain ⟨k, hk⟩ : (q : ℤ) ∣ n - strandWindow q N j :=
    D.strands.coprime.dvd_of_dvd_mul_left ⟨strandTurns q N j - l, by linear_combination -hs - h⟩
  refine Circle.exp_eq_exp.2 ⟨k, ?_⟩
  have hk' : (n : ℝ) = strandWindow q N j + q * k := by
    rw [sub_eq_iff_eq_add] at hk
    rw [hk]
    push_cast
    ring
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast D.strands.pos.ne'
  rw [hk']
  field_simp
  ring

/-- A strand several turns away has the same parameters. -/
theorem strandParam_add_mul (j k : ℤ) (θ : ℝ) :
    strandParam a₀ δ₀ q N (j + k * q) θ = strandParam a₀ δ₀ q N j θ := by
  have h : j + k * q = N * strandWindow q N j + (strandTurns q N j + k) * q := by
    linear_combination -(strandWindow_spec D.strands.coprime j)
  have e := D.exp_window_eq h (a₀ - δ₀ * θ)
  simp only [strandParam]
  rw [add_sub_right_comm a₀, add_sub_right_comm a₀, e]

/-- Over the middle of a window the curve is the strand. -/
theorem apply_strandParam (j : ℤ) {θ : ℝ} (hθ : |θ| ≤ 3 / 4) :
    γ (strandParam a₀ δ₀ q N j θ) = F.band F.μ (L j θ, θ) := by
  rw [strandParam, D.curve.apply_exp_band D.strands D.frame D.injective _ hθ]
  have := D.strands.add_mul (N * strandWindow q N j) (strandTurns q N j) θ
  rw [strandWindow_spec D.strands.coprime] at this
  rw [this]
  exact ((F.isBand F.μ).periodic_int _ _ _).symm

/-- Between the windows it is the parallel at the slot of the residue. -/
theorem apply_gapParam (r : Fin q) {x : ℝ} (hx : x ∈ gapInterval a₀ δ₀) :
    ι (γ (gapParam q N r x)) =
      torusPoint T x (gapAngle a₀ δ₀ σ (F.s₀ + (b - F.s₀ + ε * (r : ℕ))) x) := by
  rw [gapParam, D.apply_exp_gap _ hx]
  have hs := strandWindow_spec D.strands.coprime ((r : ℕ) : ℤ)
  have e := slotLevel_add_mul D.strands.pos ε (N * strandWindow q N (r : ℕ))
    (strandTurns q N (r : ℕ))
  rw [hs] at e
  have er : slotLevel q ε ((r : ℕ) : ℤ) = ε * (r : ℕ) := by
    rw [slotLevel, Int.ediv_eq_zero_of_lt (by omega) (by exact_mod_cast r.2),
      Int.emod_eq_of_lt (by omega) (by exact_mod_cast r.2)]
    simp
  rw [show b + slotLevel q ε (N * strandWindow q N (r : ℕ)) =
      F.s₀ + (b - F.s₀ + ε * (r : ℕ)) + ((-strandTurns q N (r : ℕ) : ℤ) : ℝ) * (2 * π) by
    push_cast; linarith, gapAngle_add_int_mul D.frame]
  exact torusPoint_eq_iff.2 ⟨⟨0, by simp⟩, _, rfl⟩

/-- A parameter between the windows is one of a residue. -/
theorem exists_gapParam_eq (n : ℤ) (x : ℝ) :
    ∃ r : Fin q, Circle.exp ((x + n * (2 * π)) / q) = gapParam q N r x := by
  have hq : (0 : ℤ) < q := by exact_mod_cast D.strands.pos
  have h0 := Int.emod_nonneg (N * n) hq.ne'
  refine ⟨⟨(N * n % q).toNat, by have := Int.emod_lt_of_pos (N * n) hq; omega⟩,
    D.exp_window_eq (l := -(N * n / q)) ?_ x⟩
  have := Int.mul_ediv_add_emod (N * n) q
  simp only [Int.toNat_of_nonneg h0]
  linear_combination this

variable {P : Type*} {c : P → Fin (t + 1)} {X : P → ℝ → ℝ}
  (hX : IsGapPlaces T ι F a₀ δ₀ σ η c X)
  (hb : ∀ r : Fin q, |b - F.s₀ + ε * (r : ℕ)| ≤ η / 2)

include hX hb

/-- The crossings of strands and places lie on the lower circles of their levels and places. -/
theorem crossingParam_mem (z : Crossing F L q P) :
    (∀ i w, z = .inl w → (γ (crossingParam F a₀ δ₀ q N ε b L X z) ∈ range (F.lower i) ↔
      coreLevel F.s₀ w.1.1 ∈ F.level F.μ i)) ∧
    ∀ w, z = .inr w → γ (crossingParam F a₀ δ₀ q N ε b L X z) ∈ range (F.lower (c w.1)) := by
  refine ⟨fun i w hw => ?_, fun w hw => ?_⟩ <;> subst hw
  · obtain ⟨hθ, -, hl⟩ := w.2
    rw [crossingParam, D.apply_strandParam _ hθ.le, hl]
    exact (F.isRadial F.μ).mem_iff i (_, _) (hθ.trans (by norm_num))
  · exact hX.lower _ _ _ (hb w.2) (D.apply_gapParam w.2 (hX.mem _ _ (hb w.2)))

/-- **The crossings are those of strands and places.** -/
theorem crossingParam_bijective :
    Injective (crossingParam F a₀ δ₀ q N ε b L X) ∧
      ∀ u, γ u ∈ ⋃ i, range (F.lower i) ↔ u ∈ range (crossingParam F a₀ δ₀ q N ε b L X) := by
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast D.strands.pos.ne'
  refine ⟨?_, fun u => ⟨fun hu => ?_, ?_⟩⟩
  · -- a window and a gap differ
    have hne : ∀ (j : ℤ) θ (r : Fin q) x, |θ| < 3 / 4 → x ∈ gapInterval a₀ δ₀ →
        strandParam a₀ δ₀ q N j θ ≠ gapParam q N r x := by
      intro j θ r x hθ hx e
      obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 e
      field_simp at hk
      obtain ⟨m, hm⟩ : ∃ m : ℤ, x - a₀ + δ₀ * θ = m * (2 * π) :=
        ⟨strandWindow q N j - strandWindow q N (r : ℕ) - k * q, by push_cast; linarith⟩
      obtain ⟨h1, h2⟩ := abs_lt.1 hθ
      have hδ := D.frame.pos
      have ha : (0 : ℝ) < m := by nlinarith [hx.1, Real.pi_pos]
      have hb' : (m : ℝ) < 1 := by nlinarith [hx.2, Real.pi_pos]
      have : (0 : ℤ) < m := by exact_mod_cast ha
      have : m < 1 := by exact_mod_cast hb'
      omega
    rintro (⟨⟨w, j, θ⟩, hθ, hi, hl⟩ | ⟨p, r⟩) (⟨⟨w', j', θ'⟩, hθ', hi', hl'⟩ | ⟨p', r'⟩) e <;>
      simp only [crossingParam] at e
    · have hband := congrArg γ e
      rw [D.apply_strandParam _ hθ.le, D.apply_strandParam _ hθ'.le] at hband
      obtain ⟨h2, k, hk⟩ := (F.isBand F.μ).injective (_, θ) (_, θ')
        (hθ.trans (by norm_num)) (hθ'.trans (by norm_num)) hband
      simp only at h2 hk hl hl'
      subst h2
      rw [hl, hl'] at hk
      obtain rfl : w = w' := by
        rw [← exp_coreLevel F.s₀ w, ← exp_coreLevel F.s₀ w']
        exact Circle.exp_eq_exp.2 ⟨k, by linarith⟩
      obtain rfl := (D.strands.strictMono θ).injective (hl.trans hl'.symm)
      rfl
    · exact absurd e (hne _ _ _ _ hθ (hX.mem _ _ (hb r')))
    · exact absurd e.symm (hne _ _ _ _ hθ' (hX.mem _ _ (hb r)))
    · obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 e
      have hx := hX.mem p _ (hb r)
      have hx' := hX.mem p' _ (hb r')
      field_simp at hk
      obtain ⟨m, hm, hmz⟩ : ∃ m : ℤ,
          X p (b - F.s₀ + ε * (r : ℕ)) - X p' (b - F.s₀ + ε * (r' : ℕ)) = m * (2 * π) ∧
            m = strandWindow q N (r' : ℕ) - strandWindow q N (r : ℕ) + k * q :=
        ⟨_, by push_cast; linarith, rfl⟩
      have hδ := D.frame.pos
      have ha : (-1 : ℝ) < m := by nlinarith [hx.1, hx'.2, Real.pi_pos]
      have hb' : (m : ℝ) < 1 := by nlinarith [hx.2, hx'.1, Real.pi_pos]
      have : (-1 : ℤ) < m := by exact_mod_cast ha
      have : m < 1 := by exact_mod_cast hb'
      obtain rfl : m = 0 := by omega
      have hd : (q : ℤ) ∣ ((r' : ℕ) : ℤ) - (r : ℕ) :=
        ⟨strandTurns q N (r' : ℕ) - strandTurns q N (r : ℕ) - k * N, by
          linear_combination strandWindow_spec D.strands.coprime ((r : ℕ) : ℤ) -
            strandWindow_spec D.strands.coprime ((r' : ℕ) : ℤ) - N * hmz⟩
      have h0 := Int.eq_zero_of_abs_lt_dvd hd
        (abs_lt.2 ⟨by have := r.2; omega, by have := r'.2; omega⟩)
      obtain rfl : r = r' := Fin.ext (by omega)
      rw [Int.cast_zero, zero_mul, sub_eq_zero] at hm
      rw [hX.injective p p' _ (hb r) hm]
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hu
    rcases D.exists_window_or_gap u with ⟨n, θ, hθ, rfl⟩ | ⟨n, x, hx, rfl⟩
    · have hθ1 : |θ| < 1 := hθ.trans (by norm_num)
      rw [D.curve.apply_exp_band D.strands D.frame D.injective n hθ.le] at hi
      set s := L (N * n) θ with hs
      have hmem : s ∈ F.level F.μ i := ((F.isRadial F.μ).mem_iff i (s, θ) hθ1).1 hi
      set x := coreLevel F.s₀ (Circle.exp s) with hx
      obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (exp_coreLevel F.s₀ (Circle.exp s))
      refine ⟨.inl ⟨(Circle.exp s, N * n + k * q, θ), hθ, ⟨i, ?_⟩, ?_⟩, ?_⟩
      · rw [hk]
        exact ((F.isRadial F.μ).add_int_mul_mem_iff (F.isBand _) i s k).2 hmem
      · rw [D.strands.add_mul, ← hs, hk]
      · simp only [crossingParam]
        rw [D.strandParam_add_mul, strandParam]
        have e := D.exp_window_eq (n := n) (l := 0) (j := N * n) (by ring) (a₀ - δ₀ * θ)
        rw [add_sub_right_comm a₀, add_sub_right_comm a₀, e]
    · obtain ⟨r, hr⟩ := D.exists_gapParam_eq n x
      rw [hr] at hi ⊢
      obtain ⟨p, hp⟩ := hX.exhaust x _ _ i hx (hb r) (D.apply_gapParam r hx) hi
      exact ⟨.inr (p, r), by rw [crossingParam, hp]⟩
  · rintro ⟨z, rfl⟩
    rcases z with w | w
    · obtain ⟨i, hi⟩ := w.2.2.1
      exact mem_iUnion.2 ⟨i, ((D.crossingParam_mem hX hb _).1 i w rfl).2 hi⟩
    · exact mem_iUnion.2 ⟨_, (D.crossingParam_mem hX hb _).2 w rfl⟩

end IsFractionalSystem

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
