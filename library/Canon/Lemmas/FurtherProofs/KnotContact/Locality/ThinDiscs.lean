/-
The boundaries of discs over a thin knot lie over short intervals, or over half of the circle.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Locality.Coordinates
import Canon.Lemmas.FurtherProofs.KnotContact.Locality.Strands
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.DiscLengths
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.DiscTurns
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.Classes

/-!
# The boundaries of discs over a thin knot

A disc of the quadric over a thin knot that joins short chords, or long ones, turns less than one
slice round the axis, and one that joins a long chord to short ones makes half a turn.  The ends of
a chord lie over one angle, or over opposite ones.  So the boundary stays near the slice of the
positive chord and the opposite one, or over half of the circle.

## Main results

* `KnotContact.Thin.IsSteep.eventually_boundary_mem`,
  `KnotContact.Thin.IsSliced.eventually_boundary_mem`: where the boundaries of discs lie.
-/

open Filter Set Braid
open scoped ContDiff Topology

noncomputable section

namespace KnotContact.Thin

open Compactness (Chord stripCylinder)

variable {n m : ℕ} {ρ : Equiv.Perm (Fin n)} {r z : Fin n → ℝ → ℝ}

/-- The slices are the multiples of `π / (2 m)`. -/
theorem sin_slice_eq_zero_iff (hm : 0 < m) {a : ℝ} :
    Real.sin (2 * m * a) = 0 ↔ a ∈ AddSubgroup.zmultiples (Real.pi / (2 * m)) := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  rw [Real.sin_eq_zero_iff, AddSubgroup.mem_zmultiples_iff]
  refine exists_congr fun l => ?_
  rw [zsmul_eq_mul, mul_div_assoc', div_eq_iff (by positivity), mul_comm a]

/-- An angle that is near another one, but for the slices, lies between the same slices. -/
theorem mem_Icc_of_abs_sub_le (hm : 0 < m) {σ : ℤˣ} {a b c x y : ℝ}
    (ha : a ∈ AddSubgroup.zmultiples (Real.pi / (2 * m)))
    (hb : b ∈ AddSubgroup.zmultiples (Real.pi / (2 * m)))
    (hc : c ∈ AddSubgroup.zmultiples (Real.pi / (2 * m)))
    (h : |x - y| ≤ |Real.sin (2 * m * y)| / (4 * m)) (hx : σ * (x - c) ∈ Icc a b) :
    σ * (y - c) ∈ Icc a b := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have key {d : ℝ} (hd : d ∈ AddSubgroup.zmultiples (Real.pi / (2 * m))) :
      (d ≤ x → d ≤ y) ∧ (x ≤ d → y ≤ d) := by
    have h1 : Real.sin (2 * m * y) = -(Real.cos (2 * m * d) * Real.sin (2 * m * (d - y))) := by
      rw [show 2 * m * y = 2 * m * d - 2 * m * (d - y) by ring, Real.sin_sub,
        (sin_slice_eq_zero_iff hm).2 hd]
      ring
    have h2 : |Real.sin (2 * m * y)| ≤ |2 * m * (d - y)| := by
      rw [h1, abs_neg, abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)).trans Real.abs_sin_le_abs
    rw [abs_mul, abs_of_pos (show (0 : ℝ) < 2 * m by positivity)] at h2
    rw [le_div_iff₀ (by positivity)] at h
    have h3 : 2 * |x - y| ≤ |d - y| := by nlinarith
    constructor <;> intro h4 <;> by_contra! h5
    · rw [abs_of_pos (by linarith), abs_of_pos (by linarith)] at h3
      linarith
    · rw [abs_of_neg (by linarith), abs_of_neg (by linarith)] at h3
      linarith
  obtain rfl | rfl := Int.units_eq_one_or σ
  · simp only [Units.val_one, Int.cast_one, one_mul] at hx ⊢
    exact ⟨by linarith [(key (add_mem hc ha)).1 (by linarith [hx.1])],
      by linarith [(key (add_mem hc hb)).2 (by linarith [hx.2])]⟩
  · simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at hx ⊢
    exact ⟨by linarith [(key (sub_mem hc ha)).2 (by linarith [hx.1])],
      by linarith [(key (sub_mem hc hb)).1 (by linarith [hx.2])]⟩

/-- The boundary turns in the direction `σ`, up to one slice. -/
private theorem turn_mem (hm : 0 < m) {w : ℂ → Fin 3 → ℂ} {k : ℕ} {x : Fin k → ℝ} {Ψ : ℝ → ℝ}
    {a b : Fin (k + 1) → ℝ} (h : IsTurnLift (fun y => w y 0 + w y 1 * Complex.I)
      (fun y => w y 0 - w y 1 * Complex.I) m x Ψ a b)
    {σ : ℤˣ} (hσ : ∀ y : ℂ, 0 < y.im → w y 0 - σ * w y 1 * Complex.I ≠ 0) {N : ℕ}
    (hN : ∑ j, (b j - a j) = σ * (Real.pi * N)) {i : Fin (k + 1)} {y : ℝ} (hy : y ∈ cutArc x i) :
    σ * (∑ j ∈ Finset.Iio i, (b j - a j) + (Ψ y - a i)) ∈
      Icc (-(Real.pi / (2 * m))) (Real.pi * N + Real.pi / (2 * m)) := by
  have h0 (y : ℂ) (hy : y ∈ upperHalf) : w y 0 - σ * w y 1 * Complex.I ≠ 0 := by
    obtain hy | hy := (show 0 ≤ y.im from hy).eq_or_lt
    · rw [← show ((y.re : ℝ) : ℂ) = y from Complex.ext rfl hy]
      obtain rfl | rfl := Int.units_eq_one_or σ
      · simpa using (h.ne_zero y.re).2
      · simpa using (h.ne_zero y.re).1
    · exact hσ y hy
  obtain rfl | rfl := Int.units_eq_one_or σ
  · obtain ⟨N', hN', -, h1⟩ := h.exists_turn hm (by simpa using h0)
    rw [← hN', hN] at h1
    simpa using h1 i y hy
  · obtain ⟨N', hN', -, h1⟩ := h.symm.exists_turn hm (by simpa using h0)
    have h2 (s : Finset (Fin (k + 1))) : ∑ j ∈ s, (-b j - -a j) = -∑ j ∈ s, (b j - a j) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    replace h1 := h1 i y hy
    rw [← hN', h2, h2, hN] at h1
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul, neg_neg]
      at h1 ⊢
    convert h1 using 1
    ring

/-- Where an arc begins, less the turns of the arcs before it. -/
theorem start_sub_sum {k : ℕ} {a b : Fin (k + 1) → ℝ} {P : Fin k → Prop}
    (h : ∀ i, ∃ l : ℤ, (P i → Even l) ∧ a i.succ - b i.castSucc = l * Real.pi) (i : Fin (k + 1)) :
    ∃ l : ℤ, ((∀ i, P i) → Even l) ∧
      a i - ∑ j ∈ Finset.Iio i, (b j - a j) = a 0 + l * Real.pi := by
  induction i using Fin.induction with
  | zero => exact ⟨0, fun _ => Even.zero, by simp [Finset.Iio_eq_empty.2 fun j _ => Fin.zero_le j]⟩
  | succ i ih =>
    obtain ⟨l, hl, h1⟩ := h i
    obtain ⟨l', hl', h2⟩ := ih
    refine ⟨l + l', fun hP => (hl (hP i)).add (hl' hP), ?_⟩
    have h3 : Finset.Iio i.succ = insert i.castSucc (Finset.Iio i.castSucc) := by
      ext j
      simp only [Finset.mem_Iio, Finset.mem_insert, Fin.lt_def, Fin.ext_iff, Fin.val_succ,
        Fin.val_castSucc]
      omega
    rw [h3, Finset.sum_insert (by simp)]
    push_cast
    linear_combination h1 + h2

/-- The boundary of a disc makes `N` half turns in the direction `σ`, up to one slice, and jumps by
half turns at the long chords. -/
private theorem IsSteep.eventually_exists_turn (hm : 0 < m) (C : ℝ) {k₀ : ℝ → ℝ}
    (hk : ContDiff ℝ ∞ k₀) (hk₀ : ∀ a, k₀ a ∈ Icc (0 : ℝ) 1) (h1 : ∀ a ≤ 4, k₀ a = 1) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {ρ : Equiv.Perm (Fin n)} {r z : Fin n → ℝ → ℝ}, IsSteep m C ρ r z →
      ∀ K : SpaceKnot, IsKnot r z ε K →
      ∀ (c : Chord (conormalCone K)) (k : ℕ) (e : Fin k → Chord (conormalCone K)) (x : Fin k → ℝ)
        (u : ℂ → Phase),
      IsDisc (conormalCone K) (quadricStructure fun q => k₀ (‖q‖ ^ 2)) x u
        (stripCylinder (c, false)) (fun i => stripCylinder (e i, false)) →
      ∀ (i : Fin n) (θ : ℝ), point r z ε i θ = (reebFlow c.length c.start).1 →
      ∃ (σ : ℤˣ) (N : ℕ), (1 ≤ c.length → (∀ j, (e j).length < 1) → N = 1) ∧
        ((c.length < 1 ∨ ∃ j, 1 ≤ (e j).length) → N = 0) ∧ ∀ y : ℝ, (∀ j, y ≠ x j) →
          ∃ a ∈ Icc (-(Real.pi / (2 * m))) (Real.pi * N + Real.pi / (2 * m)),
            ∃ l : ℤ, ((∀ j, (e j).length < 1) → Even l) ∧
              ∃ i, point r z ε i (θ + σ * a + l * Real.pi) = (u y).1 := by
  obtain ⟨B, hB⟩ := IsSteep.exists_boundary_angles hm C hk hk₀ h1
  filter_upwards [self_mem_nhdsWithin, hB, IsSteep.eventually_turns hm C hk hk₀ h1,
    IsSteep.eventually_ends hm C one_pos,
    ((Continuous.tendsto' (by fun_prop) 0 0 (by simp)).mono_left nhdsWithin_le_nhds :
      Tendsto (fun ε => 1000 * m * C * ε) (𝓝[>] 0) (𝓝 0)).eventually_lt_const one_pos]
    with ε (hε : 0 < ε) hB hT hE hε' ρ r z h K hK c k e x u hu i θ hθ
  obtain ⟨i₀, hK⟩ := hK
  obtain ⟨p, S, Θ, F, hΘ, hΘ', hF, hF'⟩ := exists_coordinates h.toIsConfLoop hε hK
  obtain ⟨A, hA⟩ := (hF' hu).exists_hasClasses hu.strictMono
  obtain ⟨s, hs⟩ : ∃ s : Fin (k + 1) → Fin 3 → ℝ,
    s = Fin.cons (F c).left fun i => (F (e i)).right := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : Fin (k + 1) → Fin 3 → ℝ, t = fun j =>
    (Fin.snoc (fun i => (F (e i)).left) (F c).right : Fin (k + 1) → Fin 3 → ℝ) j + turns (A j) :=
      ⟨_, rfl⟩
  obtain ⟨_, _, _, _, _, _, _, -, -, -, hst, -⟩ :=
    hB h K p i₀ hK S Θ hΘ hΘ' F hF c k e x u A hu hA s t hs ht
  obtain ⟨hK', hΨ⟩ := h.exists_torus_angles hm hε hε' K p i₀ hK
  obtain ⟨_, Ψ, -, hΨ, key⟩ := hΨ S Θ hΘ hΘ'
  obtain ⟨w, lift, hw, hw1, hwu, hwK⟩ := hu.exists_isBoundaryPath hk hk₀ hK'
    (fun a ha => h1 a (by linarith)) hF hA
  rw [← hs, ← ht] at hw
  have hL := hw.isTurnLift hm (θ := fun v => n * v 0) hΨ
    (fun v => ⟨(key v _ rfl).2.2.2.1, (key v _ rfl).2.2.2.2.1⟩)
    (fun v => (key v _ rfl).2.2.2.2.2.1) (fun v => (key v _ rfl).2.2.2.2.2.2.1)
    (fun v => (key v _ rfl).2.2.2.2.2.2.2) hst.sin_eq_zero
  obtain ⟨hT, hT'⟩ := hT h K p i₀ hK S Θ hΘ hΘ' F hF c k e x u A hu hA s t hs ht
  replace hE := fun c => hE h K p i₀ hK S Θ hΘ' c (F c) (hF c)
  -- the places of the arcs
  have hplace := start_sub_sum (a := fun j => n * s j 0) (b := fun j => n * t j 0)
    (P := fun i => (e i).length < 1) fun i => by
      obtain ⟨q, ⟨l, hl⟩, ⟨h2, ⟨l', hl'⟩, -⟩ | ⟨h2, ⟨l', hl'⟩, -⟩⟩ := hE (e i)
      · refine ⟨2 * (l - l' - n * A i.castSucc 0), fun _ => even_two_mul _, ?_⟩
        simp only [hs, ht, Fin.cons_succ, Fin.snoc_castSucc, Pi.add_apply, turns]
        push_cast
        linear_combination hl - hl'
      · refine ⟨2 * (l - l' - n * A i.castSucc 0) - 1, fun h3 => ?_, ?_⟩
        · exact absurd h3 (by linarith [h2.1])
        simp only [hs, ht, Fin.cons_succ, Fin.snoc_castSucc, Pi.add_apply, turns]
        push_cast
        linear_combination hl - hl'
  obtain ⟨-, q, hq⟩ := eq_of_point_eq h.toIsConfLoop hε ((hK ((F c).left 0)).symm.trans
    ((congrArg Prod.fst (torusPoint_ends (hF c)).2).trans hθ.symm))
  -- the turns of the arcs
  obtain ⟨σ, N, hN, hN', hσ, hsum⟩ : ∃ (σ : ℤˣ) (N : ℕ),
      (1 ≤ c.length → (∀ j, (e j).length < 1) → N = 1) ∧
      ((c.length < 1 ∨ ∃ j, 1 ≤ (e j).length) → N = 0) ∧
      (∀ y : ℂ, 0 < y.im → w y 0 - σ * w y 1 * Complex.I ≠ 0) ∧
        ∑ j, (n * t j 0 - n * s j 0) = σ * (Real.pi * N) := by
    by_cases h2 : c.length < 1 ∨ ∃ j, 1 ≤ (e j).length
    · obtain ⟨-, h3, -, h4⟩ := hT h2
      refine ⟨1, 0, fun h5 h6 => absurd h2 (not_or.2 ⟨h5.not_gt, fun ⟨j, hj⟩ => (h6 j).not_ge hj⟩),
        fun _ => rfl, fun y hy h5 => h4 y hy ?_, by simpa [mul_sub] using h3⟩
      have h6 := hw1 y hy.le
      rw [Fin.sum_univ_three] at h6
      rw [← hwu y hy]
      simp only [Units.val_one, Int.cast_one, one_mul] at h5
      linear_combination h6 - (w y 0 + w y 1 * Complex.I) * h5 - w y 1 ^ 2 * Complex.I_sq
    · have h3 := h2
      push Not at h3
      obtain ⟨σ, δ, -, h4, -, h5⟩ := hT' h3.1 h3.2
      exact ⟨σ, 1, fun _ _ => rfl, fun h => absurd h h2,
        fun y hy => by simpa [hwu y hy] using (h5 y hy).2, by simpa [mul_sub] using h4⟩
  refine ⟨σ, N, hN, hN', fun y hy => ?_⟩
  obtain ⟨j, hj⟩ := exists_mem_cutArc hu.strictMono hy
  obtain ⟨l, hl, hl'⟩ := hplace j
  have h2 (i) := (sin_slice_eq_zero_iff hm).1 (hst.sin_eq_zero i).1
  have h3 (i) := (sin_slice_eq_zero_iff hm).1 (hst.sin_eq_zero i).2
  have h4 : Real.pi * N ∈ AddSubgroup.zmultiples (Real.pi / (2 * m)) :=
    (sin_slice_eq_zero_iff hm).1 (by
      convert Real.sin_nat_mul_pi (2 * m * N) using 2
      push_cast
      ring)
  have h5 := AddSubgroup.mem_zmultiples (Real.pi / (2 * m))
  set d := n * s j 0 - ∑ i ∈ Finset.Iio j, (n * t i 0 - n * s i 0)
  refine ⟨_, mem_Icc_of_abs_sub_le hm (σ := σ) (neg_mem h5) (add_mem h4 h5) (c := d)
    (sub_mem (h2 j) (sum_mem fun i _ => sub_mem (h3 i) (h2 i)))
    (key (lift y) _ rfl).2.2.2.2.2.2.1 ?_, l + 2 * q, fun h6 => (hl h6).add (even_two_mul q), i₀,
    ?_⟩
  · convert turn_mem hm hL hσ hsum hj using 2
    ring
  · have h6 : ((σ : ℤ) : ℝ) * (σ : ℤ) = 1 := by exact_mod_cast Int.units_coe_mul_self σ
    have h7 : s 0 0 = (F c).left 0 := by rw [hs, Fin.cons_zero]
    rw [← hwK y hy, hK]
    congr 1
    push_cast
    linear_combination (n * lift y 0 - d) * h6 - hl' - hq - n * h7

/-- A point of a strand lies over an angle and all those that differ by full turns. -/
theorem mem_strandsOver_of_eq (h : IsConfLoop ρ r z) {ε : ℝ} {I : Set ℝ} {i : Fin n}
    {a b : ℝ} {q : Space} (hq : point r z ε i b = q) (l : ℤ) (hb : b = a + l * (2 * Real.pi))
    (ha : a ∈ I) : q ∈ strandsOver r z ε I := by
  rw [← strandsOver_add h l]
  exact mem_strandsOver.2 ⟨i, b, ⟨a, ha, hb.symm⟩, hq⟩

/-- **Where the boundaries of discs of the quadric over a thin knot lie.**  If the disc joins short
chords, or long ones, its boundary stays within one slice of the ends of its positive chord; if it
joins a long chord to short ones, it stays over half of the circle, and one slice beyond. -/
theorem IsSteep.eventually_boundary_mem (hm : 0 < m) (C : ℝ) {k₀ : ℝ → ℝ}
    (hk : ContDiff ℝ ∞ k₀) (hk₀ : ∀ a, k₀ a ∈ Icc (0 : ℝ) 1) (h1 : ∀ a ≤ 4, k₀ a = 1) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {ρ : Equiv.Perm (Fin n)} {r z : Fin n → ℝ → ℝ}, IsSteep m C ρ r z →
      ∀ K : SpaceKnot, IsKnot r z ε K →
      ∀ (c : Chord (conormalCone K)) (k : ℕ) (e : Fin k → Chord (conormalCone K)) (x : Fin k → ℝ)
        (u : ℂ → Phase),
      IsDisc (conormalCone K) (quadricStructure fun q => k₀ (‖q‖ ^ 2)) x u
        (stripCylinder (c, false)) (fun i => stripCylinder (e i, false)) →
      ∀ (i : Fin n) (θ : ℝ), point r z ε i θ = (reebFlow c.length c.start).1 →
      let w := Real.pi / (2 * m)
      (c.length < 1 → ∀ y : ℝ, (∀ j, y ≠ x j) →
        (u y).1 ∈ strandsOver r z ε (Icc (θ - w) (θ + w))) ∧
      ((∃ j, 1 ≤ (e j).length) → ∀ y : ℝ, (∀ j, y ≠ x j) →
        (u y).1 ∈ strandsOver r z ε
          (Icc (θ - w) (θ + w) ∪ Icc (θ + Real.pi - w) (θ + Real.pi + w))) ∧
      (1 ≤ c.length → (∀ j, (e j).length < 1) → ∃ σ : ℤˣ, ∀ y : ℝ, (∀ j, y ≠ x j) →
        (u y).1 ∈ strandsOver r z ε ((fun a => θ + σ * a) '' Icc (-w) (Real.pi + w))) := by
  filter_upwards [IsSteep.eventually_exists_turn hm C hk hk₀ h1,
    IsSteep.eventually_exists_chords hm C] with ε hT hch ρ r z h K hK c k e x u hu i θ hθ w
  obtain ⟨σ, N, hN, hN', hσ⟩ := hT h K hK c k e x u hu i θ hθ
  have hw (b : ℝ) {a : ℝ} (h2 : N = 0) (ha : a ∈ Icc (-w) (Real.pi * N + w)) :
      b + σ * a ∈ Icc (b - w) (b + w) := by
    rw [h2, Nat.cast_zero, mul_zero, zero_add] at ha
    obtain rfl | rfl := Int.units_eq_one_or σ <;>
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul, one_mul] <;>
    constructor <;> linarith [ha.1, ha.2]
  refine ⟨fun hc y hy => ?_, fun he y hy => ?_, fun hc he => ⟨σ, fun y hy => ?_⟩⟩
  all_goals obtain ⟨a, ha, l, hl, i', hi'⟩ := hσ y hy
  · obtain ⟨l, rfl⟩ := hl fun j => ((Finset.single_le_sum (fun j _ => (e j).length_pos.le)
      (Finset.mem_univ j)).trans (hu.sum_length_le
      (hch h (IsKnot.sameCycle h.toIsConfLoop hK) K hK).1 hk hk₀)).trans_lt hc
    exact mem_strandsOver_of_eq h.toIsConfLoop hi' l (by push_cast; ring) (hw θ (hN' (.inl hc)) ha)
  · obtain ⟨l, rfl | rfl⟩ := l.even_or_odd'
    · exact mem_strandsOver_of_eq h.toIsConfLoop hi' l (by push_cast; ring)
        (.inl (hw θ (hN' (.inr he)) ha))
    · exact mem_strandsOver_of_eq h.toIsConfLoop hi' l (by push_cast; ring)
        (.inr (hw (θ + Real.pi) (hN' (.inr he)) ha))
  · obtain ⟨l, rfl⟩ := hl he
    rw [hN hc he, Nat.cast_one, mul_one] at ha
    exact mem_strandsOver_of_eq h.toIsConfLoop hi' l (by push_cast; ring) ⟨a, ha, rfl⟩

/-- The same for strands without given bounds. -/
theorem IsSliced.eventually_boundary_mem (hm : 0 < m) (h : IsSliced m ρ r z) {k₀ : ℝ → ℝ}
    (hk : ContDiff ℝ ∞ k₀) (hk₀ : ∀ a, k₀ a ∈ Icc (0 : ℝ) 1) (h1 : ∀ a ≤ 4, k₀ a = 1) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ K : SpaceKnot, IsKnot r z ε K →
      ∀ (c : Chord (conormalCone K)) (k : ℕ) (e : Fin k → Chord (conormalCone K)) (x : Fin k → ℝ)
        (u : ℂ → Phase),
      IsDisc (conormalCone K) (quadricStructure fun q => k₀ (‖q‖ ^ 2)) x u
        (stripCylinder (c, false)) (fun i => stripCylinder (e i, false)) →
      ∀ (i : Fin n) (θ : ℝ), point r z ε i θ = (reebFlow c.length c.start).1 →
      let w := Real.pi / (2 * m)
      (c.length < 1 → ∀ y : ℝ, (∀ j, y ≠ x j) →
        (u y).1 ∈ strandsOver r z ε (Icc (θ - w) (θ + w))) ∧
      ((∃ j, 1 ≤ (e j).length) → ∀ y : ℝ, (∀ j, y ≠ x j) →
        (u y).1 ∈ strandsOver r z ε
          (Icc (θ - w) (θ + w) ∪ Icc (θ + Real.pi - w) (θ + Real.pi + w))) ∧
      (1 ≤ c.length → (∀ j, (e j).length < 1) → ∃ σ : ℤˣ, ∀ y : ℝ, (∀ j, y ≠ x j) →
        (u y).1 ∈ strandsOver r z ε ((fun a => θ + σ * a) '' Icc (-w) (Real.pi + w))) := by
  obtain ⟨C, -, h⟩ := h.exists_isTame hm
  exact (IsSteep.eventually_boundary_mem hm C hk hk₀ h1).mono fun ε h' => h' h.toIsSteep

end KnotContact.Thin

end
