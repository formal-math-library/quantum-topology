/-
Discs over a thin knot whose strands rest in one half of the circle.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.DiscTurns
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.RestPaths

/-!
# Half turns over strands at rest

In one half of the circle the strands of a thin knot rest at points of which, of any three, the
middle one is outside of the line through the two others.  Then a disc of the quadric that joins a
long chord to short ones over this half has at most one short end.

## Main results

* `KnotContact.Thin.IsSteep.eventually_places`: the arcs of a boundary with short chords belong to
  these points.
* `KnotContact.Thin.exists_margin_of_rest`
-/

open Filter Set Braid Braid.ClosedBraid
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace KnotContact.Thin

open Compactness (Chord stripCylinder)

/-- Angles that are near each other, and equal at the slices, lie between the same slices. -/
private theorem mem_Icc_of_abs_sub_le {m : ℕ} (hm : 0 < m) {A B θ ψ : ℝ}
    (hA : Real.sin (2 * m * A) = 0) (hB : Real.sin (2 * m * B) = 0)
    (h : |ψ - θ| ≤ |Real.sin (2 * m * θ)| / (4 * m)) (hψ : ψ ∈ Icc A B) : θ ∈ Icc A B := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have key {E : ℝ} (hE : Real.sin (2 * m * E) = 0) : |ψ - θ| ≤ |θ - E| / 2 := by
    refine h.trans ?_
    have h1 := Real.abs_sin_sub_sin_le (2 * m * θ) (2 * m * E)
    rw [hE, sub_zero, ← mul_sub, abs_mul (2 * m : ℝ),
      abs_of_pos (show (0 : ℝ) < 2 * m by positivity)] at h1
    rw [div_le_div_iff₀ (by positivity) two_pos]
    linarith
  constructor
  · by_contra! h1
    have h2 := abs_le.1 ((key hA).trans_eq (by rw [abs_of_neg (sub_neg.2 h1)]))
    linarith [hψ.1]
  · by_contra! h1
    have h2 := abs_le.1 ((key hB).trans_eq (by rw [abs_of_pos (sub_pos.2 h1)]))
    linarith [hψ.2]

/-- A boundary that makes half a turn round the axis, to the side given by the sign `σ`, never
leaves this half by more than one slice. -/
private theorem half_turn {u v : ℂ → ℂ} {m k : ℕ} {t : Fin k → ℝ} {Ψ : ℝ → ℝ}
    {a b : Fin (k + 1) → ℝ} (hm : 0 < m) (h : IsTurnLift u v m t Ψ a b) {σ : ℤˣ}
    (hσ : ∑ i, (b i - a i) = σ * Real.pi)
    (h0 : ∀ y : ℂ, 0 < y.im → (1 + σ) * v y + (1 - σ) * u y ≠ 0) (i : Fin (k + 1)) :
    ∀ s ∈ cutArc t i, σ * (∑ j ∈ Finset.Iio i, (b j - a j) + (Ψ s - a i)) ∈
        Icc (-(Real.pi / (2 * m))) (Real.pi + Real.pi / (2 * m)) := by
  have hreal {f : ℂ → ℂ} (hf : ∀ s : ℝ, f s ≠ 0) (hf' : ∀ y : ℂ, 0 < y.im → f y ≠ 0) :
      ∀ y ∈ upperHalf, f y ≠ 0 := fun y hy => by
    rcases (show (0 : ℝ) ≤ y.im from hy).eq_or_lt with h2 | h2
    · rw [← show ((y.re : ℝ) : ℂ) = y from Complex.ext rfl (by simpa using h2)]
      exact hf y.re
    · exact hf' y h2
  obtain rfl | rfl := Int.units_eq_one_or σ
  · obtain ⟨N, hN, -, h1⟩ := h.exists_turn hm (hreal (fun s => (h.ne_zero s).2)
      fun y hy h2 => by simpa [h2] using h0 y hy)
    rw [← hN, hσ] at h1
    simpa using h1 i
  · obtain ⟨N, hN, -, h1⟩ := h.symm.exists_turn hm (hreal (fun s => (h.ne_zero s).1)
      fun y hy h2 => by simpa [h2] using h0 y hy)
    have h2 (s : Finset (Fin (k + 1))) : ∑ j ∈ s, (-b j - -a j) = -∑ j ∈ s, (b j - a j) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [← hN, h2, hσ] at h1
    refine fun s hs => Eq.mp (congrArg₂ _ ?_ ?_) (h1 i s hs)
    · simp
    · rw [h2]
      simp
      ring

/-- The angle of a chord says in which direction its ends lie. -/
private theorem exists_direction {n : ℕ} {r z : Fin n → ℝ → ℝ} {ε L θ φ : ℝ} {i j : Fin n}
    {p : Space} (hε : 0 < ε) (hL : 0 < L) (h : point r z ε j θ - point r z ε i θ = L • p)
    (hp : HasAngle θ φ p) : ∃ l : ℝ, 0 < l ∧
      (r j θ + z j θ * Complex.I) - (r i θ + z i θ * Complex.I) =
        l * Complex.exp (φ * Complex.I) := by
  obtain ⟨s, hs, h1, h2⟩ := hp
  rw [point_sub_point] at h
  have h3 : ε * (r j θ - r i θ) = L * (s * Real.cos φ) := by
    rw [← h1, ← real_inner_smul_right, ← h, cyl, cyl, inner_vec]
    linear_combination -(ε * (r j θ - r i θ)) * Real.sin_sq_add_cos_sq θ
  have h4 : ε * (z j θ - z i θ) = L * (s * Real.sin φ) := by
    rw [← h2]
    simpa [cyl] using congrArg (fun v : Space => v 2) h
  refine ⟨L * s / ε, by positivity, ?_⟩
  have h5 : (ε : ℂ) ≠ 0 := by exact_mod_cast hε.ne'
  have h3' : (ε : ℂ) * (r j θ - r i θ) = L * (s * Complex.cos φ) := by exact_mod_cast h3
  have h4' : (ε : ℂ) * (z j θ - z i θ) = L * (s * Complex.sin φ) := by exact_mod_cast h4
  refine mul_left_cancel₀ h5 ?_
  rw [Complex.exp_mul_I]
  push_cast
  field_simp
  linear_combination h3' + Complex.I * h4'

/-- The sum of the changes before an arc. -/
private theorem partialSum_castSucc {k : ℕ} (f : Fin (k + 1) → ℝ) (i : Fin (k + 1)) :
    Fin.partialSum f i.castSucc = ∑ j ∈ Finset.Iio i, f j := by
  induction i using Fin.induction with
  | zero =>
    rw [Fin.castSucc_zero, Fin.partialSum_zero, Finset.sum_eq_zero fun j hj =>
      absurd (Finset.mem_Iio.1 hj) (Fin.not_lt_zero j)]
  | succ i ih =>
    have h1 : Finset.Iio i.succ = insert i.castSucc (Finset.Iio i.castSucc) := by
      ext j
      simp only [Finset.mem_Iio, Finset.mem_insert, Fin.lt_def, Fin.ext_iff, Fin.val_succ,
        Fin.val_castSucc]
      omega
    rw [← Fin.succ_castSucc, Fin.partialSum_succ, ih, h1, Finset.sum_insert (by simp), add_comm]

/-- After full turns the strands are permuted. -/
private theorem point_add_int {n : ℕ} {ρ : Equiv.Perm (Fin n)} {r z : Fin n → ℝ → ℝ}
    (h : IsConfLoop ρ r z) (ε : ℝ) (i : Fin n) (θ : ℝ) (q : ℤ) :
    point r z ε i (θ + q * (2 * Real.pi)) = point r z ε ((ρ ^ q) i) θ := by
  rw [point, point, h.shift_r_int, h.shift_z_int, cyl_add_int_mul_two_pi]

/-- A change from one direction to about the opposite one is about the half turn near it. -/
theorem eq_half_turn {S ψ : ℝ} {N : ℤ} (h : S = Real.pi - ψ + N * (2 * Real.pi)) (hψ : |ψ| ≤ 2)
    {δ : ℤˣ} (hδ : |S - δ * Real.pi| < 1) : S = δ * Real.pi - ψ := by
  have h1 : ((1 + 2 * N - δ : ℤ) : ℝ) * Real.pi = S - δ * Real.pi + ψ := by
    push_cast
    linarith
  have h2 := abs_add_le (S - δ * Real.pi) ψ
  rw [← h1, abs_mul, abs_of_pos Real.pi_pos, ← Int.cast_abs] at h2
  have h3 : |1 + 2 * N - δ| < 1 := by
    by_contra! h3
    have h4 : (1 : ℝ) ≤ (|1 + 2 * N - δ| : ℤ) := by exact_mod_cast h3
    linarith [mul_le_mul_of_nonneg_right h4 Real.pi_pos.le, Real.pi_gt_three]
  rw [Int.abs_lt_one_iff.1 h3, Int.cast_zero, zero_mul] at h1
  linarith

variable {n : ℕ} {y : Fin n → ℂ}

/-- **The places of the arcs.**  The boundary of a disc over a thin knot has only short chords, and
its arcs lie over a set `J` where the strands rest at the points `y i`, up to small common waves.
Then each arc belongs to one of these points, and the chords go from one of them to the next. -/
theorem IsSteep.eventually_places {m : ℕ} (hm : 0 < m) (C : ℝ) {M : ℝ} (hM : ∀ i, ‖y i‖ ≤ M) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {ρ : Equiv.Perm (Fin n)} {r z : Fin n → ℝ → ℝ}, IsSteep m C ρ r z →
      ∀ (K : SpaceKnot) (p : Space) (i₀ : Fin n), (∀ a, K 0 a = point r z ε i₀ (n * a)) →
      ∀ (S : LinkCoordinates K p) (Θ : (Fin 3 → ℝ) → ℝ), Continuous Θ →
      (∀ v, HasAngle (n * v 0) (Θ v) (torusPoint K S.normal (v 0) (v 1)).2) →
      ∀ {k : ℕ} (e : Fin k → Chord (conormalCone K)) (F : Fin k → S.FramedChord),
      (∀ i, (F i).IsOver (stripCylinder (e i, false))) → (∀ i, (e i).length < 1) →
      ∀ (A : Fin k → Fin 3 → ℤ) {s t : Fin (k + 1) → Fin 3 → ℝ}, (∀ i, s i.succ = (F i).right) →
      (∀ i, t i.castSucc = (F i).left + turns (A i)) → ∀ {η : ℝ}, η ≤ 1 / 2 →
      ∀ {J : Set ℝ} {B s₀ : ℝ → ℝ}, (∀ θ ∈ J, |B θ| ≤ η ∧ |s₀ θ - 1| ≤ η ∧
        ∀ i, (r i θ + z i θ * Complex.I : ℂ) = B θ + s₀ θ * y i) →
      ∀ {θ₀ : ℝ}, (∃ q : ℤ, n * s 0 0 = θ₀ + 2 * Real.pi * q) →
      (∀ i : Fin k, ∃ l : ℤ, Θ (t i.castSucc) - Θ (s i.succ) = l * (2 * Real.pi)) ∧
      ∃ (c : Fin (k + 1) → Fin n) (Q : Fin (k + 1) → ℤ),
        (∀ i, n * s i 0 = θ₀ + ∑ j ∈ Finset.Iio i, n * (t j 0 - s j 0) + Q i * (2 * Real.pi)) ∧
        (∀ i, ∀ θ ∈ J, ‖(r i₀ (θ + Q i * (2 * Real.pi)) + z i₀ (θ + Q i * (2 * Real.pi)) *
          Complex.I : ℂ) - y (c i)‖ ≤ η * (1 + M)) ∧
        ∀ i : Fin k, θ₀ + ∑ j ∈ Finset.Iic i.castSucc, n * (t j 0 - s j 0) ∈ J → ∃ l : ℝ, 0 < l ∧
          y (c i.castSucc) - y (c i.succ) = l * Complex.exp (Θ (s i.succ) * Complex.I) := by
  filter_upwards [self_mem_nhdsWithin, IsSteep.eventually_ends hm C one_pos]
    with ε (hε : 0 < ε) hends ρ r z h K p i₀ hK S Θ hΘ hΘ' k e F hF he A s t hs ht η hη J B s₀ hrest
      θ₀ hstart
  obtain ⟨q, hq⟩ := hstart
  obtain ⟨P, hP, hP'⟩ := exists_periods S.isSeifertNormal hΘ hΘ'
  have hclose (i : Fin k) : (∃ l : ℤ, n * t i.castSucc 0 - n * s i.succ 0 = l * (2 * Real.pi)) ∧
      ∃ l : ℤ, Θ (t i.castSucc) - Θ (s i.succ) = l * (2 * Real.pi) := by
    obtain ⟨j, ⟨l, hl⟩, ⟨-, ⟨l', hl'⟩, l'', hl''⟩ | ⟨h6, -⟩⟩ :=
      hends h K p i₀ hK S Θ hΘ' (e i) (F i) (hF i)
    · obtain ⟨a, ha⟩ := hP' (A i 0, A i 1)
      refine ⟨⟨l' - l + n * A i 0, ?_⟩, l'' + a, ?_⟩
      · rw [hs, ht, Pi.add_apply, turns]
        push_cast
        linear_combination hl' - hl
      · rw [hs, ht, hP, ha]
        push_cast
        linear_combination hl''
    · linarith [h6.1, he i]
  refine ⟨fun i => (hclose i).2, ?_⟩
  have hs₀ {θ : ℝ} (hθ : θ ∈ J) : 0 < s₀ θ := by
    linarith [abs_le.1 ((hrest θ hθ).2.1.trans hη)]
  -- the strands
  have hlab (i : Fin (k + 1)) : ∃ (c : Fin n) (Q : ℤ),
      n * s i 0 = θ₀ + ∑ j ∈ Finset.Iio i, n * (t j 0 - s j 0) + Q * (2 * Real.pi) ∧
      (∀ θ, point r z ε i₀ (θ + Q * (2 * Real.pi)) = point r z ε c θ) ∧
      ∀ θ ∈ J, (r i₀ (θ + Q * (2 * Real.pi)) + z i₀ (θ + Q * (2 * Real.pi)) * Complex.I : ℂ) =
        B θ + s₀ θ * y c := by
    obtain ⟨l, hl⟩ := exists_int_partialSum
      (a := fun j => n * s j 0) (b := fun j => n * t j 0) (fun i => (hclose i).1) i
    simp only [partialSum_castSucc, ← mul_sub] at hl
    refine ⟨(ρ ^ (q + l)) i₀, q + l, ?_, fun θ => point_add_int h.toIsConfLoop _ _ _ _,
      fun θ hθ => ?_⟩
    · rw [hl, hq]
      push_cast
      ring
    · rw [h.shift_r_int, h.shift_z_int]
      exact (hrest θ hθ).2.2 _
  choose c Q hQ hpoint hpos using hlab
  refine ⟨c, Q, hQ, fun i θ hθ => ?_, fun i hi => ?_⟩
  · obtain ⟨h2, h3, -⟩ := hrest θ hθ
    rw [hpos i θ hθ, show ∀ b s y : ℂ, b + s * y - y = b + (s - 1) * y by intros; ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs]
    linarith [mul_le_mul h3 (hM (c i)) (norm_nonneg _) ((abs_nonneg _).trans h3)]
  set θ := θ₀ + ∑ j ∈ Finset.Iic i.castSucc, n * (t j 0 - s j 0) with hθ
  have h1 : n * s i.succ 0 = θ + Q i.succ * (2 * Real.pi) := by
    rw [hQ, hθ, show Finset.Iio i.succ = Finset.Iic i.castSucc by ext; simp [Fin.le_castSucc_iff]]
  have h2 : n * t i.castSucc 0 = θ + Q i.castSucc * (2 * Real.pi) := by
    rw [hθ, ← Finset.Iio_insert, Finset.sum_insert (by simp)]
    linarith [hQ i.castSucc]
  have h3 := hpoint i.castSucc θ
  have h4 := hpoint i.succ θ
  rw [← h2, ← hK, ht] at h3
  rw [← h1, ← hK, hs] at h4
  have h5 : K 0 (((F i).left + turns (A i)) 0) = (e i).start.1 + (e i).length • (e i).start.2 :=
    congrArg Prod.fst ((hF i).torusPoint_eq (A i)).2
  have h6 : K 0 ((F i).right 0) = (e i).start.1 := congrArg Prod.fst (torusPoint_ends (hF i)).1
  have h7 : HasAngle θ (Θ (s i.succ)) (e i).start.2 := by
    have h7 := hΘ' (F i).right
    rw [(torusPoint_ends (hF i)).1, ← hs] at h7
    obtain ⟨l, hl, h8, h9⟩ := h7
    rw [h1, cyl_add_int_mul_two_pi] at h8
    exact ⟨l, hl, h8, h9⟩
  obtain ⟨l, hl, h8⟩ := exists_direction hε (e i).length_pos (i := c i.succ)
    (j := c i.castSucc) (by rw [← h3, ← h4, h5, h6, add_sub_cancel_left]) h7
  rw [(hrest _ hi).2.2, (hrest _ hi).2.2] at h8
  refine ⟨l / s₀ θ, div_pos hl (hs₀ hi), ?_⟩
  have h9 : (s₀ θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hs₀ hi).ne'
  push_cast
  field_simp
  linear_combination h8

/-- **Half turns over strands at rest have at most one short end.**  In one half of the circle, and
one slice beyond, the strands rest at the points `y i`, up to small common waves, and of any three
strands the middle one is outside of the line through the two others.  A disc of the quadric that
joins a long chord to short ones over this half has at most one short end, which goes up or down as
the covector turns, and the covector does not turn back on any arc. -/
theorem exists_margin_of_rest (hy : Function.Injective fun i => (y i).im)
    (hout : ∀ i j l, (y i).im < (y j).im → (y j).im < (y l).im →
      0 < ((y i - y j) * star (y l - y j)).im) :
    ∃ η > 0, ∀ {m : ℕ} (_ : 0 < m) (C : ℝ) {k₀ : ℝ → ℝ} (_ : ContDiff ℝ ∞ k₀)
      (_ : ∀ a, k₀ a ∈ Icc (0 : ℝ) 1) (_ : ∀ a ≤ 4, k₀ a = 1), ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∀ {ρ : Equiv.Perm (Fin n)} {r z : Fin n → ℝ → ℝ} (_ : IsSteep m C ρ r z) {θ₀ : ℝ}
        {B s₀ : ℝ → ℝ}
        (_ : ∀ θ ∈ Icc (θ₀ - Real.pi / (2 * m)) (θ₀ + Real.pi + Real.pi / (2 * m)),
          |B θ| ≤ η ∧ |s₀ θ - 1| ≤ η ∧ ∀ i, (r i θ + z i θ * Complex.I : ℂ) = B θ + s₀ θ * y i)
        (K : SpaceKnot) (p : Space) (i₀ : Fin n),
      (∀ a, K 0 a = point r z ε i₀ (n * a)) →
      ∀ (S : LinkCoordinates K p) (Θ : (Fin 3 → ℝ) → ℝ), Continuous Θ →
      (∀ v, HasAngle (n * v 0) (Θ v) (torusPoint K S.normal (v 0) (v 1)).2) →
      ∀ F : Chord (conormalCone K) → S.FramedChord,
      (∀ c, (F c).IsOver (stripCylinder (c, false))) →
      ∀ (c : Chord (conormalCone K)) (k : ℕ) (e : Fin k → Chord (conormalCone K)) (x : Fin k → ℝ)
        (u : ℂ → Phase) (A : Fin (k + 1) → Fin 3 → ℤ),
      IsDisc (conormalCone K) (quadricStructure fun q => k₀ (‖q‖ ^ 2)) x u
        (stripCylinder (c, false)) (fun i => stripCylinder (e i, false)) →
      S.HasClasses u x (fun i => F (e i)) (F c) A →
      ∀ s t : Fin (k + 1) → Fin 3 → ℝ,
      s = Fin.cons (F c).left (fun i => (F (e i)).right) →
      t = (fun j => (Fin.snoc (fun i => (F (e i)).left) (F c).right : Fin (k + 1) → Fin 3 → ℝ) j +
        turns (A j)) →
      1 ≤ c.length → (∀ i, (e i).length < 1) → ∀ σ δ : ℤˣ,
      |∑ j, (Θ (t j) - Θ (s j)) - δ * Real.pi| < 1 → ∑ j, n * (t j 0 - s j 0) = σ * Real.pi →
      (∃ q : ℤ, n * s 0 0 = θ₀ + (1 - σ) / 2 * Real.pi + 2 * Real.pi * q) →
        k ≤ 1 ∧ (∀ i, 0 < δ * (e i).start.2 2) ∧ ∀ j, 0 < δ * (Θ (t j) - Θ (s j)) := by
  obtain ⟨η, hη, H⟩ := exists_margin_of_isSineLift hy hout
  obtain ⟨M, hM0, hM⟩ : ∃ M ≥ 0, ∀ i, ‖y i‖ ≤ M :=
    ⟨∑ i, ‖y i‖, Finset.sum_nonneg fun _ _ => norm_nonneg _, fun i =>
      Finset.single_le_sum (f := fun i => ‖y i‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)⟩
  refine ⟨min (η / (1 + M)) (1 / 2), lt_min (by positivity) (by norm_num),
    fun {m} hm C {k₀} hk hk₀ h1 => ?_⟩
  obtain ⟨D, hD⟩ := IsSteep.exists_boundary_angles (n := n) hm C hk hk₀ h1
  filter_upwards [hD, IsSteep.eventually_turns hm C hk hk₀ h1,
    IsSteep.eventually_ends hm C (lt_min hη (show (0 : ℝ) < 1 by norm_num)), H D,
    IsSteep.eventually_places hm C hM]
    with ε h2 h3 h4 h5 hplaces ρ r z h θ₀ B s₀ hrest K p i₀ hK S Θ hΘ hΘ' F hF c k e x u A hu
      hA s t hs ht hc he σ δ hδ hσ hstart
  obtain ⟨w, θ, φ, Ψ, Λ, a, b, hw, hwu, hZ, hUV, hre, him, hbd⟩ :=
    h2 h K p i₀ hK S Θ hΘ hΘ' F hF c k e x u A hu hA s t hs ht
  obtain ⟨σ', δ', -, hσ', hpart, hne⟩ :=
    (h3 h K p i₀ hK S Θ hΘ hΘ' F hF c k e x u A hu hA s t hs ht).2 hc he
  obtain rfl : σ' = σ := by
    rw [hσ, mul_left_inj' Real.pi_ne_zero] at hσ'
    exact Units.ext (by exact_mod_cast hσ'.symm)
  have hturn := half_turn hm hUV (σ := σ') (by simpa [mul_sub] using hσ) fun y hy h6 =>
    (hne y hy).2 (by
      rw [← hwu y hy]
      linear_combination h6 / 2)
  simp only [← mul_sub] at hturn
  -- the ends of the chords
  obtain ⟨P, hP, hP'⟩ := exists_periods S.isSeifertNormal hΘ hΘ'
  have hs0 : s 0 = (F c).left := by rw [hs, Fin.cons_zero]
  have hs1 (i : Fin k) : s i.succ = (F (e i)).right := by rw [hs, Fin.cons_succ]
  have ht0 : t (Fin.last k) = (F c).right + turns (A (Fin.last k)) := by
    rw [ht]
    simp
  have ht1 (i : Fin k) : t i.castSucc = (F (e i)).left + turns (A i.castSucc) := by
    rw [ht]
    simp
  obtain ⟨j₀, -, ⟨h6, -⟩ | ⟨-, -, ψ, hψ, ⟨l₀, hl₀⟩, l₁, hl₁⟩⟩ :=
    h4 h K p i₀ hK S Θ hΘ' c (F c) (hF _)
  · linarith
  rw [le_min_iff] at hψ
  -- the strands
  have hJ {x : ℝ} (hx : σ' * x ∈ Icc (-(Real.pi / (2 * m))) (Real.pi + Real.pi / (2 * m))) :
      θ₀ + (1 - σ') / 2 * Real.pi + x ∈
        Icc (θ₀ - Real.pi / (2 * m)) (θ₀ + Real.pi + Real.pi / (2 * m)) := by
    obtain rfl | rfl := Int.units_eq_one_or σ'
    · simp at hx ⊢
      constructor <;> linarith
    · simp at hx ⊢
      constructor <;> linarith
  obtain ⟨hclose, cc, Q, hQ, hcc, hcorner⟩ := hplaces h K p i₀ hK S Θ hΘ hΘ' e (fun i => F (e i))
    (fun i => hF (e i)) he (fun i => A i.castSucc) hs1 ht1 (min_le_right _ _) hrest hstart
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  obtain ⟨q, hq⟩ := hstart
  have hsin {x : ℝ} {l : ℤ} (hx : 2 * m * x = 2 * m * θ₀ + l * Real.pi) :
      Real.sin (2 * m * x) = 0 := by
    obtain ⟨l', hl'⟩ := Real.sin_eq_zero_iff.1 (hUV.sin_eq_zero 0).1
    refine Real.sin_eq_zero_iff.2 ⟨l + l' - m * (1 - σ') - 4 * m * q, ?_⟩
    rw [hx]
    rw [hq] at hl'
    push_cast
    linear_combination hl'
  -- the points of the arcs
  have hpath (i : Fin (k + 1)) (y' : ℝ) (hy' : y' ∈ cutArc x i) :
      ∃ (φ : ℝ) (W : ℂ), ‖W - y (cc i)‖ ≤ η ∧ ‖Λ y' - (φ + Real.arsinh ((1 + ε * W) *
        Complex.exp (-φ * Complex.I)).im * Complex.I)‖ ≤ D * ε ^ 2 := by
    obtain ⟨h7, h8⟩ := hbd y' (ne_of_mem_cutArc hy')
    have h9 := hcc i (θ y' - Q i * (2 * Real.pi)) (mem_Icc_of_abs_sub_le hm (hsin (l := -1) ?_)
      (hsin (l := 2 * m + 1) ?_) (ψ := Ψ y' - Q i * (2 * Real.pi)) ?_ ?_)
    · rw [sub_add_cancel] at h9
      exact ⟨φ y', _, h9.trans ((le_div_iff₀ (by positivity)).1 (min_le_left _ _)), h8⟩
    · push_cast
      field_simp
      ring
    · push_cast
      field_simp
      ring
    · rw [sub_sub_sub_cancel_right]
      refine h7.trans_eq ?_
      congr 2
      rw [← Real.sin_sub_int_mul_two_pi _ (2 * m * Q i)]
      push_cast
      ring_nf
    · convert hJ (hturn i y' hy') using 1
      linarith [hQ i]
  have htotal : |ψ + ∑ i, ((b i).re - (a i).re) - δ * Real.pi| ≤ η := by
    obtain ⟨l, hl⟩ := exists_int_sum (a := fun j => Θ (s j)) (b := fun j => Θ (t j)) hclose
    obtain ⟨l', hl'⟩ := hP' (A (Fin.last k) 0, A (Fin.last k) 1)
    have h7 : ∑ i, (Θ (t i) - Θ (s i)) =
        Real.pi - 2 * ψ + (l' + l₁ - l₀ + l : ℤ) * (2 * Real.pi) := by
      rw [hl, ht0, hs0, hP, hl']
      push_cast
      linarith
    simp only [(hre _).1, (hre _).2]
    rw [eq_half_turn h7 (by rw [abs_mul, abs_two]; linarith) hδ]
    refine (congrArg _ ?_).trans_le ((abs_neg ψ).trans_le hψ.1)
    ring
  obtain ⟨h7, h8, h9⟩ := h5 hZ Function.injective_id cc δ ψ hψ.1 hpath
    (fun i => by rw [id, (hre i).1, (hre i).2]; exact him i) (fun i hi => absurd ⟨i, rfl⟩ hi)
    ⟨l₀, by rw [id, (hre 0).1, hs0, hl₀]⟩ htotal
    (fun i => by rw [id, id, (hre _).1, (hre _).2]; exact hclose i) fun i => by
      rw [id, (hre _).1]
      exact hcorner i (hJ (hpart i.castSucc))
  refine ⟨h7, fun i => ?_, fun j => ?_⟩
  · have h10 := hΘ' (F (e i)).right
    rw [(torusPoint_ends (hF (e i))).1, ← hs1] at h10
    obtain ⟨l, hl, -, h10⟩ := h10
    rw [h10, mul_left_comm, ← (hre _).1]
    exact mul_pos hl (h8 i)
  · rw [← (hre j).1, ← (hre j).2]
    exact h9 j

end KnotContact.Thin
