/-
Curves of knot exteriors.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.CurveLines
import Canon.Lemmas.FurtherProofs.GraphManifold.WordClasses
import Canon.Lemmas.FurtherProofs.GraphManifold.WordColumns
import Canon.Lemmas.FurtherProofs.GraphManifold.WordHeights

/-!
# The curves of the exterior of a knot

The solid torus that fills the exterior of a knot has one straight curve.  Its signed number of
intersections with the curves of the exterior is the slope `a`, up to sign.  If for large integral
slopes this is the number of intersections itself, only one of the curves matters, and the steepest
part of it tells for which slopes the two numbers agree.

## Main definitions

* `FurtherProofs.GraphManifold.SignedCurves.IsRay`: one straight curve.

## Main results

* `FurtherProofs.GraphManifold.SignedCurves.of_intersection_le`: only one of the curves matters.
* `FurtherProofs.GraphManifold.SignedCurves.exists_height`: the numbers of intersections.
-/

noncomputable section

namespace FurtherProofs.GraphManifold

open BorderedFloer BorderedFloer.CurveUniqueness BorderedFloer.CurvePairing Words

namespace Words

variable {a b : ℤ → ZMod 4} {v : Fin 2 → ℤ}

/-- Passages over a straight line. -/
theorem passes_isStraight_iff {δ σ : ℤ} (hδ : δ = 1 ∨ δ = -1) (hσ : σ = 1 ∨ σ = -1)
    (hv : IsCoprime (v 0) (v 1)) (h : IsStraight (δ • v) b) :
    Passes σ a b ↔ Passes (δ * σ) a (ray v) := by
  rw [passes_symm hσ, h.passes_iff, passes_symm (by omega), neg_neg]
  rcases hδ with rfl | rfl
  · rw [one_smul, one_mul]
  · rw [neg_one_smul, passes_ray_neg hv hσ, neg_one_mul]

/-- Passages in both directions over a straight line. -/
theorem passes_and_passes_iff {δ : ℤ} (hδ : δ = 1 ∨ δ = -1) (hv : IsCoprime (v 0) (v 1))
    (h : IsStraight (δ • v) b) :
    Passes 1 a b ∧ Passes (-1) a b ↔ Passes 1 a (ray v) ∧ Passes (-1) a (ray v) := by
  rw [passes_isStraight_iff hδ (Or.inl rfl) hv h, passes_isStraight_iff hδ (Or.inr rfl) hv h]
  rcases hδ with rfl | rfl
  · rw [one_mul, one_mul]
  · rw [neg_one_mul, neg_one_mul, neg_neg, and_comm]

end Words

namespace SignedCurves

/-- **One straight curve**, in the direction `v` or the opposite one. -/
def IsRay (v : Fin 2 → ℤ) (W : SignedCurves) : Prop :=
  ∃ d, (∀ c, c = d) ∧ W.rank d = 1 ∧ |W.mult d| = 1 ∧
    ∃ δ : ℤ, (δ = 1 ∨ δ = -1) ∧ IsStraight (δ • v) (line (W.word d))

variable {M W : SignedCurves}

/-- The linked pairs of one sign. -/
abbrev count (M W : SignedCurves) (c : Fin M.card) (d : Fin W.card) (σ : ℤ) : ℕ :=
  signCount (M.isReducedWord c) (W.isReducedWord d) (M.system c) (W.system d) σ

/-- The intersections with one curve. -/
theorem intersection_eq {d : Fin W.card} (hd : ∀ c, c = d) (hr : W.rank d = 1) :
    M.intersection W =
      ∑ c, (M.rank c * (count M W c d 1 + count M W c d (-1)) + M.excess W c d) := by
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Fintype.sum_eq_single d fun x hx => absurd (hd x) hx,
    finrank_morphismHomology_words (M.isReducedWord c) (M.system c) (W.isReducedWord d)
    (W.system d) _ (fun _ => rfl) rfl _ (fun _ => rfl) rfl, finsum_fixed_eq, mul_comm, excess,
    card_eq, show M.rank c * W.rank d = M.rank c by rw [hr, mul_one]]

/-- The signed number of intersections with one curve. -/
theorem natAbs_cross {d : Fin W.card} (hd : ∀ c, c = d) (hm : |W.mult d| = 1) :
    ((M.cross W).natAbs : ℤ) = |∑ c, M.mult c * crossNumber (M.word c) (W.word d)| := by
  rw [Int.natCast_natAbs, cross_eq, abs_neg]
  have : ∀ c, ∑ x, M.mult c * W.mult x * crossNumber (M.word c) (W.word x) =
      W.mult d * (M.mult c * crossNumber (M.word c) (W.word d)) := fun c => by
    rw [Fintype.sum_eq_single d fun x hx => absurd (hd x) hx]
    ring
  simp only [this, ← Finset.mul_sum, abs_mul, hm, one_mul]

/-- Curves in different directions have no common period. -/
theorem excess_eq_zero {c : Fin M.card} {d : Fin W.card} (h : letterSum (M.word c) 2 = 0)
    (h' : letterSum (W.word d) 2 ≠ 0) : M.excess W c d = 0 := by
  rw [excess_eq_zero_iff]
  rintro g ⟨a, b, ha, hg⟩
  have := mul_letterSum_eq hg 2
  rw [h, mul_zero, eq_comm, mul_eq_zero, or_iff_left h'] at this
  subst this
  refine absurd (eq_zero_of_commonPeriod (w := W.word d) (g := g⁻¹) (M.isReducedWord c) ?_) ha
  rw [zpow_zero, mul_one] at hg
  rw [zpow_zero, one_mul, mul_eq_right.1 hg, mul_one]

/-- The crossing numbers with a straight curve. -/
theorem exists_crossNumber_eq {a b δ : ℤ} {d : Fin W.card}
    (h : IsStraight (δ • ![-a, b]) (line (W.word d))) : ∃ z : ℤ, 0 < z ∧
      letterSum (W.word d) 2 = -(z * δ * a) ∧ ∀ c, crossNumber (M.word c) (W.word d) =
        z * δ * (b * ∑ i, stepY (M.word c i) + a * ∑ i, stepX (M.word c i)) := by
  obtain ⟨z, hz, e⟩ := h.exists_eq_smul (isLine_line (W.isReducedWord d))
  have e0 := congrFun e 0
  have e1 := congrFun e 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul] at e0 e1
  refine ⟨z, hz, ?_, fun c => ?_⟩
  · rw [← sum_stepY, e0]
    ring
  · rw [crossNumber, e0, e1]
    ring

/-- The classes of the curves of a knot exterior are multiples of the meridian. -/
theorem sum_step_eq (hF : ∀ a b : ℤ, IsCoprime a b → ∃ W : SignedCurves, W.IsRay ![-a, b] ∧
    ((M.cross W).natAbs : ℤ) = |a|) : (∀ c, ∑ i, stepY (M.word c i) = 0) ∧
      |∑ c, M.mult c * ∑ i, stepX (M.word c i)| = 1 := by
  have key : ∀ a b : ℤ, IsCoprime a b → |a| = 1 → |b * ∑ c, M.mult c * ∑ i, stepY (M.word c i) +
      a * ∑ c, M.mult c * ∑ i, stepX (M.word c i)| = 1 := fun a b hab ha => by
    obtain ⟨W, ⟨d, hd, -, hm, δ, hδ, h⟩, hW⟩ := hF a b hab
    obtain ⟨z, hz, -, hz'⟩ := exists_crossNumber_eq (M := M) h
    rw [natAbs_cross hd hm, ha] at hW
    have : ∑ c, M.mult c * crossNumber (M.word c) (W.word d) =
        z * δ * (b * ∑ c, M.mult c * ∑ i, stepY (M.word c i) +
          a * ∑ c, M.mult c * ∑ i, stepX (M.word c i)) := by
      simp only [hz', Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun c _ => by ring_nf
    rw [this, abs_mul] at hW
    exact Int.eq_one_of_mul_eq_one_left (abs_nonneg _) hW
  have h0 := key 1 0 isCoprime_one_left (by simp)
  have h1 := key 1 1 isCoprime_one_left (by simp)
  have h2 := key 1 (-1) isCoprime_one_left (by simp)
  simp only [zero_mul, zero_add, one_mul] at h0 h1 h2
  refine ⟨fun c => ?_, h0⟩
  have hY : ∑ c, M.mult c * ∑ i, stepY (M.word c i) = 0 := by
    rcases abs_eq (zero_le_one' ℤ) |>.1 h0 with h0 | h0 <;>
      rcases abs_eq (zero_le_one' ℤ) |>.1 h1 with h1 | h1 <;>
        rcases abs_eq (zero_le_one' ℤ) |>.1 h2 with h2 | h2 <;> omega
  obtain ⟨p, hp, hp'⟩ := M.exists_parallel
  have h3 : p 0 * (∑ c, M.mult c * ∑ i, stepX (M.word c i) : ℤ) =
      p 1 * (∑ c, M.mult c * ∑ i, stepY (M.word c i) : ℤ) := by
    push_cast [sum_stepX, sum_stepY, Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => by linear_combination -M.mult c * hp' c
  have hp0 : p 0 = 0 := by
    rw [hY, Int.cast_zero, mul_zero, mul_eq_zero, Int.cast_eq_zero] at h3
    refine h3.resolve_right fun h => ?_
    rw [h] at h0
    simp at h0
  have hp1 : p 1 ≠ 0 := fun h => hp (funext fun i => by fin_cases i <;> assumption)
  have := hp' c
  rw [hp0, zero_mul, zero_add, mul_eq_zero, or_iff_right hp1, Int.cast_eq_zero] at this
  rw [sum_stepY, this]

/-- **One curve alone matters** if for some slope the number of intersections is the signed one. -/
theorem of_intersection_le {c₀ : Fin M.card} (hY : ∀ c, ∑ i, stepY (M.word c i) = 0)
    (hX : M.mult c₀ * ∑ i, stepX (M.word c₀ i) ≠ 0) {a b : ℤ} (ha : 0 < a) {W : SignedCurves}
    {d : Fin W.card} (hd : ∀ c, c = d) (hr : W.rank d = 1) {δ : ℤ} (hδ : δ = 1 ∨ δ = -1)
    (h : IsStraight (δ • ![-a, b]) (line (W.word d))) (hW : M.intersection W ≤ a) :
    M.rank c₀ = 1 ∧ |∑ i, stepX (M.word c₀ i)| = 1 ∧
      (¬ (Passes 1 (line (M.word c₀)) (line (W.word d)) ∧
        Passes (-1) (line (M.word c₀)) (line (W.word d)))) ∧
      ∀ c ≠ c₀, (∑ i, stepX (M.word c i) = 0) ∧ ∀ σ : ℤ, (σ = 1 ∨ σ = -1) →
        ¬ Passes σ (line (M.word c)) (line (W.word d)) := by
  obtain ⟨z, hz, -, hz'⟩ := exists_crossNumber_eq (M := M) h
  rw [intersection_eq hd hr] at hW
  have hX0 : 1 ≤ |∑ i, stepX (M.word c₀ i)| := Int.one_le_abs (right_ne_zero_of_mul hX)
  have hcross : |crossNumber (M.word c₀) (W.word d)| = a * (z * |∑ i, stepX (M.word c₀ i)|) := by
    rw [hz', hY, mul_zero, zero_add, abs_mul, abs_mul, abs_mul, abs_of_pos hz, abs_of_pos ha,
      show |δ| = 1 by rcases hδ with rfl | rfl <;> rfl]
    ring
  have hc : ∀ c, crossNumber (M.word c) (W.word d) =
      (count M W c d 1 : ℤ) - count M W c d (-1) := fun c => crossNumber_eq _ _ _ _
  have hp : ∀ {σ : ℤ}, (σ = 1 ∨ σ = -1) → ∀ c, 0 < count M W c d σ ↔
      Passes σ (line (M.word c)) (line (W.word d)) := fun hσ c => signCount_pos_iff _ _ _ _ hσ
  have hsum : ∀ s : Finset (Fin M.card),
      ∑ c ∈ s, M.rank c * (count M W c d 1 + count M W c d (-1)) ≤
        ∑ c, (M.rank c * (count M W c d 1 + count M W c d (-1)) + M.excess W c d) := fun s =>
    (Finset.sum_le_sum fun c _ => Nat.le_add_right _ _).trans
      (Finset.sum_le_sum_of_subset (Finset.subset_univ s))
  have h0 := hsum {c₀}
  rw [Finset.sum_singleton] at h0
  have hr0 := M.rank_pos c₀
  have h1 : count M W c₀ d 1 + count M W c₀ d (-1) ≤
    M.rank c₀ * (count M W c₀ d 1 + count M W c₀ d (-1)) := Nat.le_mul_of_pos_left _ hr0
  have h2 : |crossNumber (M.word c₀) (W.word d)| ≤
      (count M W c₀ d 1 + count M W c₀ d (-1) : ℕ) := by
    rw [hc, abs_le]
    push_cast
    constructor <;> omega
  have h3 : z * |∑ i, stepX (M.word c₀ i)| = 1 := by
    refine le_antisymm (le_of_mul_le_mul_left (a := a) ?_ ha) (by nlinarith)
    rw [← hcross]
    omega
  rw [h3, mul_one] at hcross
  have h4 : M.rank c₀ = 1 := by
    by_contra h4
    have := Nat.mul_le_mul_right (count M W c₀ d 1 + count M W c₀ d (-1))
      (show 2 ≤ M.rank c₀ by omega)
    omega
  rw [h4, one_mul] at h0
  refine ⟨h4, Int.eq_one_of_mul_eq_one_left (abs_nonneg _) h3, ?_, fun c hc' => ?_⟩
  · rw [← hp (Or.inl rfl), ← hp (Or.inr rfl)]
    rw [hc] at hcross
    rcases abs_cases ((count M W c₀ d 1 : ℤ) - count M W c₀ d (-1)) with h | h <;> omega
  · have h5 := hsum {c₀, c}
    rw [Finset.sum_pair hc'.symm, h4, one_mul] at h5
    have h6 : count M W c d 1 + count M W c d (-1) ≤
      M.rank c * (count M W c d 1 + count M W c d (-1)) := Nat.le_mul_of_pos_left _ (M.rank_pos c)
    have h7 : count M W c d 1 = 0 ∧ count M W c d (-1) = 0 := by omega
    refine ⟨?_, fun σ hσ => ?_⟩
    · have h8 := hc c
      rw [hz', hY, h7.1, h7.2, mul_zero, zero_add, sub_self, mul_eq_zero, mul_eq_zero,
        mul_eq_zero] at h8
      omega
    · rw [← hp hσ]
      rcases hσ with rfl | rfl <;> omega

/-- **The steepest part of the curve** of a knot exterior comes down by `r + 1` in one column.  For
a slope `a / b > 0` the number of intersections is `a` exactly when `a / b` is at least `r`.  For
large integral slopes `-q` it is at least `q + 2 r`. -/
theorem exists_height (hF : ∀ a b : ℤ, IsCoprime a b → ∃ W : SignedCurves, W.IsRay ![-a, b] ∧
    ((M.cross W).natAbs : ℤ) = |a|) {n : ℤ} (hn : 0 < n)
    (hL : ∀ m ≥ n, ∃ W : SignedCurves, W.IsRay ![-m, 1] ∧ M.intersection W ≤ m) :
    ∃ r : ℕ, ∀ (a b : ℤ) (W : SignedCurves), IsCoprime a b → W.IsRay ![-a, b] →
      ((M.cross W).natAbs : ℤ) = |a| →
        (0 < a → 0 < b → (M.intersection W = a ↔ r * b ≤ a)) ∧
        (a < 0 → b = 1 → (r = 0 → M.intersection W = -a) ∧
          (r ≤ -a → -a + 2 * r ≤ M.intersection W)) := by
  obtain ⟨hY, hX⟩ := sum_step_eq hF
  obtain ⟨c₀, hc₀⟩ : ∃ c, M.mult c * ∑ i, stepX (M.word c i) ≠ 0 := by
    by_contra! h
    simp [h] at hX
  have hline := fun c => isLine_line (M.isReducedWord c)
  have key : ∀ m ≥ n, M.rank c₀ = 1 ∧ |∑ i, stepX (M.word c₀ i)| = 1 ∧
      (¬ (Passes 1 (line (M.word c₀)) (ray ![-m, 1]) ∧
        Passes (-1) (line (M.word c₀)) (ray ![-m, 1]))) ∧
      ∀ c ≠ c₀, (∑ i, stepX (M.word c i) = 0) ∧ ∀ σ : ℤ, (σ = 1 ∨ σ = -1) →
        ¬ Passes σ (line (M.word c)) (ray ![-m, 1]) := fun m hm => by
    obtain ⟨W, ⟨d, hd, hr, -, δ, hδ, h⟩, hW⟩ := hL m hm
    obtain ⟨h1, h2, h3, h4⟩ := of_intersection_le hY hc₀ (hn.trans_le hm) hd hr hδ h hW
    have hv : IsCoprime ((![-m, 1] : Fin 2 → ℤ) 0) ((![-m, 1] : Fin 2 → ℤ) 1) := isCoprime_one_right
    refine ⟨h1, h2, by rwa [passes_and_passes_iff hδ hv h] at h3, fun c hc =>
      ⟨(h4 c hc).1, fun σ hσ hp => (h4 c hc).2 (δ * σ) ?_ ?_⟩⟩
    · rcases hδ with rfl | rfl <;> omega
    · rw [passes_isStraight_iff hδ (by rcases hδ with rfl | rfl <;> omega) hv h, ← mul_assoc]
      rcases hδ with rfl | rfl <;> simpa using hp
  obtain ⟨h1, h2, h3, h4⟩ := key n le_rfl
  have hturn : ∀ c ≠ c₀, IsTurning (line (M.word c)) := fun c hc => by
    by_contra h
    have h0 := hline c
    rw [hY, (h4 c hc).1] at h0
    obtain ⟨σ, hσ, h5⟩ := IsLine.exists_passes_ray (v := ![-n, 1]) (w := ![-(n + 1), 1])
      (by convert h0 using 1; ext i; fin_cases i <;> rfl) h isCoprime_one_right isCoprime_one_right
      (by simp)
    exact h5.elim ((h4 c hc).2 σ hσ) (((key (n + 1) (by omega)).2.2.2 c hc).2 σ hσ)
  have hw : IsWide (line (M.word c₀)) := by
    refine (hline c₀).isWide_or.resolve_right ?_
    rintro ⟨v, hv, hs⟩
    obtain ⟨z, -, hz⟩ := hs.exists_eq_smul (hline c₀)
    have := congrFun hz 1
    simp only [Matrix.cons_val_one, Pi.smul_apply, hv, smul_zero] at this
    exact right_ne_zero_of_mul hc₀ this
  have hr := (hline c₀).1
  have hV : ¬ (Passes 1 (line (M.word c₀)) (ray ![1, 0]) ∧
      Passes (-1) (line (M.word c₀)) (ray ![1, 0])) := by
    rw [hw.passes_ray_iff hr isCoprime_one_left (Or.inl rfl),
      hw.passes_ray_iff hr isCoprime_one_left (Or.inr rfl)]
    rintro ⟨⟨l, j, h5, h6⟩, l', j', h7, h8⟩
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h6 h8
    have h9 := abs_nonneg j
    have h10 := abs_nonneg j'
    have h11 := le_abs_self j
    have h12 := neg_abs_le j'
    refine (key (n + |j| + |j'| + 2) (by omega)).2.2.1 ?_
    rw [hw.passes_ray_iff hr isCoprime_one_right (Or.inl rfl),
      hw.passes_ray_iff hr isCoprime_one_right (Or.inr rfl)]
    refine ⟨⟨l', j', h7, ?_⟩, l, j, h5, ?_⟩ <;>
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, abs_one, abs_zero] at h6 h8 ⊢
    · nlinarith
    · nlinarith
  have hρ : ∑ i, stepX (M.word c₀ i) = 1 ∨ ∑ i, stepX (M.word c₀ i) = -1 :=
    (abs_eq (zero_le_one' ℤ)).1 h2
  have hper : Function.Periodic (line (M.word c₀)) (M.length c₀ + 1 : ℤ) :=
    fun n => congrArg (M.word c₀) (stepIdx_add_period n)
  have hx : lineX (line (M.word c₀)) (M.length c₀ + 1) = ∑ i, stepX (M.word c₀ i) := by
    exact_mod_cast primitive_line (w := M.word c₀) stepX
  have hy : lineY (line (M.word c₀)) (M.length c₀ + 1) = 0 := by
    rw [← hY c₀]
    exact_mod_cast primitive_line (w := M.word c₀) stepY
  obtain ⟨r, hr0, hneg, hpos⟩ := exists_drop (by positivity) hper hρ hx hy hr hw hV hn h3
  refine ⟨r, fun a b W hab ⟨d, hd, hr', hm, δ, hδ, h⟩ hW => ?_⟩
  obtain ⟨z, hz, hz2, hz'⟩ := exists_crossNumber_eq (M := M) h
  have hsum : ∀ f : Fin M.card → ℤ, (∀ c ≠ c₀, f c = 0) → |∑ c, M.mult c * f c| = |f c₀| := by
    have h5 : |M.mult c₀| = 1 := by
      rw [Fintype.sum_eq_single c₀ fun c hc => by rw [(h4 c hc).1, mul_zero], abs_mul, h2,
        mul_one] at hX
      exact hX
    intro f hf
    rw [Fintype.sum_eq_single c₀ fun c hc => by rw [hf c hc, mul_zero], abs_mul, h5, one_mul]
  have hcross : |(count M W c₀ d 1 : ℤ) - count M W c₀ d (-1)| = |a| := by
    rw [← hW, natAbs_cross hd hm, hsum _ fun c hc => by rw [hz', hY, (h4 c hc).1]; ring]
    exact congrArg _ (crossNumber_eq _ _ _ _).symm
  have hboth : 0 < count M W c₀ d 1 ∧ 0 < count M W c₀ d (-1) ↔
      Passes 1 (line (M.word c₀)) (ray ![-a, b]) ∧
        Passes (-1) (line (M.word c₀)) (ray ![-a, b]) := by
    rw [← passes_and_passes_iff hδ hab.neg_left h]
    exact and_congr (signCount_pos_iff _ _ _ _ (Or.inl rfl))
      (signCount_pos_iff _ _ _ _ (Or.inr rfl))
  have hint : a ≠ 0 → M.intersection W = count M W c₀ d 1 + count M W c₀ d (-1) := fun ha => by
    have hex : ∀ c, M.excess W c d = 0 := fun c => excess_eq_zero (by rw [← sum_stepY, hY]) (by
      rw [hz2]
      rcases hδ with rfl | rfl <;> simp [hz.ne', ha])
    rw [intersection_eq hd hr', Fintype.sum_eq_single c₀ fun c hc => ?_, h1, one_mul, hex, add_zero]
    have : ∀ {σ : ℤ}, (σ = 1 ∨ σ = -1) → count M W c d σ = 0 := fun hσ =>
      Nat.eq_zero_of_not_pos fun h =>
        (hturn c hc).not_passes hσ ((signCount_pos_iff _ _ _ _ hσ).1 h)
    rw [hex, this (Or.inl rfl), this (Or.inr rfl), add_zero, add_zero, mul_zero]
  refine ⟨fun ha hb => ?_, ?_⟩
  · rw [hint ha.ne', ← not_lt, ← hneg a b ha hb hab, ← hboth]
    rw [abs_of_pos ha] at hcross
    rcases abs_cases ((count M W c₀ d 1 : ℤ) - count M W c₀ d (-1)) with h | h <;> omega
  · rintro ha rfl
    have h5 := hpos (-a) (by omega)
    rw [← hboth] at h5
    rw [hint ha.ne]
    rw [abs_of_neg ha] at hcross
    refine ⟨fun hr => ?_, fun hra => ?_⟩
    · rcases abs_cases ((count M W c₀ d 1 : ℤ) - count M W c₀ d (-1)) with h | h <;> omega
    · rcases Nat.eq_zero_or_pos r with hr | hr
      · rcases abs_cases ((count M W c₀ d 1 : ℤ) - count M W c₀ d (-1)) with h | h <;> omega
      · have h6 : r ≤ count M W c₀ d _ := le_signCount _ _ _ _ hρ hy (hr0.resolve_left hr.ne') h
          (by simpa using hδ) (by
            have : |δ| = 1 := by rcases hδ with rfl | rfl <;> rfl
            simpa [abs_mul, this, abs_of_neg ha] using hra)
        have h7 : (count M W c₀ d 1 : ℤ) - count M W c₀ d (-1) = _ :=
          (crossNumber_eq _ _ _ _).symm.trans (hz' c₀)
        have h8 := mul_neg_of_pos_of_neg hz ha
        rw [hY, mul_zero, zero_add] at h7
        rcases abs_cases ((count M W c₀ d 1 : ℤ) - count M W c₀ d (-1)) with h | h <;>
        rcases hρ with hρ | hρ <;> rcases hδ with rfl | rfl <;> simp [hρ] at h6 h7 <;> omega

end SignedCurves

end FurtherProofs.GraphManifold
