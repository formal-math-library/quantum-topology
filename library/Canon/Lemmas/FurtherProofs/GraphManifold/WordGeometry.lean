/-
Lines that pass over each other with one sign, and slopes of straight lines.
-/
import Canon.Lemmas.FurtherProofs.GraphManifold.LineFamilies
import Canon.Lemmas.FurtherProofs.GraphManifold.WordHull

/-!
# Passages and slopes

The slopes of the straight lines over which a graph passes with both signs, or not at all, are the
rational ones in the hull of the graph, and their closure is the hull.  A line that is not straight
passes over a graph that is not straight with one sign exactly if the closures of these sets of
slopes are disjoint.  This completes what has to be known about single lines.

## Main definitions

* `Words.PassesSlope`: passages over straight lines of a given slope.

## Main results

* `Words.coe_mem_mixedSlopes_iff`, `Words.mixedSlopes_subset`, `Words.coe_mem_closure`: the slopes
  of the straight lines that are passed both ways or not at all.
* `Words.disjoint_of_isOneWay`, `Words.exists_isOneWay_of_disjoint`: passages over a graph.
* `Words.isGeometry`: what is known about lines.
-/

open Filter Set Topology
open scoped OnePoint

namespace FurtherProofs.GraphManifold.Words

variable {a b : ℤ → ZMod 4} {d e v : Fin 2 → ℤ} {σ : ℤ} {c : ℤ → ℤ} {θ : ℝ}

/-- Passages of one line over another with one sign. -/
theorem isOneWay_singleton_iff {ε : ℤˣ} :
    IsOneWay ε {a} {b} ↔ Passes ε a b ∧ ¬ Passes (-ε) a b := by
  constructor
  · rintro ⟨h1, _, rfl, _, rfl, h2⟩
    exact ⟨h2, fun h3 => neg_units_ne_self ε (h1 _ rfl _ rfl (-ε) (by simpa using h3))⟩
  · rintro ⟨h1, h2⟩
    refine ⟨?_, a, rfl, b, rfl, h1⟩
    rintro _ rfl _ rfl σ hσ
    rcases Int.units_eq_one_or σ with rfl | rfl <;> rcases Int.units_eq_one_or ε with rfl | rfl <;>
      simp_all

/-- Lines that do not pass over each other with one sign pass both ways or not at all. -/
theorem forall_not_isOneWay_iff :
    (∀ ε, ¬ IsOneWay ε {a} {b}) ↔ (Passes 1 a b ↔ Passes (-1) a b) := by
  simp only [isOneWay_singleton_iff]
  constructor
  · intro h
    have h1 := h 1
    have h2 := h (-1)
    simp only [Units.val_one, Units.val_neg, neg_neg, not_and_not_right] at h1 h2
    exact ⟨h1, h2⟩
  · intro h ε
    rcases Int.units_eq_one_or ε with rfl | rfl <;> simp [h]

/-- Directions of rational slopes. -/
theorem exists_isCoprime (q : ℚ) :
    ∃ v : Fin 2 → ℤ, IsCoprime (v 0) (v 1) ∧ 0 < v 1 ∧ (v 0 / v 1 : ℝ) = q :=
  ⟨![q.num, q.den], Int.isCoprime_iff_gcd_eq_one.2 q.reduced, by simpa using q.pos, by
    rw [Rat.cast_def]
    simp⟩

/-- The line `a` passes with the sign `σ` over straight lines of slope `θ` that go to the right. -/
def PassesSlope (σ : ℤ) (a : ℤ → ZMod 4) (θ : ℝ) : Prop :=
  ∃ l j : ℤ, (l, j) ∈ shifts a ∧ σ * (θ * l) + 1 < σ * j

/-- Passages over straight lines that go to the right. -/
theorem passes_ray_iff_passesSlope (hw : IsWide a) (hr : IsReducedLine a)
    (hv : IsCoprime (v 0) (v 1)) (h : 0 < v 1) (hσ : σ = 1 ∨ σ = -1) :
    Passes σ a (ray v) ↔ PassesSlope σ a (v 0 / v 1) := by
  have h' : (0 : ℝ) < v 1 := by exact_mod_cast h
  rw [hw.passes_ray_iff hr hv hσ, abs_of_pos h]
  refine exists_congr fun l => exists_congr fun j => and_congr_right fun _ => ?_
  have e1 : (v 1 : ℝ) * (σ * (v 0 / v 1 * l) + 1) = σ * (v 0 * l) + v 1 := by
    field_simp
  have e2 := mul_lt_mul_iff_right₀ (b := (σ * (v 0 / v 1 * l) + 1 : ℝ)) (c := (σ * j : ℝ)) h'
  rw [← e2, e1, ← @Int.cast_lt ℝ]
  push_cast
  constructor <;> intro h <;> linarith

/-- The slopes of the straight lines that a line passes both ways or not at all. -/
theorem coe_mem_mixedSlopes_iff (hw : IsWide a) (hr : IsReducedLine a) :
    (θ : OnePoint ℝ) ∈ mixedSlopes ray {a} ↔
      (∃ q : ℚ, (q : ℝ) = θ) ∧ (PassesSlope 1 a θ ↔ PassesSlope (-1) a θ) := by
  have key : ∀ {v : Fin 2 → ℤ}, IsCoprime (v 0) (v 1) → 0 < v 1 → (v 0 / v 1 : ℝ) = θ →
      ((Passes 1 a (ray v) ↔ Passes (-1) a (ray v)) ↔
        (PassesSlope 1 a θ ↔ PassesSlope (-1) a θ)) := fun hv h1 h2 => by
    rw [passes_ray_iff_passesSlope hw hr hv h1 (Or.inl rfl),
      passes_ray_iff_passesSlope hw hr hv h1 (Or.inr rfl), h2]
  constructor
  · rintro ⟨v, hv, h, h'⟩
    rw [forall_not_isOneWay_iff] at h'
    rw [slope] at h
    split_ifs at h with h1
    · exact absurd h (OnePoint.infty_ne_coe θ)
    rw [OnePoint.coe_eq_coe] at h
    refine ⟨⟨v 0 / v 1, by rw [← h]; push_cast; rfl⟩, ?_⟩
    rcases lt_or_gt_of_ne h1 with h2 | h2
    · refine (key (v := -v) hv.neg_neg (by simpa using h2) ?_).1 ?_
      · rw [← h]
        simp [neg_div_neg_eq]
      rw [passes_ray_neg hv (Or.inl rfl), passes_ray_neg hv (Or.inr rfl), neg_neg]
      exact h'.symm
    · exact (key hv h2 h).1 h'
  · rintro ⟨⟨q, rfl⟩, h⟩
    obtain ⟨v, hv, h1, h2⟩ := exists_isCoprime q
    refine ⟨v, hv, ?_, forall_not_isOneWay_iff.2 ((key hv h1 h2).2 h)⟩
    rw [slope, if_neg h1.ne', h2]

/-- The slope of the class of a line is one of them. -/
theorem IsLine.coe_mem_mixedSlopes (ha : IsLine d a) (he : e 1 ≠ 0) (h : cross d e = 0) :
    ((e 0 / e 1 : ℝ) : OnePoint ℝ) ∈ mixedSlopes ray {a} := by
  obtain ⟨v, hv, h1, h2⟩ := exists_isCoprime (e 0 / e 1)
  refine ⟨v, hv, ?_, forall_not_isOneWay_iff.2
    (ha.passes_iff_of_eq_zero (isLine_ray (ne_zero_of_isCoprime hv)) ?_)⟩
  · rw [slope, if_neg h1.ne', h2]
    push_cast
    rfl
  · have h1' : (v 1 : ℝ) ≠ 0 := Int.cast_ne_zero.2 h1.ne'
    have he' : (e 1 : ℝ) ≠ 0 := Int.cast_ne_zero.2 he
    push_cast at h2
    rw [div_eq_div_iff h1' he'] at h2
    have h3 : v 0 * e 1 = e 0 * v 1 := by exact_mod_cast h2
    rw [cross] at h
    refine (mul_eq_zero.1 (?_ : (d 0 * v 1 - d 1 * v 0) * e 1 = 0)).resolve_right he
    linear_combination v 1 * h - d 1 * h3

/-- A line is straight if it does not pass over a graph with one of the signs and has a slope in its
hull. -/
theorem IsLine.exists_isStraight_of_mem_hull (ha : IsLine d a) (hw : IsWide a) (hd : d 1 ≠ 0)
    (hσ : σ = 1 ∨ σ = -1)
    (H : ∀ {l j : ℤ}, (l, j) ∈ shifts a → ∀ s, σ * j < σ * (c (s + l) - c s) + 2)
    (hμ : (d 0 / d 1 : ℝ) ∈ hull c) : ∃ v, IsStraight v a := by
  have hd' : (d 1 : ℝ) ≠ 0 := Int.cast_ne_zero.2 hd
  have hdd : (d 0 / d 1 : ℝ) * d 1 = d 0 := div_mul_cancel₀ _ hd'
  refine ha.exists_isStraight hw hd fun l j h => ?_
  obtain ⟨-, N, hN, hp, h0, h1⟩ := ha
  have key : ∀ {l j : ℤ}, (l, j) ∈ shifts a → σ * (j - d 0 / d 1 * l : ℝ) < 1 := fun {l j} h => by
    rcases eq_or_ne l 0 with rfl | hl
    · have h2 := add_period_mem_shifts hp hN h 1
      rw [h0, h1] at h2
      have h3 := lt_of_mem_hull hσ H hμ h2 (by simpa using hd)
      push_cast at h3 ⊢
      linear_combination h3 + σ * hdd
    · linear_combination lt_of_mem_hull hσ H hμ h hl
  obtain ⟨k, hk⟩ := sub_mem_shifts hp hN h
  have h2 := key (hk k le_rfl)
  rw [h0, h1] at h2
  push_cast at h2
  have h3 : |(j - d 0 / d 1 * l : ℝ)| < 1 := by
    have h4 : -(σ * (j - d 0 / d 1 * l : ℝ)) < 1 := by linear_combination h2 + σ * k * hdd
    have h5 := key h
    rw [abs_lt]
    rcases hσ with rfl | rfl <;> push_cast at h4 h5 <;> constructor <;> linarith
  have h4 := mul_lt_of_lt_one_right (abs_pos.2 hd') h3
  rw [← abs_mul, mul_sub, ← mul_assoc, mul_comm (d 1 : ℝ) (d 0 / d 1), hdd] at h4
  exact_mod_cast h4

section graph

variable (hc : IsGraph c b (lineX b) (lineY b)) (hb : IsLine e b) (hs : ∀ v, ¬ IsStraight v b)
  (hw : IsWide b)

include hc hb hs hw

/-- The straight lines that a graph does not pass with one sign have slopes in its hull. -/
theorem mixedSlopes_subset : mixedSlopes ray {b} ⊆ (↑) '' hull c := by
  intro x hx
  induction x using OnePoint.rec with
  | infty =>
    obtain ⟨v, hv, h, h'⟩ := hx
    have h1 : v 1 = 0 := by
      by_contra h1
      rw [slope, if_neg h1] at h
      exact OnePoint.coe_ne_infty _ h
    rw [forall_not_isOneWay_iff, hw.passes_ray_iff hb.1 hv (Or.inl rfl),
      hw.passes_ray_iff hb.1 hv (Or.inr rfl), h1, abs_zero] at h'
    have h2 := mul_mem_shifts hc hb one_pos
    have h3 : ∀ {l j : ℤ}, (l, j) ∈ shifts b → 0 < l := fun h => (hc.mem_shifts.1 h).1
    rw [h1, isCoprime_zero_right, Int.isUnit_iff] at hv
    exfalso
    rcases hv with hv | hv <;> rw [hv] at h'
    · obtain ⟨l, j, h4, h5⟩ := h'.2 ⟨_, _, h2, by linarith [h3 h2]⟩
      linarith [h3 h4]
    · obtain ⟨l, j, h4, h5⟩ := h'.1 ⟨_, _, h2, by linarith [h3 h2]⟩
      linarith [h3 h4]
  | coe θ =>
    refine mem_image_of_mem _ ?_
    obtain ⟨-, h⟩ := (coe_mem_mixedSlopes_iff hw hb.1).1 hx
    by_cases h1 : PassesSlope 1 b θ
    · obtain ⟨l', j', h2', h3'⟩ := h.1 h1
      obtain ⟨l, j, h2, h3⟩ := h1
      push_cast at h3 h3'
      exact (mem_hull_iff hc).2 ⟨⟨l, j, h2, by linarith⟩, l', j', h2', by linarith⟩
    · convert slope_mem_hull hc hb hs hw
      by_contra hne
      rcases lt_or_gt_of_ne hne with h2 | h2
      · obtain ⟨l, j, h3, h4⟩ := exists_shifts_of_lt hc hb h2
        exact h1 ⟨l, j, h3, by push_cast; linarith⟩
      · obtain ⟨l, j, h3, h4⟩ := exists_shifts_of_gt hc hb h2
        exact h1 (h.2 ⟨l, j, h3, by push_cast; linarith⟩)

omit hs in
/-- The hull of a graph and the slopes of straight lines. -/
theorem coe_mem_closure (hθ : θ ∈ hull c) : (θ : OnePoint ℝ) ∈ closure (mixedSlopes ray {b}) := by
  rcases eq_or_ne θ (e 0 / e 1) with rfl | hne
  · exact subset_closure (hb.coe_mem_mixedSlopes (class_pos hc hb).ne' (by rw [cross]; ring))
  have key : θ ∈ closure (Ioo (min θ (e 0 / e 1)) (max θ (e 0 / e 1)) ∩ range ((↑) : ℚ → ℝ)) := by
    refine closure_minimal (Rat.denseRange_cast.open_subset_closure_inter isOpen_Ioo)
      isClosed_closure ?_
    rw [closure_Ioo (min_lt_max.2 hne).ne]
    exact ⟨min_le_left _ _, le_max_left _ _⟩
  refine map_mem_closure OnePoint.continuous_coe key ?_
  rintro _ ⟨h, q, rfl⟩
  rw [mem_Ioo, min_lt_iff, lt_max_iff] at h
  obtain ⟨⟨l, j, h1, h2⟩, l', j', h1', h2'⟩ := exists_shifts_of_mem_hull hc hb hθ (θ := q) (by
    rcases h with ⟨h | h, h' | h'⟩
    · exact absurd h h'.not_gt
    · exact Or.inl ⟨h, h'⟩
    · exact Or.inr ⟨h, h'⟩
    · exact absurd h h'.not_gt)
  exact (coe_mem_mixedSlopes_iff hw hb.1).2 ⟨⟨q, rfl⟩, iff_of_true
    ⟨l, j, h1, by push_cast; linarith⟩ ⟨l', j', h1', by push_cast; linarith⟩⟩

/-- If a line passes over a graph with one sign, then no straight lines near each other pass over
both with both signs. -/
theorem disjoint_of_isOneWay (ha : IsLine d a) (haw : IsWide a) (ha' : ∀ v, ¬ IsStraight v a)
    {ε : ℤˣ} (h : IsOneWay ε {a} {b}) :
    Disjoint (closure (mixedSlopes ray {a})) (closure (mixedSlopes ray {b})) := by
  rw [disjoint_left]
  intro x hxa hxb
  have hc' := isCompact_hull hc hb hs hw
  obtain ⟨θ, hθ, rfl⟩ := closure_minimal (mixedSlopes_subset hc hb hs hw)
    (OnePoint.isClosed_image_coe.2 ⟨hc'.isClosed, hc'⟩) hxb
  -- no passages with the opposite sign
  have hσ : (-ε : ℤ) = 1 ∨ (-ε : ℤ) = -1 := Int.isUnit_eq_one_or (-ε).isUnit
  have H := (isOneWay_singleton_iff.1 h).2
  rw [hc.passes_iff_shifts hσ ha.1 haw] at H
  push Not at H
  have hd : d ≠ 0 := fun hd => forall_not_isOneWay_iff.2
    (ha.passes_iff_of_eq_zero hb (by simp [hd])) ε h
  obtain ⟨-, N, hN, hp, h0, h1⟩ := id ha
  have hne : d 1 = 0 ∨ (d 0 : ℝ) ≠ θ * d 1 := by
    refine or_iff_not_imp_left.2 fun hd1 hθ' => ?_
    obtain ⟨v, hv⟩ := ha.exists_isStraight_of_mem_hull (c := c) haw hd1 hσ (H _ _) (by
      rwa [hθ', mul_div_cancel_right₀ _ (Int.cast_ne_zero.2 hd1)])
    exact ha' v hv
  have ev := eventually_of_mem_hull hp hN hσ (H _ _) hθ (by rwa [h0, h1])
  have ev' : ∀ᶠ θ' : ℝ in 𝓝 θ, d 1 = 0 ∨ (d 0 : ℝ) ≠ θ' * d 1 := by
    rcases hne with hne | hne
    · exact Eventually.of_forall fun _ => Or.inl hne
    · have hcont : Continuous fun θ' : ℝ => θ' * d 1 := by fun_prop
      exact (hcont.continuousAt.eventually_ne hne.symm).mono fun _ h => Or.inr h.symm
  rw [mem_closure_iff_frequently, OnePoint.nhds_coe_eq, frequently_map] at hxa
  obtain ⟨θ', h2, h3, h4⟩ := (hxa.and_eventually (ev.and ev')).exists
  obtain ⟨⟨q, rfl⟩, h5⟩ := (coe_mem_mixedSlopes_iff haw ha.1).1 h2
  -- no passages at all
  have h6 : ∀ τ : ℤˣ, ¬ PassesSlope τ a q := by
    have h6 : ¬ PassesSlope (-ε) a q := fun ⟨l, j, h, h'⟩ => (h3 l j h).not_gt h'
    intro τ
    rcases Int.units_eq_one_or τ with rfl | rfl <;>
      rcases Int.units_eq_one_or ε with rfl | rfl <;> simp_all
  obtain ⟨v, hv, hv1, hvq⟩ := exists_isCoprime q
  have h8 : cross d v = 0 := by
    by_contra h8
    obtain ⟨τ, hτ⟩ := exists_units_pos h8
    have hτ' := Int.isUnit_eq_one_or τ.isUnit
    refine h6 τ (hvq ▸ (passes_ray_iff_passesSlope haw ha.1 hv hv1 hτ').1
      (ha.passes_of_pos (isLine_ray (ne_zero_of_isCoprime hv)) hτ' hτ))
  have h9 : d 0 * v 1 = d 1 * v 0 := sub_eq_zero.1 h8
  rcases h4 with h4 | h4
  · rw [h4, zero_mul] at h9
    refine hd ?_
    ext i
    fin_cases i
    exacts [(mul_eq_zero.1 h9).resolve_right hv1.ne', h4]
  · refine h4 ?_
    rw [← hvq, div_mul_eq_mul_div, eq_div_iff (by exact_mod_cast hv1.ne'), mul_comm (v 0 : ℝ)]
    exact_mod_cast h9

/-- If no straight lines near each other pass over a line and a graph with both signs, then the line
passes over the graph with one sign. -/
theorem exists_isOneWay_of_disjoint (ha : IsLine d a) (haw : IsWide a)
    (h : Disjoint (closure (mixedSlopes ray {a})) (closure (mixedSlopes ray {b}))) :
    ∃ ε, IsOneWay ε {a} {b} := by
  have he := class_pos hc hb
  have he' : (0 : ℝ) < e 1 := by exact_mod_cast he
  have hde : cross d e ≠ 0 := fun hde => disjoint_left.1 h
    (subset_closure (ha.coe_mem_mixedSlopes he.ne' hde))
    (subset_closure (hb.coe_mem_mixedSlopes he.ne' (by rw [cross]; ring)))
  obtain ⟨ε, hε⟩ := exists_units_pos hde
  refine ⟨ε, isOneWay_singleton_iff.2
    ⟨ha.passes_of_pos hb (Int.isUnit_eq_one_or ε.isUnit) hε, fun hp => ?_⟩⟩
  have hσ : (-ε : ℤ) = 1 ∨ (-ε : ℤ) = -1 := Int.isUnit_eq_one_or (-ε).isUnit
  obtain ⟨l, j, h1, s, h2⟩ := (hc.passes_iff_shifts hσ ha.1 haw).1 hp
  obtain ⟨θ₀, hθ₀, hcl⟩ := exists_mem_hull hc hb hs hw hσ h2
  have h3 := disjoint_right.1 h (coe_mem_closure hc hb hw hθ₀)
  have h4 : (0 : ℝ) ≤ -ε * (d 0 - θ₀ * d 1) := by
    by_contra h4
    have hcont : Continuous fun θ : ℝ => -ε * (d 0 - θ * d 1) := by fun_prop
    have ev := hcont.continuousAt.eventually (gt_mem_nhds (not_le.1 h4))
    have ev' : ∀ᶠ θ : ℝ in 𝓝 θ₀, (θ : OnePoint ℝ) ∉ mixedSlopes ray {a} :=
      (OnePoint.continuous_coe.continuousAt.eventually
        (isClosed_closure.isOpen_compl.mem_nhds h3)).mono fun _ h h' => h (subset_closure h')
    obtain ⟨U, hU, hU', hθU⟩ := eventually_nhds_iff.1 (ev.and ev')
    have hO : IsOpen {θ : ℝ | (-ε : ℤ) * (θ * l) + 1 < (-ε : ℤ) * j} :=
      isOpen_lt (by fun_prop) continuous_const
    obtain ⟨q, hq, hq'⟩ := Rat.denseRange_cast.exists_mem_open (hU'.inter hO)
      (mem_closure_iff.1 hcl U hU' hθU)
    obtain ⟨h5, h6⟩ := hU _ hq
    -- passages with both signs
    have h7 : PassesSlope (-ε) a q := ⟨l, j, h1, hq'⟩
    have h8 : PassesSlope ε a q := by
      obtain ⟨v, hv, hv1, hvq⟩ := exists_isCoprime q
      refine hvq ▸ (passes_ray_iff_passesSlope haw ha.1 hv hv1 (Int.isUnit_eq_one_or ε.isUnit)).1
        (ha.passes_of_pos (isLine_ray (ne_zero_of_isCoprime hv))
          (Int.isUnit_eq_one_or ε.isUnit) ?_)
      have hv1' : (0 : ℝ) < v 1 := by exact_mod_cast hv1
      have hvq' : (v 0 : ℝ) = q * v 1 := by rw [← hvq, div_mul_cancel₀ _ hv1'.ne']
      have h9 : (0 : ℝ) < ε * (d 0 * v 1 - d 1 * v 0) := by
        rw [hvq']
        linear_combination mul_pos_of_neg_of_neg h5 (neg_lt_zero.2 hv1')
      exact_mod_cast h9
    refine h6 ((coe_mem_mixedSlopes_iff haw ha.1).2 ⟨⟨q, rfl⟩, ?_⟩)
    rcases Int.units_eq_one_or ε with rfl | rfl
    · exact iff_of_true h8 h7
    · exact iff_of_true (by simpa using h7) h8
  have h5 : (0 : ℝ) < ε * (d 0 - e 0 / e 1 * d 1) := by
    have h6 : (0 : ℝ) < ε * (d 0 * e 1 - d 1 * e 0) := by exact_mod_cast hε
    have h7 : (ε * (d 0 - e 0 / e 1 * d 1) : ℝ) = ε * (d 0 * e 1 - d 1 * e 0) / e 1 := by
      field_simp
    rw [h7]
    exact div_pos h6 he'
  have hd1 : d 1 ≠ 0 := by
    intro hd1
    rw [hd1] at h4 h5
    simp at h4 h5
    linarith
  have hd1' : (d 1 : ℝ) ≠ 0 := Int.cast_ne_zero.2 hd1
  have hd0 : (d 0 / d 1 : ℝ) * d 1 = d 0 := div_mul_cancel₀ _ hd1'
  refine disjoint_left.1 h (subset_closure (ha.coe_mem_mixedSlopes hd1 (by rw [cross]; ring)))
    (coe_mem_closure hc hb hw ?_)
  have h0 := slope_mem_hull hc hb hs hw
  have h4' : (0 : ℝ) ≤ ε * d 1 * (θ₀ - d 0 / d 1) := by linear_combination h4 + ε * hd0
  have h5' : (0 : ℝ) < ε * d 1 * (d 0 / d 1 - e 0 / e 1) := by linear_combination h5 - ε * hd0
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos h5' with ⟨h6, h7⟩ | ⟨h6, h7⟩
  · exact mem_hull_of_le hc h0 hθ₀ (sub_pos.1 h7).le
      (sub_nonneg.1 (nonneg_of_mul_nonneg_right h4' h6))
  · exact mem_hull_of_le hc hθ₀ h0 (sub_nonpos.1 (nonpos_of_mul_nonneg_right h4' h6))
      (sub_neg.1 h7).le

/-- Lines of class zero that do not turn round a corner pass over graphs. -/
theorem exists_passes_of_zero (ha : IsLine 0 a) (h : ¬ IsTurning a) : ∃ σ : ℤˣ, Passes σ a b := by
  by_contra hno
  push Not at hno
  have haw := ha.isWide_of_zero
  have H1 := hno 1
  have H2 := hno (-1)
  rw [hc.passes_iff_shifts (Int.isUnit_eq_one_or (Units.isUnit _)) ha.1 haw] at H1 H2
  push Not at H1 H2
  simp only [Units.val_one, Units.val_neg] at H1 H2
  have h0 : ∀ j, (0, j) ∈ shifts a → |j| ≤ 1 := fun j hj => by
    have h1 := H1 _ _ hj 0
    have h2 := H2 _ _ hj 0
    simp only [add_zero, sub_self] at h1 h2
    rw [abs_le]
    omega
  obtain ⟨-, N, hN, hp, hY, hX⟩ := id ha
  by_cases hl : ∃ l j, (l, j) ∈ shifts a ∧ l ≠ 0
  · obtain ⟨l, j, hlj, hl⟩ := hl
    obtain ⟨ε, hε⟩ := exists_units_pos hl
    obtain ⟨F, -, hF⟩ := exists_finset_shifts hp hN
    obtain ⟨B, hB⟩ := (F.image fun v => (ε : ℤ) * v.1).exists_le
    obtain ⟨l, j, h1, h2, h3⟩ := haw.exists_pair ha.1 (Int.isUnit_eq_one_or ε.isUnit) (B := B)
      (fun l j hlj => by
        obtain ⟨v, hv, k, rfl, -⟩ := hF l j hlj
        rw [hX]
        simpa using hB _ (Finset.mem_image_of_mem _ hv)) ⟨l, j, hlj, hε⟩ h0
    have hl : l ≠ 0 := by
      rintro rfl
      simp at h1
    have hμ := slope_mem_hull hc hb hs hw
    have h4 := lt_of_mem_hull (Or.inl rfl) (H1 _ _) hμ h3 hl
    have h5 := lt_of_mem_hull (Or.inr rfl) (H2 _ _) hμ h2 hl
    push_cast at h4 h5
    linarith
  · push Not at hl
    exact h (isTurning_of_shifts ha.1 haw fun l j hlj => by
      obtain rfl := hl l j hlj
      exact ⟨rfl, h0 j hlj⟩)

end graph

/-- Lines that never go to the left. -/
theorem IsLine.ne_zero_and_not_isTurning (hb : IsLine e b) (h1 : ∀ n, b n ≠ 1) :
    e ≠ 0 ∧ ¬ IsTurning b := by
  constructor
  · rintro rfl
    obtain ⟨c, hc⟩ := exists_isGraph hb.1 hb.isWide_of_zero h1
    exact lt_irrefl _ (class_pos hc hb)
  · have key : ∀ x : ZMod 4, ¬ (x ≠ 1 ∧ x + 1 ≠ 1 ∧ x + 1 + 1 ≠ 1 ∧ x + 1 + 1 + 1 ≠ 1) ∧
        ¬ (x ≠ 1 ∧ x - 1 ≠ 1 ∧ x - 1 - 1 ≠ 1 ∧ x - 1 - 1 - 1 ≠ 1) := by decide
    rintro (h | h)
    · exact (key (b 0)).1 ⟨h1 _, h 0 ▸ h1 _, h 0 ▸ h (0 + 1) ▸ h1 _,
        h 0 ▸ h (0 + 1) ▸ h (0 + 1 + 1) ▸ h1 _⟩
    · exact (key (b 0)).2 ⟨h1 _, h 0 ▸ h1 _, h 0 ▸ h (0 + 1) ▸ h1 _,
        h 0 ▸ h (0 + 1) ▸ h (0 + 1 + 1) ▸ h1 _⟩

/-- **What is known about lines.** -/
theorem isGeometry : IsGeometry ray IsLine IsStraight IsTurning fun b => ∀ n, b n ≠ 1 where
  passes_of_cross_pos ha hb σ h := ha.passes_of_pos hb (Int.isUnit_eq_one_or σ.isUnit) h
  passes_iff_of_cross_eq_zero ha hb h := ha.passes_iff_of_eq_zero hb h
  passes_symm {a b σ} := passes_symm (Int.isUnit_eq_one_or σ.isUnit)
  isStraight_ray hv := ⟨hv, 0, fun n => by rw [add_zero]⟩
  isLine_ray hv := isLine_ray (ne_zero_of_isCoprime hv)
  passes_ray_neg hv a σ := passes_ray_neg hv (Int.isUnit_eq_one_or σ.isUnit)
  cross_pos_of_passes_ray hv hw σ h :=
    pos_of_passes_ray hv hw (Int.isUnit_eq_one_or σ.isUnit) h
  isCoprime_of_isStraight h := h.1
  isLine_of_isStraight h d ha := h.exists_eq_smul ha
  passes_iff_of_isStraight h b σ := h.passes_iff
  not_passes_of_isTurning h σ := h.not_passes (Int.isUnit_eq_one_or σ.isUnit)
  not_passes_ray ha hv hw hx k m n hk hm hn h σ h1 h2 :=
    ha.not_passes_ray hv hw hx hk hm hn h (Int.isUnit_eq_one_or σ.isUnit) h1 h2
  exists_passes_ray ha h v w hv hw hvw := by
    obtain ⟨σ, rfl | rfl, h⟩ := ha.exists_passes_ray h hv hw hvw
    exacts [⟨1, h⟩, ⟨-1, h⟩]
  exists_passes ha h e hb hb' hb'' := by
    have hw : IsWide _ := hb.isWide_or.resolve_right fun ⟨v, _, hv⟩ => hb'' v hv
    obtain ⟨c, hc⟩ := exists_isGraph hb.1 hw hb'
    exact exists_passes_of_zero hc hb hb'' hw ha h
  isGood hb hb' := hb.ne_zero_and_not_isTurning hb'
  exists_isOneWay_iff ha ha' ha'' hb hb' hb'' := by
    have haw : IsWide _ := ha.isWide_or.resolve_right fun ⟨v, _, hv⟩ => ha' v hv
    have hw : IsWide _ := hb.isWide_or.resolve_right fun ⟨v, _, hv⟩ => hb'' v hv
    obtain ⟨c, hc⟩ := exists_isGraph hb.1 hw hb'
    exact ⟨fun ⟨ε, h⟩ => disjoint_of_isOneWay hc hb hb'' hw ha haw ha' h,
      exists_isOneWay_of_disjoint hc hb hb'' hw ha haw⟩

end FurtherProofs.GraphManifold.Words
