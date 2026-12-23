/-
The strip along which a curve with an opening gap is changed.
-/
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.Saddle.Opening

/-!
# The strip of a curve with an opening gap

The flat surface of a curve with an opening gap is the product of the curve with the times until
`1 / 2`, a strip between the two arcs at that time, and the product of what the strip leaves of the
curve, with the other two sides of the strip, with the later times.

## Main definitions

* `Opening.strip`: the strip, as an embedded square.
* `stripTrace J b`: the surface that a strip `b` makes out of a set `J`.
* `Opening.top`: what is left of the homeomorphism in the end.

## Main results

* `Opening.flatten_image`: the surface becomes flat.
* `Opening.top_symm_strip`: where the strip comes from, if one sees it from the end.
-/

noncomputable section

open Set Topology

namespace FurtherProofs.HaydenSundberg

/-- The product of the set `J` with the times until `1 / 2`, at the time `1 / 2` the strip `b`, and
afterwards what is left of `J` with the two other sides of the strip. -/
def stripTrace {V : Type*} (J : Set V) (b : ℝ × ℝ → V) : Set (V × ℝ) :=
  {w | w.2 ≤ 1 / 2 ∧ w.1 ∈ J ∨ w.2 = 1 / 2 ∧ w.1 ∈ b '' Icc (-1) 1 ×ˢ Icc (-1) 1 ∨
    1 / 2 ≤ w.2 ∧ w.1 ∈ J \ b '' Icc (-1) 1 ×ˢ Icc (-1) 1 ∪ b '' Icc (-1) 1 ×ˢ {-1, 1}}

namespace Opening

variable (O : Opening) (h₀ : ℝ)

/-- Half of the length of the strip over the first coordinate `u`. -/
def reach (u : ℝ) : ℝ :=
  (O.q₂ O.τ - O.q₁ O.τ) / 2 + O.c * (O.t₁ - O.τ + O.τ / 2 * |u|)

/-- The second coordinate in the strip. -/
def along (w : ℝ × ℝ) : ℝ := (O.q₁ O.τ + O.q₂ O.τ) / 2 + w.2 * O.reach w.1

/-- The strip between the arcs of the first curve, as a square. -/
def strip (w : ℝ × ℝ) : (ℝ × ℝ) × ℝ := ((w.1 * O.α (O.along w) 0, O.along w), h₀)

theorem reach_pos (u : ℝ) : 0 < O.reach u := by
  have h1 := O.le O.τ
  have h2 := mul_pos O.c_pos (sub_pos.2 O.τ_lt)
  have h3 := mul_nonneg O.c_pos.le (mul_nonneg (half_pos O.τ_pos).le (abs_nonneg u))
  unfold reach
  linarith

theorem continuous_strip : Continuous (O.strip h₀) := by
  have h1 : Continuous O.along := by
    unfold along reach
    fun_prop
  exact ((continuous_fst.mul (O.continuous_α.comp (h1.prodMk continuous_const))).prodMk h1).prodMk
    continuous_const

theorem strip_injective : Function.Injective (O.strip h₀) := by
  intro w w' h
  have h1 : O.along w = O.along w' := congrArg (fun x => x.1.2) h
  have h2 : w.1 * O.α (O.along w) 0 = w'.1 * O.α (O.along w') 0 := congrArg (fun x => x.1.1) h
  rw [h1] at h2
  have h3 := mul_right_cancel₀ (O.α_zero_pos _).ne' h2
  rw [along, along, h3] at h1
  exact Prod.ext h3 (mul_right_cancel₀ (O.reach_pos w'.1).ne' (by linarith))

/-- The level along the strip. -/
theorem level_strip (w : ℝ × ℝ) :
    (O.level (O.strip h₀ w).1.1 (O.strip h₀ w).1.2 ≤ O.t₁ ↔ |w.2| ≤ 1) ∧
    (O.level (O.strip h₀ w).1.1 (O.strip h₀ w).1.2 = O.t₁ ↔ |w.2| = 1) := by
  have h1 := O.reach_pos w.1
  have h2 := O.c_pos
  have h3 := O.α_zero_pos (O.along w)
  set s := O.c * (O.t₁ - O.τ + O.τ / 2 * |w.1|) with hs
  have h4 : 0 < s := mul_pos h2 (by nlinarith [O.τ_lt, O.τ_pos, abs_nonneg w.1])
  have h5 : O.level (O.strip h₀ w).1.1 (O.strip h₀ w).1.2 - O.t₁ =
      (O.dist (O.along w) - s) / O.c := by
    show O.level (w.1 * O.α (O.along w) 0) (O.along w) - O.t₁ = _
    rw [level, abs_mul, abs_of_pos h3, mul_div_cancel_right₀ _ h3.ne', hs]
    field_simp
    ring
  have h6 : O.dist (O.along w) - s = max (-s) ((|w.2| - 1) * O.reach w.1) := by
    have h7 : O.reach w.1 = (O.q₂ O.τ - O.q₁ O.τ) / 2 + s := rfl
    have h8 : max (O.q₁ O.τ - O.along w) (O.along w - O.q₂ O.τ) =
        (|w.2| - 1) * O.reach w.1 + s := by
      rw [along]
      rcases le_total 0 w.2 with h | h
      · rw [abs_of_nonneg h, max_eq_right (by nlinarith)]
        linear_combination h7
      · rw [abs_of_nonpos h, max_eq_left (by nlinarith)]
        linear_combination h7
    rw [dist, h8, ← max_sub_sub_right, zero_sub, add_sub_cancel_right]
  constructor
  · rw [← sub_nonpos, h5, div_le_iff₀ h2, zero_mul, h6, max_le_iff, and_iff_right (by linarith)]
    exact ⟨fun h => by nlinarith, fun h => by nlinarith⟩
  · rw [← sub_eq_zero, h5, div_eq_zero_iff, or_iff_left h2.ne', h6, ← sub_eq_zero (a := |w.2|)]
    constructor
    · intro h
      rcases max_cases (-s) ((|w.2| - 1) * O.reach w.1) with h' | h'
      · linarith
      · exact (mul_eq_zero.1 (h'.1.symm.trans h)).resolve_right h1.ne'
    · intro h
      rw [h, zero_mul, max_eq_right (by linarith)]

/-- The strip covers the places inside the first curve. -/
theorem exists_strip_eq {x : (ℝ × ℝ) × ℝ} (hx : x.2 = h₀) : ∃ w, O.strip h₀ w = x := by
  obtain ⟨⟨p, q⟩, z⟩ := x
  obtain rfl : z = h₀ := hx
  have h1 : O.along (p / O.α q 0, (q - (O.q₁ O.τ + O.q₂ O.τ) / 2) / O.reach (p / O.α q 0)) = q := by
    rw [along, div_mul_cancel₀ _ (O.reach_pos _).ne']
    ring
  refine ⟨(p / O.α q 0, (q - (O.q₁ O.τ + O.q₂ O.τ) / 2) / O.reach (p / O.α q 0)), ?_⟩
  rw [strip, h1, div_mul_cancel₀ _ (O.α_zero_pos q).ne']

/-- Where the strip is inside the first curve. -/
theorem abs_strip (w : ℝ × ℝ) :
    (|(O.strip h₀ w).1.1| ≤ O.α (O.strip h₀ w).1.2 0 ↔ |w.1| ≤ 1) ∧
    (|(O.strip h₀ w).1.1| = O.α (O.strip h₀ w).1.2 0 ↔ |w.1| = 1) := by
  have h1 := O.α_zero_pos (O.along w)
  have h2 : |(O.strip h₀ w).1.1| = |w.1| * O.α (O.strip h₀ w).1.2 0 := by
    show |w.1 * O.α (O.along w) 0| = |w.1| * O.α (O.along w) 0
    rw [abs_mul, abs_of_pos h1]
  rw [h2]
  exact ⟨mul_le_iff_le_one_left h1, mul_eq_right₀ h1.ne'⟩

/-- The places of the strip. -/
theorem mem_strip_iff {x : (ℝ × ℝ) × ℝ} : x ∈ O.strip h₀ '' Icc (-1) 1 ×ˢ Icc (-1) 1 ↔
    x.2 = h₀ ∧ |x.1.1| ≤ O.α x.1.2 0 ∧ O.level x.1.1 x.1.2 ≤ O.t₁ := by
  constructor
  · rintro ⟨w, ⟨h1, h2⟩, rfl⟩
    exact ⟨rfl, (O.abs_strip h₀ w).1.2 (abs_le.2 h1), (O.level_strip h₀ w).1.2 (abs_le.2 h2)⟩
  · rintro ⟨h, h1, h2⟩
    obtain ⟨w, rfl⟩ := O.exists_strip_eq h₀ h
    exact ⟨w, ⟨abs_le.1 ((O.abs_strip h₀ w).1.1 h1), abs_le.1 ((O.level_strip h₀ w).1.1 h2)⟩, rfl⟩

/-- The places of the two ends of the strip that are not on the curve. -/
theorem mem_strip_ends_iff {x : (ℝ × ℝ) × ℝ} : x ∈ O.strip h₀ '' Icc (-1) 1 ×ˢ {-1, 1} ↔
    x.2 = h₀ ∧ |x.1.1| ≤ O.α x.1.2 0 ∧ O.level x.1.1 x.1.2 = O.t₁ := by
  have h0 : ∀ v : ℝ, v ∈ ({-1, 1} : Set ℝ) ↔ |v| = 1 := fun v => by
    rw [abs_eq zero_le_one, or_comm, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨w, ⟨h1, h2⟩, rfl⟩
    exact ⟨rfl, (O.abs_strip h₀ w).1.2 (abs_le.2 h1), (O.level_strip h₀ w).2.2 ((h0 _).1 h2)⟩
  · rintro ⟨h, h1, h2⟩
    obtain ⟨w, rfl⟩ := O.exists_strip_eq h₀ h
    exact ⟨w, ⟨abs_le.1 ((O.abs_strip h₀ w).1.1 h1), (h0 _).2 ((O.level_strip h₀ w).2.1 h2)⟩, rfl⟩

/-- The strip lies over the square. -/
theorem strip_mem_inside {x : (ℝ × ℝ) × ℝ} (hx : x ∈ O.strip h₀ '' Icc (-1) 1 ×ˢ Icc (-1) 1)
    (t : ℝ) : (x, t) ∈ inside := by
  obtain ⟨-, h1, h2⟩ := (O.mem_strip_iff h₀).1 hx
  refine ⟨h1.trans ((O.α_le _ _).trans O.m_lt.le), ?_⟩
  have h3 : |x.1.1| / O.α x.1.2 0 ≤ 1 := div_le_one_of_le₀ h1 (O.α_nonneg _ _)
  have h4 : O.dist x.1.2 / O.c < 1 := by
    have := O.τ_pos
    have := O.t₁_lt
    rw [level] at h2
    nlinarith
  obtain ⟨h5, h6⟩ := (O.dist_lt_iff O.c_pos).1 ((div_lt_one O.c_pos).1 h4)
  have h7 : O.c ≤ 1 - O.q₂ O.τ := min_le_left _ _
  have h8 : O.c ≤ 1 + O.q₁ O.τ := min_le_right _ _
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The surface begins with the first curve. -/
theorem mem_surface_zero {x : (ℝ × ℝ) × ℝ} :
    (x, 0) ∈ O.surface h₀ ↔ x.2 = h₀ ∧ |x.1.1| = O.α x.1.2 0 := by
  have h : O.clock 0 = 0 := max_eq_left (min_le_left _ _)
  show x.2 = h₀ ∧ |x.1.1| = O.α x.1.2 (O.clock 0) ∧ ¬ (O.τ < O.clock 0 ∧ _) ↔ _
  rw [h]
  simp [O.τ_pos.not_gt]

/-- The surface of a saddle with the given curve becomes flat. -/
theorem flatten_image {A : Set ((ℝ × ℝ) × ℝ)} {C : Set Place}
    (hout : ∀ w, w ∉ inside → (w ∈ C ↔ w.1 ∈ A)) (hin : ∀ w ∈ inside, w ∈ C ↔ w ∈ O.surface h₀)
    (hA : ∀ x, (x, 0) ∈ C ↔ x ∈ A) : O.flatten h₀ '' C = stripTrace A (O.strip h₀) := by
  ext w
  obtain ⟨w, rfl⟩ := (O.flatten h₀).surjective w
  rw [(O.flatten h₀).injective.mem_set_image]
  by_cases hw : w ∈ inside
  · rw [hin w hw, O.flatten_mem_iff h₀ hw]
    have hw' := (O.flatten_mem_inside h₀ w).2 hw
    generalize O.flatten h₀ w = w' at *
    obtain ⟨x, t⟩ := w'
    have h1 : x ∈ A ↔ x.2 = h₀ ∧ |x.1.1| = O.α x.1.2 0 := by
      rw [← hA, hin (x, 0) hw', mem_surface_zero]
    show _ ↔ t ≤ 1 / 2 ∧ x ∈ A ∨ t = 1 / 2 ∧ x ∈ O.strip h₀ '' Icc (-1) 1 ×ˢ Icc (-1) 1 ∨
      1 / 2 ≤ t ∧ (x ∈ A ∧ x ∉ O.strip h₀ '' Icc (-1) 1 ×ˢ Icc (-1) 1 ∨
        x ∈ O.strip h₀ '' Icc (-1) 1 ×ˢ {-1, 1})
    rw [h1, O.mem_strip_iff, O.mem_strip_ends_iff]
    show x.2 = h₀ ∧ _ ↔ _
    grind
  · have h1 := O.flatten_outside h₀ hw
    rw [hout w hw, ← h1]
    have hw' := mt (O.flatten_mem_inside h₀ w).1 hw
    generalize O.flatten h₀ w = w' at *
    obtain ⟨x, t⟩ := w'
    have h2 : x ∉ O.strip h₀ '' Icc (-1) 1 ×ˢ Icc (-1) 1 := fun h => hw' (O.strip_mem_inside h₀ h t)
    have h3 : x ∉ O.strip h₀ '' Icc (-1) 1 ×ˢ {-1, 1} := fun h => h2 (image_mono
      (Set.prod_mono le_rfl (by rintro _ (rfl | rfl) <;> norm_num)) h)
    show _ ↔ t ≤ 1 / 2 ∧ x ∈ A ∨ t = 1 / 2 ∧ x ∈ O.strip h₀ '' Icc (-1) 1 ×ˢ Icc (-1) 1 ∨
      1 / 2 ≤ t ∧ (x ∈ A ∧ x ∉ O.strip h₀ '' Icc (-1) 1 ×ˢ Icc (-1) 1 ∨
        x ∈ O.strip h₀ '' Icc (-1) 1 ×ˢ {-1, 1})
    have := le_total t (1 / 2)
    tauto

/-- Only the time one becomes the time one. -/
theorem flatten_snd_eq_one {w : Place} (h : (O.flatten h₀ w).2 = 1) : w.2 = 1 := by
  have h1 : (O.timeFamily h₀).homeomorph (O.moveSnd h₀ (O.moveFst h₀ w)) =
      (O.timeFamily h₀).homeomorph ((O.moveSnd h₀ (O.moveFst h₀ w)).1, 1) := by
    rw [O.time_of_eq h₀ (w := ((O.moveSnd h₀ (O.moveFst h₀ w)).1, 1)) (.inr (.inl le_rfl))]
    exact Prod.ext rfl h
  exact congrArg Prod.snd ((O.timeFamily h₀).homeomorph.injective h1)

/-- The homeomorphism of the places that is left at the end. -/
def top : (ℝ × ℝ) × ℝ ≃ₜ (ℝ × ℝ) × ℝ where
  toFun x := (O.flatten h₀ (x, 1)).1
  invFun x := ((O.flatten h₀).symm (x, 1)).1
  left_inv x := by
    dsimp only
    rw [← O.flatten_late h₀ le_rfl, Homeomorph.symm_apply_apply]
  right_inv x := by
    have h1 : ((O.flatten h₀).symm (x, 1)).2 = 1 :=
      O.flatten_snd_eq_one h₀ (by rw [Homeomorph.apply_symm_apply])
    have h2 : (((O.flatten h₀).symm (x, 1)).1, (1 : ℝ)) = (O.flatten h₀).symm (x, 1) :=
      Prod.ext rfl h1.symm
    dsimp only
    rw [h2, Homeomorph.apply_symm_apply]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem flatten_top {t : ℝ} (ht : 1 ≤ t) (x : (ℝ × ℝ) × ℝ) :
    O.flatten h₀ (x, t) = (O.top h₀ x, t) := O.flatten_late h₀ ht x

/-- A place of the first curve that the new surface has met before is outside the new curve. -/
theorem curve_le_abs {p q t : ℝ} (h : O.level p q ≤ O.clock t) : O.curve q t ≤ |p| := by
  have hα := O.α_zero_pos q
  have hc := O.c_pos
  have hτ := O.τ_pos
  set r := |p| / O.α q 0 with hr
  have hpr : |p| = O.α q 0 * r := (mul_div_cancel₀ _ hα.ne').symm
  have h9 : 0 ≤ r := by positivity
  rw [curve, hpr]
  refine mul_le_mul_of_nonneg_left (max_le h9 ((min_le_right _ _).trans ?_)) hα.le
  rw [level, ← hr] at h
  rw [div_le_iff₀ (by positivity), grow]
  have h1 : O.dist q = O.dist q / O.c * O.c := (div_mul_cancel₀ _ hc.ne').symm
  rw [h1]
  nlinarith

/-- Where the strip comes from. -/
theorem top_symm_strip {w : ℝ × ℝ} (hw : w ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :
    ∃ p q : ℝ, (O.top h₀).symm (O.strip h₀ w) = ((p, q), h₀) ∧ |p| ≤ 1 ∧ |q| ≤ 1 ∧
      O.α q O.t₁ ≤ |p| ∧ (w.2 = 1 → O.q₂ O.t₁ ≤ q) ∧ (w.2 = -1 → q ≤ O.q₁ O.t₁) := by
  obtain ⟨⟨⟨p, q⟩, z⟩, hy⟩ : ∃ y, (O.top h₀).symm (O.strip h₀ w) = y := ⟨_, rfl⟩
  have h1 : O.flatten h₀ (((p, q), z), 1) = (O.strip h₀ w, 1) := by
    rw [O.flatten_top h₀ le_rfl, ← hy, Homeomorph.apply_symm_apply]
  have h2 : (((p, q), z), (1 : ℝ)) ∈ inside := (O.flatten_mem_inside h₀ _).1
    (h1 ▸ O.strip_mem_inside h₀ (mem_image_of_mem _ hw) 1)
  have h3 : O.moveSnd h₀ (O.moveFst h₀ (((p, q), z), 1)) = (O.strip h₀ w, 1) := by
    rw [← h1]
    exact (O.time_of_eq h₀ (.inr (.inl le_rfl))).symm
  have hz : z = h₀ := congrArg (fun w : Place => w.1.2) h3
  subst hz
  rw [O.moveFst_apply] at h3
  have hb := O.isBend_curve q 1
  set p' := bend (-1) 1 (-O.α q (O.clock 1)) (O.α q (O.clock 1)) (-O.curve (O.shift 1 q) 1)
    (O.curve (O.shift 1 q) 1) p with hp'
  have h4 : (O.strip z w).1.1 = p' := congrArg (fun w : Place => w.1.1.1) h3.symm
  obtain ⟨-, h5, h6⟩ := (O.mem_strip_iff z).1 (mem_image_of_mem _ hw)
  rw [O.moveSnd_apply z (h4 ▸ h5.trans (O.α_le _ _))] at h3
  have h7 : (O.strip z w).1.2 = O.shift 1 q := congrArg (fun w : Place => w.1.1.2) h3.symm
  have h8 : O.clock 1 = O.t₁ := by
    rw [clock, min_eq_right O.t₁_lt.le, max_eq_right (O.τ_pos.trans O.τ_lt).le]
  rw [h4, h7, ← h8] at h6
  have h9 := O.curve_le_abs h6
  have hg := O.isBend_gap 1
  have h10 : O.reach w.1 = (O.q₂ O.τ - O.q₁ O.τ) / 2 + max 0 (O.grow 1) +
      O.c * (O.τ / 2 * |w.1|) := by
    rw [max_eq_right ((O.grow_nonneg_iff 1).2 (h8 ▸ O.τ_lt.le)), reach, grow, h8]
    ring
  have h11 : 0 ≤ O.c * (O.τ / 2 * |w.1|) := mul_nonneg O.c_pos.le (mul_nonneg
    (half_pos O.τ_pos).le (abs_nonneg _))
  rw [← h8]
  refine ⟨p, q, hy, h2.1, h2.2, ?_, fun h => ?_, fun h => ?_⟩
  · rcases le_abs.1 h9 with h | h
    · exact le_abs.2 (.inl (hb.snd_le_iff.1 h))
    · exact le_abs.2 (.inr (le_neg.1 (hb.le_fst_iff.1 (le_neg.1 h))))
  · refine hg.snd_le_iff.1 (le_trans ?_ h7.le)
    show _ ≤ (O.q₁ O.τ + O.q₂ O.τ) / 2 + w.2 * O.reach w.1
    rw [h, h10]
    linarith
  · refine hg.le_fst_iff.1 (h7.symm.le.trans ?_)
    show (O.q₁ O.τ + O.q₂ O.τ) / 2 + w.2 * O.reach w.1 ≤ _
    rw [h, h10]
    linarith

end Opening

end FurtherProofs.HaydenSundberg

end
