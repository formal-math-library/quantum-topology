/-
A homeomorphism of the line that almost commutes with a given contraction.
-/
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Analysis.Normed.Ring.Basic

/-!
# A homeomorphism of the line that almost commutes with a given one

Let `g` be a bi-Lipschitz homeomorphism of the line whose only fixed point between `c` and `l`
is `c`.  There is a bi-Lipschitz homeomorphism `f`, supported between `c` and `l`, for which the
difference of `g ∘ f` and `f ∘ g` has one sign everywhere and is strict on an interval whose
translates under `g` fill the whole interval between `c` and `l`.

If `g` moves the points towards `c`, then `f` agrees with `g` near `c` and is slowed down to the
identity between `g (g l)` and `g l`.

## Main results

* `FurtherProofs.TautFoliation.exists_twist`: the homeomorphism `f`.
-/

open scoped NNReal
open Set Filter

namespace FurtherProofs.TautFoliation

/-- The weight: one up to `p`, zero from `r` on, linear in between. -/
private noncomputable def twistWeight (p r x : ℝ) : ℝ := max 0 (min 1 ((r - x) / (r - p)))

section Weight

variable {p r x y : ℝ}

private lemma twistWeight_nonneg : 0 ≤ twistWeight p r x := le_max_left _ _

private lemma twistWeight_le_one : twistWeight p r x ≤ 1 := max_le zero_le_one (min_le_left _ _)

private lemma twistWeight_eq_zero (hpr : p < r) (hx : r ≤ x) : twistWeight p r x = 0 :=
  max_eq_left ((min_le_right _ _).trans
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hx) (sub_pos.2 hpr).le))

private lemma twistWeight_eq_one (hpr : p < r) (hx : x ≤ p) : twistWeight p r x = 1 := by
  have h : 1 ≤ (r - x) / (r - p) := (one_le_div (sub_pos.2 hpr)).2 (by linarith)
  rw [twistWeight, min_eq_left h, max_eq_right zero_le_one]

private lemma twistWeight_lt_one (hpr : p < r) (hx : p < x) : twistWeight p r x < 1 :=
  max_lt one_pos ((min_le_right _ _).trans_lt ((div_lt_one (sub_pos.2 hpr)).2 (by linarith)))

private lemma twistWeight_pos (hpr : p < r) (hx : x < r) : 0 < twistWeight p r x :=
  (lt_min one_pos (div_pos (sub_pos.2 hx) (sub_pos.2 hpr))).trans_le (le_max_right _ _)

private lemma twistWeight_antitone (hpr : p < r) (hxy : x ≤ y) :
    twistWeight p r y ≤ twistWeight p r x :=
  max_le_max le_rfl (min_le_min le_rfl
    (div_le_div_of_nonneg_right (by linarith) (sub_pos.2 hpr).le))

private lemma twistWeight_sub_le (hpr : p < r) (hxy : x ≤ y) :
    twistWeight p r x - twistWeight p r y ≤ (y - x) / (r - p) := by
  have h0 : 0 ≤ (y - x) / (r - p) := div_nonneg (sub_nonneg.2 hxy) (sub_pos.2 hpr).le
  have h1 : (r - x) / (r - p) = (r - y) / (r - p) + (y - x) / (r - p) := by
    rw [← add_div]; ring_nf
  rw [sub_le_iff_le_add, twistWeight, h1]
  refine max_le (add_nonneg h0 twistWeight_nonneg) ?_
  rw [add_comm, ← sub_le_iff_le_add']
  refine le_trans ?_ (le_max_right _ _)
  refine le_min ?_ ?_
  · linarith [min_le_left 1 ((y - x) / (r - p) + (r - y) / (r - p))]
  · linarith [min_le_right 1 ((y - x) / (r - p) + (r - y) / (r - p))]

end Weight

section Core

variable {h : ℝ ≃o ℝ} {L : ℝ≥0} {c l : ℝ}

/-- The distance by which `h` moves a point to the left, extended by zero to the left of `c`. -/
private noncomputable def twistShift (h : ℝ → ℝ) (c x : ℝ) : ℝ := max x c - h (max x c)

/-- The twist: `h` near `c`, slowed down to the identity between `p` and `r`. -/
private noncomputable def twistMap (h : ℝ → ℝ) (c p r x : ℝ) : ℝ :=
  x - twistWeight p r x * twistShift h c x

private lemma twistShift_of_le (hc : h c = c) {x : ℝ} (hx : x ≤ c) : twistShift h c x = 0 := by
  rw [twistShift, max_eq_right hx, hc, sub_self]

private lemma twistShift_of_ge {x : ℝ} (hx : c ≤ x) : twistShift h c x = x - h x := by
  rw [twistShift, max_eq_left hx]

private lemma twistShift_nonneg (hc : h c = c) (hne : ∀ x ∈ Ioc c l, h x < x) {x : ℝ}
    (hx : x ≤ l) : 0 ≤ twistShift h c x := by
  rcases le_or_gt x c with hxc | hxc
  · exact (twistShift_of_le hc hxc).ge
  · rw [twistShift_of_ge hxc.le]
    exact (sub_pos.2 (hne x ⟨hxc, hx⟩)).le

private lemma twistShift_le (hc : h c = c) (hcl : c < l) {x : ℝ} (hx : x ≤ l) :
    twistShift h c x ≤ l - c := by
  have h1 : c ≤ h (max x c) := by simpa only [hc] using h.monotone (le_max_right x c)
  exact sub_le_sub (max_le hx hcl.le) h1

/-- The difference of two values of the twist, from below and from above. -/
private lemma twistMap_sub_bounds (hh : LipschitzWith L h) (hh' : LipschitzWith L h.symm)
    (hc : h c = c) (hcl : c < l) (hne : ∀ x ∈ Ioc c l, h x < x) {p r : ℝ} (hpr : p < r)
    (hrl : r ≤ l) {x y : ℝ} (hxy : x ≤ y) :
    y - x ≤ (L + 1) * (twistMap h c p r y - twistMap h c p r x) ∧
      twistMap h c p r y - twistMap h c p r x ≤ (1 + L + (l - c) / (r - p)) * (y - x) := by
  have hL : (0 : ℝ) ≤ L := L.coe_nonneg
  have hm : max x c ≤ max y c := max_le_max hxy le_rfl
  have he : h (max x c) ≤ h (max y c) := h.monotone hm
  have ht : max y c - max x c ≤ y - x := by
    rcases le_total x c with h1 | h1
    · rw [max_eq_right h1]
      rcases le_total y c with h2 | h2
      · rw [max_eq_right h2]; linarith
      · rw [max_eq_left h2]; linarith
    · rw [max_eq_left h1, max_eq_left (h1.trans hxy)]
  have h1 : h (max y c) - h (max x c) ≤ L * (max y c - max x c) := by
    have := hh.dist_le_mul (max y c) (max x c)
    rwa [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 he),
      abs_of_nonneg (sub_nonneg.2 hm)] at this
  have h2 : max y c - max x c ≤ L * (h (max y c) - h (max x c)) := by
    have := hh'.dist_le_mul (h (max y c)) (h (max x c))
    rwa [h.symm_apply_apply, h.symm_apply_apply, Real.dist_eq, Real.dist_eq,
      abs_of_nonneg (sub_nonneg.2 he), abs_of_nonneg (sub_nonneg.2 hm)] at this
  have hw : 0 ≤ (twistWeight p r x - twistWeight p r y) * twistShift h c x ∧
      (twistWeight p r x - twistWeight p r y) * twistShift h c x ≤
        (l - c) / (r - p) * (y - x) := by
    have h0 : 0 ≤ (l - c) / (r - p) * (y - x) :=
      mul_nonneg (div_nonneg (sub_pos.2 hcl).le (sub_pos.2 hpr).le) (sub_nonneg.2 hxy)
    rcases le_total x l with hx | hx
    · have h3 := twistShift_nonneg hc hne hx
      have h4 := sub_nonneg.2 (twistWeight_antitone hpr hxy)
      refine ⟨mul_nonneg h4 h3, ?_⟩
      calc _ ≤ (y - x) / (r - p) * (l - c) :=
            mul_le_mul (twistWeight_sub_le hpr hxy) (twistShift_le hc hcl hx) h3
              (div_nonneg (sub_nonneg.2 hxy) (sub_pos.2 hpr).le)
        _ = _ := by ring
    · rw [twistWeight_eq_zero hpr (hrl.trans hx),
        twistWeight_eq_zero hpr ((hrl.trans hx).trans hxy), sub_zero, zero_mul]
      exact ⟨le_rfl, h0⟩
  have hf : twistMap h c p r y - twistMap h c p r x = (y - x) -
      twistWeight p r y * ((max y c - max x c) - (h (max y c) - h (max x c))) +
        (twistWeight p r x - twistWeight p r y) * twistShift h c x := by
    simp only [twistMap, twistShift]
    ring
  have hw0 : 0 ≤ twistWeight p r y := twistWeight_nonneg
  have hw1 : twistWeight p r y ≤ 1 := twistWeight_le_one
  rw [hf]
  generalize (twistWeight p r x - twistWeight p r y) * twistShift h c x = q at hw ⊢
  generalize twistWeight p r y = w at hw0 hw1 ⊢
  have he0 := sub_nonneg.2 he
  generalize h (max y c) - h (max x c) = e at h1 h2 he0 ⊢
  have ht0 := sub_nonneg.2 hm
  generalize max y c - max x c = t at h1 h2 ht ht0 ⊢
  generalize (l - c) / (r - p) = k at hw ⊢
  generalize y - x = z at hw ht ⊢
  constructor
  · nlinarith [mul_nonneg hL hw.1, mul_le_mul_of_nonneg_left h2 hw0, mul_nonneg hw0 he0,
      mul_nonneg hL (sub_nonneg.2 ht), mul_nonneg hL (mul_nonneg (sub_nonneg.2 hw1) ht0)]
  · nlinarith [mul_nonneg hw0 ht0, mul_le_mul_of_nonneg_left h1 hw0,
      mul_nonneg hL (mul_nonneg (sub_nonneg.2 hw1) ht0), mul_nonneg hL (sub_nonneg.2 ht)]

/-- A contraction towards `c` between `c` and `l` has a twist. -/
private lemma exists_twist_core (hh : LipschitzWith L h) (hh' : LipschitzWith L h.symm)
    (hc : h c = c) (hcl : c < l) (hne : ∀ x ∈ Ioc c l, h x < x) :
    ∃ f : ℝ ≃o ℝ, ∃ L' : ℝ≥0, LipschitzWith L' f ∧ LipschitzWith L' f.symm ∧
      (∀ x ∉ Ioo c l, f x = x) ∧ (∀ x, f (h x) ≤ h (f x)) ∧
        ∀ x ∈ Ioo (h (h l)) l, f (h x) < h (f x) := by
  have hr : h l ∈ Ioc c l := ⟨by simpa only [hc] using h.strictMono hcl, (hne l ⟨hcl, le_rfl⟩).le⟩
  have hpr : h (h l) < h l := hne _ hr
  have hp : c < h (h l) := by simpa only [hc] using h.strictMono hr.1
  have hrl : h l < l := hne l ⟨hcl, le_rfl⟩
  have hb := fun {x y : ℝ} (hxy : x ≤ y) =>
    twistMap_sub_bounds hh hh' hc hcl hne hpr hrl.le hxy
  have hK : 0 ≤ 1 + (L : ℝ) + (l - c) / (h l - h (h l)) :=
    add_nonneg (add_nonneg zero_le_one L.coe_nonneg)
      (div_nonneg (sub_pos.2 hcl).le (sub_pos.2 hpr).le)
  have hmono : StrictMono (twistMap h c (h (h l)) (h l)) := fun x y hxy =>
    sub_pos.1 (pos_of_mul_pos_right ((sub_pos.2 hxy).trans_le (hb hxy.le).1)
      (add_nonneg L.coe_nonneg zero_le_one))
  have hzero : ∀ x, h l ≤ x → twistMap h c (h (h l)) (h l) x = x := fun x hx => by
    rw [twistMap, twistWeight_eq_zero hpr hx, zero_mul, sub_zero]
  have hzero' : ∀ x ≤ c, twistMap h c (h (h l)) (h l) x = x := fun x hx => by
    rw [twistMap, twistShift_of_le hc hx, mul_zero, sub_zero]
  have hlip : LipschitzWith ⟨_, hK⟩ (twistMap h c (h (h l)) (h l)) :=
    LipschitzWith.of_le_add_mul _ fun x y => by
      rcases le_total x y with hxy | hxy
      · exact (hmono.monotone hxy).trans (le_add_of_nonneg_right (mul_nonneg hK dist_nonneg))
      · rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hxy)]
        exact sub_le_iff_le_add'.1 (hb hxy).2
  have hsurj : Function.Surjective (twistMap h c (h (h l)) (h l)) :=
    hlip.continuous.surjective
      (tendsto_id.congr' ((eventually_ge_atTop (h l)).mono fun x hx => (hzero x hx).symm))
      (tendsto_id.congr' ((eventually_le_atBot c).mono fun x hx => (hzero' x hx).symm))
  have hpos : ∀ x, c < x → x ≤ l → 0 < x - h x := fun x hx hxl => sub_pos.2 (hne x ⟨hx, hxl⟩)
  have hnear : ∀ x, c ≤ x → x ≤ h l →
      twistMap h c (h (h l)) (h l) (h x) = h (h x) := fun x hx hxl => by
    rw [twistMap, twistWeight_eq_one hpr (h.monotone hxl), one_mul,
      twistShift_of_ge (by simpa only [hc] using h.monotone hx), sub_sub_cancel]
  have hfar : ∀ x ∈ Ioo c (h l), twistMap h c (h (h l)) (h l) x < x := fun x hx => by
    rw [twistMap, twistShift_of_ge hx.1.le]
    exact sub_lt_self _ (mul_pos (twistWeight_pos hpr hx.2) (hpos x hx.1 (hx.2.trans hrl).le))
  refine ⟨hmono.orderIsoOfSurjective _ hsurj, _, hlip.weaken (le_max_left _ (L + 1)),
    LipschitzWith.weaken (LipschitzWith.of_le_add_mul _ fun x y => ?_) (le_max_right _ _),
    fun x hx => ?_, fun x => ?_, fun x hx => ?_⟩
  · obtain ⟨a, rfl⟩ := hsurj x
    obtain ⟨b, rfl⟩ := hsurj y
    rw [hmono.orderIsoOfSurjective_symm_apply_self, hmono.orderIsoOfSurjective_symm_apply_self]
    rcases le_total a b with hab | hab
    · exact hab.trans (le_add_of_nonneg_right (mul_nonneg (L + 1).coe_nonneg dist_nonneg))
    · rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 (hmono.monotone hab))]
      exact sub_le_iff_le_add'.1 (hb hab).1
  · rcases le_or_gt x c with h1 | h1
    · exact hzero' x h1
    · exact hzero x (hrl.le.trans (not_lt.1 fun h2 => hx ⟨h1, h2⟩))
  · change twistMap h c (h (h l)) (h l) (h x) ≤ h (twistMap h c (h (h l)) (h l) x)
    rcases le_or_gt x c with h1 | h1
    · rw [hzero' x h1, hzero' (h x) (by simpa only [hc] using h.monotone h1)]
    rcases le_or_gt x (h l) with h2 | h2
    · rw [hnear x h1.le h2]
      refine h.monotone ?_
      rw [twistMap, twistShift_of_ge h1.le]
      nlinarith [hpos x h1 (h2.trans hrl.le), twistWeight_le_one (p := h (h l)) (r := h l) (x := x)]
    · rw [hzero x h2.le]
      rcases lt_or_ge (h x) (h l) with h3 | h3
      · exact (hfar (h x) ⟨by simpa only [hc] using h.strictMono h1, h3⟩).le
      · exact (hzero (h x) h3).le
  · change twistMap h c (h (h l)) (h l) (h x) < h (twistMap h c (h (h l)) (h l) x)
    have h1 := hp.trans hx.1
    rcases le_or_gt (h l) x with h2 | h2
    · rw [hzero x h2]
      exact hfar (h x) ⟨by simpa only [hc] using h.strictMono h1, h.strictMono hx.2⟩
    · rw [hnear x h1.le h2.le]
      refine h.strictMono ?_
      rw [twistMap, twistShift_of_ge h1.le]
      nlinarith [mul_pos (sub_pos.2 (twistWeight_lt_one hpr hx.1)) (hpos x h1 hx.2.le)]

/-- A set that `h` preserves and that contains an interval from `h (h l)` to `l` contains every
point between `c` and `l`. -/
private lemma Ioo_subset_of_invariant (hc : h c = c) (hcl : c < l) (hne : ∀ x ∈ Ioc c l, h x < x)
    {A : Set ℝ} (hA : Ioo (h (h l)) l ⊆ A) (hinv : ∀ x ∈ Ioo c l, (h x ∈ A ↔ x ∈ A)) :
    Ioo c l ⊆ A := by
  by_contra hcon
  have hr : h l ∈ Ioc c l := ⟨by simpa only [hc] using h.strictMono hcl, (hne l ⟨hcl, le_rfl⟩).le⟩
  have hB : (Ioo c l \ A).Nonempty := Set.sdiff_nonempty.2 hcon
  have hbdd : BddAbove (Ioo c l \ A) := ⟨l, fun x hx => hx.1.2.le⟩
  obtain ⟨x₀, hx₀⟩ := hB
  have hs : sSup (Ioo c l \ A) ∈ Ioc c l :=
    ⟨hx₀.1.1.trans_le (le_csSup hbdd hx₀), csSup_le ⟨x₀, hx₀⟩ fun x hx => hx.1.2.le⟩
  refine (hne _ hs).not_ge (csSup_le ⟨x₀, hx₀⟩ fun y hy => ?_)
  have h1 : y ≤ h (h l) := not_lt.1 fun h2 => hy.2 (hA ⟨h2, hy.1.2⟩)
  have h2 : h.symm y < l := h.symm_apply_lt.2 (h1.trans_lt (hne _ hr))
  have h3 : c < h.symm y := h.lt_symm_apply.2 (hc.trans_lt hy.1.1)
  have h4 : h.symm y ∈ Ioo c l \ A := ⟨⟨h3, h2⟩, fun h5 => hy.2 (by
    simpa only [h.apply_symm_apply] using (hinv _ ⟨h3, h2⟩).2 h5)⟩
  exact h.symm_apply_le.1 (le_csSup hbdd h4)

end Core

/-- The twist, when the fixed point is on the left. -/
private lemma exists_twist_of_lt {g : ℝ ≃o ℝ} {L : ℝ≥0} (hg : LipschitzWith L g)
    (hg' : LipschitzWith L g.symm) {c l : ℝ} (hc : g c = c) (hcl : c < l)
    (hne : ∀ x ∈ Icc c l, g x = x → x = c) :
    ∃ f : ℝ ≃o ℝ, ∃ L' : ℝ≥0, LipschitzWith L' f ∧ LipschitzWith L' f.symm ∧
      (∀ x ∉ Ioo c l, f x = x) ∧ ∃ σ : ℝ, (∀ x, 0 ≤ σ * (g (f x) - f (g x))) ∧
      ∃ a b, Ioo a b ⊆ Ioo c l ∧ (∀ x ∈ Ioo a b, 0 < σ * (g (f (g.symm x)) - f x)) ∧
        ∀ A : Set ℝ, Ioo a b ⊆ A → (∀ x ∈ Ioo c l, g x ∈ Ioo c l → (g x ∈ A ↔ x ∈ A)) →
          Ioo c l ⊆ A := by
  have hcont : Continuous fun x => g x - x := hg.continuous.sub continuous_id
  have hgl : g l ≠ l := fun h => hcl.ne' (hne l ⟨hcl.le, le_rfl⟩ h)
  have hzero : ∀ x ∈ Ioc c l, (0 : ℝ) ∉ (fun x => g x - x) '' Icc x l := by
    rintro x hx ⟨y, hy, hy0⟩
    exact (hx.1.trans_le hy.1).ne' (hne y ⟨hx.1.le.trans hy.1, hy.2⟩ (sub_eq_zero.1 hy0))
  rcases lt_or_gt_of_ne hgl with hl | hl
  · have hlt : ∀ x ∈ Ioc c l, g x < x := fun x hx => not_le.1 fun h => hzero x hx
      (intermediate_value_Icc' hx.2 hcont.continuousOn ⟨(sub_neg.2 hl).le, sub_nonneg.2 h⟩)
    obtain ⟨f, L', hf, hf', hout, hle, hstrict⟩ := exists_twist_core hg hg' hc hcl hlt
    have hmem : ∀ x ∈ Ioo c l, g x ∈ Ioo c l := fun x hx =>
      ⟨by simpa only [hc] using g.strictMono hx.1, (hlt x ⟨hx.1, hx.2.le⟩).trans hx.2⟩
    have hr : c < g l := by simpa only [hc] using g.strictMono hcl
    have hr' : c < g (g l) := by simpa only [hc] using g.strictMono hr
    refine ⟨f, L', hf, hf', hout, 1, fun x => ?_, g (g (g l)), g l,
      Ioo_subset_Ioo (by simpa only [hc] using g.monotone hr'.le) hl.le, fun x hx => ?_,
      fun A hA hinv => Ioo_subset_of_invariant hc hcl hlt (fun x hx => ?_)
        fun x hx => hinv x hx (hmem x hx)⟩
    · rw [one_mul]
      exact sub_nonneg.2 (hle x)
    · have := hstrict (g.symm x) ⟨g.lt_symm_apply.2 hx.1, g.symm_apply_lt.2 hx.2⟩
      rw [g.apply_symm_apply] at this
      rw [one_mul]
      exact sub_pos.2 this
    · have h1 : x ∈ Ioo c l := ⟨hr'.trans hx.1, hx.2⟩
      exact (hinv x h1 (hmem x h1)).1 (hA ⟨g.strictMono hx.1, g.strictMono hx.2⟩)
  · have hlt : ∀ x ∈ Ioc c l, g.symm x < x := fun x hx => g.symm_apply_lt.2 (not_le.1 fun h =>
      hzero x hx (intermediate_value_Icc hx.2 hcont.continuousOn
        ⟨sub_nonpos.2 h, (sub_pos.2 hl).le⟩))
    have hc' : g.symm c = c := by rw [g.symm_apply_eq, hc]
    obtain ⟨f, L', hf, hf', hout, hle, hstrict⟩ := exists_twist_core hg' hg hc' hcl hlt
    have hr : c < g.symm l := by simpa only [hc'] using g.symm.strictMono hcl
    refine ⟨f, L', hf, hf', hout, -1, fun x => ?_, g.symm (g.symm l), l,
      Ioo_subset_Ioo_left (by simpa only [hc'] using g.symm.monotone hr.le), fun x hx => ?_,
      fun A hA hinv => Ioo_subset_of_invariant hc' hcl hlt hA fun x hx => ?_⟩
    · have := g.monotone (hle (g x))
      rw [g.apply_symm_apply, g.symm_apply_apply] at this
      linarith
    · have := g.strictMono (hstrict x hx)
      rw [g.apply_symm_apply] at this
      linarith
    · have := hinv (g.symm x) ⟨by simpa only [hc'] using g.symm.strictMono hx.1,
        (hlt x ⟨hx.1, hx.2.le⟩).trans hx.2⟩
      rw [g.apply_symm_apply] at this
      exact (this hx).symm

/-- The homeomorphism `g`, seen in the reversed line. -/
private noncomputable def reversed (g : ℝ ≃o ℝ) : ℝ ≃o ℝ :=
  (OrderIso.neg ℝ).trans (g.dual.trans (OrderIso.neg ℝ).symm)

private lemma reversed_apply (g : ℝ ≃o ℝ) (x : ℝ) : reversed g x = -g (-x) := rfl

private lemma reversed_symm_apply (g : ℝ ≃o ℝ) (x : ℝ) : (reversed g).symm x = -g.symm (-x) := rfl

private lemma lipschitzWith_reversed {g : ℝ ≃o ℝ} {L : ℝ≥0} (hg : LipschitzWith L g) :
    LipschitzWith L (reversed g) := LipschitzWith.of_dist_le_mul fun x y => by
  rw [reversed_apply, reversed_apply, dist_neg_neg, ← dist_neg_neg x y]
  exact hg.dist_le_mul _ _

/-- Let `g` be a bi-Lipschitz homeomorphism of the line whose only fixed point between `c` and `l`
is `c`.  There is a bi-Lipschitz homeomorphism `f`, supported between `c` and `l`, such that the
difference of `g ∘ f` and `f ∘ g` has one sign, and is strict on an interval whose translates
under `g` cover everything between `c` and `l`. -/
theorem exists_twist {g : ℝ ≃o ℝ} {L : ℝ≥0} (hg : LipschitzWith L g)
    (hg' : LipschitzWith L g.symm) {c l : ℝ} (hc : g c = c) (hcl : c ≠ l)
    (hne : ∀ x ∈ uIcc c l, g x = x → x = c) :
    ∃ f : ℝ ≃o ℝ, ∃ L', LipschitzWith L' f ∧ LipschitzWith L' f.symm ∧
      (∀ x ∉ uIoo c l, f x = x) ∧ ∃ σ : ℝ, (∀ x, 0 ≤ σ * (g (f x) - f (g x))) ∧
      ∃ a b, Ioo a b ⊆ uIoo c l ∧ (∀ x ∈ Ioo a b, 0 < σ * (g (f (g.symm x)) - f x)) ∧
        ∀ A : Set ℝ, Ioo a b ⊆ A → (∀ x ∈ uIoo c l, g x ∈ uIoo c l → (g x ∈ A ↔ x ∈ A)) →
          uIoo c l ⊆ A := by
  rcases lt_or_gt_of_ne hcl with hcl | hcl
  · rw [uIcc_of_le hcl.le] at hne
    rw [uIoo_of_le hcl.le]
    exact exists_twist_of_lt hg hg' hc hcl hne
  · rw [uIcc_of_ge hcl.le] at hne
    rw [uIoo_of_ge hcl.le]
    obtain ⟨f, L', hf, hf', hout, σ, hle, a, b, hab, hlt, hA⟩ :=
      exists_twist_of_lt (lipschitzWith_reversed hg) (lipschitzWith_reversed (g := g.symm) hg')
        (by rw [reversed_apply, neg_neg, hc] : reversed g (-c) = -c) (neg_lt_neg hcl)
        fun x hx h => by
          rw [reversed_apply, neg_eq_iff_eq_neg] at h
          rw [← neg_eq_iff_eq_neg]
          exact hne _ ⟨le_neg.2 hx.2, neg_le.2 hx.1⟩ h
    have hmem : ∀ x, x ∈ Ioo l c ↔ -x ∈ Ioo (-c) (-l) := fun x =>
      ⟨fun h => ⟨neg_lt_neg h.2, neg_lt_neg h.1⟩,
        fun h => ⟨neg_lt_neg_iff.1 h.2, neg_lt_neg_iff.1 h.1⟩⟩
    have hmem' : ∀ x, x ∈ Ioo (-b) (-a) ↔ -x ∈ Ioo a b := fun x =>
      ⟨fun h => ⟨lt_neg.2 h.2, neg_lt.2 h.1⟩, fun h => ⟨neg_lt.2 h.2, lt_neg.2 h.1⟩⟩
    refine ⟨reversed f, L', lipschitzWith_reversed hf, lipschitzWith_reversed (g := f.symm) hf',
      fun x hx => ?_, -σ, fun x => ?_, -b, -a, fun x hx => ?_, fun x hx => ?_,
      fun A hA' hinv x hx => ?_⟩
    · rw [reversed_apply, hout _ fun h => hx ((hmem x).2 h), neg_neg]
    · have := hle (-x)
      simp only [reversed_apply, neg_neg] at this ⊢
      linarith
    · exact (hmem x).2 (hab ((hmem' x).1 hx))
    · have := hlt _ ((hmem' x).1 hx)
      simp only [reversed_apply, reversed_symm_apply, neg_neg] at this ⊢
      linarith
    · have := hA (Neg.neg ⁻¹' A) (fun y hy => hA' ((hmem' _).2 (by rwa [neg_neg])))
        (fun y hy hgy => by
          rw [reversed_apply] at hgy ⊢
          have h1 := hinv (-y) ((hmem _).2 (by rwa [neg_neg])) ((hmem _).2 hgy)
          rwa [mem_preimage, mem_preimage, neg_neg]) ((hmem x).1 hx)
      rwa [mem_preimage, neg_neg] at this

end FurtherProofs.TautFoliation
