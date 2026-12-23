/-
Disjoint arcs on the boundary torus of a tube from the feet of tunnels to a place beside a meridian.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Comparison.Proofs.DoubledArc
import Canon.Lemmas.FloerApplications.LensSpace.Integral.Proofs.NarrowAngle

/-!
# Hairpins

The feet of tunnels in a page stand on the boundary torus of the tube.  From the top of each foot an
arc leads up, then along the torus over the feet before it and down to the page beside a meridian.
These arcs are disjoint, like nested hairpins.

## Main definitions

* `FurtherProofs.ContactClass.hairpin`: the arc in the plane.

## Main results

* `FurtherProofs.ContactClass.exists_doubledArcs`: the circles.
-/

open Set Function Metric Topology Filter FloerAnalysis.Surgery FarFloer.LensSpace Manifold3
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.ContactClass

/-- The nearest number in the unit interval. -/
def unitClamp (y : ℝ) : ℝ :=
  max 0 (min 1 y)

/-- The place in the interval `(b, b + δ)` where the hairpin over `a` ends. -/
def hairpinEnd (b δ a : ℝ) : ℝ :=
  b + δ * (1 - (a - b) / (2 * π))

/-- The height of the hairpin over `a`. -/
def hairpinTop (b a : ℝ) : ℝ :=
  π / 4 + (a - b) / 16

/-- The hairpin over `a`: up from the height `π / 4`, along to a place beside `b` and down. -/
def hairpin (b δ a y : ℝ) : ℝ × ℝ :=
  (a + (hairpinEnd b δ a - a) * unitClamp (y - 1),
    π / 4 + (hairpinTop b a - π / 4) * unitClamp y - hairpinTop b a * unitClamp (y - 2))

section Plane

variable {b δ a a' y y' : ℝ}

/-- Hairpins are continuous. -/
theorem continuous_hairpin : Continuous (hairpin b δ a) := by
  unfold hairpin unitClamp
  fun_prop

/-- The three parts of a hairpin. -/
theorem hairpin_cases (hy : y ∈ Icc (0 : ℝ) 3) :
    (y ≤ 1 ∧ hairpin b δ a y = (a, π / 4 + (hairpinTop b a - π / 4) * y)) ∨
      (1 < y ∧ y ≤ 2 ∧ hairpin b δ a y =
        (a + (hairpinEnd b δ a - a) * (y - 1), hairpinTop b a)) ∨
      2 < y ∧ hairpin b δ a y = (hairpinEnd b δ a, hairpinTop b a * (3 - y)) := by
  have h0 : ∀ x : ℝ, x ≤ 0 → unitClamp x = 0 := fun x hx => by
    rw [unitClamp, max_eq_left ((min_le_right _ _).trans hx)]
  have h1 : ∀ x : ℝ, 1 ≤ x → unitClamp x = 1 := fun x hx => by
    rw [unitClamp, min_eq_left hx, max_eq_right zero_le_one]
  have h2 : ∀ x ∈ Icc (0 : ℝ) 1, unitClamp x = x := fun x hx => by
    rw [unitClamp, min_eq_right hx.2, max_eq_right hx.1]
  rcases le_or_gt y 1 with h | h
  · refine Or.inl ⟨h, ?_⟩
    rw [hairpin, h0 (y - 1) (sub_nonpos.2 h), h2 y ⟨hy.1, h⟩, h0 (y - 2)
        (sub_nonpos.2 (h.trans one_le_two))]
    simp
  rcases le_or_gt y 2 with h' | h'
  · refine Or.inr (Or.inl ⟨h, h', ?_⟩)
    rw [hairpin, h2 (y - 1) ⟨sub_nonneg.2 h.le, sub_le_iff_le_add.2 (h'.trans (by norm_num))⟩, h1 y
        h.le,
        h0 (y - 2) (sub_nonpos.2 h')]
    simp
  · refine Or.inr (Or.inr ⟨h', ?_⟩)
    rw [hairpin, h1 (y - 1) (le_sub_iff_add_le.2 (le_trans (by norm_num) h'.le)), h1 y h.le, h2
        (y - 2)
        ⟨sub_nonneg.2 h'.le, sub_le_iff_le_add.2
        (hy.2.trans (by norm_num))⟩]
    refine Prod.ext ?_ ?_ <;>
    · simp only [mul_one]
      ring

/-- The hairpins over the interval `(b + 2 * δ, b + 2 * π)` are nested. -/
theorem hairpinEnd_spec (hδ : 0 < δ) (ha : a ∈ Ioo (b + 2 * δ) (b + 2 * π)) :
    hairpinEnd b δ a ∈ Ioo b (b + δ) ∧ hairpinTop b a ∈ Ioo (π / 4) (π / 2) := by
  have hp := Real.pi_pos
  have h1 : (a - b) / (2 * π) ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos (by linarith [ha.1]) (by positivity), (div_lt_one (by positivity)).2 (
      sub_lt_iff_lt_add'.2 ha.2)⟩
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [hairpinEnd]
    nlinarith [h1.2]
  · rw [hairpinEnd]
    nlinarith [h1.1]
  · rw [hairpinTop]
    linarith [ha.1]
  · rw [hairpinTop]
    linarith [ha.2]

/-- The hairpins over two places are disjoint. -/
theorem hairpin_ne (hδ : 0 < δ) (ha : a ∈ Ioo (b + 2 * δ) (b + 2 * π))
    (ha' : a' ∈ Ioo (b + 2 * δ) (b + 2 * π)) (hlt : a < a') (hy : y ∈ Icc (0 : ℝ) 3)
    (hy' : y' ∈ Icc (0 : ℝ) 3) : hairpin b δ a y ≠ hairpin b δ a' y' := fun he => by
  have hp := Real.pi_pos
  obtain ⟨hE, hT⟩ := hairpinEnd_spec hδ ha
  obtain ⟨hE', -⟩ := hairpinEnd_spec hδ ha'
  have hdE : hairpinEnd b δ a' < hairpinEnd b δ a := by
    rw [hairpinEnd, hairpinEnd]
    gcongr
  have hdT : hairpinTop b a < hairpinTop b a' := by
    rw [hairpinTop, hairpinTop]
    gcongr
  -- the extent of the first hairpin
  have h1 : (hairpin b δ a y).1 ∈ Icc (hairpinEnd b δ a) a ∧
      (hairpin b δ a y).2 ≤ hairpinTop b a := by
    rcases hairpin_cases (b := b) (δ := δ) (a := a) hy with ⟨h, e⟩ | ⟨h, h', e⟩ | ⟨h, e⟩ <;> rw [e]
    · exact ⟨⟨by linarith [hE.2, ha.1], le_rfl⟩, by nlinarith [hT.1]⟩
    · refine ⟨⟨?_, ?_⟩, le_rfl⟩ <;> simp only <;> nlinarith [hE.2, ha.1]
    · exact ⟨⟨le_rfl, by linarith [hE.2, ha.1]⟩, by nlinarith [hT.1]⟩
  rw [he] at h1
  rcases hairpin_cases (b := b) (δ := δ) (a := a') hy' with ⟨h, e⟩ | ⟨h, h', e⟩ | ⟨h, e⟩ <;>
    rw [e] at h1
  exacts [h1.1.2.not_gt hlt, h1.2.not_gt hdT, h1.1.1.not_gt hdE]

/-- **Hairpins are embedded and disjoint.** -/
theorem hairpin_injective (hδ : 0 < δ) (ha : a ∈ Ioo (b + 2 * δ) (b + 2 * π))
    (ha' : a' ∈ Ioo (b + 2 * δ) (b + 2 * π)) (hy : y ∈ Icc (0 : ℝ) 3) (hy' : y' ∈ Icc (0 : ℝ) 3)
    (he : hairpin b δ a y = hairpin b δ a' y') : a = a' ∧ y = y' := by
  rcases lt_trichotomy a a' with hlt | rfl | hlt
  · exact absurd he (hairpin_ne hδ ha ha' hlt hy hy')
  · refine ⟨rfl, ?_⟩
    have hp := Real.pi_pos
    obtain ⟨hE, hT⟩ := hairpinEnd_spec hδ ha
    have hEa : hairpinEnd b δ a - a < 0 := by linarith [hE.2, ha.1]
    rcases hairpin_cases (b := b) (δ := δ) (a := a) hy with ⟨h, e⟩ | ⟨h, h', e⟩ | ⟨h, e⟩ <;>
    rcases hairpin_cases (b := b) (δ := δ) (a := a) hy' with ⟨k, e'⟩ | ⟨k, k', e'⟩ | ⟨k, e'⟩ <;>
    rw [e, e', Prod.mk.injEq] at he <;> obtain ⟨h1, h2⟩ := he
    · nlinarith [hT.1]
    · nlinarith
    · linarith
    · nlinarith
    · nlinarith
    · nlinarith [mul_pos (show 0 < hairpinTop b a from (div_nonneg hp.le (by norm_num)).trans_lt
        hT.1) (sub_pos.2 k)]
    · linarith
    · nlinarith [mul_pos (show 0 < hairpinTop b a from (div_nonneg hp.le (by norm_num)).trans_lt
        hT.1) (sub_pos.2 h)]
    · nlinarith [hT.1]
  · exact absurd he.symm (hairpin_ne hδ ha' ha hlt hy' hy)

end Plane

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {K : Knot.Link (𝓡 3) M 1} {d : ℕ} {T : Knot.Tube K} {θ : M → ℂ} {H : ℝ → M ≃ₜ M}
  {G : Fin d → ℝ × ℝ → M} {b δ : ℝ}

/-- The point of the boundary torus over the page at the height `p.2`. -/
def rimPoint (T : Knot.Tube K) (p : ℝ × ℝ) : M :=
  T 0 (p.1, -(Circle.exp p.2 : ℂ))

/-- The height of an end of a tunnel. -/
def endHeight (k : Bool) : ℝ :=
  if k then 1 else -1

/-- The points of the boundary torus depend continuously on the coordinates. -/
theorem continuous_rimPoint : Continuous (rimPoint T) := by
  have h1 : Continuous fun p : ℝ × ℝ => (p.1, -(Circle.exp p.2 : ℂ)) :=
    continuous_fst.prodMk (continuous_subtype_val.comp (Circle.exp.continuous.comp
      continuous_snd)).neg
  exact (T.contMDiff 0).continuous.comp h1

section Feet

variable (h : IsPageTunnels θ H T G)
include h

/-- The height of a point of the boundary torus. -/
theorem pageAngle_rimPoint {p : ℝ × ℝ} (hp : p.2 ∈ Ioc (-π) π) :
    pageAngle θ (rimPoint T p) = p.2 := by
  have hne : -(Circle.exp p.2 : ℂ) ≠ 0 := neg_ne_zero.2 (Circle.coe_ne_zero _)
  rw [rimPoint, pageAngle, h.angle_tube _ _ hne, norm_neg, Circle.norm_coe, Complex.ofReal_one,
    div_one, neg_neg, Circle.coe_exp, Complex.arg_exp_mul_I, toIocMod_eq_self,
    show -π + 2 * π = π by ring]
  exact hp

/-- A point of a tunnel on the boundary torus is over the end of a strip. -/
theorem eq_of_pageTunnel_eq_rimPoint {i : Fin d} {q : EuclideanSpace ℝ (Fin 3)} {p : ℝ × ℝ}
    (hp : p.2 ∈ Ioc (-π) π) (he : pageTunnel H G i q = rimPoint T p) :
    Real.arctan (q 0) = p.2 ∧ G i (q 1, q 2) = rimPoint T (p.1, 0) := by
  have h1 := pageAngle_rimPoint h hp
  rw [← he, pageAngle_pageTunnel h] at h1
  refine ⟨h1, ?_⟩
  have h2 : G i (q 1, q 2) = H (-p.2) (rimPoint T p) := by
    rw [← he, pageTunnel, ← h1, h.turn_neg]
  rw [h2, rimPoint, h.turn_tube _ _ _ (by rw [norm_neg, Circle.norm_coe]), rimPoint, mul_neg,
    ← Circle.coe_mul, ← Circle.exp_add, neg_add_cancel]

/-- **The feet stand on the rim.** -/
theorem exists_feet (hfeet : ∀ p : ℝ × ℝ, |p.1 - b| ≤ 2 * δ →
      rimPoint T p ∉ ⋃ i, pageTunnel H G i '' closedFeet) :
    ∃ a : Fin d × Bool → ℝ, Injective a ∧ (∀ k, a k ∈ Ioo (b + 2 * δ) (b + 2 * π - 2 * δ)) ∧
      ∀ k, G k.1 (0, endHeight k.2) = rimPoint T (a k, 0) := by
  have hend : ∀ k : Fin d × Bool, |endHeight k.2| = 1 := fun k => by
    cases hk : k.2 <;> simp [endHeight]
  have key : ∀ k : Fin d × Bool, ∃ a ∈ Ico b (b + 2 * π), G k.1 (0, endHeight k.2) =
      rimPoint T (a, 0) := fun k => by
    obtain ⟨⟨a, w⟩, ⟨-, rfl : w = -1⟩, e⟩ := (h.mem_rim_iff
      ((h.strip_mem_cutPage_iff k.1 (0, endHeight k.2)).1.2 (hend k).le)).1
        ((h.strip_mem_cutPage_iff k.1 (0, endHeight k.2)).2.2 (hend k).ge)
    refine ⟨toIcoMod Real.two_pi_pos b a, toIcoMod_mem_Ico _ _ _, ?_⟩
    rw [rimPoint, toIcoMod, zsmul_eq_mul, sub_eq_add_neg, ← neg_mul, ← Int.cast_neg,
      T.apply_add_int_mul, ← e]
    simp
  choose a ha he using key
  have hoff : ∀ k, ∀ x : ℝ, rimPoint T (x, 0) = rimPoint T (a k, 0) → ¬|x - b| ≤ 2 * δ :=
    fun k x hx hxb => hfeet (x, 0) hxb (mem_iUnion.2 ⟨k.1, WithLp.toLp 2 ![0, 0, endHeight k.2],
      ⟨by simpa using hend k, by simp⟩, by
        rw [hx, ← he k]
        exact h.pageTunnel_flat k.1 (0, endHeight k.2)⟩)
  refine ⟨a, fun k k' hk => ?_, fun k => ⟨?_, ?_⟩, he⟩
  · have h1 := he k
    rw [hk, ← he k'] at h1
    obtain ⟨h2, h3⟩ := h.strip_eq_strip h1
    refine Prod.ext h2 ?_
    have h4 : endHeight k.2 = endHeight k'.2 := congrArg Prod.snd h3
    revert h4
    cases k.2 <;> cases k'.2 <;> norm_num [endHeight]
  · have h1 := hoff k (a k) rfl
    rw [abs_of_nonneg (sub_nonneg.2 (ha k).1)] at h1
    exact lt_sub_iff_add_lt'.1 (not_le.1 h1)
  · have h1 := hoff k (a k - 2 * π) (by
      have := T.apply_add_int_mul 0 (a k) (-1) (-(Circle.exp 0 : ℂ))
      rw [rimPoint, rimPoint, ← this]
      congr 3
      push_cast
      ring)
    rw [abs_of_nonpos (sub_nonpos.2 (sub_le_iff_le_add.2 (ha k).2.le))] at h1
    linarith

/-- The arc along the top of the tunnel `j` at the angles `g` and down two hairpins. -/
def topArc (T : Knot.Tube K) (H : ℝ → M ≃ₜ M) (G : Fin d → ℝ × ℝ → M) (b δ : ℝ)
    (a : Fin d × Bool → ℝ) (g : ℝ → ℝ) (j : Fin d) (t : ℝ) : M :=
  if |t| ≤ 1 then pageTunnel H G j (sidePoint t (Circle.exp (g t)))
  else rimPoint T (hairpin b δ (a (j, decide (0 < t))) (|t| - 1))

section TopArc

variable {a : Fin d × Bool → ℝ} {g : ℝ → ℝ} {j : Fin d}

/-- The arc on a hairpin. -/
theorem topArc_hairpin (ha : ∀ k, G k.1 (0, endHeight k.2) = rimPoint T (a k, 0))
    (hg : ∀ t : ℝ, |t| = 1 → g t = 0) (k : Bool) {y : ℝ} (hy : 0 ≤ y) :
    topArc T H G b δ a g j (endHeight k * (1 + y)) = rimPoint T (hairpin b δ (a (j, k)) y) := by
  have hk : |endHeight k * (1 + y)| = 1 + y := by
    rw [abs_mul, abs_of_nonneg (show 0 ≤ 1 + y from add_nonneg zero_le_one hy)]
    cases k <;> simp [endHeight]
  have hk' : decide (0 < endHeight k * (1 + y)) = k := by
    cases k <;> simp [endHeight] <;> linarith
  rcases hy.eq_or_lt with rfl | hy
  · have h1 : |endHeight k| = 1 := by cases k <;> simp [endHeight]
    have h2 : hairpin b δ (a (j, k)) 0 = (a (j, k), π / 4) := by
      have h3 := hairpin_cases (b := b) (δ := δ) (a := a (j, k)) (y := 0) ⟨le_rfl, by norm_num⟩
      rcases h3 with ⟨-, e⟩ | ⟨h4, -⟩ | ⟨h4, -⟩
      · simpa using e
      · norm_num at h4
      · norm_num at h4
    rw [add_zero, mul_one, topArc, if_pos h1.le, hg _ h1, h2, pageTunnel]
    have h3 : sidePoint (endHeight k) (Circle.exp 0) 0 = 1 ∧
        sidePoint (endHeight k) (Circle.exp 0) 1 = 0 ∧
        sidePoint (endHeight k) (Circle.exp 0) 2 = endHeight k := by
      simp [sidePoint, sideSq_eq_one h1]
    rw [h3.1, h3.2.1, h3.2.2, Real.arctan_one, ha (j, k), rimPoint, h.turn_tube _ _ _ (by simp),
      rimPoint]
    simp
  · rw [topArc, if_neg (by rw [hk]; exact (lt_add_of_pos_right _ hy).not_ge), hk, hk']
    congr 2
    exact add_sub_cancel_left _ _

omit h in
/-- The points of the hairpins. -/
theorem exists_endHeight_eq {t : ℝ} (ht : 1 ≤ |t|) (ht' : |t| ≤ 4) :
    ∃ k, ∃ y ∈ Icc (0 : ℝ) 3, t = endHeight k * (1 + y) := by
  rcases le_total 0 t with h0 | h0
  · rw [abs_of_nonneg h0] at ht ht'
    exact ⟨true, t - 1, ⟨by linarith, sub_le_iff_le_add.2 (ht'.trans (by norm_num))⟩, by simp
        [endHeight]⟩
  · rw [abs_of_nonpos h0] at ht ht'
    exact ⟨false, -t - 1, ⟨sub_nonneg.2 ht, by linarith⟩, by simp [endHeight]⟩

omit h in
/-- The range of the coordinates of a hairpin. -/
theorem hairpin_mem (hδ : 0 < δ) {x : ℝ} (hx : x ∈ Ioo (b + 2 * δ) (b + 2 * π)) {y : ℝ}
    (hy : y ∈ Icc (0 : ℝ) 3) : (hairpin b δ x y).1 ∈ Icc (hairpinEnd b δ x) x ∧
      (hairpin b δ x y).2 ∈ Ico 0 (π / 2) ∧ ((hairpin b δ x y).2 = 0 ↔ y = 3) ∧
      ((hairpin b δ x y).2 = 0 → (hairpin b δ x y).1 = hairpinEnd b δ x) := by
  have hp := Real.pi_pos
  obtain ⟨hE, hT⟩ := hairpinEnd_spec hδ hx
  rcases hairpin_cases (b := b) (δ := δ) (a := x) hy with ⟨h, e⟩ | ⟨h, h', e⟩ | ⟨h, e⟩ <;> rw [e]
  · have h1 : 0 < π / 4 + (hairpinTop b x - π / 4) * y := by nlinarith [hT.1, hy.1]
    exact ⟨⟨by linarith [hE.2, hx.1], le_rfl⟩, ⟨h1.le, by nlinarith [hT.1, hT.2]⟩,
      ⟨fun h0 => absurd h0 h1.ne', fun h0 => by linarith⟩, fun h0 => absurd h0 h1.ne'⟩
  · have h1 : 0 < hairpinTop b x := by linarith [hT.1]
    refine ⟨⟨?_, ?_⟩, ⟨h1.le, hT.2⟩, ⟨fun h0 => absurd h0 h1.ne', fun h0 => by linarith⟩,
      fun h0 => absurd h0 h1.ne'⟩ <;> simp only <;> nlinarith [hE.2, hx.1]
  · have h1 : 0 < hairpinTop b x := (div_nonneg hp.le (by norm_num)).trans_lt hT.1
    refine ⟨⟨le_rfl, by linarith [hE.2, hx.1]⟩, ⟨mul_nonneg h1.le (sub_nonneg.2 hy.2), ?_⟩,
      ⟨fun h0 => ?_, fun h0 => by simp [h0]⟩, fun _ => rfl⟩
    · nlinarith [hT.2]
    · linarith [(mul_eq_zero.1 h0).resolve_left h1.ne']

omit h in
/-- The coordinates of the boundary torus are injective. -/
theorem rimPoint_injective {p p' : ℝ × ℝ} (hp : p.1 ∈ Ico b (b + 2 * π))
    (hp' : p'.1 ∈ Ico b (b + 2 * π)) (h2 : p.2 ∈ Ioc (-π) π) (h2' : p'.2 ∈ Ioc (-π) π)
    (he : rimPoint T p = rimPoint T p') : p = p' := by
  obtain ⟨-, hw, k, hk⟩ := T.injective he
  have hp0 := Real.pi_pos
  refine Prod.ext ?_ ?_
  · have h1 : (-1 : ℝ) < k := by
      by_contra! hn
      nlinarith [hp.1, hp'.2]
    have h3 : (k : ℝ) < 1 := by
      by_contra! hn
      nlinarith [hp.2, hp'.1]
    have h4 : k = 0 := by
      have h5 : -1 < k := by exact_mod_cast h1
      have h6 : k < 1 := by exact_mod_cast h3
      omega
    rw [h4, Int.cast_zero, zero_mul] at hk
    linarith
  · have h1 : Circle.exp p.2 = Circle.exp p'.2 := Subtype.ext (neg_injective hw)
    have h3 : Complex.arg (Circle.exp p.2 : ℂ) = Complex.arg (Circle.exp p'.2 : ℂ) := by rw [h1]
    rwa [Circle.coe_exp, Circle.coe_exp, Complex.arg_exp_mul_I, Complex.arg_exp_mul_I,
      (toIocMod_eq_self _).2 (by rwa [show -π + 2 * π = π by ring]),
      (toIocMod_eq_self _).2 (by rwa [show -π + 2 * π = π by ring])] at h3

variable (ha : ∀ k, G k.1 (0, endHeight k.2) = rimPoint T (a k, 0))
  (hg : ∀ t : ℝ, |t| = 1 → g t = 0)
include ha hg

/-- The arc is continuous. -/
theorem continuousOn_topArc (hgc : Continuous g) :
    ContinuousOn (topArc T H G b δ a g j) (Icc (-4) 4) := by
  have h1 : ContinuousOn (topArc T H G b δ a g j) (Icc (-1) 1) := by
    have h0 : Continuous fun t : ℝ => sidePoint t (Circle.exp (g t)) :=
      continuous_sidePoint.comp (f := fun t : ℝ => (t, Circle.exp (g t)))
        (continuous_id.prodMk (Circle.exp.continuous.comp hgc))
    have h2 : Continuous fun t : ℝ => pageTunnel H G j (sidePoint t (Circle.exp (g t))) :=
      (isOpenEmbedding_chart h.isTunnelCharts j).continuous.comp h0
    refine h2.continuousOn.congr fun t ht => ?_
    rw [topArc, if_pos (abs_le.2 ht)]
  have h3 : ∀ k, ContinuousOn (topArc T H G b δ a g j) {t | 1 ≤ endHeight k * t} := fun k => by
    have h4 : Continuous fun t : ℝ => rimPoint T (hairpin b δ (a (j, k)) (endHeight k * t - 1)) :=
      continuous_rimPoint.comp (continuous_hairpin.comp (by fun_prop))
    refine h4.continuousOn.congr fun t ht => ?_
    have h5 : endHeight k * endHeight k = 1 := by cases k <;> simp [endHeight]
    have h6 := topArc_hairpin h (b := b) (δ := δ) (j := j) ha hg k (y := endHeight k * t - 1)
      (sub_nonneg.2 ht)
    rwa [add_sub_cancel, ← mul_assoc, h5, one_mul] at h6
  have hcl : ∀ k, IsClosed {t : ℝ | 1 ≤ endHeight k * t} := fun k =>
    isClosed_le continuous_const (by fun_prop)
  refine ((h1.union_of_isClosed (h3 true) isClosed_Icc (hcl true)).union_of_isClosed (h3 false)
    (isClosed_Icc.union (hcl true)) (hcl false)).mono fun t ht => ?_
  simp only [endHeight, mem_union, mem_Icc, mem_ofPred_eq]
  rcases le_total t 1 with h7 | h7
  · rcases le_total (-1) t with h8 | h8
    · exact Or.inl (Or.inl ⟨h8, h7⟩)
    · exact Or.inr (by simp; exact le_neg.2 h8)
  · exact Or.inl (Or.inr (by simpa using h7))

/-- The heights of the arc: it is over the page except at its ends. -/
theorem pageAngle_topArc (hδ : 0 < δ) (ha1 : ∀ k, a k ∈ Ioo (b + 2 * δ) (b + 2 * π))
    (hg' : ∀ t : ℝ, |t| ≤ 1 → |g t| < π / 2) :
    (∀ t ∈ Ioo (-4 : ℝ) 4, pageAngle θ (topArc T H G b δ a g j t) ∈ Ioo 0 π) ∧
      ∀ t : ℝ, |t| = 4 → pageAngle θ (topArc T H G b δ a g j t) = 0 := by
  have key : ∀ k, ∀ y ∈ Icc (0 : ℝ) 3,
      pageAngle θ (topArc T H G b δ a g j (endHeight k * (1 + y))) =
        (hairpin b δ (a (j, k)) y).2 := fun k y hy => by
    obtain ⟨-, h1, -⟩ := hairpin_mem hδ (ha1 (j, k)) hy
    rw [topArc_hairpin h ha hg k hy.1,
      pageAngle_rimPoint h ⟨by linarith [h1.1, Real.pi_pos], by linarith [h1.2, Real.pi_pos]⟩]
  have habs : ∀ k, ∀ y ∈ Icc (0 : ℝ) 3, |endHeight k * (1 + y)| = 1 + y := fun k y hy => by
    rw [abs_mul, abs_of_nonneg (show 0 ≤ 1 + y from add_nonneg zero_le_one hy.1)]
    cases k <;> simp [endHeight]
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · rcases lt_or_ge |t| 1 with h1 | h1
    · rw [topArc, if_pos h1.le, pageAngle_pageTunnel h]
      have h2 : 0 < sidePoint t (Circle.exp (g t)) 0 := by
        have h3 := abs_lt.1 (hg' t h1.le)
        have h4 : 0 < Real.cos (g t) := Real.cos_pos_of_mem_Ioo ⟨h3.1, h3.2⟩
        have h5 : 0 < √(sideSq t) := Real.sqrt_pos.2 (sideSq_pos h1.le)
        simp only [sidePoint, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Matrix.cons_val_zero]
        positivity
      have h3 := Real.arctan_lt_pi_div_two (sidePoint t (Circle.exp (g t)) 0)
      exact ⟨Real.arctan_pos.2 h2, h3.trans_le (half_le_self Real.pi_pos.le)⟩
    · obtain ⟨k, y, hy, rfl⟩ := exists_endHeight_eq h1 (abs_lt.2 ht).le
      have h2 := habs k y hy
      obtain ⟨-, h3, h4, -⟩ := hairpin_mem hδ (ha1 (j, k)) hy
      rw [key k y hy]
      refine ⟨h3.1.lt_of_ne fun h0 => ?_, h3.2.trans (half_lt_self Real.pi_pos)⟩
      have h5 := abs_lt.2 ht
      rw [h2, h4.1 h0.symm] at h5
      norm_num at h5
  · obtain ⟨k, y, hy, rfl⟩ := exists_endHeight_eq (le_of_le_of_eq (by norm_num) ht.symm) ht.le
    rw [habs k y hy] at ht
    rw [key k y hy]
    exact (hairpin_mem hδ (ha1 (j, k)) hy).2.2.1.2 (by linarith)

/-- The arc lies on the boundary of the tube with tunnels. -/
theorem topArc_mem_frontier [T2Space M] (hδ : 0 < δ)
    (ha1 : ∀ k, a k ∈ Ioo (b + 2 * δ) (b + 2 * π)) (hfeet : ∀ p : ℝ × ℝ, |p.1 - b| ≤ 2 * δ →
      rimPoint T p ∉ ⋃ i, pageTunnel H G i '' closedFeet) {t : ℝ} (ht : |t| ≤ 4) :
    topArc T H G b δ a g j t ∈ frontier (tunnelBody T (pageTunnel H G)) := by
  rw [frontier_tunnelBody h.isTunnelCharts]
  rcases lt_or_ge |t| 1 with h1 | h1
  · rw [topArc, if_pos h1.le]
    exact Or.inr (mem_iUnion.2 ⟨j, _, ⟨by rwa [sidePoint_two], modelDefect_sidePoint h1.le _⟩, rfl⟩)
  · obtain ⟨k, y, hy, rfl⟩ := exists_endHeight_eq h1 ht
    obtain ⟨h2, h3, -⟩ := hairpin_mem hδ (ha1 (j, k)) hy
    obtain ⟨hE, hT⟩ := hairpinEnd_spec hδ (ha1 (j, k))
    rw [topArc_hairpin h ha hg k hy.1]
    refine Or.inl ⟨T.apply_mem_boundaryTorus_iff.2 ⟨rfl, by rw [norm_neg, Circle.norm_coe]⟩,
      fun hm => ?_⟩
    obtain ⟨i, q, ⟨hz, hr⟩, e⟩ := mem_iUnion.1 hm
    obtain ⟨h4, h5⟩ := eq_of_pageTunnel_eq_rimPoint h
      ⟨neg_lt_iff_pos_add.2 (add_pos_of_nonneg_of_pos h3.1 Real.pi_pos), h3.2.le.trans
          (half_le_self Real.pi_pos.le)⟩ e
    have h6 := Real.arctan_lt_pi_div_two (q 0)
    rcases hairpin_cases (b := b) (δ := δ) (a := a (j, k)) hy with ⟨h7, e'⟩ | ⟨h7, h7', e'⟩ |
      ⟨h7, e'⟩ <;> rw [e'] at h4 h5
    · rw [← ha (j, k)] at h5
      obtain ⟨-, h8⟩ := h.strip_eq_strip h5
      have h9 : q 1 = 0 := congrArg Prod.fst h8
      have h10 : 1 ≤ q 0 := by
        rw [← Real.arctan_le_arctan_iff, Real.arctan_one, h4]
        nlinarith [hT.1, hy.1, Real.pi_pos]
      rw [h9] at hr
      nlinarith
    · have h10 : 1 < q 0 := by
        rw [← Real.arctan_lt_arctan_iff, Real.arctan_one, h4]
        exact hT.1
      nlinarith [sq_nonneg (q 1)]
    · refine hfeet (hairpin b δ (a (j, k)) y) ?_ (mem_iUnion.2 ⟨i, q, ⟨hz, hr.le⟩, e⟩)
      rw [e', abs_of_nonneg (sub_nonneg.2 hE.1.le)]
      linarith [hE.2]

/-- **The arcs are embedded and disjoint.** -/
theorem topArc_injective {g' : ℝ → ℝ} {j' : Fin d} (hδ : 0 < δ) (ha0 : Injective a)
    (ha1 : ∀ k, a k ∈ Ioo (b + 2 * δ) (b + 2 * π)) (hg' : ∀ t : ℝ, |t| = 1 → g' t = 0) {t t' : ℝ}
    (ht : |t| ≤ 4) (ht' : |t'| ≤ 4)
    (he : topArc T H G b δ a g j t = topArc T H G b δ a g' j' t') : j = j' ∧ t = t' := by
  have hoff : ∀ {g j} {t : ℝ}, |t| < 1 → topArc T H G b δ a g j t ∉ T.boundaryTorus 0 :=
    fun {g j t} h1 hm => by
      rw [topArc, if_pos h1.le, ← mem_preimage, preimage_boundaryTorus h.isTunnelCharts,
        mem_ofPred_eq, sidePoint_two] at hm
      exact h1.ne hm
  have hon : ∀ {g j} {t : ℝ}, (∀ t : ℝ, |t| = 1 → g t = 0) → 1 ≤ |t| → |t| ≤ 4 →
      topArc T H G b δ a g j t ∈ T.boundaryTorus 0 := fun {g j t} hg h1 h2 => by
    obtain ⟨k, y, hy, rfl⟩ := exists_endHeight_eq h1 h2
    rw [topArc_hairpin h ha hg k hy.1]
    exact T.apply_mem_boundaryTorus_iff.2 ⟨rfl, by rw [norm_neg, Circle.norm_coe]⟩
  rcases lt_or_ge |t| 1 with h1 | h1 <;> rcases lt_or_ge |t'| 1 with h2 | h2
  · rw [topArc, topArc, if_pos h1.le, if_pos h2.le] at he
    obtain rfl : j = j' := by
      by_contra hne
      exact disjoint_left.1 (h.isTunnelCharts.2.1 hne) (mem_range_self _) ⟨_, he.symm⟩
    exact ⟨rfl, (sidePoint_injective h1.le ((h.isTunnelCharts.1 j).2 he)).1⟩
  · exact absurd (he ▸ hon hg' h2 ht') (hoff h1)
  · exact absurd (he ▸ hon hg h1 ht) (hoff h2)
  · obtain ⟨k, y, hy, rfl⟩ := exists_endHeight_eq h1 ht
    obtain ⟨k', y', hy', rfl⟩ := exists_endHeight_eq h2 ht'
    rw [topArc_hairpin h ha hg k hy.1, topArc_hairpin h ha hg' k' hy'.1] at he
    obtain ⟨h3, h4, -⟩ := hairpin_mem hδ (ha1 (j, k)) hy
    obtain ⟨h3', h4', -⟩ := hairpin_mem hδ (ha1 (j', k')) hy'
    obtain ⟨hE, -⟩ := hairpinEnd_spec hδ (ha1 (j, k))
    obtain ⟨hE', -⟩ := hairpinEnd_spec hδ (ha1 (j', k'))
    obtain ⟨h5, rfl⟩ := hairpin_injective hδ (ha1 _) (ha1 _) hy hy' (rimPoint_injective (b := b)
      ⟨hE.1.le.trans h3.1, h3.2.trans_lt (ha1 _).2⟩ ⟨hE'.1.le.trans h3'.1, h3'.2.trans_lt (ha1 _).2⟩
      ⟨neg_lt_iff_pos_add.2 (add_pos_of_nonneg_of_pos h4.1 Real.pi_pos), h4.2.le.trans
          (half_le_self Real.pi_pos.le)⟩
      ⟨neg_lt_iff_pos_add.2 (add_pos_of_nonneg_of_pos h4'.1 Real.pi_pos), h4'.2.le.trans
          (half_le_self Real.pi_pos.le)⟩ he)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ha0 h5)
    exact ⟨rfl, rfl⟩

end TopArc

/-- The mirror image of a point of the boundary torus. -/
theorem mirror_rimPoint {p : ℝ × ℝ} (hp : p.2 ∈ Ioc (-π) π) :
    mirror θ H (rimPoint T p) = rimPoint T (p.1, -p.2) := by
  rw [mirror, pageAngle_rimPoint h hp, rimPoint, h.turn_tube _ _ _ (by
    rw [norm_neg, Circle.norm_coe]), rimPoint, mul_neg, ← Circle.coe_mul, ← Circle.exp_add,
    show -2 * p.2 + p.2 = -p.2 by ring]

/-- The mirror image of a point of the side of a tunnel. -/
theorem mirror_sidePoint (j : Fin d) (t s : ℝ) :
    mirror θ H (pageTunnel H G j (sidePoint t (Circle.exp s))) =
      pageTunnel H G j (sidePoint t (Circle.exp (π - s))) := by
  rw [mirror_pageTunnel h]
  congr 1
  simp only [sidePoint, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
    Real.cos_pi_sub, Real.sin_pi_sub, mul_neg, Matrix.cons_val]

/-- **Doubled arcs over the tunnels.**  Over each tunnel a circle leads along the top at the angles
`g` and back along the bottom.  At the ends it runs along the torus to a place beside the
meridian. -/
theorem exists_doubledArcs [T2Space M] (hδ : 0 < δ) (hfeet : ∀ p : ℝ × ℝ, |p.1 - b| ≤ 2 * δ →
      rimPoint T p ∉ ⋃ i, pageTunnel H G i '' closedFeet) {g : Fin d → ℝ → ℝ}
    (hgc : ∀ j, Continuous (g j)) (hg0 : ∀ j t, |t| = 1 → g j t = 0)
    (hg1 : ∀ j t, |t| ≤ 1 → |g j t| < π / 2) :
    ∃ e : Fin d → Circle → M, (∀ j, IsEmbedding (e j)) ∧
      (Pairwise fun i j => Disjoint (range (e i)) (range (e j))) ∧
      (∀ j z, e j z ∈ frontier (tunnelBody T (pageTunnel H G))) ∧
      (∀ j, Bridge.BoundsSingularDisc (tunnelBody T (pageTunnel H G)) (range (e j))) ∧
      (∀ j t, |t| < 1 → pageTunnel H G j (sidePoint t (Circle.exp (g j t))) ∈ range (e j)) ∧
      ∀ j, ∀ x ∈ range (e j), (∃ p : ℝ × ℝ, p.1 ∈ Ioo b (b + 2 * π - 2 * δ) ∧
        p.2 ∈ Ioo (-(π / 2)) (π / 2) ∧ (p.2 = 0 → p.1 < b + δ) ∧ x = rimPoint T p) ∨
        ∃ t s : ℝ, |t| < 1 ∧ (s = g j t ∨ s = π - g j t) ∧
          x = pageTunnel H G j (sidePoint t (Circle.exp s)) := by
  obtain ⟨a, ha0, ha1, ha⟩ := exists_feet h hfeet
  have ha1' : ∀ k, a k ∈ Ioo (b + 2 * δ) (b + 2 * π) := fun k =>
    ⟨(ha1 k).1, by linarith [(ha1 k).2]⟩
  obtain ⟨γ, hγ⟩ : ∃ γ : Fin d → ℝ → M, γ = fun j x => topArc T H G b δ a (g j) j (4 * x) :=
    ⟨_, rfl⟩
  have h4 : ∀ x ∈ Icc (-1 : ℝ) 1, |4 * x| ≤ 4 := fun x hx =>
    abs_le.2 ⟨by linarith [hx.1], mul_le_of_le_one_right (by norm_num) hx.2⟩
  have hfr : ∀ j, ∀ x ∈ Icc (-1 : ℝ) 1, γ j x ∈ frontier (tunnelBody T (pageTunnel H G)) :=
    fun j x hx => hγ ▸ topArc_mem_frontier h ha (hg0 j) hδ ha1' hfeet (h4 x hx)
  have hpos := fun j => pageAngle_topArc h (j := j) ha (hg0 j) hδ ha1' (hg1 j)
  have key := fun j => exists_doubledArc h (γ := γ j)
    (hγ ▸ (continuousOn_topArc h ha (hg0 j) (hgc j)).comp (by fun_prop) fun x hx =>
      abs_le.1 (h4 x hx))
    (fun x hx y hy he => by
      rw [hγ] at he
      linarith [(topArc_injective h ha (hg0 j) hδ ha0 ha1' (hg0 j) (h4 x hx) (h4 y hy) he).2])
    (hfr j) (fun x hx => hγ ▸ (hpos j).1 _ ⟨by linarith [hx.1], mul_lt_of_lt_one_right zero_lt_four
        hx.2⟩)
    (hγ ▸ (hpos j).2 _ (by norm_num)) (hγ ▸ (hpos j).2 _ (by norm_num))
  choose e he hef hup hlow hdisc using key
  have hre : ∀ z : Circle, (z : ℂ).re ∈ Icc (-1 : ℝ) 1 := fun z =>
    abs_le.1 ((Complex.abs_re_le_norm _).trans_eq (Circle.norm_coe z))
  have hoff : ∀ j, ∀ x ∈ Icc (-1 : ℝ) 1, γ j x ∉ ⋃ i, range (K i) := fun j x hx hm => by
    have h1 := hfr j x hx
    rw [← tunnelExterior_inter_tunnelBody h.isTunnelCharts] at h1
    exact tunnelExterior_subset_complement h1.1 hm
  have hang : ∀ j, ∀ x ∈ Icc (-1 : ℝ) 1, pageAngle θ (γ j x) ∈ Ico 0 π := fun j x hx => by
    rcases (h4 x hx).lt_or_eq with h1 | h1
    · exact hγ ▸ Ioo_subset_Ico_self ((hpos j).1 _ (abs_lt.1 h1))
    · rw [hγ]
      exact ((hpos j).2 _ h1).symm ▸ ⟨le_rfl, Real.pi_pos⟩
  have hmir := fun j x hx => pageAngle_mirror h (hoff j x hx) (hang j x hx).2.ne
  have hflat : ∀ j, ∀ x ∈ Icc (-1 : ℝ) 1, pageAngle θ (γ j x) = 0 → mirror θ H (γ j x) = γ j x :=
    fun j x _ h0 => by
      rw [mirror, h0, mul_zero]
      exact h.isPageTurn.2.1 _
  have hside : ∀ j z, (0 ≤ pageAngle θ (e j z) → ∃ y ∈ Icc (-1 : ℝ) 1, e j z = γ j y) ∧
      (pageAngle θ (e j z) ≤ 0 → ∃ y ∈ Icc (-1 : ℝ) 1, e j z = mirror θ H (γ j y)) := fun j z => by
    have h1 := (hang j _ (hre z)).1
    rcases le_total 0 (z : ℂ).im with h0 | h0
    · have h2 := hup j z h0
      rw [h2]
      exact ⟨fun _ => ⟨_, hre z, rfl⟩,
        fun h3 => ⟨_, hre z, (hflat j _ (hre z) (h3.antisymm h1)).symm⟩⟩
    · have h2 := hlow j z h0
      rw [h2, (hmir j _ (hre z)).1]
      exact ⟨fun h3 => ⟨_, hre z, hflat j _ (hre z) (by linarith)⟩, fun _ => ⟨_, hre z, rfl⟩⟩
  have hinj : ∀ i j, i ≠ j → ∀ y ∈ Icc (-1 : ℝ) 1, ∀ y' ∈ Icc (-1 : ℝ) 1, γ i y ≠ γ j y' :=
    fun i j hij y hy y' hy' he => by
      rw [hγ] at he
      exact hij (topArc_injective h ha (hg0 i) hδ ha0 ha1' (hg0 j) (h4 y hy) (h4 y' hy') he).1
  refine ⟨e, he, fun i j hij => disjoint_left.2 ?_, hef, hdisc, fun j t ht => ?_, fun j x hx => ?_⟩
  · rintro _ ⟨z, rfl⟩ ⟨z', hz'⟩
    rcases le_total 0 (pageAngle θ (e i z)) with h0 | h0
    · obtain ⟨y, hy, h1⟩ := (hside i z).1 h0
      obtain ⟨y', hy', h2⟩ := (hside j z').1 (hz' ▸ h0)
      exact hinj i j hij y hy y' hy' (by rw [← h1, ← h2, hz'])
    · obtain ⟨y, hy, h1⟩ := (hside i z).2 h0
      obtain ⟨y', hy', h2⟩ := (hside j z').2 (hz' ▸ h0)
      exact hinj i j hij y hy y' hy' (by
        rw [← (hmir i y hy).2, ← h1, ← hz', h2, (hmir j y' hy').2])
  · have ht' := abs_lt.1 ht
    have h1 : Real.cos (Real.arccos (t / 4)) = t / 4 :=
      Real.cos_arccos ((le_div_iff₀ zero_lt_four).2 (le_trans (by norm_num) ht'.1.le))
          ((div_le_one₀ zero_lt_four).2 (ht'.2.le.trans (by norm_num)))
    refine ⟨Circle.exp (Real.arccos (t / 4)), ?_⟩
    have h2 := hup j (Circle.exp (Real.arccos (t / 4))) (by
      rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
      exact Real.sin_nonneg_of_mem_Icc ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩)
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, h1] at h2
    rw [h2, hγ]
    simp only
    rw [show 4 * (t / 4) = t by ring, topArc, if_pos ht.le]
  · obtain ⟨z, rfl⟩ := hx
    obtain ⟨t, ht, h1⟩ : ∃ t : ℝ, |t| ≤ 4 ∧ (e j z = topArc T H G b δ a (g j) j t ∨
        e j z = mirror θ H (topArc T H G b δ a (g j) j t)) := by
      refine ⟨4 * (z : ℂ).re, h4 _ (hre z), ?_⟩
      rw [← show γ j (z : ℂ).re = topArc T H G b δ a (g j) j (4 * (z : ℂ).re) by rw [hγ]]
      exact (le_total 0 (z : ℂ).im).imp (hup j z) (hlow j z)
    rcases lt_or_ge |t| 1 with h2 | h2
    · rw [topArc, if_pos h2.le, mirror_sidePoint h] at h1
      exact Or.inr (h1.elim (fun h1 => ⟨t, _, h2, Or.inl rfl, h1⟩)
        fun h1 => ⟨t, _, h2, Or.inr rfl, h1⟩)
    · obtain ⟨k, y, hy, rfl⟩ := exists_endHeight_eq h2 ht
      obtain ⟨h3, h5, h6, h7⟩ := hairpin_mem hδ (ha1' (j, k)) hy
      obtain ⟨hE, -⟩ := hairpinEnd_spec hδ (ha1' (j, k))
      rw [topArc_hairpin h ha (hg0 j) k hy.1,
        mirror_rimPoint h
            ⟨neg_lt_iff_pos_add.2 (add_pos_of_nonneg_of_pos h5.1 Real.pi_pos), h5.2.le.trans
            (half_le_self Real.pi_pos.le)⟩] at h1
      have h8 : (hairpin b δ (a (j, k)) y).1 ∈ Ioo b (b + 2 * π - 2 * δ) :=
        ⟨hE.1.trans_le h3.1, h3.2.trans_lt (ha1 (j, k)).2⟩
      refine Or.inl (h1.elim (fun h1 => ⟨_, h8, ⟨by linarith [h5.1, Real.pi_pos], h5.2⟩,
        fun h0 => ?_, h1⟩) fun h1 => ⟨(_, -(hairpin b δ (a (j, k)) y).2), h8, ⟨neg_lt_neg h5.2,
          (neg_nonpos.2 h5.1).trans_lt Real.pi_div_two_pos⟩, fun h0 => ?_, h1⟩)
      · rw [h7 h0]
        exact hE.2
      · exact (h7 (neg_eq_zero.1 h0)).trans_lt hE.2

end Feet

end FurtherProofs.ContactClass

end
