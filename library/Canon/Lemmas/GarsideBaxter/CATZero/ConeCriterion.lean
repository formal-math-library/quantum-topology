import Canon.Lemmas.GarsideBaxter.CATZero.Local

/-!
# The midpoint inequality on a cone

A metric cone has an apex `o` and scalings that follow the law of cosines. Only minimising
geodesics are used. Two facts come from the cone law alone: the middle `m` of `a` and `b`
satisfies the parallelogram identity with the apex, and if `x` and `m` are joined through the
apex then their pairings with every further point are negatively related. Hence the midpoint
inequality can only fail at a point that is seen from the third corner past the apex, and there
it needs no more than unique geodesics.

* `GarsideBaxter.CATZero.IsCone`: the cone law.
* `GarsideBaxter.CATZero.IsCone.sq_dist_mid_le_of_not_short`: the midpoint inequality at a
  point that is not short from the third corner.
* `GarsideBaxter.CATZero.IsCone.sq_dist_le_of_local`: the inequality along a geodesic, from the
  midpoint inequality near the points that are short from the third corner.
* `GarsideBaxter.CATZero.IsCone.isMidpointCN_of_pole`: the criterion.
-/

open Set EMetric

namespace GarsideBaxter.CATZero

variable {C : Type*} [MetricSpace C]

/-- The cone law for an apex `o` and scalings `sm`. -/
structure IsCone (o : C) (sm : ℝ → C → C) : Prop where
  /-- Scaling by `0` gives the apex. -/
  smul_zero : ∀ p, sm 0 p = o
  /-- Scaling by `1` changes nothing. -/
  smul_one : ∀ p, sm 1 p = p
  /-- The law of cosines for two scaled points. -/
  sq_dist_smul : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → ∀ p q,
    dist (sm a p) (sm b q) ^ 2 =
      a * b * dist p q ^ 2 + (a - b) * (a * dist o p ^ 2 - b * dist o q ^ 2)

/-- The pairing of two points, seen from the apex. -/
noncomputable def pairing (o p q : C) : ℝ :=
  (dist o p ^ 2 + dist o q ^ 2 - dist p q ^ 2) / 2

/-- There is at most one geodesic from `x` to `y`. -/
def HasUniqueGeodesic (x y : C) : Prop :=
  ∀ (γ γ' : ℝ → C) (L L' : ℝ), IsGeodesic γ L x y → IsGeodesic γ' L' x y →
    EqOn γ γ' (Icc 0 L)

/-- A geodesic run backwards. -/
theorem isGeodesic_reverse {γ : ℝ → C} {L : ℝ} {x y : C} (h : IsGeodesic γ L x y) :
    IsGeodesic (fun r => γ (L - r)) L y x := by
  refine ⟨h.1, by simp [h.2.2.1], by simp [h.2.1], fun s hs t ht => ?_⟩
  rw [h.2.2.2 _ ⟨sub_nonneg.2 hs.2, by linarith [hs.1]⟩ _ ⟨sub_nonneg.2 ht.2, by linarith [ht.1]⟩,
    sub_sub_sub_cancel_left, abs_sub_comm]

/-- Having a unique geodesic does not depend on the order of the ends. -/
theorem HasUniqueGeodesic.symm {x y : C} (h : HasUniqueGeodesic x y) : HasUniqueGeodesic y x := by
  intro γ γ' L L' hγ hγ' r hr
  have hL : L = L' := by rw [length_eq_dist hγ, length_eq_dist hγ']
  have := h _ _ _ _ (isGeodesic_reverse hγ) (isGeodesic_reverse hγ')
    (x := L - r) ⟨sub_nonneg.2 hr.2, by linarith [hr.1]⟩
  simpa [← hL] using this

/-- Two points are short when the way through the apex is longer than their distance. -/
def IsShort (o x y : C) : Prop :=
  dist x y < dist o x + dist o y

/-- Being short does not depend on the order of the points. -/
theorem isShort_comm {o x y : C} : IsShort o x y ↔ IsShort o y x := by
  rw [IsShort, IsShort, dist_comm, add_comm]

/-- Two points that are not short are exactly as far apart as the way through the apex. -/
theorem dist_eq_of_not_short {o x y : C} (h : ¬ IsShort o x y) :
    dist x y = dist o x + dist o y :=
  le_antisymm ((dist_triangle x o y).trans_eq (by rw [dist_comm x o])) (not_lt.1 h)

/-- A point between two short points is not the apex, and it is short from both of them. -/
theorem IsShort.of_between {o x y z : C} (h : IsShort o x y)
    (hz : dist x z + dist z y = dist x y) : z ≠ o ∧ IsShort o z x := by
  constructor
  · rintro rfl
    rw [IsShort, ← hz, dist_comm x z] at h
    exact lt_irrefl _ h
  · rw [IsShort] at h ⊢
    by_contra! hle
    have h1 := dist_triangle o z y
    rw [dist_comm z x] at hle
    linarith

namespace IsCone

variable {o : C} {sm : ℝ → C → C} (hc : IsCone o sm)
include hc

/-- The squared distance from a point to a scaled one. -/
theorem sq_dist_smul_right {a : ℝ} (ha : 0 ≤ a) (p q : C) :
    dist (sm a p) q ^ 2 = a ^ 2 * dist o p ^ 2 + dist o q ^ 2 - 2 * a * pairing o p q := by
  have h := hc.sq_dist_smul a 1 ha zero_le_one p q
  rw [hc.smul_one] at h
  rw [h, pairing]
  ring

/-- **The parallelogram identity with the apex at the middle of a geodesic.** -/
theorem sq_dist_apex_mid {a b m : C} {h : ℝ} (ha : dist a m = h) (hb : dist m b = h)
    (hab : dist a b = 2 * h) :
    dist o a ^ 2 + dist o b ^ 2 = 2 * dist o m ^ 2 + 2 * h ^ 2 := by
  have key : ∀ l : ℝ, 0 ≤ l → 2 * h ^ 2 ≤
      2 * l ^ 2 * dist o m ^ 2 + dist o a ^ 2 + dist o b ^ 2 -
        2 * l * (pairing o m a + pairing o m b) := by
    intro l hl
    have ht := dist_triangle_left a b (sm l m)
    rw [hab] at ht
    have h0 : 0 ≤ h := ha ▸ dist_nonneg
    nlinarith [hc.sq_dist_smul_right hl m a, hc.sq_dist_smul_right hl m b,
      sq_nonneg (dist (sm l m) a - dist (sm l m) b),
      pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ 2 * h) ht 2]
  have hS : 2 * (pairing o m a + pairing o m b) =
      2 * dist o m ^ 2 + dist o a ^ 2 + dist o b ^ 2 - 2 * h ^ 2 := by
    rw [pairing, pairing, dist_comm m a, ha, hb]
    ring
  rcases (dist_nonneg : 0 ≤ dist o m).eq_or_lt with hm | hm
  · obtain rfl : o = m := dist_eq_zero.1 hm.symm
    rw [dist_comm o a, ha, hb, dist_self]
    ring
  -- the quadratic in `l` is least at `l = 1`
  set E := dist o a ^ 2 + dist o b ^ 2 - 2 * dist o m ^ 2 - 2 * h ^ 2 with hE
  have hl : 0 ≤ 1 + E / (4 * dist o m ^ 2) := by
    have := key 0 le_rfl
    have hM : 0 < dist o m ^ 2 := by positivity
    rw [one_add_div (by positivity)]
    exact div_nonneg (by linarith) (by positivity)
  have h1 := key _ hl
  have h2 : (2 * (1 + E / (4 * dist o m ^ 2)) ^ 2 * dist o m ^ 2 + dist o a ^ 2 +
      dist o b ^ 2 - 2 * (1 + E / (4 * dist o m ^ 2)) * (pairing o m a + pairing o m b)) -
      2 * h ^ 2 = -(E ^ 2 / (8 * dist o m ^ 2)) := by
    rw [mul_comm 2 (1 + _), mul_assoc _ (2 : ℝ) (pairing o m a + pairing o m b), hS, hE]
    field_simp
    ring
  have h3 : E ^ 2 / (8 * dist o m ^ 2) ≤ 0 := by linarith
  have h4 : E ^ 2 ≤ 0 := by
    rwa [div_le_iff₀ (by positivity), zero_mul] at h3
  nlinarith [pow_eq_zero_iff (n := 2) two_ne_zero |>.1 (le_antisymm h4 (sq_nonneg E))]

/-- **Opposite points.** If `x` and `m` are joined through the apex, their pairings with any
third point, divided by their norms, add up to at most `0`. -/
theorem pairing_add_le {x m : C} (hx : x ≠ o) (hm : m ≠ o) (h : ¬ IsShort o x m) (y : C) :
    dist o m * pairing o x y + dist o x * pairing o m y ≤ 0 := by
  have hX : 0 < dist o x := dist_pos.2 hx.symm
  have hM : 0 < dist o m := dist_pos.2 hm.symm
  by_contra! hpos
  -- far out along the two rays
  set S := dist o m * pairing o x y + dist o x * pairing o m y
  set N := dist o y ^ 2 / S + 1 with hN
  have hN0 : 0 < N := by positivity
  set a := N * dist o m
  set b := N * dist o x
  have h1 := hc.sq_dist_smul a b (by positivity) (by positivity) x m
  have h2 := hc.sq_dist_smul_right (a := a) (by positivity) x y
  have h3 := hc.sq_dist_smul_right (a := b) (by positivity) m y
  have ht := pow_le_pow_left₀ dist_nonneg
    (dist_triangle_right (sm a x) (sm b m) y) 2
  rw [h1, dist_eq_of_not_short h] at ht
  have hsq := sq_nonneg (dist (sm a x) y - dist (sm b m) y)
  have hge : N * S ≤ dist o y ^ 2 := by
    simp only [a, b, S] at ht h2 h3 hsq ⊢
    nlinarith
  rw [hN, add_mul, div_mul_cancel₀ _ hpos.ne'] at hge
  linarith

/-- **The midpoint inequality at a point that is not short from the third corner.** -/
theorem sq_dist_mid_le_of_not_short {p a b m : C} {h : ℝ} (ha : dist a m = h)
    (hb : dist m b = h) (hab : dist a b = 2 * h) (hp : ¬ IsShort o p m) :
    dist p m ^ 2 + h ^ 2 ≤ (dist p a ^ 2 + dist p b ^ 2) / 2 := by
  have hap := hc.sq_dist_apex_mid ha hb hab
  rw [dist_eq_of_not_short hp]
  rcases eq_or_ne p o with rfl | hpo
  · rw [dist_self, zero_add]
    linarith
  rcases eq_or_ne m o with rfl | hmo
  · rw [dist_comm a m] at ha
    rcases (hb ▸ dist_nonneg : (0 : ℝ) ≤ h).eq_or_lt with h0 | h0
    · obtain rfl : m = a := dist_eq_zero.1 (ha.trans h0.symm)
      obtain rfl : m = b := dist_eq_zero.1 (hb.trans h0.symm)
      rw [dist_self, add_zero, ← h0, dist_comm p m]
      linarith
    have key := hc.pairing_add_le (x := a) (m := b) (by rintro rfl; simp at ha; linarith)
      (by rintro rfl; simp at hb; linarith)
      (by rw [IsShort, ha, hb, hab, not_lt]; linarith) p
    rw [ha, hb, ← mul_add, pairing, pairing, ha, hb, dist_comm a p, dist_comm b p] at key
    rw [dist_self]
    nlinarith
  have hM : 0 < dist o m := dist_pos.2 hmo.symm
  have ka := hc.pairing_add_le hpo hmo hp a
  have kb := hc.pairing_add_le hpo hmo hp b
  simp only [pairing] at ka kb
  rw [dist_comm m a, ha] at ka
  rw [hb] at kb
  have hfin : dist o m * ((dist o p + dist o m) ^ 2 + h ^ 2) ≤
      dist o m * ((dist p a ^ 2 + dist p b ^ 2) / 2) := by nlinarith
  exact le_of_mul_le_mul_left hfin hM

/-- **The inequality along a geodesic** from its local form at the points short from `p`. -/
theorem sq_dist_le_of_local {p x y : C} {γ : ℝ → C} {L : ℝ} (hγ : IsGeodesic γ L x y)
    (hloc : ∀ c ∈ Ioo (0 : ℝ) L, IsShort o p (γ c) → ∃ δ > 0, ∀ h ∈ Ioc (0 : ℝ) δ, h ≤ c →
      c + h ≤ L →
        dist p (γ c) ^ 2 + h ^ 2 ≤ (dist p (γ (c - h)) ^ 2 + dist p (γ (c + h)) ^ 2) / 2)
    {s : ℝ} (hs : s ∈ Icc 0 L) :
    dist p (γ s) ^ 2 ≤ (1 - s / L) * dist p x ^ 2 + s / L * dist p y ^ 2 -
      s / L * (1 - s / L) * L ^ 2 := by
  have key := le_chord_sub_of_local_midpoint (g := fun u => dist p (γ u) ^ 2)
    (((continuous_const.dist continuous_id).comp_continuousOn (continuousOn_geodesic hγ)).pow 2)
    (fun c hcL => ?_) hs
  · simpa only [hγ.2.1, hγ.2.2.1] using key
  by_cases hsh : IsShort o p (γ c)
  · exact hloc c hcL hsh
  refine ⟨1, one_pos, fun h hh h1 h2 => ?_⟩
  have m1 : c - h ∈ Icc 0 L := ⟨sub_nonneg.2 h1, by linarith [hh.1, hcL.2]⟩
  have m2 : c + h ∈ Icc 0 L := ⟨by linarith [hh.1, hcL.1], h2⟩
  have mc : c ∈ Icc 0 L := ⟨hcL.1.le, hcL.2.le⟩
  refine hc.sq_dist_mid_le_of_not_short ?_ ?_ ?_ hsh
  · rw [dist_geodesic hγ m1 mc, abs_of_nonpos (by linarith [hh.1])]
    ring
  · rw [dist_geodesic hγ mc m2, abs_of_nonpos (by linarith [hh.1])]
    ring
  · rw [dist_geodesic hγ m1 m2, abs_of_nonpos (by linarith [hh.1])]
    ring

/-- **Short pairs have unique geodesics.** Suppose that `pole` is a predicate such that geodesics
from a pole to a short point are unique, and geodesics with short ends and no pole inside are
unique. A pole on one geodesic between short points then lies on every other one, by the
inequality along that one. -/
theorem hasUniqueGeodesic_of_pole (pole : C → Prop)
    (hpole : ∀ z y, pole z → IsShort o z y → HasUniqueGeodesic z y)
    (hfree : ∀ (x y : C) (γ γ' : ℝ → C) (L : ℝ), IsShort o x y → IsGeodesic γ L x y →
      IsGeodesic γ' L x y → (∀ s ∈ Ioo 0 L, ¬ pole (γ s)) → (∀ s ∈ Ioo 0 L, ¬ pole (γ' s)) →
        EqOn γ γ' (Icc 0 L))
    (hloc : ∀ (p x y : C) (γ : ℝ → C) (L : ℝ), IsGeodesic γ L x y →
      (∀ t, IsShort o p t → HasUniqueGeodesic p t) → ∀ c ∈ Ioo (0 : ℝ) L, IsShort o p (γ c) →
        ∃ δ > 0, ∀ h ∈ Ioc (0 : ℝ) δ, h ≤ c → c + h ≤ L →
          dist p (γ c) ^ 2 + h ^ 2 ≤ (dist p (γ (c - h)) ^ 2 + dist p (γ (c + h)) ^ 2) / 2)
    {x y : C} (hxy : IsShort o x y) : HasUniqueGeodesic x y := by
  have main : ∀ (γ γ' : ℝ → C) (L : ℝ), IsGeodesic γ L x y → IsGeodesic γ' L x y →
      ∀ c ∈ Ioo 0 L, pole (γ c) → EqOn γ γ' (Icc 0 L) := by
    intro γ γ' L hγ hγ' c hcL hz
    have mc : c ∈ Icc 0 L := ⟨hcL.1.le, hcL.2.le⟩
    have d1 := dist_left_geodesic hγ mc
    have d2 := dist_geodesic_right hγ mc
    have hd : dist x (γ c) + dist (γ c) y = dist x y := by
      rw [d1, d2, ← length_eq_dist hγ]
      ring
    -- the pole is on the second geodesic
    have hle := hc.sq_dist_le_of_local hγ'
      (hloc (γ c) x y γ' L hγ' fun t => hpole (γ c) t hz) mc
    rw [dist_comm (γ c) x, d1, d2] at hle
    have hL0 : L ≠ 0 := by linarith [hcL.1, hcL.2]
    rw [show (1 - c / L) * c ^ 2 + c / L * (L - c) ^ 2 - c / L * (1 - c / L) * L ^ 2 = 0 by
      field_simp
      ring] at hle
    have hcc : γ c = γ' c :=
      dist_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 (le_antisymm hle (sq_nonneg _)))
    have hsx : IsShort o (γ c) x := (hxy.of_between hd).2
    have hsy : IsShort o (γ c) y := ((isShort_comm.1 hxy).of_between
      (by rw [dist_comm y (γ c), dist_comm (γ c) x, dist_comm y x, add_comm, hd])).2
    intro r hr
    rcases le_total r c with hrc | hrc
    · have g1 := isGeodesic_shift hγ le_rfl hcL.1.le hcL.2.le
      have g1' := isGeodesic_shift hγ' le_rfl hcL.1.le hcL.2.le
      rw [hγ.2.1, sub_zero] at g1
      rw [hγ'.2.1, sub_zero, ← hcc] at g1'
      have h := (hpole _ _ hz hsx).symm _ _ _ _ g1 g1'
      simpa using h (show r ∈ Icc 0 c from ⟨hr.1, hrc⟩)
    · have g1 := isGeodesic_shift hγ hcL.1.le hcL.2.le le_rfl
      have g1' := isGeodesic_shift hγ' hcL.1.le hcL.2.le le_rfl
      rw [hγ.2.2.1] at g1
      rw [hγ'.2.2.1, ← hcc] at g1'
      have h := hpole _ _ hz hsy _ _ _ _ g1 g1'
      simpa using h (show r - c ∈ Icc 0 (L - c) from ⟨sub_nonneg.2 hrc, by linarith [hr.2]⟩)
  intro γ γ' L L' hγ hγ'
  obtain rfl : L = L' := by rw [length_eq_dist hγ, length_eq_dist hγ']
  by_cases h1 : ∃ c ∈ Ioo 0 L, pole (γ c)
  · obtain ⟨c, hcL, hz⟩ := h1
    exact main γ γ' L hγ hγ' c hcL hz
  by_cases h2 : ∃ c ∈ Ioo 0 L, pole (γ' c)
  · obtain ⟨c, hcL, hz⟩ := h2
    exact (main γ' γ L hγ' hγ c hcL hz).symm
  push Not at h1 h2
  exact hfree x y γ γ' L hxy hγ hγ' h1 h2

/-- **The cone criterion.** A cone in which the local inequality follows from unique geodesics,
with unique geodesics from every pole and between short points with no pole inside, satisfies
the midpoint inequality. -/
theorem isMidpointCN_of_pole (pole : C → Prop)
    (hpole : ∀ z y, pole z → IsShort o z y → HasUniqueGeodesic z y)
    (hfree : ∀ (x y : C) (γ γ' : ℝ → C) (L : ℝ), IsShort o x y → IsGeodesic γ L x y →
      IsGeodesic γ' L x y → (∀ s ∈ Ioo 0 L, ¬ pole (γ s)) → (∀ s ∈ Ioo 0 L, ¬ pole (γ' s)) →
        EqOn γ γ' (Icc 0 L))
    (hloc : ∀ (p x y : C) (γ : ℝ → C) (L : ℝ), IsGeodesic γ L x y →
      (∀ t, IsShort o p t → HasUniqueGeodesic p t) → ∀ c ∈ Ioo (0 : ℝ) L, IsShort o p (γ c) →
        ∃ δ > 0, ∀ h ∈ Ioc (0 : ℝ) δ, h ≤ c → c + h ≤ L →
          dist p (γ c) ^ 2 + h ^ 2 ≤ (dist p (γ (c - h)) ^ 2 + dist p (γ (c + h)) ^ 2) / 2) :
    IsMidpointCN C := by
  intro z x y γ L hγ
  have huniq : ∀ t, IsShort o z t → HasUniqueGeodesic z t := fun t ht =>
    hc.hasUniqueGeodesic_of_pole pole hpole hfree hloc ht
  have hL := hγ.1
  have h := hc.sq_dist_le_of_local hγ (hloc z x y γ L hγ huniq)
    (s := L / 2) ⟨by linarith, by linarith⟩
  simp only [← dist_edist]
  rcases hL.eq_or_lt with rfl | hpos
  · obtain rfl : x = y := by
      have := hγ.2.2.1
      rw [hγ.2.1] at this
      exact this
    simp [hγ.2.1]
  · rw [show L / 2 / L = 1 / 2 by field_simp] at h
    linear_combination h

end IsCone

end GarsideBaxter.CATZero
