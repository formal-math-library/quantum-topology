/-
Pairs of planes recognised from their reflections and a few points at infinity.
-/
import Canon.Lemmas.Hyperbolic.Reflection.CapFamily
import Canon.Lemmas.Kleinian.ConicalCriterion

/-!
# Pairs of planes

In a discrete group the product of the reflections in two planes that cross fixes a point, so it
has finite order. If it has infinite order the planes have product of absolute value at least one,
and a point of each cap beyond the other plane and two points of one circle outside the other cap
show that the caps are disjoint. An open set invariant under a reflection whose frontier lies on
the circle of the plane is dense.

## Main results

* `Hyperbolic.Wall.exists_value_eq_zero_pair`: planes with product less than one in absolute value
  meet.
* `Hyperbolic.Wall.one_le_abs_inner`: reflections with product of infinite order.
* `Hyperbolic.Wall.disjoint_cap_of_points`: recognition of disjoint caps.
* `Hyperbolic.Wall.closure_eq_univ_of_frontier`: invariant sets bounded by the circle.
-/

open Set Filter Topology Complex ComplexConjugate
open scoped OnePoint MatrixGroups

noncomputable section

namespace Hyperbolic

namespace Wall

variable {u v : Wall}

/-- Two planes with product less than one in absolute value meet. -/
theorem exists_value_eq_zero_pair (h : |u.inner v| < 1) :
    ∃ q, u.value q = 0 ∧ v.value q = 0 := by
  set c := u.inner v with hc
  obtain ⟨h₁, h₂⟩ := abs_lt.1 h
  set s := √(1 - c ^ 2)
  have hs : s ^ 2 = 1 - c ^ 2 := Real.sq_sqrt (by nlinarith)
  have hs0 : s ≠ 0 := fun h0 => by rw [h0] at hs; nlinarith
  let t : Wall :=
    { a := (v.a - c * u.a) / s
      b := (v.b - c * u.b) / s
      d := (v.d - c * u.d) / s
      normal := by
        have hu := u.normal
        have hv := v.normal
        simp only [inner, normSq_apply, mul_re, mul_im, sub_re, sub_im, conj_re, conj_im,
          ofReal_re, ofReal_im, div_ofReal_re, div_ofReal_im] at hc hu hv ⊢
        field_simp
        linear_combination hv + c ^ 2 * hu + 2 * c * hc - hs }
  have hval : ∀ p, v.value p = s * t.value p + c * u.value p := fun p => by
    simp only [value, t, map_div₀, map_sub, map_mul, conj_ofReal, sub_mul, div_mul_eq_mul_div,
      div_ofReal_re, sub_re, mul_assoc, re_ofReal_mul]
    field_simp
    ring
  have hut : u.inner t = 0 := by
    have hu := u.normal
    simp only [inner, t, normSq_apply, mul_re, mul_im, sub_re, sub_im, conj_re, conj_im,
      ofReal_re, ofReal_im, div_ofReal_re, div_ofReal_im] at hc hu ⊢
    field_simp
    linear_combination -2 * hc - 2 * c * hu
  obtain ⟨q₁, hq₁, -⟩ := t.exists_value_eq_zero (UpperHalfSpace.mk 0 1 one_pos)
  obtain ⟨q, hq, k, -, hk⟩ := u.exists_value_eq_zero q₁
  exact ⟨q, hq, by rw [hval, hk, hq, hut, hq₁]; ring⟩

/-- **Reflections whose product has infinite order** in a discrete group: the planes do not
cross. -/
theorem one_le_abs_inner {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}
    [DiscreteTopology (Γ.comap moebius)] (hΓ : u.refl * v.refl ∈ Γ)
    (hinf : ¬ IsOfFinOrder (u.refl * v.refl)) : 1 ≤ |u.inner v| := by
  by_contra! h
  obtain ⟨q, hu, hv⟩ := exists_value_eq_zero_pair h
  obtain ⟨A, hA⟩ : ∃ A : SL(2, ℂ), moebius A = u.refl * v.refl :=
    ⟨u.reflMatrix * Matrix.SpecialLinearGroup.map (starRingEnd ℂ) v.reflMatrix, by
      rw [map_mul, ← reflection_mul_moebius_mul_reflection, refl, refl]
      simp only [mul_assoc]⟩
  have hq : ∀ n : ℕ, (A ^ n) • q = q := fun n => by
    induction n with
    | zero => rw [pow_zero, one_smul]
    | succ n ih =>
      rw [pow_succ, mul_smul, show A • q = moebius A q from rfl, hA, IsometryEquiv.mul_apply,
        refl_eq_self hv, refl_eq_self hu, ih]
  refine hinf ?_
  by_contra hinf'
  have hinj : Function.Injective fun n : ℕ => A ^ n := fun m n e =>
    injective_pow_iff_not_isOfFinOrder.2 hinf' (by
      simpa only [map_pow, hA] using congrArg moebius e)
  refine Set.infinite_range_of_injective hinj ((Kleinian.finite_dist_basePoint_le (Γ.comap moebius)
    (2 * dist UpperHalfSpace.basePoint q)).subset ?_)
  rintro _ ⟨n, rfl⟩
  refine ⟨Subgroup.mem_comap.2 (by rw [map_pow, hA]; exact pow_mem hΓ n), ?_⟩
  have hd := (moebius (A ^ n)).dist_eq q UpperHalfSpace.basePoint
  change dist ((A ^ n) • q) ((A ^ n) • UpperHalfSpace.basePoint) = _ at hd
  rw [hq] at hd
  linarith [dist_triangle UpperHalfSpace.basePoint q ((A ^ n) • UpperHalfSpace.basePoint),
    dist_comm q UpperHalfSpace.basePoint]

/-- Planes of product at most `-1`, not the two sides of one plane, have ideal values with
nonzero sum at all points of the sphere but one. -/
theorem subsingleton_setOf_idealValue_add_eq_zero (h : u.inner v ≤ -1) (hne : v ≠ u.neg) :
    {w | u.idealValue w + v.idealValue w = 0}.Subsingleton := by
  have hu := u.normal
  have hv := v.normal
  set A := u.a + v.a
  set B := u.b + v.b
  set D := u.d + v.d
  have hB : normSq B ≤ A * D := by
    simp only [A, B, D, inner, normSq_apply, add_re, add_im, mul_re, conj_re, conj_im] at h hu hv ⊢
    nlinarith
  rcases eq_or_ne A 0 with hA | hA
  · have hB0 : B = 0 := normSq_eq_zero.1 (le_antisymm (by simpa [hA] using hB) (normSq_nonneg B))
    intro w hw w' hw'
    suffices ∀ z, u.idealValue z + v.idealValue z = 0 → z = ∞ by rw [this w hw, this w' hw']
    intro z hz
    induction z using OnePoint.rec with
    | infty => rfl
    | coe y =>
      refine absurd ?_ hne
      have ha : v.a = -u.a := by linarith
      have hb : v.b = -u.b := eq_neg_of_add_eq_zero_right hB0
      simp only [idealValue_coe, boundaryValue, ha, hb, map_neg, neg_mul, neg_re] at hz
      exact Wall.ext ha hb (show v.d = -u.d by linarith)
  · intro w hw w' hw'
    suffices ∀ z, u.idealValue z + v.idealValue z = 0 → z = ((-B / A : ℂ) : OnePoint ℂ) by
      rw [this w hw, this w' hw']
    intro z hz
    induction z using OnePoint.rec with
    | infty => exact absurd hz hA
    | coe y =>
      have e : normSq ((A : ℂ) * y + B) + (A * D - normSq B) =
          A * (u.boundaryValue y + v.boundaryValue y) := by
        simp only [A, B, D, boundaryValue, normSq_apply, add_re, add_im, mul_re, mul_im, conj_re,
          conj_im, ofReal_re, ofReal_im]
        ring
      simp only [idealValue_coe] at hz
      rw [hz, mul_zero] at e
      have h0 : (A : ℂ) * y + B = 0 :=
        normSq_eq_zero.1 (le_antisymm (by linarith) (normSq_nonneg _))
      rw [OnePoint.coe_eq_coe, eq_div_iff (ofReal_ne_zero.2 hA)]
      linear_combination h0

/-- Planes of product at most `-1` have ideal values with sum of one sign. -/
theorem idealValue_add_nonneg_or_nonpos (h : u.inner v ≤ -1) :
    (∀ w, 0 ≤ u.idealValue w + v.idealValue w) ∨
      v ≠ u.neg ∧ ∀ w, u.idealValue w + v.idealValue w ≤ 0 := by
  by_cases hne : v = u.neg
  · exact Or.inl fun w => by rw [hne, idealValue_neg, add_neg_cancel]
  obtain ⟨o, ho⟩ : ∃ o, u.value o + v.value o ≠ 0 := by
    by_contra! h0
    exact hne (ext_of_value fun p => by rw [value_neg]; linarith [h0 p])
  rcases lt_or_gt_of_ne ho with ho | ho
  · refine Or.inr ⟨hne, fun w => ?_⟩
    have := idealValue_add_nonneg (u := u.neg) (v := v.neg) (o := o)
      (by convert h using 1; simp only [inner, neg, map_neg, neg_mul_neg])
      (by rw [value_neg, value_neg]; linarith) w
    rw [idealValue_neg, idealValue_neg] at this
    linarith
  · exact Or.inl (idealValue_add_nonneg h ho)

/-- **Recognition of disjoint caps**: the planes do not cross, each cap has a point beyond the
other plane, and two points of one circle are outside the other cap. -/
theorem disjoint_cap_of_points (h : 1 ≤ |u.inner v|) {x y p q : OnePoint ℂ}
    (hxv : x ∈ v.cap) (hxu : x ∈ u.neg.cap) (hyu : y ∈ u.cap) (hyv : y ∈ v.neg.cap)
    (hpq : p ≠ q) (hp : u.idealValue p = 0) (hq : u.idealValue q = 0)
    (hpv : p ∉ v.cap) (hqv : q ∉ v.cap) : Disjoint u.cap v.cap := by
  replace hxv : v.idealValue x < 0 := hxv
  replace hxu : u.neg.idealValue x < 0 := hxu
  replace hyu : u.idealValue y < 0 := hyu
  replace hyv : v.neg.idealValue y < 0 := hyv
  replace hpv : 0 ≤ v.idealValue p := not_lt.1 hpv
  replace hqv : 0 ≤ v.idealValue q := not_lt.1 hqv
  rw [idealValue_neg] at hxu hyv
  rcases le_abs'.1 h with hc | hc
  · rcases idealValue_add_nonneg_or_nonpos hc with hs | ⟨hne, hs⟩
    · refine Set.disjoint_left.2 fun w (hu : u.idealValue w < 0) (hv : v.idealValue w < 0) => ?_
      linarith [hs w]
    · exact absurd (subsingleton_setOf_idealValue_add_eq_zero hc hne
        (show _ = 0 by linarith [hs p]) (show _ = 0 by linarith [hs q])) hpq
  · have hc' : u.inner v.neg ≤ -1 := by
      have e : u.inner v.neg = -u.inner v := by
        simp only [inner, neg, mul_neg, neg_re]
        ring
      linarith
    rcases idealValue_add_nonneg_or_nonpos hc' with hs | ⟨-, hs⟩
    · linarith [hs y, idealValue_neg v y]
    · linarith [hs x, idealValue_neg v x]

/-- An open set mapped into itself by a reflection, with frontier on the circle of the plane, is
dense. -/
theorem closure_eq_univ_of_frontier {U : Set (OnePoint ℂ)} (hU : IsOpen U) (hne : U.Nonempty)
    (hinv : MapsTo (sphereMap u.refl) U U)
    (hfr : ∀ w ∈ frontier U, sphereMap u.refl w = w) : closure U = univ := by
  have key : ∀ s : Wall, s.refl = u.refl → (s.cap ∩ U).Nonempty → s.cap ⊆ U := fun s hs hmeet =>
    s.isPreconnected_cap.subset_of_closure_inter_subset hU hmeet fun w ⟨hw, hws⟩ => by
      by_contra hwU
      have h := hfr w (by rw [hU.frontier_eq]; exact ⟨hw, hwU⟩)
      rw [← hs, sphereMap_refl_eq_self_iff] at h
      exact (show s.idealValue w < 0 from hws).ne h
  have cross : ∀ s : Wall, s.refl = u.refl → ∀ w ∈ s.cap ∩ U,
      sphereMap u.refl w ∈ s.neg.cap ∩ U := fun s hs w ⟨hws, hwU⟩ => by
    refine ⟨?_, hinv hwU⟩
    obtain ⟨k, hk, e⟩ := s.exists_idealValue_sphereMap_refl w
    show s.neg.idealValue _ < 0
    rw [← hs, idealValue_neg, e, inner_self]
    have : s.idealValue w < 0 := hws
    nlinarith
  obtain ⟨x, hx⟩ := hne
  have hcap : (u.cap ∩ U).Nonempty := by
    rcases lt_trichotomy (u.idealValue x) 0 with h | h | h
    · exact ⟨x, h, hx⟩
    · obtain ⟨y, hyU, hy⟩ := mem_closure_iff.1 (u.mem_closure_cap h) U hU hx
      exact ⟨y, hy, hyU⟩
    · have hxn : x ∈ u.neg.cap ∩ U := ⟨by simp [cap, idealValue_neg, h], hx⟩
      have hnn : u.neg.neg = u := Wall.ext (by simp [neg]) (by simp [neg]) (by simp [neg])
      exact ⟨_, by simpa only [hnn] using cross u.neg u.refl_neg x hxn⟩
  obtain ⟨w, hw⟩ := hcap
  have h₁ := key u rfl ⟨w, hw⟩
  have h₂ := key u.neg u.refl_neg ⟨_, cross u rfl w hw⟩
  refine eq_univ_of_forall fun z => ?_
  rcases lt_trichotomy (u.idealValue z) 0 with h | h | h
  · exact subset_closure (h₁ h)
  · exact closure_mono h₁ (u.mem_closure_cap h)
  · exact subset_closure (h₂ (by simp [cap, idealValue_neg, h]))

end Wall

end Hyperbolic
