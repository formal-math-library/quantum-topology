/-
Two regular ideal tetrahedra that fill a hyperbolic 3-manifold.
-/
import Canon.Lemmas.Hyperbolic.CuspTorus
import Canon.Lemmas.Hyperbolic.StructureHausdorff
import Canon.Lemmas.FurtherTheorems.FigureEightComplement.Fold
import Canon.Lemmas.FurtherTheorems.FigureEightComplement.Group

/-!
# The two tetrahedra of the ideal triangulation

The orbit space of the group of the figure-eight knot is filled by two regular ideal tetrahedra.
With barycentric coordinates on them, they are glued in the pattern of the ideal triangulation, and
the vertices become the point at infinity of the one-point compactification.

## Main definitions

* `FurtherTheorems.FigureEight.place`: the two tetrahedra in the compactified orbit space.

## Main results

* `FurtherTheorems.FigureEight.place_slide`: the gluing of the sides.
* `FurtherTheorems.FigureEight.eqvGen_of_proj_eq`: there are no other identifications.
* `FurtherTheorems.FigureEight.continuous_place`
-/

noncomputable section

open Hyperbolic Topology
open scoped OnePoint

namespace FurtherTheorems.FigureEight

/-- The orbit space of the group. -/
abbrev Orbits : Type := MulAction.orbitRel.Quotient group Hyperbolic.UpperHalfSpace

theorem form_smul (c : ℝ) (x : Fin 4 → ℝ) : form (c • x) = c ^ 2 * form x := by
  simp only [form, Fin.sum_univ_four, Pi.smul_apply, smul_eq_mul]
  ring

theorem sum_smul (c : ℝ) (x : Fin 4 → ℝ) : ∑ j, (c • x) j = c * ∑ j, x j := by
  simp [Finset.mul_sum]

/-- The factor that makes a vector one of coordinates of a point. -/
def factor (y : Fin 4 → ℝ) : ℝ := √(2 / 3 / form y)

theorem factor_pos {y : Fin 4 → ℝ} (h : 0 < form y) : 0 < factor y :=
  Real.sqrt_pos.2 (by positivity)

theorem form_factor_smul {y : Fin 4 → ℝ} (h : 0 < form y) : form (factor y • y) = 2 / 3 := by
  rw [form_smul, factor, Real.sq_sqrt (by positivity), div_mul_cancel₀ _ h.ne']

/-- The crossing from the first tetrahedron to the one of a truth value. -/
def start (t : Bool) : List (Fin 4) := if t then [0] else []

/-- A point of one of the two tetrahedra. -/
def tile (t : Bool) (y : Fin 4 → ℝ) : Hyperbolic.UpperHalfSpace :=
  have : Nonempty Hyperbolic.UpperHalfSpace := ⟨Hyperbolic.UpperHalfSpace.mk 0 1 one_pos⟩
  Function.invFun coord (act ℝ (start t) (factor y • y))

theorem coord_tile (t : Bool) {y : Fin 4 → ℝ} (hs : 0 < ∑ j, y j) (hf : 0 < form y) :
    coord (tile t y) = act ℝ (start t) (factor y • y) := by
  have : Nonempty Hyperbolic.UpperHalfSpace := ⟨Hyperbolic.UpperHalfSpace.mk 0 1 one_pos⟩
  refine Function.invFun_eq (exists_coord_eq (sum_act_pos ?_ ?_ _) ?_)
  · rw [sum_smul]
    exact mul_pos (factor_pos hf) hs
  · rw [form_factor_smul hf]
    norm_num
  · rw [form_act, form_factor_smul hf]

theorem proj_eq_iff {p q : Hyperbolic.UpperHalfSpace} : model.proj p = model.proj q ↔
    ∃ w : List (Fin 4), Even w.length ∧ act ℝ w (coord q) = coord p := by
  constructor
  · intro h
    obtain ⟨⟨g, w, hw, hg⟩, h⟩ := Quotient.exact h
    exact ⟨w, hw, by rw [← hg, ← h]; rfl⟩
  · rintro ⟨w, hw, h⟩
    obtain ⟨g, hg⟩ := exists_isometry w
    exact Quotient.sound ⟨⟨g, w, hw, hg⟩, coord_injective ((hg q).trans h)⟩

/-- The two tetrahedra in the one-point compactification of the orbit space. -/
def place (t : Bool) (y : Fin 4 → ℝ) : OnePoint Orbits :=
  if 0 < form y then (model.proj (tile t y) : OnePoint Orbits) else ∞

theorem form_slide {i : Fin 4} {y : Fin 4 → ℝ} (hi : y i = 0) : form (y ∘ slide i) = form y := by
  rw [← cross_of_eq_zero hi, form_cross]

theorem sum_slide {i : Fin 4} {y : Fin 4 → ℝ} (hi : y i = 0) :
    ∑ j, (y ∘ slide i) j = ∑ j, y j := by
  rw [← cross_of_eq_zero hi, sum_cross, add_assoc i, show (2 : Fin 4) + 2 = 0 from rfl, add_zero, hi,
    add_zero]

/-- **The gluing of the sides.** -/
theorem place_slide (t : Bool) {i : Fin 4} {y : Fin 4 → ℝ} (hi : y i = 0) (hs : 0 < ∑ j, y j) :
    place (!t) (y ∘ slide i) = place t y := by
  rw [place, place, form_slide hi]
  split_ifs with hf
  · refine congrArg _ (proj_eq_iff.2 ⟨start (!t) ++ (i + 2) :: back (start t), ?_, ?_⟩)
    · cases t <;> simp [start, back]
    · rw [coord_tile t hs hf, coord_tile (!t) (by rwa [sum_slide hi]) (by rwa [form_slide hi]),
        act_append, act_cons, Module.End.mul_apply, Module.End.mul_apply,
        ← Module.End.mul_apply (act ℝ (back _)), act_back_mul, Module.End.one_apply, map_smul,
        cross_of_eq_zero hi, factor, factor, form_slide hi]
  · rfl

/-- **There are no other identifications.** -/
theorem eqvGen_of_proj_eq {t t' : Bool} {y y' : Fin 4 → ℝ} (hy : ∀ j, 0 ≤ y j)
    (hy' : ∀ j, 0 ≤ y' j) (hs : 0 < ∑ j, y j) (hs' : 0 < ∑ j, y' j) (hf : 0 < form y)
    (hf' : 0 < form y') (h : model.proj (tile t y) = model.proj (tile t' y')) :
    Relation.EqvGen Step (t, factor y • y) (t', factor y' • y') := by
  obtain ⟨w, hw, h⟩ := proj_eq_iff.1 h
  rw [coord_tile t hs hf, coord_tile t' hs' hf'] at h
  have h1 := (eqvGen_and_act_eq (w := back (start t) ++ (w ++ start t'))
    (y := factor y • y) (y' := factor y' • y')
    (fun j => mul_nonneg (factor_pos hf).le (hy j)) (fun j => mul_nonneg (factor_pos hf').le (hy' j))
    (by rw [form_factor_smul hf]; norm_num)
    (by rw [act_append, act_append, Module.End.mul_apply, Module.End.mul_apply, h,
      ← Module.End.mul_apply, act_back_mul, Module.End.one_apply]) t).1
  convert h1
  have hw' : ¬ Odd w.length := by simpa using hw
  cases t <;> cases t' <;> simp [start, back, Nat.odd_add_one, hw, hw', parity_simps]

open FurtherTheory.FiveTwoCollapse (Bary)

variable {A : Type*} {r : Bool → ℝ → ℝ → ℝ → ℝ → A}

/-- Functions that agree on the glued sides agree on glued points. -/
theorem IdealGlued.eq_of_eq_zero (h : IdealGlued r) (t : Bool) {y : Fin 4 → ℝ} {i : Fin 4}
    (hy : Bary (y 0) (y 1) (y 2) (y 3)) (hi : y i = 0) :
    r (!t) (y (slide i 0)) (y (slide i 1)) (y (slide i 2)) (y (slide i 3)) =
      r t (y 0) (y 1) (y 2) (y 3) := by
  obtain ⟨h0, h1, h2, h3, hs⟩ := hy
  cases t <;> fin_cases i <;> simp only [slide, Matrix.cons_val, Bool.not_true, Bool.not_false,
    Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hi ⊢ <;> rw [hi]
  · exact (h.f0 ⟨le_rfl, h1, h2, h3, by linarith⟩).symm
  · exact (h.f1 ⟨le_rfl, h0, h2, h3, by linarith⟩).symm
  · exact (h.f2 ⟨le_rfl, h0, h1, h3, by linarith⟩).symm
  · exact (h.f3 ⟨le_rfl, h0, h1, h2, by linarith⟩).symm
  · exact h.f2 ⟨le_rfl, h1, h2, h3, by linarith⟩
  · exact h.f3 ⟨le_rfl, h0, h2, h3, by linarith⟩
  · exact h.f0 ⟨le_rfl, h0, h1, h3, by linarith⟩
  · exact h.f1 ⟨le_rfl, h0, h1, h2, by linarith⟩

/-- All vertices are glued to one point. -/
theorem IdealGlued.vertex_eq (h : IdealGlued r) (t : Bool) (i : Fin 4) :
    r t ((Pi.single i 1 : Fin 4 → ℝ) 0) ((Pi.single i 1 : Fin 4 → ℝ) 1)
      ((Pi.single i 1 : Fin 4 → ℝ) 2) ((Pi.single i 1 : Fin 4 → ℝ) 3) = r true 0 0 1 0 := by
  have v1 : Bary 0 1 0 0 := ⟨le_rfl, zero_le_one, le_rfl, le_rfl, by norm_num⟩
  have v2 : Bary 0 0 1 0 := ⟨le_rfl, le_rfl, zero_le_one, le_rfl, by norm_num⟩
  have v3 : Bary 0 0 0 1 := ⟨le_rfl, le_rfl, le_rfl, zero_le_one, by norm_num⟩
  have e00 := h.f0 v1
  have e01 := h.f0 v2
  have e02 := h.f0 v3
  have e10 := h.f1 v1
  have e12 := h.f1 v3
  have e20 := h.f2 v1
  have e21 := h.f2 v2
  have e32 := h.f3 v3
  cases t <;> fin_cases i <;> simp <;> simp_all

/-- A point of a simplex at which the quadratic form vanishes is a vertex. -/
theorem exists_eq_single {y : Fin 4 → ℝ} (hy : y ∈ stdSimplex ℝ (Fin 4)) (h : ¬ 0 < form y) :
    ∃ i, y = Pi.single i 1 := by
  by_contra! h'
  refine h ?_
  obtain ⟨a, ha⟩ : ∃ a, 0 < y a := by
    by_contra! h0
    have := hy.2
    simp [fun j => le_antisymm (h0 j) (hy.1 j)] at this
  have hlt : y a < 1 := by
    refine lt_of_le_of_ne (hy.2 ▸ Finset.single_le_sum (fun j _ => hy.1 j) (Finset.mem_univ a)) ?_
    intro h1
    refine h' a (funext fun b => ?_)
    by_cases hb : b = a
    · simp [hb, h1]
    · have h2 : y a + y b ≤ 1 := by
        rw [← hy.2, ← Finset.sum_pair (f := y) (Ne.symm hb)]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ => hy.1 j
      rw [Pi.single_eq_of_ne hb]
      exact le_antisymm (by linarith) (hy.1 b)
  rw [form, hy.2, one_pow, sub_pos, ← hy.2]
  refine Finset.sum_lt_sum (fun b _ => ?_) ⟨a, Finset.mem_univ a, by nlinarith⟩
  have : y b ≤ 1 := hy.2 ▸ Finset.single_le_sum (fun j _ => hy.1 j) (Finset.mem_univ b)
  nlinarith [hy.1 b]

/-- A function on the tetrahedra, on vectors of arbitrary length. -/
def spread (r : Bool → ℝ → ℝ → ℝ → ℝ → A) (p : Bool × (Fin 4 → ℝ)) : Option A :=
  if (∀ j, 0 ≤ p.2 j) ∧ 0 < ∑ j, p.2 j then
    some (r p.1 (p.2 0 / ∑ j, p.2 j) (p.2 1 / ∑ j, p.2 j) (p.2 2 / ∑ j, p.2 j)
      (p.2 3 / ∑ j, p.2 j)) else none

theorem IdealGlued.spread_eq (h : IdealGlued r) {p q : Bool × (Fin 4 → ℝ)}
    (hpq : Relation.EqvGen Step p q) : spread r p = spread r q := by
  induction hpq with
  | refl p => rfl
  | symm p q _ ih => exact ih.symm
  | trans p q s _ _ ih ih' => exact ih.trans ih'
  | rel p q hpq =>
    obtain ⟨i, hi, rfl⟩ := hpq
    have hj : (∀ j, 0 ≤ (p.2 ∘ slide i) j) ↔ ∀ j, 0 ≤ p.2 j := by
      refine ⟨fun h j => ?_, fun h j => h _⟩
      obtain ⟨k, rfl⟩ : ∃ k, slide i k = j := by
        clear h hi
        revert i j
        decide
      exact h k
    simp only [spread, hj, sum_slide hi]
    split_ifs with hc
    · obtain ⟨h0, hs⟩ := hc
      refine congrArg some (h.eq_of_eq_zero p.1 (y := fun j => p.2 j / ∑ j, p.2 j) (i := i)
        ⟨by have := h0 0; positivity, by have := h0 1; positivity, by have := h0 2; positivity,
          by have := h0 3; positivity, ?_⟩ (by simp [hi])).symm
      rw [← add_div, ← add_div, ← add_div, ← Fin.sum_univ_four, div_self hs.ne']
    · rfl

theorem spread_smul {y : Fin 4 → ℝ} (hy : y ∈ stdSimplex ℝ (Fin 4)) {c : ℝ} (hc : 0 < c)
    (t : Bool) : spread r (t, c • y) = some (r t (y 0) (y 1) (y 2) (y 3)) := by
  have hs : ∑ j, (c • y) j = c := by rw [sum_smul, hy.2, mul_one]
  rw [spread, if_pos ⟨fun j => mul_nonneg hc.le (hy.1 j), by rwa [hs]⟩, hs]
  simp only [Pi.smul_apply, smul_eq_mul, mul_div_cancel_left₀ _ hc.ne']

/-- **A map from the tetrahedra that agrees on the glued sides is a map from the compactified orbit
space.** -/
theorem IdealGlued.exists_lift (h : IdealGlued r) : ∃ e : OnePoint Orbits → A,
    ∀ t, ∀ y ∈ stdSimplex ℝ (Fin 4), e (place t y) = r t (y 0) (y 1) (y 2) (y 3) := by
  let f : Bool × stdSimplex ℝ (Fin 4) → OnePoint Orbits := fun x => place x.1 x.2
  let g : Bool × stdSimplex ℝ (Fin 4) → A := fun x => r x.1 (x.2 0) (x.2 1) (x.2 2) (x.2 3)
  have key : Function.FactorsThrough g f := by
    rintro ⟨t, y, hy⟩ ⟨t', y', hy'⟩ hxy
    change place t y = place t' y' at hxy
    change r t (y 0) (y 1) (y 2) (y 3) = r t' (y' 0) (y' 1) (y' 2) (y' 3)
    by_cases hf : 0 < form y
    · by_cases hf' : 0 < form y'
      · rw [place, place, if_pos hf, if_pos hf', OnePoint.coe_eq_coe] at hxy
        have := h.spread_eq (eqvGen_of_proj_eq hy.1 hy'.1 (by rw [hy.2]; exact one_pos)
          (by rw [hy'.2]; exact one_pos) hf hf' hxy)
        rwa [spread_smul hy (factor_pos hf), spread_smul hy' (factor_pos hf'),
          Option.some_inj] at this
      · rw [place, place, if_pos hf, if_neg hf'] at hxy
        exact absurd hxy (OnePoint.coe_ne_infty _)
    · by_cases hf' : 0 < form y'
      · rw [place, place, if_neg hf, if_pos hf'] at hxy
        exact absurd hxy (OnePoint.infty_ne_coe _)
      · obtain ⟨i, rfl⟩ := exists_eq_single hy hf
        obtain ⟨j, rfl⟩ := exists_eq_single hy' hf'
        rw [h.vertex_eq, h.vertex_eq]
  exact ⟨Function.extend f g fun _ => r true 0 0 1 0,
    fun t y hy => key.extend_apply _ (t, ⟨y, hy⟩)⟩

/-- The two tetrahedra fill the compactified orbit space. -/
theorem exists_place_eq (s : OnePoint Orbits) : ∃ t, ∃ y ∈ stdSimplex ℝ (Fin 4), place t y = s := by
  induction s using OnePoint.rec with
  | infty =>
    refine ⟨true, Pi.single 0 1, single_mem_stdSimplex ℝ 0, if_neg ?_⟩
    simp [form, Pi.single_apply]
  | coe s =>
    obtain ⟨p, rfl⟩ := model.proj_surj s
    obtain ⟨w, y, hy, h⟩ := exists_act_eq (sum_coord_pos p) (by rw [form_coord]; norm_num)
    have hf : form y = 2 / 3 := by rw [← form_act w, h, form_coord]
    have hs : 0 < ∑ j, y j := by
      refine lt_of_le_of_ne (Finset.sum_nonneg fun j _ => hy j) fun h0 => ?_
      have : form y ≤ 0 := by
        rw [form, ← h0, zero_pow two_ne_zero, zero_sub]
        exact neg_nonpos.2 (Finset.sum_nonneg fun j _ => sq_nonneg _)
      rw [hf] at this
      norm_num at this
    set z := (∑ j, y j)⁻¹ • y with hz
    have hzs : ∑ j, z j = 1 := by rw [hz, sum_smul, inv_mul_cancel₀ hs.ne']
    have hzf : form z = 2 / 3 / (∑ j, y j) ^ 2 := by
      rw [hz, form_smul, hf, inv_pow]
      ring
    have hzp : 0 < form z := by rw [hzf]; positivity
    have hzc : factor z • z = y := by
      have : factor z = ∑ j, y j := by
        rw [factor, hzf, div_div_cancel₀ (by norm_num), Real.sqrt_sq hs.le]
      rw [this, hz, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
    refine ⟨decide (Odd w.length), z, ⟨fun j => mul_nonneg (inv_nonneg.2 hs.le) (hy j), hzs⟩, ?_⟩
    rw [place, if_pos hzp]
    refine congrArg _ (Eq.symm (proj_eq_iff.2 ?_))
    rw [coord_tile _ (by rw [hzs]; exact one_pos) hzp, hzc, ← h]
    by_cases hw : Odd w.length
    · refine ⟨w ++ [2], by simpa [parity_simps] using hw, ?_⟩
      have h1 : cross ℝ 2 * cross ℝ 0 = 1 := cross_mul_cross ℝ 2
      rw [decide_eq_true hw, start, if_pos rfl, act_append, Module.End.mul_apply, act_cons, act_nil,
        mul_one, act_cons, act_nil, mul_one, ← Module.End.mul_apply (cross ℝ 2), h1,
        Module.End.one_apply]
    · exact ⟨w, Nat.not_odd_iff_even.1 hw, by rw [decide_eq_false hw]; rfl⟩

/-- The tetrahedra are mapped continuously, also at their vertices. -/
theorem continuous_place (t : Bool) {X : Type*} [TopologicalSpace X] {f : X → Fin 4 → ℝ}
    (hf : Continuous f) (hx : ∀ x, f x ∈ stdSimplex ℝ (Fin 4)) :
    Continuous fun x => place t (f x) := by
  have hform : Continuous fun x => form (f x) := by
    simp only [form, Fin.sum_univ_four]
    fun_prop
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hy : 0 < form (f x)
  · let U : Set X := {x | 0 < form (f x)}
    have hU : IsOpen U := isOpen_lt continuous_const hform
    suffices h : ContinuousOn (fun x => place t (f x)) U from h.continuousAt (hU.mem_nhds hy)
    rw [continuousOn_iff_continuous_domRestrict]
    have h1 : Continuous fun x : U => tile t (f x) := by
      refine UpperHalfSpace.continuous_of_continuous_sheetVector ?_
      have h2 : Continuous fun x : U => factor (f x) • f x :=
        (Real.continuous_sqrt.comp (continuous_const.div (hform.comp continuous_subtype_val)
          fun y => y.2.ne')).smul (hf.comp continuous_subtype_val)
      refine ((LinearMap.continuous_of_finiteDimensional
        (frame.toLinearMap ∘ₗ act ℝ (start t))).comp h2).congr fun y => ?_
      rw [← frame_coord, coord_tile t (by rw [(hx y).2]; exact one_pos) y.2]
      rfl
    exact (OnePoint.continuous_coe.comp (model.proj_continuous.comp h1)).congr fun y =>
      (if_pos y.2).symm
  · have h0 : place t (f x) = ∞ := if_neg hy
    rw [ContinuousAt, h0, OnePoint.hasBasis_nhds_infty.tendsto_right_iff]
    rintro C ⟨-, hC⟩
    obtain ⟨K, hK, hCK⟩ := model.exists_isCompact_subset_proj_image hC
    have hsum : Continuous fun p => ∑ j, coord p j := by
      have := (LinearMap.continuous_of_finiteDimensional frame.symm.toLinearMap).comp
        UpperHalfSpace.continuous_sheetVector
      exact continuous_finsetSum _ fun j _ => (continuous_apply j).comp this
    obtain ⟨M, hM⟩ := (hK.image hsum).bddAbove
    have hev : ∀ᶠ z in 𝓝 x, form (f z) * M ^ 2 < 2 / 3 := by
      refine (hform.mul continuous_const).continuousAt.eventually_lt_const ?_
      show form (f x) * M ^ 2 < 2 / 3
      nlinarith [sq_nonneg M]
    filter_upwards [hev] with z hz
    by_cases hzf : 0 < form (f z)
    · refine Or.inl ⟨_, fun hzC => ?_, (if_pos hzf).symm⟩
      obtain ⟨p, hp, hpz⟩ := hCK hzC
      obtain ⟨w, -, hw⟩ := proj_eq_iff.1 hpz
      have hc := factor_pos hzf
      rw [coord_tile t (by rw [(hx z).2]; exact one_pos) hzf, ← Module.End.mul_apply,
        ← act_append] at hw
      have h1 := sum_le_sum_act (w ++ start t) (y := factor (f z) • f z)
        fun j => mul_nonneg hc.le ((hx z).1 j)
      rw [hw, sum_smul, (hx z).2, mul_one] at h1
      have h2 : factor (f z) ≤ M := h1.trans (hM ⟨p, hp, rfl⟩)
      have h3 : factor (f z) ^ 2 * form (f z) = 2 / 3 := by
        rw [factor, Real.sq_sqrt (by positivity), div_mul_cancel₀ _ hzf.ne']
      nlinarith [pow_le_pow_left₀ hc.le h2 2]
    · exact Or.inr (if_neg hzf)

end FurtherTheorems.FigureEight

end
