/-
A plane with a handle, given by an equation of degree three.
-/
import Canon.Lemmas.Port.Topology.SingularHomology.EulerAdditivity
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# A plane with a handle

The zeros of `t (t² + |w|² - 1) + re w²`, where `w` is complex and `t` real, are a plane with a
handle.  At positive times `t` they are a strip, so are they at negative times, and in between they
are a star-shaped part of the plane.

## Main definition and results

* `FurtherProofs.PropertyP.isConnected_and_hasEulerChar_cubic`
* `FurtherProofs.PropertyP.handleHole`
* `FurtherProofs.PropertyP.isConnected_and_hasEulerChar_handle`
-/

open Port Set

noncomputable section

namespace FurtherProofs.PropertyP

/-! ### Sets of zeros -/

section Sets

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- Two maps which are inverse to each other on two sets. -/
private def setHomeomorph {A : Set X} {B : Set Y} (f : X → Y) (g : Y → X) (hf : ContinuousOn f A)
    (hg : ContinuousOn g B) (hAB : MapsTo f A B) (hBA : MapsTo g B A) (h : ∀ x ∈ A, g (f x) = x)
    (h' : ∀ y ∈ B, f (g y) = y) : A ≃ₜ B where
  toFun := MapsTo.restrict f A B hAB
  invFun := MapsTo.restrict g B A hBA
  left_inv x := Subtype.ext (h x x.2)
  right_inv y := Subtype.ext (h' y y.2)
  continuous_toFun := hf.mapsToRestrict hAB
  continuous_invFun := hg.mapsToRestrict hBA

/-- Inclusion and exclusion for the parts of a set in two open sets. -/
private theorem hasEulerChar_union {M U V : Set X} (hU : IsOpen U) (hV : IsOpen V) {a b c : ℤ}
    (ha : HasEulerChar ↥(M ∩ U) a) (hb : HasEulerChar ↥(M ∩ V) b)
    (hc : HasEulerChar ↥(M ∩ (U ∩ V)) c) : HasEulerChar ↥(M ∩ (U ∪ V)) (a + b - c) := by
  have e {W : Set X} (hW : W ⊆ U ∪ V) :
      ↥(M ∩ W) ≃ₜ ↥(Subtype.val ⁻¹' W : Set ↥(M ∩ (U ∪ V))) :=
    { toFun := fun x => ⟨⟨x, x.2.1, hW x.2.2⟩, x.2.2⟩
      invFun := fun x => ⟨x, x.1.2.1, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact HasEulerChar.of_cover (hU.preimage continuous_subtype_val)
    (hV.preimage continuous_subtype_val) (eq_univ_of_forall fun x => x.2.2)
    (ha.of_homeomorph (e subset_union_left)) (hb.of_homeomorph (e subset_union_right))
    (hc.of_homeomorph (e (inter_subset_left.trans subset_union_left)))

end Sets

/-! ### Roots of cubic polynomials -/

/-- The root of an increasing cubic polynomial is continuous in the coefficients. -/
private theorem exists_cubicRoot : ∃ ρ : ℝ × ℝ → ℝ, Continuous ρ ∧
    ∀ a y t : ℝ, 0 ≤ a → (t ^ 3 + a * t = y ↔ ρ (a, y) = t) := by
  have hmono (a : ℝ) : StrictMono fun t : ℝ => t ^ 3 + max a 0 * t := fun s t h =>
    add_lt_add_of_lt_of_le (Odd.strictMono_pow (by decide) h)
      (mul_le_mul_of_nonneg_left h.le (le_max_right _ _))
  have hsurj (p : ℝ × ℝ) : ∃ t : ℝ, t ^ 3 + max p.1 0 * t = p.2 := by
    have h0 := le_max_right p.1 0
    have h1 := abs_nonneg p.2
    have h2 : p.2 ∈ Icc ((-(|p.2| + 1)) ^ 3 + max p.1 0 * -(|p.2| + 1))
        ((|p.2| + 1) ^ 3 + max p.1 0 * (|p.2| + 1)) :=
      ⟨by nlinarith [neg_abs_le p.2, mul_nonneg h0 h1, pow_nonneg h1 3, sq_nonneg |p.2|],
        by nlinarith [le_abs_self p.2, mul_nonneg h0 h1, pow_nonneg h1 3, sq_nonneg |p.2|]⟩
    obtain ⟨t, -, ht⟩ := intermediate_value_Icc (by linarith) (f := fun t => t ^ 3 + max p.1 0 * t)
      (by fun_prop) h2
    exact ⟨t, ht⟩
  choose ρ hρ using hsurj
  refine ⟨ρ, OrderTopology.continuous_iff.2 fun x => ⟨?_, ?_⟩, fun a y t ha => ?_⟩
  · have h : ρ ⁻¹' Ioi x = {p | x ^ 3 + max p.1 0 * x < p.2} := by
      ext p
      show x < ρ p ↔ x ^ 3 + max p.1 0 * x < p.2
      rw [← (hmono p.1).lt_iff_lt, hρ]
    exact h ▸ isOpen_lt (by fun_prop) continuous_snd
  · have h : ρ ⁻¹' Iio x = {p | p.2 < x ^ 3 + max p.1 0 * x} := by
      ext p
      show ρ p < x ↔ p.2 < x ^ 3 + max p.1 0 * x
      rw [← (hmono p.1).lt_iff_lt, hρ]
    exact h ▸ isOpen_lt continuous_snd (by fun_prop)
  · have h1 := hρ (a, y)
    have h2 := (hmono a).injective.eq_iff (a := t) (b := ρ (a, y))
    simp only [max_eq_left ha] at h1 h2
    rw [h1] at h2
    exact h2.trans eq_comm

/-! ### The surface of a cubic polynomial -/

/-- The zeros of the polynomial `t (t² + u² + v² - 1) + u² - v²`. -/
private def saddle : Set (ℂ × ℝ) :=
  {q | q.1.re ^ 2 * (1 + q.2) = (1 - q.2) * (q.1.im ^ 2 + q.2 * (1 + q.2))}

private theorem continuous_mk : Continuous fun x : ℝ × ℝ => (⟨x.1, x.2⟩ : ℂ) :=
  Complex.equivRealProdCLM.symm.continuous

/-- Between the times `-1` and `1` the surface is star-shaped. -/
private theorem contractibleSpace_middle :
    ContractibleSpace ↥(saddle ∩ {q | -1 < q.2 ∧ q.2 < 1}) := by
  let R : Set (ℝ × ℝ) := {x | -1 < x.1 ^ 2 - x.2 ^ 2 ∧ x.1 ^ 2 - x.2 ^ 2 < 1}
  have hR : StarConvex ℝ 0 R := starConvex_zero_iff.2 fun x hx a h0 h1 => by
    have h2 : (a • x).1 ^ 2 - (a • x).2 ^ 2 = a ^ 2 * (x.1 ^ 2 - x.2 ^ 2) := by
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    have h3 : a ^ 2 ≤ 1 := pow_le_one₀ h0 h1
    have h4 := sq_nonneg a
    show -1 < (a • x).1 ^ 2 - (a • x).2 ^ 2 ∧ (a • x).1 ^ 2 - (a • x).2 ^ 2 < 1
    rw [h2]
    constructor <;> nlinarith [hx.1, hx.2]
  have := hR.contractibleSpace ⟨0, by constructor <;> simp⟩
  have hpos {t : ℝ} (h : -1 < t ∧ t < 1) : 0 < √(1 - t) ∧ 0 < √(1 + t) ∧
      √(1 - t) ^ 2 = 1 - t ∧ √(1 + t) ^ 2 = 1 + t :=
    ⟨Real.sqrt_pos.2 (by linarith), Real.sqrt_pos.2 (by linarith), Real.sq_sqrt (by linarith),
      Real.sq_sqrt (by linarith)⟩
  have ht {q : ℂ × ℝ} (hq : q ∈ saddle ∩ {q | -1 < q.2 ∧ q.2 < 1}) :
      (q.1.re / √(1 - q.2)) ^ 2 - (q.1.im / √(1 + q.2)) ^ 2 = q.2 := by
    obtain ⟨h1, h2, h3, h4⟩ := hpos hq.2
    have h5 : 1 - q.2 ≠ 0 := h3 ▸ (pow_pos h1 2).ne'
    have h6 : 1 + q.2 ≠ 0 := h4 ▸ (pow_pos h2 2).ne'
    have h7 : q.1.re ^ 2 * (1 + q.2) = (1 - q.2) * (q.1.im ^ 2 + q.2 * (1 + q.2)) := hq.1
    rw [div_pow, div_pow, h3, h4, div_sub_div _ _ h5 h6, div_eq_iff (mul_ne_zero h5 h6)]
    linear_combination h7
  refine (setHomeomorph
    (fun q : ℂ × ℝ => (q.1.re / √(1 - q.2), q.1.im / √(1 + q.2)))
    (fun x : ℝ × ℝ => ((⟨x.1 * √(1 - (x.1 ^ 2 - x.2 ^ 2)), x.2 * √(1 + (x.1 ^ 2 - x.2 ^ 2))⟩ : ℂ),
      x.1 ^ 2 - x.2 ^ 2)) ?_ ?_ ?_ ?_ ?_ ?_ :
        ↥(saddle ∩ {q | -1 < q.2 ∧ q.2 < 1}) ≃ₜ R).contractibleSpace
  · exact ((Complex.continuous_re.comp continuous_fst).continuousOn.div (by fun_prop)
      fun q hq => (hpos hq.2).1.ne').prodMk ((Complex.continuous_im.comp
        continuous_fst).continuousOn.div (by fun_prop) fun q hq => (hpos hq.2).2.1.ne')
  · exact ((continuous_mk.comp (f := fun x : ℝ × ℝ => (x.1 * √(1 - (x.1 ^ 2 - x.2 ^ 2)),
      x.2 * √(1 + (x.1 ^ 2 - x.2 ^ 2)))) (by fun_prop)).prodMk (by fun_prop)).continuousOn
  · intro q hq
    show _ < _ ∧ _ < _
    rw [ht hq]
    exact hq.2
  · intro x hx
    obtain ⟨-, -, h3, h4⟩ := hpos hx
    refine ⟨?_, hx⟩
    show (x.1 * √(1 - (x.1 ^ 2 - x.2 ^ 2))) ^ 2 * (1 + (x.1 ^ 2 - x.2 ^ 2)) =
      (1 - (x.1 ^ 2 - x.2 ^ 2)) * ((x.2 * √(1 + (x.1 ^ 2 - x.2 ^ 2))) ^ 2 +
        (x.1 ^ 2 - x.2 ^ 2) * (1 + (x.1 ^ 2 - x.2 ^ 2)))
    rw [mul_pow, mul_pow, h3, h4]
    ring
  · intro q hq
    obtain ⟨h1, h2, -, -⟩ := hpos hq.2
    simp only [ht hq, div_mul_cancel₀ _ h1.ne', div_mul_cancel₀ _ h2.ne']
  · intro x hx
    obtain ⟨h1, h2, -, -⟩ := hpos hx
    exact Prod.ext (mul_div_cancel_right₀ _ h1.ne') (mul_div_cancel_right₀ _ h2.ne')

/-- The factor which makes the upper half of the surface a strip. -/
private def stripFactor (v t : ℝ) : ℝ := √((1 + t) / (v ^ 2 + t * (1 + t)))

private theorem stripFactor_pos {v t : ℝ} (ht : 0 < t) :
    0 < stripFactor v t ∧ stripFactor v t ^ 2 * (v ^ 2 + t * (1 + t)) = 1 + t := by
  have h1 : 0 < v ^ 2 + t * (1 + t) := by positivity
  have h2 : 0 < (1 + t) / (v ^ 2 + t * (1 + t)) := by positivity
  exact ⟨Real.sqrt_pos.2 h2, by rw [stripFactor, Real.sq_sqrt h2.le, div_mul_cancel₀ _ h1.ne']⟩

private theorem continuousOn_stripFactor :
    ContinuousOn (fun x : ℝ × ℝ => stripFactor x.1 x.2) {x | 0 < x.2} := by
  refine Real.continuous_sqrt.comp_continuousOn (ContinuousOn.div (by fun_prop) (by fun_prop) ?_)
  intro x (hx : 0 < x.2)
  positivity

private theorem continuousOn_strip :
    ContinuousOn (fun q : ℂ × ℝ => q.1.re * stripFactor q.1.im q.2) {q | 0 < q.2} :=
  (Complex.continuous_re.comp continuous_fst).continuousOn.mul (continuousOn_stripFactor.comp
    (f := fun q : ℂ × ℝ => (q.1.im, q.2)) (by fun_prop) fun _ hq => hq)

private theorem one_sub_sq_eq {q : ℂ × ℝ} (hq : q ∈ saddle) (h0 : 0 < q.2) :
    1 - (q.1.re * stripFactor q.1.im q.2) ^ 2 = q.2 := by
  obtain ⟨-, h1⟩ := stripFactor_pos (v := q.1.im) h0
  have h2 : q.1.im ^ 2 + q.2 * (1 + q.2) ≠ 0 := by positivity
  have h3 : q.1.re ^ 2 * (1 + q.2) = (1 - q.2) * (q.1.im ^ 2 + q.2 * (1 + q.2)) := hq
  refine mul_right_cancel₀ h2 ?_
  linear_combination -q.1.re ^ 2 * h1 - h3

/-- At positive times the surface is a strip, and so are the parts of it over intervals. -/
private theorem contractibleSpace_upper {a b : ℝ} (ha : -1 ≤ a) (hab : a < b) (hb : b ≤ 1) :
    ContractibleSpace ↥(saddle ∩ {q | 0 < q.2 ∧ q.1.re * stripFactor q.1.im q.2 ∈ Ioo a b}) := by
  have := ((convex_Ioo a b).prod convex_univ).contractibleSpace
    ((nonempty_Ioo.2 hab).prod (univ_nonempty (α := ℝ)))
  have hx1 {x : ℝ × ℝ} (hx : x ∈ Ioo a b ×ˢ univ) : 0 < 1 - x.1 ^ 2 :=
    sub_pos.2 ((sq_lt_one_iff_abs_lt_one _).2 (abs_lt.2
      ⟨ha.trans_lt hx.1.1, hx.1.2.trans_le hb⟩))
  refine (setHomeomorph (fun q : ℂ × ℝ => (q.1.re * stripFactor q.1.im q.2, q.1.im))
    (fun x : ℝ × ℝ => ((⟨x.1 / stripFactor x.2 (1 - x.1 ^ 2), x.2⟩ : ℂ), 1 - x.1 ^ 2))
    ?_ ?_ ?_ ?_ ?_ ?_ : ↥(saddle ∩ {q | 0 < q.2 ∧
      q.1.re * stripFactor q.1.im q.2 ∈ Ioo a b}) ≃ₜ ↥(Ioo a b ×ˢ (univ : Set ℝ))).contractibleSpace
  · exact (continuousOn_strip.mono fun q hq => hq.2.1).prodMk (by fun_prop)
  · have hc : ContinuousOn (fun x : ℝ × ℝ => stripFactor x.2 (1 - x.1 ^ 2)) (Ioo a b ×ˢ univ) :=
      continuousOn_stripFactor.comp (f := fun x : ℝ × ℝ => (x.2, 1 - x.1 ^ 2)) (by fun_prop)
        fun x hx => hx1 hx
    exact (continuous_mk.comp_continuousOn (f := fun x : ℝ × ℝ =>
      (x.1 / stripFactor x.2 (1 - x.1 ^ 2), x.2)) ((continuousOn_fst.div hc fun x hx =>
        (stripFactor_pos (hx1 hx)).1.ne').prodMk continuousOn_snd)).prodMk (by fun_prop)
  · exact fun q hq => ⟨hq.2.2, mem_univ _⟩
  · intro x hx
    obtain ⟨h1, h2⟩ := stripFactor_pos (v := x.2) (hx1 hx)
    refine ⟨?_, hx1 hx, ?_⟩
    · show (x.1 / stripFactor x.2 (1 - x.1 ^ 2)) ^ 2 * (1 + (1 - x.1 ^ 2)) =
        (1 - (1 - x.1 ^ 2)) * (x.2 ^ 2 + (1 - x.1 ^ 2) * (1 + (1 - x.1 ^ 2)))
      rw [div_pow, div_mul_eq_mul_div, div_eq_iff (pow_pos h1 2).ne']
      linear_combination -x.1 ^ 2 * h2
    · show x.1 / stripFactor x.2 (1 - x.1 ^ 2) * stripFactor x.2 (1 - x.1 ^ 2) ∈ Ioo a b
      rw [div_mul_cancel₀ _ h1.ne']
      exact hx.1
  · intro q hq
    simp only [one_sub_sq_eq hq.1 hq.2.1, mul_div_cancel_right₀ _ (stripFactor_pos hq.2.1).1.ne']
  · intro x hx
    exact Prod.ext (div_mul_cancel₀ _ (stripFactor_pos (hx1 hx)).1.ne') rfl

/-- The two halves of the surface are mirror images. -/
private theorem nonempty_homeomorph_swap {U V : Set (ℂ × ℝ)}
    (h : ∀ q : ℂ × ℝ, ((⟨q.1.im, q.1.re⟩ : ℂ), -q.2) ∈ V ↔ q ∈ U) :
    Nonempty (↥(saddle ∩ U) ≃ₜ ↥(saddle ∩ V)) := by
  have hc : Continuous fun q : ℂ × ℝ => ((⟨q.1.im, q.1.re⟩ : ℂ), -q.2) :=
    (continuous_mk.comp (f := fun q : ℂ × ℝ => (q.1.im, q.1.re)) (by fun_prop)).prodMk (by fun_prop)
  have hs {q : ℂ × ℝ} (hq : q ∈ saddle) : ((⟨q.1.im, q.1.re⟩ : ℂ), -q.2) ∈ saddle := by
    have h3 : q.1.re ^ 2 * (1 + q.2) = (1 - q.2) * (q.1.im ^ 2 + q.2 * (1 + q.2)) := hq
    show q.1.im ^ 2 * (1 + -q.2) = (1 - -q.2) * (q.1.re ^ 2 + -q.2 * (1 + -q.2))
    linear_combination -h3
  have hq (q : ℂ × ℝ) : ((⟨q.1.re, q.1.im⟩ : ℂ), - -q.2) = q := by rw [neg_neg]
  exact ⟨setHomeomorph _ _ hc.continuousOn hc.continuousOn (fun q hq => ⟨hs hq.1, (h q).2 hq.2⟩)
    (fun q hq' => ⟨hs hq'.1, (h _).1 ((hq q).symm ▸ hq'.2)⟩) (fun q _ => hq q) fun q _ => hq q⟩

/-- At positive times below `1` the surface consists of two strips. -/
private theorem saddle_inter_eq : saddle ∩ ({q | -1 < q.2 ∧ q.2 < 1} ∩ {q | 0 < q.2}) =
    saddle ∩ ({q | 0 < q.2 ∧ q.1.re * stripFactor q.1.im q.2 ∈ Ioo (-1) 0} ∪
      {q | 0 < q.2 ∧ q.1.re * stripFactor q.1.im q.2 ∈ Ioo 0 1}) := by
  ext q
  refine and_congr_right fun hq => ?_
  rw [mem_inter_iff, mem_union]
  show (-1 < q.2 ∧ q.2 < 1) ∧ 0 < q.2 ↔ 0 < q.2 ∧ _ ∨ 0 < q.2 ∧ _
  by_cases h0 : 0 < q.2
  · have h1 := one_sub_sq_eq hq h0
    set x := q.1.re * stripFactor q.1.im q.2
    have h2 : x ^ 2 < 1 := by linarith
    obtain ⟨h3, h4⟩ := abs_lt.1 ((sq_lt_one_iff_abs_lt_one x).1 h2)
    have h5 : q.2 < 1 ↔ x ≠ 0 := by
      rw [← h1, sub_lt_self_iff, sq_pos_iff]
    simp only [h0, true_and, and_true, h5, mem_Ioo, h3, h4, ne_iff_lt_or_gt]
    exact and_iff_right (by linarith)
  · simp [h0]

private theorem saddle_inter_pos : saddle ∩ {q | 0 < q.2} =
    saddle ∩ {q | 0 < q.2 ∧ q.1.re * stripFactor q.1.im q.2 ∈ Ioo (-1) 1} := by
  ext q
  refine and_congr_right fun hq => ⟨fun h0 => ⟨h0, ?_⟩, fun h => h.1⟩
  have h1 := one_sub_sq_eq hq h0
  have h0' : 0 < q.2 := h0
  exact abs_lt.1 ((sq_lt_one_iff_abs_lt_one _).1 (by linarith))

/-- The surface is connected, and its Euler characteristic is that of a plane with a handle. -/
private theorem isConnected_and_hasEulerChar_saddle :
    IsConnected saddle ∧ HasEulerChar saddle (-1) := by
  let A : Set (ℂ × ℝ) := {q | -1 < q.2 ∧ q.2 < 1}
  let B : Set (ℂ × ℝ) := {q | 0 < q.2}
  let C : Set (ℂ × ℝ) := {q | q.2 < 0}
  have hAo : IsOpen A := (isOpen_lt continuous_const continuous_snd).inter
    (isOpen_lt continuous_snd continuous_const)
  have hBo : IsOpen B := isOpen_lt continuous_const continuous_snd
  have hCo : IsOpen C := isOpen_lt continuous_snd continuous_const
  have hA : ContractibleSpace ↥(saddle ∩ A) := contractibleSpace_middle
  have hB : ContractibleSpace ↥(saddle ∩ B) := by
    rw [saddle_inter_pos]
    exact contractibleSpace_upper le_rfl (by norm_num) le_rfl
  have hC : ContractibleSpace ↥(saddle ∩ C) :=
    (nonempty_homeomorph_swap (V := B) fun q => neg_pos (a := q.2)).some.contractibleSpace
  have hAB : HasEulerChar ↥(saddle ∩ (A ∩ B)) 2 := by
    rw [saddle_inter_eq]
    have h1 := contractibleSpace_upper (a := -1) (b := 0) le_rfl (by norm_num) zero_le_one
    have h2 := contractibleSpace_upper (a := 0) (b := 1) (by norm_num) one_pos le_rfl
    have ho (a b : ℝ) : IsOpen {q : ℂ × ℝ | 0 < q.2 ∧ q.1.re * stripFactor q.1.im q.2 ∈ Ioo a b} :=
      continuousOn_strip.isOpen_inter_preimage hBo isOpen_Ioo
    refine hasEulerChar_union (ho (-1) 0) (ho 0 1) hasEulerChar_of_contractible
      hasEulerChar_of_contractible (c := 0) ?_
    have : IsEmpty ↥(saddle ∩ ({q | 0 < q.2 ∧ q.1.re * stripFactor q.1.im q.2 ∈ Ioo (-1) 0} ∩
        {q | 0 < q.2 ∧ q.1.re * stripFactor q.1.im q.2 ∈ Ioo 0 1})) :=
      ⟨fun q => lt_asymm q.2.2.1.2.2 q.2.2.2.2.1⟩
    exact hasEulerChar_of_isEmpty
  have hAC : HasEulerChar ↥(saddle ∩ ((A ∪ B) ∩ C)) 2 := by
    refine hAB.of_homeomorph (nonempty_homeomorph_swap fun q => ?_).some
    show ((-1 < -q.2 ∧ -q.2 < 1) ∨ 0 < -q.2) ∧ -q.2 < 0 ↔ (-1 < q.2 ∧ q.2 < 1) ∧ 0 < q.2
    constructor
    · rintro ⟨h1 | h1, h2⟩
      · exact ⟨⟨by linarith, by linarith⟩, by linarith⟩
      · linarith
    · exact fun h => ⟨Or.inl ⟨by linarith, by linarith⟩, by linarith⟩
  have hABC : saddle ∩ (A ∪ B ∪ C) = saddle := by
    refine inter_eq_left.2 fun q _ => ?_
    rcases lt_trichotomy q.2 0 with h | h | h
    · exact Or.inr h
    · exact Or.inl (Or.inl ⟨by linarith, by linarith⟩)
    · exact Or.inl (Or.inr h)
  refine ⟨?_, ?_⟩
  · have hc {U : Set (ℂ × ℝ)} [ContractibleSpace ↥(saddle ∩ U)] : IsConnected (saddle ∩ U) :=
      isConnected_iff_connectedSpace.2 inferInstance
    have h1 : ((⟨1 / 2, 0⟩ : ℂ), (1 / 2 : ℝ)) ∈ saddle := by norm_num [saddle]
    have h2 : ((⟨0, 1 / 2⟩ : ℂ), (-1 / 2 : ℝ)) ∈ saddle := by norm_num [saddle]
    rw [← hABC, inter_union_distrib_left, inter_union_distrib_left]
    exact .union ⟨_, Or.inl ⟨h2, by norm_num [A]⟩, h2, by norm_num [C]⟩
      (.union ⟨_, ⟨h1, by norm_num [A]⟩, h1, by norm_num [B]⟩ hc hc) hc
  · have h := hasEulerChar_union (hAo.union hBo) hCo (hasEulerChar_union hAo hBo
      hasEulerChar_of_contractible hasEulerChar_of_contractible hAB) hasEulerChar_of_contractible
        hAC
    rwa [hABC] at h

/-! ### The whole surface -/

section Unfold

variable {r R : ℝ} {w : ℂ}

/-- A homeomorphism from the disc of radius `R` onto the plane, which is the identity on the disc of
radius `r`. -/
private def unfold (r R : ℝ) (w : ℂ) : ℂ := (min 1 ((R - ‖w‖) / (R - r)))⁻¹ • w

/-- The inverse homeomorphism. -/
private def fold (r R : ℝ) (w : ℂ) : ℂ := min 1 (R / (R - r + ‖w‖)) • w

private theorem unfold_of_le (hR : r < R) (h : ‖w‖ ≤ r) : unfold r R w = w := by
  rw [unfold, min_eq_left ((le_div_iff₀ (sub_pos.2 hR)).2 (by linarith)), inv_one, one_smul]

private theorem fold_of_le (hR : r < R) (h : ‖w‖ ≤ r) : fold r R w = w := by
  have h1 := norm_nonneg w
  rw [fold, min_eq_left ((le_div_iff₀ (by linarith)).2 (by linarith)), one_smul]

private theorem unfold_of_ge (hR : r < R) (h : r ≤ ‖w‖) :
    unfold r R w = ((R - ‖w‖) / (R - r))⁻¹ • w := by
  rw [unfold, min_eq_right ((div_le_iff₀ (sub_pos.2 hR)).2 (by linarith))]

private theorem fold_of_ge (hR : r < R) (h : r ≤ ‖w‖) :
    fold r R w = (R / (R - r + ‖w‖)) • w := by
  have h1 := norm_nonneg w
  rw [fold, min_eq_right ((div_le_iff₀ (by linarith)).2 (by linarith))]

private theorem le_norm_unfold (hr : 0 ≤ r) (hR : r < R) (h : r ≤ ‖w‖) (h' : ‖w‖ < R) :
    r ≤ ‖unfold r R w‖ ∧ ‖unfold r R w‖ = (R - r) * ‖w‖ / (R - ‖w‖) := by
  have h1 : 0 < R - ‖w‖ := sub_pos.2 h'
  have h2 : ‖unfold r R w‖ = (R - r) * ‖w‖ / (R - ‖w‖) := by
    rw [unfold_of_ge hR h, norm_smul, inv_div, Real.norm_of_nonneg
      (div_nonneg (sub_pos.2 hR).le h1.le), div_mul_eq_mul_div]
  exact ⟨h2 ▸ (le_div_iff₀ h1).2 (by nlinarith), h2⟩

private theorem le_norm_fold (hr : 0 ≤ r) (hR : r < R) (h : r ≤ ‖w‖) :
    r ≤ ‖fold r R w‖ ∧ ‖fold r R w‖ = R * ‖w‖ / (R - r + ‖w‖) := by
  have h1 : 0 < R - r + ‖w‖ := by linarith
  have h2 : ‖fold r R w‖ = R * ‖w‖ / (R - r + ‖w‖) := by
    rw [fold_of_ge hR h, norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith) h1.le),
      div_mul_eq_mul_div]
  exact ⟨h2 ▸ (le_div_iff₀ h1).2 (by nlinarith), h2⟩

private theorem fold_unfold (hr : 0 < r) (hR : r < R) (h' : ‖w‖ < R) :
    fold r R (unfold r R w) = w := by
  rcases le_total ‖w‖ r with h | h
  · rw [unfold_of_le hR h, fold_of_le hR h]
  · obtain ⟨h1, h2⟩ := le_norm_unfold hr.le hR h h'
    have h4 : R - ‖w‖ ≠ 0 := (sub_pos.2 h').ne'
    have h5 : R - r ≠ 0 := (sub_pos.2 hR).ne'
    have h6 : R ≠ 0 := (hr.trans hR).ne'
    have h7 : R - r + (R - r) * ‖w‖ / (R - ‖w‖) = (R - r) * R / (R - ‖w‖) := by
      field_simp
      ring
    rw [fold_of_ge hR h1, h2, unfold_of_ge hR h, smul_smul, h7]
    convert one_smul ℝ w using 2
    field_simp

private theorem unfold_fold (hr : 0 < r) (hR : r < R) : unfold r R (fold r R w) = w := by
  rcases le_total ‖w‖ r with h | h
  · rw [fold_of_le hR h, unfold_of_le hR h]
  · obtain ⟨h1, h2⟩ := le_norm_fold hr.le hR h
    have h4 : R - r + ‖w‖ ≠ 0 := by linarith
    have h5 : R - r ≠ 0 := (sub_pos.2 hR).ne'
    have h6 : R ≠ 0 := (hr.trans hR).ne'
    have h7 : R - R * ‖w‖ / (R - r + ‖w‖) = R * (R - r) / (R - r + ‖w‖) := by
      field_simp
      ring
    rw [unfold_of_ge hR h1, h2, fold_of_ge hR h, smul_smul, h7]
    convert one_smul ℝ w using 2
    field_simp

private theorem norm_fold_lt (hr : 0 < r) (hR : r < R) : ‖fold r R w‖ < R := by
  rcases le_total ‖w‖ r with h | h
  · rw [fold_of_le hR h]
    linarith
  · rw [(le_norm_fold hr.le hR h).2, div_lt_iff₀ (by linarith)]
    nlinarith

end Unfold

/-- The zeros of `t (t² + |w|² - 1) + c (w)` over the set `D`. -/
private def zeroSurface (D : Set ℂ) (c : ℂ → ℝ) : Set (ℂ × ℝ) :=
  {q | q.1 ∈ D ∧ q.2 * (q.2 ^ 2 + ‖q.1‖ ^ 2 - 1) + c q.1 = 0}

/-- Far from the origin the surface is a graph, so it is carried along by maps of the plane. -/
private theorem mapsTo_zeroSurface {ρ : ℝ × ℝ → ℝ}
    (hρ : ∀ a y t : ℝ, 0 ≤ a → (t ^ 3 + a * t = y ↔ ρ (a, y) = t)) {D D' : Set ℂ} {φ : ℂ → ℂ}
    {r : ℝ} (hr : 1 ≤ r) (hφ : MapsTo φ D D') (h1 : ∀ w, ‖w‖ ≤ r → φ w = w)
    (h2 : ∀ w ∈ D, r ≤ ‖w‖ → r ≤ ‖φ w‖) {c c' : ℂ → ℝ} (hc : ∀ w, ‖w‖ ≤ r → c' w = c w) :
    MapsTo (fun q : ℂ × ℝ => (φ q.1, q.2 + ρ (‖φ q.1‖ ^ 2 - 1, -c' (φ q.1)) -
      ρ (‖q.1‖ ^ 2 - 1, -c q.1))) (zeroSurface D c) (zeroSurface D' c') := by
  rintro ⟨w, t⟩ ⟨hw, ht⟩
  refine ⟨hφ hw, ?_⟩
  dsimp only at hw ht ⊢
  rcases le_total ‖w‖ r with h | h
  · rw [h1 w h, hc w h, add_sub_cancel_right]
    exact ht
  · have h3 := h2 w hw h
    have h4 : ρ (‖w‖ ^ 2 - 1, -c w) = t := (hρ _ _ _ (by nlinarith)).1 (by linear_combination ht)
    have h5 := (hρ (‖φ w‖ ^ 2 - 1) (-c' (φ w)) _ (by nlinarith)).2 rfl
    rw [h4, add_sub_cancel_left]
    linear_combination h5

/-- **A plane with a handle.**  If `c (w)` is the real part of `w²` near the origin, then the zeros
of `t (t² + |w|² - 1) + c (w)` are connected, and their Euler characteristic is `-1`. -/
theorem isConnected_and_hasEulerChar_cubic {r R : ℝ} (hr : 1 ≤ r) (hR : r < R) {c : ℂ → ℝ}
    (hc : ContinuousOn c {w | ‖w‖ < R}) (hcr : ∀ w, ‖w‖ ≤ r → c w = (w ^ 2).re) :
    IsConnected {q : ℂ × ℝ | ‖q.1‖ < R ∧ q.2 * (q.2 ^ 2 + ‖q.1‖ ^ 2 - 1) + c q.1 = 0} ∧
      HasEulerChar {q : ℂ × ℝ | ‖q.1‖ < R ∧ q.2 * (q.2 ^ 2 + ‖q.1‖ ^ 2 - 1) + c q.1 = 0} (-1) := by
  obtain ⟨ρ, hρc, hρ⟩ := exists_cubicRoot
  have hr0 : 0 < r := one_pos.trans_le hr
  let c' : ℂ → ℝ := fun w => (w ^ 2).re
  have hc' : Continuous c' := Complex.continuous_re.comp (by fun_prop)
  have hs : saddle = zeroSurface univ c' := by
    ext ⟨w, t⟩
    have h1 : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply, sq, sq]
    have h2 : c' w = w.re ^ 2 - w.im ^ 2 := by
      show (w ^ 2).re = _
      rw [sq, Complex.mul_re, sq, sq]
    show w.re ^ 2 * (1 + t) = (1 - t) * (w.im ^ 2 + t * (1 + t)) ↔
      w ∈ univ ∧ t * (t ^ 2 + ‖w‖ ^ 2 - 1) + c' w = 0
    rw [h1, h2, and_iff_right (mem_univ w)]
    constructor <;> intro h <;> linear_combination h
  have hu : ContinuousOn (unfold r R) {w | ‖w‖ < R} :=
    ContinuousOn.smul (ContinuousOn.inv₀ (by fun_prop) fun w (hw : ‖w‖ < R) =>
      (lt_min one_pos (div_pos (sub_pos.2 hw) (sub_pos.2 hR))).ne') continuousOn_id
  have hf : Continuous (fold r R) := by
    have h1 : Continuous fun w : ℂ => R / (R - r + ‖w‖) :=
      continuous_const.div (by fun_prop) fun w => by linarith [norm_nonneg w]
    exact (continuous_const.min h1).smul continuous_id
  have hcon {Z : Set (ℂ × ℝ)} {φ : ℂ × ℝ → ℂ} {b b' : ℂ × ℝ → ℝ} (h : ContinuousOn φ Z)
      (hb : ContinuousOn b Z) (hb' : ContinuousOn b' Z) : ContinuousOn (fun q =>
        (φ q, q.2 + ρ (‖φ q‖ ^ 2 - 1, -b q) - ρ (‖q.1‖ ^ 2 - 1, -b' q))) Z :=
    h.prodMk ((continuousOn_snd.add (hρc.comp_continuousOn
      (((h.norm.pow 2).sub continuousOn_const).prodMk hb.neg))).sub (hρc.comp_continuousOn
        (((continuousOn_fst.norm.pow 2).sub continuousOn_const).prodMk hb'.neg)))
  have e : ↥(zeroSurface univ c') ≃ₜ ↥(zeroSurface {w | ‖w‖ < R} c) := setHomeomorph _ _
    (hcon (hf.comp continuous_fst).continuousOn
      ((hc.comp_continuous hf fun w => norm_fold_lt hr0 hR).comp continuous_fst).continuousOn
      (hc'.comp continuous_fst).continuousOn)
    (by
      have h1 : ContinuousOn (fun q : ℂ × ℝ => unfold r R q.1) (zeroSurface {w | ‖w‖ < R} c) :=
        hu.comp continuousOn_fst fun q hq => hq.1
      exact hcon h1 (hc'.comp_continuousOn h1) (hc.comp continuousOn_fst fun q hq => hq.1))
    (mapsTo_zeroSurface hρ hr (φ := fold r R) (fun w _ => norm_fold_lt hr0 hR)
      (fun w h => fold_of_le hR h) (fun w _ h => (le_norm_fold hr0.le hR h).1) hcr)
    (mapsTo_zeroSurface hρ hr (φ := unfold r R) (fun w _ => mem_univ _)
      (fun w h => unfold_of_le hR h) (fun w hw h => (le_norm_unfold hr0.le hR h hw).1)
      fun w h => (hcr w h).symm)
    (fun q _ => Prod.ext (unfold_fold hr0 hR) (by
      simp only [Function.comp_apply, unfold_fold hr0 hR]
      ring))
    fun q hq => Prod.ext (fold_unfold hr0 hR hq.1) (by
      simp only [Function.comp_apply, fold_unfold hr0 hR hq.1]
      ring)
  obtain ⟨h1, h2⟩ := isConnected_and_hasEulerChar_saddle
  rw [hs] at h1 h2
  have := isConnected_iff_connectedSpace.1 h1
  exact ⟨isConnected_iff_connectedSpace.2 (e.surjective.connectedSpace e.continuous),
    h2.of_homeomorph e⟩

/-- A function whose zeros are a plane with a handle. -/
def handleHole (w : ℂ) (t : ℝ) : ℝ :=
  t * (t ^ 2 + ‖w‖ ^ 2 - 1) + Real.smoothTransition (5 - ‖w‖ ^ 2) * (w ^ 2).re

/-- The zeros of `handleHole` in a ball are a plane with a handle. -/
theorem isConnected_and_hasEulerChar_handle :
    IsConnected {q : ℂ × ℝ | ‖q.1‖ < 3 ∧ handleHole q.1 q.2 = 0} ∧
      HasEulerChar {q : ℂ × ℝ | ‖q.1‖ < 3 ∧ handleHole q.1 q.2 = 0} (-1) := by
  refine isConnected_and_hasEulerChar_cubic (r := 2) one_le_two (by norm_num)
    (c := fun w => Real.smoothTransition (5 - ‖w‖ ^ 2) * (w ^ 2).re) ?_ fun w h => ?_
  · exact ((Real.smoothTransition.continuous.comp (by fun_prop)).mul
      (Complex.continuous_re.comp (by fun_prop))).continuousOn
  · rw [Real.smoothTransition.one_of_one_le (by nlinarith [norm_nonneg w]), one_mul]

end FurtherProofs.PropertyP
