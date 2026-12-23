import Canon.Lemmas.Links2.Graph.Thickening
import Canon.Lemmas.Links2.GraphHomology.Examples
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The surface of two loops on the torus is a torus without a point

The torus is covered by the plane, with the periods `2`.  The two loops on it are the images of the
lines on which one of the coordinates is odd, and the point without which the torus is the surface
of these loops is the image of the origin.

## Main results

* `Published2.FatGraph.torusPoint x y`: the point of the torus with the coordinates `x` and `y`.
* `Published2.FatGraph.exists_homeomorph_torusLoops`: the surface of two loops on the torus.
-/

noncomputable section

namespace Published2.FatGraph

open Set unitInterval NNReal Graph Realization Thickening GraphHomology

/-- The point of the torus with the coordinates `x` and `y`, which have the periods `2`. -/
def torusPoint (x y : ℝ) : Circle × Circle :=
  (Circle.exp (Real.pi * x), Circle.exp (Real.pi * y))

theorem torusPoint_eq_iff {x y x' y' : ℝ} : torusPoint x y = torusPoint x' y' ↔
    (∃ m : ℤ, x = x' + 2 * m) ∧ ∃ n : ℤ, y = y' + 2 * n := by
  have h (a b : ℝ) : Circle.exp (Real.pi * a) = Circle.exp (Real.pi * b) ↔
      ∃ m : ℤ, a = b + 2 * m := by
    refine Circle.exp_eq_exp.trans (exists_congr fun m => ?_)
    rw [show Real.pi * b + m * (2 * Real.pi) = Real.pi * (b + 2 * m) by ring,
      mul_right_inj' Real.pi_ne_zero]
  rw [torusPoint, torusPoint, Prod.mk.injEq, h, h]

theorem torusPoint_zero : torusPoint 0 0 = (1, 1) := by
  simp [torusPoint]

theorem continuous_torusPoint : Continuous fun p : ℝ × ℝ => torusPoint p.1 p.2 := by
  unfold torusPoint
  fun_prop

/-- The cosines of the multiples of a right angle. -/
private def c : Fin 4 → ℝ := ![1, 0, -1, 0]

/-- The sines of the multiples of a right angle. -/
private def s : Fin 4 → ℝ := ![0, 1, 0, -1]

/-- The point of the torus at the time `t` on the side number `e` of the square with the half side
length `r` around the origin. -/
private def side (e : Fin 4) (t r : ℝ) : Circle × Circle :=
  torusPoint (r * ((2 * t - 1) * c e - s e)) (r * ((2 * t - 1) * s e + c e))

private theorem continuous_side (e : Fin 4) : Continuous fun p : ℝ × ℝ => side e p.1 p.2 := by
  unfold side torusPoint
  fun_prop

private theorem facePerm_eq (e : Fin 4) : torusLoops.facePerm e = e + 3 := by
  revert e
  decide

private theorem side_one (e : Fin 4) (r : ℝ) : side e 1 r = side (torusLoops.facePerm e) 0 r := by
  rw [facePerm_eq]
  fin_cases e <;> simp [side, c, s] <;> congr 1 <;> ring

private theorem side_reverse (e : Fin 4) (t : ℝ) : side (e + 2) (1 - t) 1 = side e t 1 := by
  refine torusPoint_eq_iff.2 ?_
  fin_cases e <;> simp [c, s]
  · exact ⟨⟨0, by push_cast; ring⟩, -1, by norm_num⟩
  · exact ⟨⟨1, by norm_num⟩, 0, by push_cast; ring⟩
  · exact ⟨⟨0, by push_cast; ring⟩, 1, by norm_num⟩
  · exact ⟨⟨-1, by norm_num⟩, 0, by push_cast; ring⟩

private theorem side_zero_one (e : Fin 4) : side e 0 1 = torusPoint 1 1 := by
  refine torusPoint_eq_iff.2 ?_
  fin_cases e <;> simp [c, s] <;> exact ⟨-1, by norm_num⟩

private theorem abs_le_of_mem {t r : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hr : 0 ≤ r) (e : Fin 4) :
    |r * ((2 * t - 1) * c e - s e)| ≤ r ∧ |r * ((2 * t - 1) * s e + c e)| ≤ r := by
  have h1 := mul_nonneg hr ht.1
  have h2 := mul_nonneg hr (sub_nonneg.2 ht.2)
  rw [abs_le, abs_le]
  fin_cases e <;> simp [c, s] <;> constructor <;> (try constructor) <;> linarith

/-- A point of a side is determined by its place on the torus, unless the square is that of the two
loops. -/
private theorem eq_of_side_eq {e e' : Fin 4} {t t' r r' : ℝ} (ht : t ∈ Ico (0 : ℝ) 1)
    (ht' : t' ∈ Ico (0 : ℝ) 1) (hr : r ∈ Ioc (0 : ℝ) 1) (hr' : r' ∈ Ioc (0 : ℝ) 1)
    (h : side e t r = side e' t' r') : r = r' ∧ (r = 1 ∨ e = e' ∧ t = t') := by
  obtain ⟨⟨m, hm⟩, n, hn⟩ := torusPoint_eq_iff.1 h
  rcases (add_le_add hr.2 hr'.2).eq_or_lt with h1 | h1
  · have h2 : r = 1 := by linarith [hr.2, hr'.2]
    exact ⟨by linarith, .inl h2⟩
  have key {a b : ℝ} {k : ℤ} (hk : a = b + 2 * k) (ha : |a| ≤ r) (hb : |b| ≤ r') : a = b := by
    have h2 : |2 * (k : ℝ)| = |a - b| := by rw [hk, add_sub_cancel_left]
    rw [abs_mul, abs_two] at h2
    have h3 : |(k : ℝ)| < 1 := by linarith [abs_sub a b]
    simp [hk, Int.abs_lt_one_iff.1 (by exact_mod_cast h3 : |k| < 1)]
  have hx := key hm (abs_le_of_mem ⟨ht.1, ht.2.le⟩ hr.1.le e).1
    (abs_le_of_mem ⟨ht'.1, ht'.2.le⟩ hr'.1.le e').1
  have hy := key hn (abs_le_of_mem ⟨ht.1, ht.2.le⟩ hr.1.le e).2
    (abs_le_of_mem ⟨ht'.1, ht'.2.le⟩ hr'.1.le e').2
  have h2 := mul_nonneg hr.1.le ht.1
  have h3 := mul_pos hr.1 (sub_pos.2 ht.2)
  have h4 := mul_nonneg hr'.1.le ht'.1
  have h5 := mul_pos hr'.1 (sub_pos.2 ht'.2)
  by_cases he : e = e'
  · subst he
    have h6 : r = r' := by fin_cases e <;> simp [c, s] at hx hy <;> assumption
    subst h6
    refine ⟨rfl, .inr ⟨rfl, ?_⟩⟩
    have h7 := mul_left_cancel₀ hr.1.ne' hx
    have h8 := mul_left_cancel₀ hr.1.ne' hy
    fin_cases e <;> simp [c, s] at h7 h8 <;> assumption
  · exfalso
    fin_cases e <;> fin_cases e' <;> simp [c, s] at hx hy he <;> linarith [hr.1, hr'.1]

/-- Every point of the torus lies on the side of a square around the origin. -/
private theorem exists_side_eq (z : Circle × Circle) : ∃ e, ∃ t r : I, side e t r = z := by
  have h1 (z : Circle) : ∃ x : ℝ, |x| ≤ 1 ∧ Circle.exp (Real.pi * x) = z := by
    refine ⟨(z : ℂ).arg / Real.pi, ?_, ?_⟩
    · rw [abs_div, abs_of_pos Real.pi_pos, div_le_one Real.pi_pos]
      exact Complex.abs_arg_le_pi _
    · rw [mul_div_cancel₀ _ Real.pi_ne_zero, Circle.exp_arg]
  obtain ⟨z, w⟩ := z
  obtain ⟨x, hx, rfl⟩ := h1 z
  obtain ⟨y, hy, rfl⟩ := h1 w
  have h2 {a r : ℝ} (h : |a| ≤ r) (hr : r ≤ 1) :
      ∃ t r' : I, (r' : ℝ) = r ∧ r * (2 * t - 1) = a := by
    have h0 : 0 ≤ r := (abs_nonneg a).trans h
    rcases h0.eq_or_lt with rfl | h0
    · exact ⟨0, 0, rfl, by rw [zero_mul, abs_nonpos_iff.1 h]⟩
    have h3 : |a / r| ≤ 1 := by rwa [abs_div, abs_of_pos h0, div_le_one h0]
    exact ⟨⟨(a / r + 1) / 2, by linarith [(abs_le.1 h3).1], by linarith [(abs_le.1 h3).2]⟩,
      ⟨r, h0.le, hr⟩, rfl, by field_simp; ring⟩
  have h3 (e : Fin 4) (t r' : I) {r : ℝ} (hr : (r' : ℝ) = r)
      (hx : r * ((2 * t - 1) * c e - s e) = x) (hy : r * ((2 * t - 1) * s e + c e) = y) :
      ∃ e, ∃ t r : I, side e t r = (Circle.exp (Real.pi * x), Circle.exp (Real.pi * y)) :=
    ⟨e, t, r', by rw [side, hr, hx, hy, torusPoint]⟩
  rcases le_total |x| |y| with h | h
  · rcases abs_choice y with h4 | h4 <;> rw [h4] at h hy
    · obtain ⟨t, r, hr, ht⟩ := h2 h hy
      exact h3 0 t r hr (by simpa [c, s] using ht) (by simp [c, s])
    · rw [← abs_neg] at h
      obtain ⟨t, r, hr, ht⟩ := h2 h hy
      exact h3 2 t r hr (by simp [c, s]; linarith) (by simp [c, s])
  · rcases abs_choice x with h4 | h4 <;> rw [h4] at h hx
    · rw [← abs_neg] at h
      obtain ⟨t, r, hr, ht⟩ := h2 h hx
      exact h3 3 t r hr (by simp [c, s]) (by simp [c, s]; linarith)
    · obtain ⟨t, r, hr, ht⟩ := h2 h hx
      exact h3 1 t r hr (by simp [c, s]) (by simpa [c, s] using ht)

/-- The sides of the squares around the origin do not contain the origin. -/
private theorem side_eq_one_iff (e : Fin 4) (t r : I) : side e t r = (1, 1) ↔ r = 0 := by
  refine ⟨fun h => ?_, fun h => by simp [h, side, torusPoint]⟩
  rw [← torusPoint_zero] at h
  obtain ⟨⟨m, hm⟩, n, hn⟩ := torusPoint_eq_iff.1 h
  have key {a : ℝ} {k : ℤ} (hk : a = 0 + 2 * k) (ha : |a| ≤ r) : a = 0 := by
    rw [hk, zero_add, abs_mul, abs_two] at ha
    have h3 : |(k : ℝ)| < 1 := by linarith [r.2.2]
    simp [hk, Int.abs_lt_one_iff.1 (by exact_mod_cast h3 : |k| < 1)]
  have hx := key hm (abs_le_of_mem t.2 r.2.1 e).1
  have hy := key hn (abs_le_of_mem t.2 r.2.1 e).2
  refine Subtype.ext ?_
  fin_cases e <;> simp [c, s] at hx hy <;> simp [hx, hy]

/-- The map of the two loops to the torus. -/
private def loopsMap : C(Realization torusLoops.toLinkGraph, Circle × Circle) :=
  Realization.lift (fun _ => torusPoint 1 1) (fun e t => side e t 1) side_zero_one
    (fun e t => side_reverse e t) fun e => (continuous_side e).comp
      (by fun_prop : Continuous fun t : I => ((t : ℝ), (1 : ℝ)))

/-- Every point of the two loops lies on the loop `0` or on the loop `1`. -/
theorem exists_edgePoint_torusLoops (p : Realization torusLoops.toLinkGraph) :
    ∃ e : Fin 4, (e = 0 ∨ e = 1) ∧ ∃ t, edgePoint _ e t = p := by
  rcases Realization.exists_eq p with ⟨v, rfl⟩ | ⟨e, t, rfl⟩
  · exact ⟨0, .inl rfl, 0, edgePoint_zero 0⟩
  · have h := edgePoint_reverse (Γ := torusLoops.toLinkGraph) e t
    fin_cases e
    exacts [⟨0, .inl rfl, t, rfl⟩, ⟨1, .inr rfl, t, rfl⟩, ⟨0, .inl rfl, σ t, h⟩,
      ⟨1, .inr rfl, σ t, h⟩]

private theorem loopsMap_injective : Function.Injective loopsMap := by
  have h0 (e : Fin 4) {t : I} (ht : (t : ℝ) = 0) :
      edgePoint torusLoops.toLinkGraph e t = vertex _ () := by
    rw [show t = 0 from Subtype.ext ht]
    exact edgePoint_zero e
  have h1 (p : Realization torusLoops.toLinkGraph) : ∃ e : Fin 4, (e = 0 ∨ e = 1) ∧
      ∃ t : I, (t : ℝ) < 1 ∧ edgePoint _ e t = p := by
    obtain ⟨e, he, t, rfl⟩ := exists_edgePoint_torusLoops p
    rcases t.2.2.lt_or_eq with ht | ht
    · exact ⟨e, he, t, ht, rfl⟩
    · refine ⟨0, .inl rfl, 0, zero_lt_one, ?_⟩
      rw [show t = 1 from Subtype.ext ht, edgePoint_one, h0 _ rfl]
  have h2 {a b : I} (ha : (a : ℝ) < 1) (hb : (b : ℝ) < 1) {m : ℤ} (h : (a : ℝ) = b + m) :
      a = b := by
    have h3 : |(m : ℝ)| < 1 := abs_lt.2 ⟨by linarith [a.2.1], by linarith [b.2.1]⟩
    exact Subtype.ext (by simp [h, Int.abs_lt_one_iff.1 (by exact_mod_cast h3 : |m| < 1)])
  intro p q h
  obtain ⟨e, he, t, ht, rfl⟩ := h1 p
  obtain ⟨e', he', t', ht', rfl⟩ := h1 q
  obtain ⟨⟨m, hm⟩, n, hn⟩ := torusPoint_eq_iff.1 h
  rcases he with rfl | rfl <;> rcases he' with rfl | rfl <;> simp [c, s] at hm hn
  · rw [h2 ht ht' (m := m) (by linarith)]
  · have h3 := h2 (b := 0) ht zero_lt_one (m := m) (by push_cast; linarith)
    have h4 := h2 (b := 0) ht' zero_lt_one (m := 1 - n) (by push_cast; linarith)
    rw [h0 _ (congrArg _ h3), h0 _ (congrArg _ h4)]
  · have h3 := h2 (b := 0) ht zero_lt_one (m := 1 + n) (by push_cast; linarith)
    have h4 := h2 (b := 0) ht' zero_lt_one (m := -m) (by push_cast; linarith)
    rw [h0 _ (congrArg _ h3), h0 _ (congrArg _ h4)]
  · rw [h2 ht ht' (m := n) (by linarith)]

/-- The map of the surface of the two loops to the torus. -/
private def toTorus : C(Thickening torusLoops, Circle × Circle) :=
  Thickening.lift loopsMap (fun e => ⟨fun p => side e p.1 (1 + p.2)⁻¹, (continuous_side e).comp
      (g := fun p : ℝ × ℝ => side e p.1 p.2) (.prodMk (by fun_prop)
        (.inv₀ (by fun_prop) fun p => by positivity))⟩)
    (fun v => (v.2 0 rfl).elim) (fun e t => by simp; rfl) (fun e y => side_one e _)
    fun v => (v.2 0 rfl).elim

private theorem exists_strip (x : Thickening torusLoops) :
    ∃ e, ∃ t : I, (t : ℝ) < 1 ∧ ∃ y, strip torusLoops e t y = x := by
  have h (e : Fin 4) (t : I) (y : ℝ≥0) :
      ∃ e', ∃ t' : I, (t' : ℝ) < 1 ∧ ∃ y', strip torusLoops e' t' y' = strip torusLoops e t y := by
    rcases t.2.2.lt_or_eq with ht | ht
    · exact ⟨e, t, ht, y, rfl⟩
    · refine ⟨torusLoops.facePerm e, 0, zero_lt_one, y, ?_⟩
      rw [← strip_one, show t = 1 from Subtype.ext ht]
  rcases Thickening.exists_eq x with ⟨p, rfl⟩ | ⟨e, t, y, rfl⟩ | ⟨v, -⟩
  · rcases Realization.exists_eq p with ⟨v, rfl⟩ | ⟨e, t, rfl⟩
    · exact ⟨0, 0, zero_lt_one, 0, (strip_zero 0 0).trans (congrArg _ (edgePoint_zero 0))⟩
    · exact strip_zero (Γ := torusLoops) e t ▸ h e t 0
  · exact h e t y
  · exact (v.2 0 rfl).elim

private theorem inv_mem (y : ℝ≥0) : (1 + (y : ℝ))⁻¹ ∈ Ioc (0 : ℝ) 1 :=
  ⟨by positivity, inv_le_one_of_one_le₀ (by simp)⟩

private theorem toTorus_injective : Function.Injective toTorus := by
  intro x x' h
  obtain ⟨e, t, ht, y, rfl⟩ := exists_strip x
  obtain ⟨e', t', ht', y', rfl⟩ := exists_strip x'
  obtain ⟨h1, h2⟩ := eq_of_side_eq ⟨t.2.1, ht⟩ ⟨t'.2.1, ht'⟩ (inv_mem y) (inv_mem y') h
  obtain rfl : y = y' := NNReal.eq (add_left_cancel (inv_injective h1))
  rcases h2 with h2 | ⟨rfl, h2⟩
  · obtain rfl : y = 0 := by simpa using h2
    rw [strip_zero, strip_zero] at h ⊢
    exact congrArg _ (loopsMap_injective h)
  · rw [Subtype.ext h2]

/-- **The punctured torus.**  The surface of two loops on the torus that cross at their vertex is
the torus without a point. -/
theorem exists_homeomorph_torusLoops :
    ∃ h : Thickening torusLoops ≃ₜ ↥({(1, 1)}ᶜ : Set (Circle × Circle)), ∀ t : I,
      (h (spine torusLoops (edgePoint _ 0 t)) : Circle × Circle) = torusPoint (2 * t - 1) 1 ∧
      (h (spine torusLoops (edgePoint _ 1 t)) : Circle × Circle) = torusPoint (-1) (2 * t - 1) := by
  let F (p : Fin 4 × I × I) : Circle × Circle := side p.1 p.2.1 p.2.2
  have hF : Continuous F := continuous_prod_of_discrete_left.2 fun e =>
    (continuous_side e).comp (by fun_prop : Continuous fun p : I × I => ((p.1 : ℝ), (p.2 : ℝ)))
  have hF' : Function.Surjective F := fun z => by
    obtain ⟨e, t, r, h⟩ := exists_side_eq z
    exact ⟨(e, t, r), h⟩
  have hr (p : F ⁻¹' {(1, 1)}ᶜ) : (p.1.2.2 : ℝ) ≠ 0 := fun h =>
    p.2 ((side_eq_one_iff _ _ _).2 (Subtype.ext h))
  let k (p : F ⁻¹' {(1, 1)}ᶜ) : Thickening torusLoops :=
    strip torusLoops p.1.1 p.1.2.1 ((p.1.2.2 : ℝ)⁻¹ - 1).toNNReal
  have hk : Continuous k := by
    have h : Continuous fun p : Fin 4 × I × ℝ≥0 => strip torusLoops p.1 p.2.1 p.2.2 :=
      continuous_prod_of_discrete_left.2 continuous_strip
    exact h.comp (.prodMk (by fun_prop) (.prodMk (by fun_prop) (continuous_real_toNNReal.comp
      ((Continuous.inv₀ (by fun_prop) hr).sub continuous_const))))
  have hf (x : Thickening torusLoops) : toTorus x ∈ ({(1, 1)}ᶜ : Set (Circle × Circle)) := by
    obtain ⟨e, t, -, y, rfl⟩ := exists_strip x
    intro h
    have h1 := (side_eq_one_iff e t ⟨_, (inv_mem y).1.le, (inv_mem y).2⟩).1 h
    exact (inv_mem y).1.ne' (congrArg Subtype.val h1)
  let f (x : Thickening torusLoops) : ↥({(1, 1)}ᶜ : Set (Circle × Circle)) := ⟨toTorus x, hf x⟩
  have hfk : f ∘ k = ({(1, 1)}ᶜ : Set (Circle × Circle)).restrictPreimage F := by
    ext1 p
    refine Subtype.ext (congrArg (side p.1.1 p.1.2.1) ?_)
    have h := (one_le_inv₀ (p.1.2.2.2.1.lt_of_ne' (hr p))).2 p.1.2.2.2.2
    rw [Real.coe_toNNReal _ (sub_nonneg.2 h), add_sub_cancel, inv_inv]
  have hq : Topology.IsQuotientMap (f ∘ k) := by
    rw [hfk]
    exact (hF.isClosedMap.restrictPreimage _).isQuotientMap (hF.restrictPreimage)
      (restrictPreimage_surjective _ hF')
  have hfc : Continuous f := toTorus.continuous.subtype_mk hf
  refine ⟨(isHomeomorph_iff_isQuotientMap_injective.2 ⟨hq.of_comp hk hfc,
    fun x y h => toTorus_injective (congrArg Subtype.val h)⟩).homeomorph, fun t => ⟨?_, ?_⟩⟩
  · change side 0 t 1 = _
    simp [side, c, s]
  · change side 1 t 1 = _
    simp [side, c, s]

end Published2.FatGraph

end
