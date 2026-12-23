import Canon.Graph.TuttePlane
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Ring.Finite
import Mathlib.Logic.Relation
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Moves along a hyperbola of the Tutte plane

Replacing every edge of a graph by `k` parallel edges (the `k`-thickening) or by a path of `k`
edges (the `k`-stretch) turns the value of the Tutte polynomial at a point `(a, b)` into a
nonzero multiple of its value at another point of the same hyperbola `(a - 1) * (b - 1) = q`:
`b` becomes `b ^ k` for the thickening and `a` becomes `a ^ k` for the stretch. This file holds
the arithmetic of these moves and no graph: from every point off the hyperbolas `q = 0` and
`q = 1` that is not one of the special points of Jaeger, Vertigan and Welsh, at most two moves
reach a point with a coordinate that is nonzero and not a root of unity, so that further
thickenings or stretches give infinitely many points of the hyperbola
(`Graph.TutteMove.exists_reflTransGen_step_not_isOfFinOrder`). On the two lines of the
hyperbola `q = 0` one move does the same for the coordinate that is not `1`
(`Graph.TutteMove.exists_reflTransGen_step_good` holds both cases).
-/

namespace Graph.TutteMove

open Complex Finset

variable {F : Type*} [Field F]

/-- One move along a hyperbola `(a - 1) * (b - 1) = q` of the Tutte plane. With
`S = 1 + b + ⋯ + b ^ (k - 1)` the `k`-thickening leads from `(a, b)` to
`(1 + (a - 1) / S, b ^ k)`, and with `S = 1 + a + ⋯ + a ^ (k - 1)` the `k`-stretch leads to
`(a ^ k, 1 + (b - 1) / S)`; the move is allowed when `S` is not zero. -/
inductive Step : F × F → F × F → Prop
  | thicken (a b : F) (k : ℕ) (h : ∑ i ∈ range k, b ^ i ≠ 0) :
      Step (a, b) (1 + (a - 1) / ∑ i ∈ range k, b ^ i, b ^ k)
  | stretch (a b : F) (k : ℕ) (h : ∑ i ∈ range k, a ^ i ≠ 0) :
      Step (a, b) (a ^ k, 1 + (b - 1) / ∑ i ∈ range k, a ^ i)

/-- Off the line `b = 1`, the `k`-thickening is allowed when `b ^ k ≠ 1`, and leads to the
point of the hyperbola with second coordinate `b ^ k`. -/
theorem Step.thicken_of_ne_one {a b : F} (hb : b ≠ 1) (k : ℕ) (h : b ^ k ≠ 1) :
    Step (a, b) (1 + (a - 1) * (b - 1) / (b ^ k - 1), b ^ k) := by
  have hb' : b - 1 ≠ 0 := sub_ne_zero.2 hb
  have hk : b ^ k - 1 ≠ 0 := sub_ne_zero.2 h
  have hS : ∑ i ∈ range k, b ^ i ≠ 0 := by
    rw [geom_sum_eq hb]
    exact div_ne_zero hk hb'
  have := Step.thicken a b k hS
  rwa [geom_sum_eq hb, div_div_eq_mul_div] at this

/-- Off the line `a = 1`, the `k`-stretch is allowed when `a ^ k ≠ 1`, and leads to the point
of the hyperbola with first coordinate `a ^ k`. -/
theorem Step.stretch_of_ne_one {a b : F} (ha : a ≠ 1) (k : ℕ) (h : a ^ k ≠ 1) :
    Step (a, b) (a ^ k, 1 + (a - 1) * (b - 1) / (a ^ k - 1)) := by
  have ha' : a - 1 ≠ 0 := sub_ne_zero.2 ha
  have hk : a ^ k - 1 ≠ 0 := sub_ne_zero.2 h
  have hS : ∑ i ∈ range k, a ^ i ≠ 0 := by
    rw [geom_sum_eq ha]
    exact div_ne_zero hk ha'
  have := Step.stretch a b k hS
  rwa [geom_sum_eq ha, div_div_eq_mul_div, mul_comm (b - 1)] at this

/-- The moves are symmetric in the two coordinates: thickenings and stretches change places. -/
theorem Step.swap {p p' : F × F} (h : Step p p') : Step p.swap p'.swap := by
  cases h with
  | thicken a b k h => exact Step.stretch b a k h
  | stretch a b k h => exact Step.thicken b a k h

/-- A chain of moves, with the two coordinates exchanged. -/
theorem reflTransGen_step_swap {p p' : F × F} (h : Relation.ReflTransGen Step p p') :
    Relation.ReflTransGen Step p.swap p'.swap :=
  Relation.ReflTransGen.lift Prod.swap (fun _ _ h => Step.swap h) _ _ h

/-- A move between images under a homomorphism of fields comes from a move. -/
theorem Step.exists_of_map {K : Type*} [Field K] (φ : F →+* K) {p : F × F} {q : K × K}
    (h : Step (φ p.1, φ p.2) q) : ∃ p' : F × F, Step p p' ∧ (φ p'.1, φ p'.2) = q := by
  obtain ⟨a, b⟩ := p
  generalize hp : (φ a, φ b) = r at h
  cases h with
  | thicken a' b' k h =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
    have hS : ∑ i ∈ range k, b ^ i ≠ 0 := fun h0 => h (by simp [← map_pow, ← map_sum, h0])
    exact ⟨_, Step.thicken a b k hS, by simp [map_div₀]⟩
  | stretch a' b' k h =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
    have hS : ∑ i ∈ range k, a ^ i ≠ 0 := fun h0 => h (by simp [← map_pow, ← map_sum, h0])
    exact ⟨_, Step.stretch a b k hS, by simp [map_div₀]⟩

/-- A chain of moves between images under a homomorphism of fields comes from a chain. -/
theorem exists_reflTransGen_step_of_map {K : Type*} [Field K] (φ : F →+* K) {p : F × F}
    {q : K × K} (h : Relation.ReflTransGen Step (φ p.1, φ p.2) q) :
    ∃ p' : F × F, Relation.ReflTransGen Step p p' ∧ (φ p'.1, φ p'.2) = q := by
  induction h with
  | refl => exact ⟨p, .refl, rfl⟩
  | tail _ hs ih =>
    obtain ⟨p₁, h₁, rfl⟩ := ih
    obtain ⟨p₂, h₂, rfl⟩ := hs.exists_of_map φ
    exact ⟨p₂, h₁.tail h₂, rfl⟩

/-! ### Numbers of modulus one -/

/-- Two complex numbers of the same modulus have the same product with their conjugates. -/
private theorem mul_conj_eq_of_norm_eq {x y : ℂ} (h : ‖x‖ = ‖y‖) :
    x * (starRingEnd ℂ) x = y * (starRingEnd ℂ) y := by
  rw [Complex.mul_conj, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, h]

/-- A complex number of modulus one is not zero. -/
private theorem ne_zero_of_norm_eq_one {a : ℂ} (ha : ‖a‖ = 1) : a ≠ 0 := by
  rintro rfl
  simp at ha

/-- For `a`, `b` of modulus one, `a + b` and `1 + b` have the same modulus only if `a = 1` or
`a = b ^ 2`. -/
private theorem eq_of_norm_add_eq {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (h : ‖a + b‖ = ‖1 + b‖) : a = 1 ∨ a = b ^ 2 := by
  have ha0 := ne_zero_of_norm_eq_one ha
  have hb0 := ne_zero_of_norm_eq_one hb
  have key := mul_conj_eq_of_norm_eq h
  simp only [map_add, map_one, ← Complex.inv_eq_conj ha, ← Complex.inv_eq_conj hb] at key
  field_simp at key
  have : (a - 1) * (a - b ^ 2) = 0 := by linear_combination key
  rcases mul_eq_zero.1 this with h | h
  · exact .inl (sub_eq_zero.1 h)
  · exact .inr (sub_eq_zero.1 h)

/-- For `a`, `b` of modulus one, `a + b + b ^ 2` and `1 + b + b ^ 2` have the same modulus only
if `b = -1`, `a = 1` or `a = b ^ 3`. -/
private theorem eq_of_norm_add_add_eq {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (h : ‖a + b + b ^ 2‖ = ‖1 + b + b ^ 2‖) : b = -1 ∨ a = 1 ∨ a = b ^ 3 := by
  have ha0 := ne_zero_of_norm_eq_one ha
  have hb0 := ne_zero_of_norm_eq_one hb
  have key := mul_conj_eq_of_norm_eq h
  simp only [map_add, map_one, map_pow, ← Complex.inv_eq_conj ha, ← Complex.inv_eq_conj hb]
    at key
  field_simp at key
  have : (b + 1) * ((a - 1) * (a - b ^ 3)) = 0 := by linear_combination key
  rcases mul_eq_zero.1 this with h | h
  · exact .inl (eq_neg_of_add_eq_zero_left h)
  rcases mul_eq_zero.1 h with h | h
  · exact .inr (.inl (sub_eq_zero.1 h))
  · exact .inr (.inr (sub_eq_zero.1 h))

/-- For `a`, `b` of modulus one, `a + b + b ^ 2 = 0` forces `b ^ 3 = 1`. -/
private theorem pow_three_eq_one_of_add_add_eq_zero {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (h : a + b + b ^ 2 = 0) : b ^ 3 = 1 := by
  have ha0 := ne_zero_of_norm_eq_one ha
  have hb0 := ne_zero_of_norm_eq_one hb
  have key := congrArg (starRingEnd ℂ) h
  simp only [map_add, map_zero, map_pow, ← Complex.inv_eq_conj ha, ← Complex.inv_eq_conj hb]
    at key
  field_simp at key
  have h2 : b * (b ^ 2 + b + 1) = 0 := by
    have ha' : a = -b - b ^ 2 := by linear_combination h
    rw [ha'] at key
    linear_combination -key
  have h3 : b ^ 2 + b + 1 = 0 := (mul_eq_zero.1 h2).resolve_left hb0
  linear_combination (b - 1) * h3

/-- If the `2`-thickening of a point with both coordinates of modulus one is not allowed, or
leads to a first coordinate of modulus `0` or `1`, then `b = -1`, `a = -b` or `a = b ^ 2`. -/
private theorem eq_of_thicken_two {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (ha1 : a ≠ 1)
    (hb1 : b ≠ 1)
    (h : b ^ 2 ≠ 1 → ‖1 + (a - 1) * (b - 1) / (b ^ 2 - 1)‖ ≠ 0 →
      ‖1 + (a - 1) * (b - 1) / (b ^ 2 - 1)‖ = 1) :
    b = -1 ∨ a = -b ∨ a = b ^ 2 := by
  by_cases hb2 : b ^ 2 = 1
  · have : (b - 1) * (b + 1) = 0 := by linear_combination hb2
    exact .inl (eq_neg_of_add_eq_zero_left ((mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hb1)))
  have hb' : 1 + b ≠ 0 := fun h0 => hb2 (by linear_combination (b - 1) * h0)
  have e : 1 + (a - 1) * (b - 1) / (b ^ 2 - 1) = (a + b) / (1 + b) := by
    have : b ^ 2 - 1 ≠ 0 := sub_ne_zero.2 hb2
    field_simp
    ring
  rw [e, norm_div] at h
  by_cases hab : a + b = 0
  · exact .inr (.inl (eq_neg_of_add_eq_zero_left hab))
  have hn : ‖a + b‖ / ‖1 + b‖ ≠ 0 := div_ne_zero (norm_ne_zero_iff.2 hab) (norm_ne_zero_iff.2 hb')
  have := (div_eq_one_iff_eq (norm_ne_zero_iff.2 hb')).1 (h hb2 hn)
  exact .inr (.inr ((eq_of_norm_add_eq ha hb this).resolve_left ha1))

/-- If the `3`-thickening of a point with both coordinates of modulus one is not allowed, or
leads to a first coordinate of modulus `0` or `1`, then `b ^ 3 = 1`, `b = -1` or `a = b ^ 3`. -/
private theorem eq_of_thicken_three {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (ha1 : a ≠ 1)
    (h : b ^ 3 ≠ 1 → ‖1 + (a - 1) * (b - 1) / (b ^ 3 - 1)‖ ≠ 0 →
      ‖1 + (a - 1) * (b - 1) / (b ^ 3 - 1)‖ = 1) :
    b ^ 3 = 1 ∨ b = -1 ∨ a = b ^ 3 := by
  by_cases hb3 : b ^ 3 = 1
  · exact .inl hb3
  have hb' : 1 + b + b ^ 2 ≠ 0 := fun h0 => hb3 (by linear_combination (b - 1) * h0)
  have e : 1 + (a - 1) * (b - 1) / (b ^ 3 - 1) = (a + b + b ^ 2) / (1 + b + b ^ 2) := by
    have : b ^ 3 - 1 ≠ 0 := sub_ne_zero.2 hb3
    field_simp
    ring
  rw [e, norm_div] at h
  have hab : a + b + b ^ 2 ≠ 0 := fun h0 => hb3 (pow_three_eq_one_of_add_add_eq_zero ha hb h0)
  have hn : ‖a + b + b ^ 2‖ / ‖1 + b + b ^ 2‖ ≠ 0 :=
    div_ne_zero (norm_ne_zero_iff.2 hab) (norm_ne_zero_iff.2 hb')
  have := (div_eq_one_iff_eq (norm_ne_zero_iff.2 hb')).1 (h hb3 hn)
  rcases eq_of_norm_add_add_eq ha hb this with h | h | h
  · exact .inr (.inl h)
  · exact absurd h ha1
  · exact .inr (.inr h)

/-- From a point with both coordinates of modulus one and different from `1`, one of the
`2`- and `3`-thickenings and stretches leads to a coordinate of modulus other than `0` and
`1`, unless the point is `(-1, -1)`, `(i, -i)`, `(-i, i)`, `(j, j²)` or `(j², j)`. -/
private theorem exists_step_of_norm_eq_one {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (ha1 : a ≠ 1) (hb1 : b ≠ 1) :
    (∃ p, Step (a, b) p ∧ ((‖p.1‖ ≠ 0 ∧ ‖p.1‖ ≠ 1) ∨ (‖p.2‖ ≠ 0 ∧ ‖p.2‖ ≠ 1))) ∨
      (a = -1 ∧ b = -1) ∨ (b ^ 2 = -1 ∧ a = -b) ∨ (a ^ 2 + a + 1 = 0 ∧ b = a ^ 2) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hstep, h1, h2, h3⟩ := hcon
  have ha0 := ne_zero_of_norm_eq_one ha
  have hb0 := ne_zero_of_norm_eq_one hb
  have hT2 : b = -1 ∨ a = -b ∨ a = b ^ 2 :=
    eq_of_thicken_two ha hb ha1 hb1 fun h => (hstep _ (Step.thicken_of_ne_one hb1 2 h)).1
  have hT3 : b ^ 3 = 1 ∨ b = -1 ∨ a = b ^ 3 :=
    eq_of_thicken_three ha hb ha1 fun h => (hstep _ (Step.thicken_of_ne_one hb1 3 h)).1
  have hS2 : a = -1 ∨ b = -a ∨ b = a ^ 2 :=
    eq_of_thicken_two hb ha hb1 ha1 fun h => by
      rw [mul_comm (b - 1)]
      exact (hstep _ (Step.stretch_of_ne_one ha1 2 h)).2
  have hS3 : a ^ 3 = 1 ∨ a = -1 ∨ b = a ^ 3 :=
    eq_of_thicken_three hb ha hb1 fun h => by
      rw [mul_comm (b - 1)]
      exact (hstep _ (Step.stretch_of_ne_one ha1 3 h)).2
  -- the case `b = -1`
  have hbm : b ≠ -1 := by
    rintro rfl
    rcases hS2 with h | h | h
    · exact h1 h rfl
    · exact ha1 (by linear_combination h)
    · rcases hS3 with h' | h' | h'
      · have : a = -1 := by linear_combination -h' - a * h
        exact h1 this rfl
      · exact h1 h' rfl
      · exact ha1 (by linear_combination h' - a * h)
  -- the case `a = -1`
  have ham : a ≠ -1 := by
    rintro rfl
    rcases hT2 with h | h | h
    · exact hbm h
    · exact hb1 (by linear_combination h)
    · rcases hT3 with h' | h' | h'
      · exact hbm (by linear_combination -h' - b * h)
      · exact hbm h'
      · exact hb1 (by linear_combination h' - b * h)
  have hT2' : a = -b ∨ a = b ^ 2 := hT2.resolve_left hbm
  have hS2' : b = -a ∨ b = a ^ 2 := hS2.resolve_left ham
  have hT3' : b ^ 3 = 1 ∨ a = b ^ 3 := hT3.imp_right fun h => h.resolve_left hbm
  have hS3' : a ^ 3 = 1 ∨ b = a ^ 3 := hS3.imp_right fun h => h.resolve_left ham
  by_cases hab : a = -b
  · -- then `b ^ 2 = -1`
    refine h2 ?_ hab
    subst hab
    have key : ∀ {x : ℂ}, x ≠ 0 → -x = x ^ 3 → x ^ 2 = -1 := fun {x} hx h =>
      mul_left_cancel₀ hx (by linear_combination -h)
    rcases hT3' with h | h
    · rcases hS3' with h' | h'
      · exact absurd (by linear_combination (-1 / 2 : ℂ) * h - (1 / 2 : ℂ) * h') one_ne_zero
      · exact key hb0 (by linear_combination -h')
    · exact key hb0 h
  · have hab' : b ≠ -a := fun h => hab (by linear_combination h)
    have e1 := hT2'.resolve_left hab
    have e2 := hS2'.resolve_left hab'
    refine h3 ?_ e2
    have : a * ((a - 1) * (a ^ 2 + a + 1)) = 0 := by
      rw [e2] at e1
      linear_combination -e1
    exact ((mul_eq_zero.1 ((mul_eq_zero.1 this).resolve_left ha0)).resolve_left
      (sub_ne_zero.2 ha1))

/-- From a point `(a, 0)` with `a` of modulus one other than `1` and `-1`, the `2`-stretch, or
the `2`-stretch followed by the `3`-thickening when `a` is a primitive cube root of unity, leads
to a coordinate of modulus other than `0` and `1`. -/
private theorem exists_reflTransGen_step_of_eq_zero {a : ℂ} (ha : ‖a‖ = 1) (ha1 : a ≠ 1)
    (ham : a ≠ -1) :
    ∃ p, Relation.ReflTransGen Step (a, (0 : ℂ)) p ∧
      ((‖p.1‖ ≠ 0 ∧ ‖p.1‖ ≠ 1) ∨ (‖p.2‖ ≠ 0 ∧ ‖p.2‖ ≠ 1)) := by
  have ha0 := ne_zero_of_norm_eq_one ha
  have hap : a + 1 ≠ 0 := fun h => ham (eq_neg_of_add_eq_zero_left h)
  have ha2 : a ^ 2 ≠ 1 := fun h => by
    have : (a - 1) * (a + 1) = 0 := by linear_combination h
    exact hap ((mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 ha1))
  have e : 1 + (a - 1) * (0 - 1) / (a ^ 2 - 1) = a / (a + 1) := by
    have : a ^ 2 - 1 ≠ 0 := sub_ne_zero.2 ha2
    field_simp
    ring
  have hstep : Step (a, (0 : ℂ)) _ := Step.stretch_of_ne_one ha1 2 ha2
  rw [e] at hstep
  by_cases hn : ‖a + 1‖ = 1
  · have h3 : a ^ 2 + a + 1 = 0 := by
      have key := mul_conj_eq_of_norm_eq (hn.trans norm_one.symm)
      simp only [map_add, map_one, ← Complex.inv_eq_conj ha] at key
      field_simp at key
      linear_combination key
    have e' : a / (a + 1) = -a ^ 2 := by
      field_simp
      linear_combination h3
    rw [e'] at hstep
    have h6 : (-a ^ 2) ^ 3 = -1 := by linear_combination (-(a - 1) * (a ^ 3 + 1)) * h3
    have hb3 : (-a ^ 2) ^ 3 ≠ 1 := by
      rw [h6]
      norm_num
    have hb1 : -a ^ 2 ≠ 1 := fun h => ha0 (by linear_combination h3 + h)
    have hstep2 : Step (a ^ 2, -a ^ 2) _ := Step.thicken_of_ne_one hb1 3 hb3
    have e'' : 1 + (a ^ 2 - 1) * (-a ^ 2 - 1) / ((-a ^ 2) ^ 3 - 1) = (a + 1) / 2 := by
      rw [h6]
      field_simp
      linear_combination (-2 * a * (a - 1)) * h3
    rw [e''] at hstep2
    refine ⟨_, (Relation.ReflTransGen.single hstep).tail hstep2, .inl ?_⟩
    simp only [norm_div, hn]
    norm_num
  · refine ⟨_, .single hstep, .inr ?_⟩
    simp only [norm_div, ha]
    have hpos : 0 < ‖a + 1‖ := norm_pos_iff.2 hap
    refine ⟨by positivity, fun h => hn ?_⟩
    field_simp at h
    exact h.symm

/-- A complex number of modulus other than `0` and `1` is nonzero and not a root of unity. -/
private theorem not_isOfFinOrder_of_norm {p : ℂ × ℂ}
    (h : (‖p.1‖ ≠ 0 ∧ ‖p.1‖ ≠ 1) ∨ (‖p.2‖ ≠ 0 ∧ ‖p.2‖ ≠ 1)) :
    (p.1 ≠ 0 ∧ ¬ IsOfFinOrder p.1) ∨ (p.2 ≠ 0 ∧ ¬ IsOfFinOrder p.2) :=
  h.imp (fun h => ⟨norm_ne_zero_iff.1 h.1, fun hf => h.2 hf.norm_eq_one⟩)
    fun h => ⟨norm_ne_zero_iff.1 h.1, fun hf => h.2 hf.norm_eq_one⟩

/-- The lemma of Jaeger, Vertigan and Welsh on the orbits of thickenings and stretches, for
complex points. -/
private theorem exists_reflTransGen_step_complex (a b : ℂ) (h0 : (a - 1) * (b - 1) ≠ 0)
    (h1 : (a - 1) * (b - 1) ≠ 1)
    (hs : (a, b) ∉ tutteSpecialPoints) :
    ∃ p : ℂ × ℂ, Relation.ReflTransGen Step (a, b) p ∧
      ((p.1 ≠ 0 ∧ ¬ IsOfFinOrder p.1) ∨ (p.2 ≠ 0 ∧ ¬ IsOfFinOrder p.2)) := by
  have ha1 : a ≠ 1 := fun h => h0 (by simp [h])
  have hb1 : b ≠ 1 := fun h => h0 (by simp [h])
  by_cases hga : a ≠ 0 ∧ ¬ IsOfFinOrder a
  · exact ⟨(a, b), .refl, .inl hga⟩
  by_cases hgb : b ≠ 0 ∧ ¬ IsOfFinOrder b
  · exact ⟨(a, b), .refl, .inr hgb⟩
  have ha' : a = 0 ∨ ‖a‖ = 1 := by
    by_contra h
    push Not at h
    exact hga ⟨h.1, fun hf => h.2 hf.norm_eq_one⟩
  have hb' : b = 0 ∨ ‖b‖ = 1 := by
    by_contra h
    push Not at h
    exact hgb ⟨h.1, fun hf => h.2 hf.norm_eq_one⟩
  have hj := Complex.isPrimitiveRoot_exp 3 (by norm_num)
  simp only [Nat.cast_ofNat] at hj
  set j : ℂ := exp (2 * Real.pi * I / 3)
  simp only [tutteSpecialPoints, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq,
    not_or] at hs
  obtain ⟨-, hs1, hs2, hs3, hs4, hs5, hs6, hs7⟩ := hs
  rcases ha' with rfl | ha <;> rcases hb' with rfl | hb
  · exact absurd (by norm_num) h1
  · have hbm : b ≠ -1 := fun h => hs2 ⟨rfl, h⟩
    obtain ⟨p, hp, hg⟩ := exists_reflTransGen_step_of_eq_zero hb hb1 hbm
    exact ⟨p.swap, reflTransGen_step_swap hp, (not_isOfFinOrder_of_norm hg).symm⟩
  · have ham : a ≠ -1 := fun h => hs3 ⟨h, rfl⟩
    obtain ⟨p, hp, hg⟩ := exists_reflTransGen_step_of_eq_zero ha ha1 ham
    exact ⟨p, hp, not_isOfFinOrder_of_norm hg⟩
  · rcases exists_step_of_norm_eq_one ha hb ha1 hb1 with
      ⟨p, hp, hg⟩ | ⟨rfl, rfl⟩ | ⟨h2, rfl⟩ | ⟨h3, rfl⟩
    · exact ⟨p, .single hp, not_isOfFinOrder_of_norm hg⟩
    · exact absurd ⟨rfl, rfl⟩ hs1
    · have : (b - I) * (b + I) = 0 := by linear_combination h2 - I_sq
      rcases mul_eq_zero.1 this with h | h
      · obtain rfl : b = I := sub_eq_zero.1 h
        exact absurd ⟨rfl, rfl⟩ hs5
      · obtain rfl : b = -I := eq_neg_of_add_eq_zero_left h
        exact absurd ⟨neg_neg I, rfl⟩ hs4
    · have hj3 : j ^ 3 = 1 := hj.pow_eq_one
      have hj1 : j ^ 2 + j + 1 = 0 := by
        have : (j - 1) * (j ^ 2 + j + 1) = 0 := by linear_combination hj3
        exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 (hj.ne_one (by norm_num)))
      have : (a - j) * (a - j ^ 2) = 0 := by linear_combination h3 - a * hj1 + hj3
      rcases mul_eq_zero.1 this with h | h
      · obtain rfl : a = j := sub_eq_zero.1 h
        exact absurd ⟨rfl, rfl⟩ hs6
      · obtain rfl : a = j ^ 2 := sub_eq_zero.1 h
        exact absurd ⟨rfl, by linear_combination j * hj3⟩ hs7

/-- **The orbit lemma of Jaeger, Vertigan and Welsh.** Let `(a, b)` be a point of a field that
maps to `ℂ`, off the hyperbolas `(a - 1) * (b - 1) = 0` and `(a - 1) * (b - 1) = 1` and not one
of the special points `Graph.tutteSpecialPoints`. Then finitely many thickenings and stretches
(at most two, of orders `2` and `3`) lead from `(a, b)` to a point one of whose coordinates is
nonzero and not a root of unity. -/
theorem exists_reflTransGen_step_not_isOfFinOrder (φ : F →+* ℂ) (a b : F)
    (h0 : (a - 1) * (b - 1) ≠ 0) (h1 : (a - 1) * (b - 1) ≠ 1)
    (hs : (φ a, φ b) ∉ tutteSpecialPoints) :
    ∃ p : F × F, Relation.ReflTransGen Step (a, b) p ∧
      ((p.1 ≠ 0 ∧ ¬ IsOfFinOrder p.1) ∨ (p.2 ≠ 0 ∧ ¬ IsOfFinOrder p.2)) := by
  have h0' : (φ a - 1) * (φ b - 1) ≠ 0 := by
    rw [← map_one φ, ← map_sub, ← map_sub, ← map_mul]
    exact (map_ne_zero φ).2 h0
  have h1' : (φ a - 1) * (φ b - 1) ≠ 1 := fun h =>
    h1 (φ.injective (by simpa using h))
  obtain ⟨q, hq, hg⟩ := exists_reflTransGen_step_complex (φ a) (φ b) h0' h1' hs
  obtain ⟨p, hp, rfl⟩ := exists_reflTransGen_step_of_map φ (p := (a, b)) hq
  refine ⟨p, hp, hg.imp ?_ ?_⟩ <;> rintro ⟨hne, hfin⟩ <;>
    exact ⟨fun h => hne (by simp [h]), fun h => hfin (φ.toMonoidHom.isOfFinOrder h)⟩

/-- For a complex number `β ≠ 1` that is zero or of modulus one, one of `1 + (β - 1) / 2` and
`1 + (β - 1) / 3` has a modulus other than `0` and `1`. -/
private theorem exists_norm_one_add_sub_div {β : ℂ} (hβ : β ≠ 1) (h : β = 0 ∨ ‖β‖ = 1) :
    ∃ k : ℕ, k ≠ 0 ∧ ‖1 + (β - 1) / (k : ℂ)‖ ≠ 0 ∧ ‖1 + (β - 1) / (k : ℂ)‖ ≠ 1 := by
  by_cases hm : β = -1
  · subst hm
    exact ⟨3, by norm_num, by norm_num, by norm_num⟩
  · have e : 1 + (β - 1) / ((2 : ℕ) : ℂ) = (1 + β) / 2 := by
      push_cast
      ring
    refine ⟨2, by norm_num, ?_, fun h1 => ?_⟩
    · rw [e, norm_div]
      exact div_ne_zero (norm_ne_zero_iff.2 fun h0 => hm (eq_neg_of_add_eq_zero_right h0))
        (by norm_num)
    · rw [e, norm_div, div_eq_one_iff_eq (by norm_num)] at h1
      rcases h with rfl | hn
      · norm_num at h1
      · have hβ0 := ne_zero_of_norm_eq_one hn
        have key := mul_conj_eq_of_norm_eq h1
        simp only [map_add, map_one, map_ofNat, ← Complex.inv_eq_conj hn] at key
        field_simp at key
        have : (β - 1) ^ 2 = 0 := by linear_combination key
        exact hβ (sub_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 this))

/-- On the line `a = 1` of the Tutte plane, away from `(1, 1)`, at most one stretch (by `2` or
`3`) leads to a point whose second coordinate is nonzero and not a root of unity. -/
theorem exists_reflTransGen_step_of_eq_one (φ : F →+* ℂ) {b : F} (hb : b ≠ 1) :
    ∃ p : F × F, Relation.ReflTransGen Step (1, b) p ∧ p.2 ≠ 0 ∧ ¬ IsOfFinOrder p.2 := by
  by_cases hg : b ≠ 0 ∧ ¬ IsOfFinOrder b
  · exact ⟨(1, b), .refl, hg⟩
  have hφ : φ b = 0 ∨ ‖φ b‖ = 1 := by
    by_contra h
    push Not at h
    exact hg ⟨fun h0 => h.1 (by rw [h0, map_zero]),
      fun hf => h.2 (φ.toMonoidHom.isOfFinOrder hf).norm_eq_one⟩
  obtain ⟨k, hk, h0, h1⟩ := exists_norm_one_add_sub_div
    (fun h => hb (φ.injective (by rw [h, map_one]))) hφ
  have hk' : (k : F) ≠ 0 := fun h => hk (by
    have := congrArg φ h
    rw [map_natCast, map_zero] at this
    exact_mod_cast this)
  have hS : ∑ i ∈ range k, (1 : F) ^ i = k := by simp
  have hstep := Step.stretch (1 : F) b k (by rwa [hS])
  rw [hS] at hstep
  have e : φ (1 + (b - 1) / (k : F)) = 1 + (φ b - 1) / (k : ℂ) := by simp [map_div₀]
  refine ⟨_, .single hstep, fun h => h0 ?_, fun h => h1 ?_⟩
  · rw [← e, show 1 + (b - 1) / (k : F) = 0 from h, map_zero, norm_zero]
  · rw [← e]
    exact (φ.toMonoidHom.isOfFinOrder h).norm_eq_one

/-- **Moving to a good point of a hyperbola.** Let `(a, b)` be a point of a field that maps to
`ℂ`, off the hyperbola `(a - 1) * (b - 1) = 1` and not one of the special points
`Graph.tutteSpecialPoints`. Then finitely many thickenings and stretches lead from `(a, b)` to a
point `p` such that `a ≠ 1` and the first coordinate of `p` is nonzero and not a root of unity,
or `b ≠ 1` and the second coordinate of `p` is nonzero and not a root of unity. -/
theorem exists_reflTransGen_step_good (φ : F →+* ℂ) (a b : F) (h1 : (a - 1) * (b - 1) ≠ 1)
    (hs : (φ a, φ b) ∉ tutteSpecialPoints) :
    ∃ p : F × F, Relation.ReflTransGen Step (a, b) p ∧
      ((a ≠ 1 ∧ p.1 ≠ 0 ∧ ¬ IsOfFinOrder p.1) ∨ (b ≠ 1 ∧ p.2 ≠ 0 ∧ ¬ IsOfFinOrder p.2)) := by
  by_cases ha : a = 1
  · subst ha
    have hb : b ≠ 1 := by
      rintro rfl
      exact hs (by simp [tutteSpecialPoints])
    obtain ⟨p, hp, hg⟩ := exists_reflTransGen_step_of_eq_one φ hb
    exact ⟨p, hp, .inr ⟨hb, hg⟩⟩
  by_cases hb : b = 1
  · subst hb
    obtain ⟨p, hp, hg⟩ := exists_reflTransGen_step_of_eq_one φ ha
    exact ⟨p.swap, reflTransGen_step_swap hp, .inl ⟨ha, hg⟩⟩
  · obtain ⟨p, hp, hg⟩ := exists_reflTransGen_step_not_isOfFinOrder φ a b
      (mul_ne_zero (sub_ne_zero.2 ha) (sub_ne_zero.2 hb)) h1 hs
    exact ⟨p, hp, hg.imp (fun h => ⟨ha, h⟩) fun h => ⟨hb, h⟩⟩

end Graph.TutteMove
