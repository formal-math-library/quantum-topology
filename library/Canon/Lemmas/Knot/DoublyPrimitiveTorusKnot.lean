/-
The torus knot `T(2, 3)` is doubly primitive.
-/
import Canon.Knot.DoublyPrimitive
import Canon.Lemmas.Manifold3.TunnelOneTrefoil

/-!
# A nontrivial doubly primitive knot

The trefoil `Manifold3.TunnelOne.bridgeKnot` lies on the surface of genus two of the great circle
with one tunnel.  The two sides go to the plane without the points `0` and `1`, and there the
trefoil becomes the products of loops `a b a` and `a b⁻¹ a`, for `a` around `0` and `b` around
`1`.  Both are primitive in the free group on `a` and `b`, and the circle of
`Canon.Lemmas.Manifold3.TunnelOneCurve` goes to `a`, so the trefoil is primitive on both sides.

## Main results

* `Manifold3.TunnelOne.isPrimitiveCurve_bridgeKnot_one`,
  `Manifold3.TunnelOne.isPrimitiveCurve_bridgeKnot_two`: the trefoil is primitive on both sides.
* `Knot.isDoublyPrimitive_torusKnot_two_three`: the torus knot `T(2, 3)` is doubly primitive.
-/

open Set Complex Surface Surface.PointPush
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Manifold3.TunnelOne

open Knot.SphereTunnel (S3)

/-- A segment avoids `0` and `1` if its ends are not on opposite sides of the real line and, when
both are real, in the same component of the line without these points. -/
theorem segment_mem_pants {z w : ℂ} (hz : z ∈ twicePuncturedPlane) (hw : w ∈ twicePuncturedPlane)
    (him : 0 ≤ z.im * w.im)
    (hre : z.im = 0 → w.im = 0 → 0 < z.re * w.re ∧ 0 < (z.re - 1) * (w.re - 1)) (s : I) :
    (1 - (s : ℝ) : ℂ) * z + (s : ℂ) * w ∈ twicePuncturedPlane := by
  have hs0 := s.2.1
  have hs1 := s.2.2
  rcases hs0.eq_or_lt with hs | hs
  · simpa [← hs] using hz
  rcases hs1.eq_or_lt with hs' | hs'
  · simpa [hs'] using hw
  have key : ∀ c : ℝ, (1 - (s : ℝ) : ℂ) * z + (s : ℂ) * w = (c : ℂ) →
      z.im = 0 ∧ w.im = 0 ∧ (1 - (s : ℝ)) * (z.re - c) + s * (w.re - c) = 0 := fun c h => by
    have e1 := congrArg Complex.re h
    have e2 := congrArg Complex.im h
    simp at e1 e2
    have h0 : z.im = 0 := by
      have h1 : (1 - (s : ℝ)) * z.im ^ 2 + s * (z.im * w.im) = 0 := by linear_combination z.im * e2
      have h2 : (1 - (s : ℝ)) * z.im ^ 2 = 0 := le_antisymm (by linarith [mul_nonneg hs0 him])
        (mul_nonneg (sub_nonneg.2 hs1) (sq_nonneg _))
      exact sq_eq_zero_iff.1 ((mul_eq_zero.1 h2).resolve_left (sub_pos.2 hs').ne')
    refine ⟨h0, ?_, by linear_combination e1⟩
    rw [h0, mul_zero, zero_add] at e2
    exact (mul_eq_zero.1 e2).resolve_left hs.ne'
  refine mem_twicePuncturedPlane.2 ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨hzi, hwi, e⟩ := key 0 (by simpa using h)
    have hp := (hre hzi hwi).1
    have : (1 - (s : ℝ)) * z.re ^ 2 + s * (z.re * w.re) = 0 := by linear_combination z.re * e
    linarith [mul_pos hs hp, mul_nonneg (sub_nonneg.2 hs1) (sq_nonneg z.re)]
  · obtain ⟨hzi, hwi, e⟩ := key 1 (by simpa using h)
    have hp := (hre hzi hwi).2
    have : (1 - (s : ℝ)) * (z.re - 1) ^ 2 + s * ((z.re - 1) * (w.re - 1)) = 0 := by
      linear_combination (z.re - 1) * e
    linarith [mul_pos hs hp, mul_nonneg (sub_nonneg.2 hs1) (sq_nonneg (z.re - 1))]

/-- Two loops whose values at corresponding parameters are joined by such segments are
homotopic. -/
theorem homotopic_of_segments {γ δ : Path pantsBase pantsBase} (φ : ℝ → ℝ) (hφ : Continuous φ)
    (h0 : φ 0 = 0) (h1 : φ 1 = 1) (hI : ∀ u : I, φ u ∈ I)
    (him : ∀ u : I, 0 ≤ (γ ⟨φ u, hI u⟩ : ℂ).im * (δ u : ℂ).im)
    (hre : ∀ u : I, (γ ⟨φ u, hI u⟩ : ℂ).im = 0 → (δ u : ℂ).im = 0 →
      0 < (γ ⟨φ u, hI u⟩ : ℂ).re * (δ u : ℂ).re ∧
        0 < ((γ ⟨φ u, hI u⟩ : ℂ).re - 1) * ((δ u : ℂ).re - 1)) :
    γ.Homotopic δ := by
  let γ' : Path pantsBase pantsBase :=
    { toFun := fun u => γ ⟨φ u, hI u⟩
      continuous_toFun := γ.continuous.comp ((hφ.comp continuous_subtype_val).subtype_mk _)
      source' := by
        show γ ⟨φ (0 : I), _⟩ = _
        exact (congrArg γ (Subtype.ext h0)).trans γ.source
      target' := by
        show γ ⟨φ (1 : I), _⟩ = _
        exact (congrArg γ (Subtype.ext h1)).trans γ.target }
  refine Path.Homotopic.trans (show γ.Homotopic γ' from homotopic_of_family
    (fun s u => ((γ.extend ((1 - s) * u + s * φ u) : ↥twicePuncturedPlane) : ℂ)) ?_
    (fun s t => Subtype.coe_prop _) ?_ ?_ ?_ ?_) ?_
  · exact continuous_subtype_val.comp (γ.continuous_extend.comp (by fun_prop))
  · intro t
    simp [Path.extend_apply]
  · intro t
    simp only [sub_self, zero_mul, zero_add, one_mul]
    rw [Path.extend_apply γ (hI t)]
    rfl
  · intro s
    simp only [h0, mul_zero, add_zero]
    rw [Path.extend_zero]
    rfl
  · intro s
    simp only [h1, mul_one, sub_add_cancel]
    rw [Path.extend_one]
    rfl
  · have e0 : ((γ' 0 : ↥twicePuncturedPlane) : ℂ) = 1 / 2 := congrArg Subtype.val γ'.source
    have e1 : ((γ' 1 : ↥twicePuncturedPlane) : ℂ) = 1 / 2 := congrArg Subtype.val γ'.target
    have d0 : ((δ 0 : ↥twicePuncturedPlane) : ℂ) = 1 / 2 := congrArg Subtype.val δ.source
    have d1 : ((δ 1 : ↥twicePuncturedPlane) : ℂ) = 1 / 2 := congrArg Subtype.val δ.target
    refine homotopic_of_family
      (fun s u => (1 - (s : ℂ)) * (γ'.extend u : ↥twicePuncturedPlane) +
        (s : ℂ) * (δ.extend u : ↥twicePuncturedPlane)) ?_ ?_ ?_ ?_ ?_ ?_
    · refine Continuous.add (Continuous.mul (by fun_prop) ?_) (Continuous.mul (by fun_prop) ?_)
      · exact continuous_subtype_val.comp (γ'.continuous_extend.comp (by fun_prop))
      · exact continuous_subtype_val.comp (δ.continuous_extend.comp (by fun_prop))
    · intro s t
      rw [Path.extend_apply γ' t.2, Path.extend_apply δ t.2]
      exact segment_mem_pants (Subtype.coe_prop _) (Subtype.coe_prop _) (him t) (hre t) s
    · intro t
      simp
    · intro t
      simp
    · intro s
      rw [Path.extend_zero, Path.extend_zero]
      show (1 - ((s : ℝ) : ℂ)) * (1 / 2) + ((s : ℝ) : ℂ) * (1 / 2) = 1 / 2
      ring
    · intro s
      rw [Path.extend_one, Path.extend_one]
      show (1 - ((s : ℝ) : ℂ)) * (1 / 2) + ((s : ℝ) : ℂ) * (1 / 2) = 1 / 2
      ring

/-- A loop of a handlebody of genus two is primitive if the plane without two points sees it as
`a c a`, with `c` the loop `b` or its inverse, and some other loop as `a`. -/
theorem isPrimitiveElement_of_aca {H : Set S3} (hH : IsSmoothHandlebody 2 H) {x : H}
    (Ψ : C(H, ↥twicePuncturedPlane)) (hx : Ψ x = pantsBase) (k a : Path x x)
    {c : Path pantsBase pantsBase} (hc : c = pantsLoopOne ∨ c = pantsLoopOne.symm)
    (hk : ((k.map Ψ.continuous).cast hx.symm hx.symm).Homotopic
      (pantsLoopZero.trans (c.trans pantsLoopZero)))
    (ha : ((a.map Ψ.continuous).cast hx.symm hx.symm).Homotopic pantsLoopZero) :
    IsFreeGroup.IsPrimitiveElement
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk k)) := by
  obtain ⟨e, he⟩ := exists_surjective_freeGroup_two hH x
  set g₀ : FreeGroup (Fin 2) := FreeGroup.of 0
  set g₁ : FreeGroup (Fin 2) := FreeGroup.of 1
  have key : ∀ (l : Path x x) (m : Path pantsBase pantsBase),
      ((l.map Ψ.continuous).cast hx.symm hx.symm).Homotopic m →
      FundamentalGroup.mapOfEq Ψ hx (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l)) =
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk m) := fun l m h => by
    rw [FundamentalGroup.mapOfEq_apply]
    exact Quotient.sound h
  have hmul : ∀ p q : Path pantsBase pantsBase,
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (p.trans q)) =
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q) *
          FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p) := fun p q => rfl
  have hinv : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk pantsLoopOne.symm) =
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk pantsLoopOne))⁻¹ := rfl
  obtain ⟨v, hv⟩ : ∃ v,
      ∀ (φ : FundamentalGroup ↥twicePuncturedPlane pantsBase →* FreeGroup (Fin 2)),
      φ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk pantsLoopOne)) = v →
      φ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk c)) = g₁⁻¹ * g₀ * g₁⁻¹ := by
    rcases hc with rfl | rfl
    · exact ⟨_, fun φ h => h⟩
    · exact ⟨(g₁⁻¹ * g₀ * g₁⁻¹)⁻¹, fun φ h => by rw [hinv, map_inv, h, inv_inv]⟩
  obtain ⟨φ, hφ0, hφ1⟩ := exists_monoidHom_pantsLoop g₁ v
  refine IsFreeGroup.isPrimitiveElement_of_surjective he
    (f := φ.comp (FundamentalGroup.mapOfEq Ψ hx))
    (b := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk a)) ?_ ?_
  · rw [MonoidHom.comp_apply, key k _ hk, hmul, hmul, map_mul, map_mul, hφ0, hv φ hφ1]
    simp only [g₀, g₁]
    group
  · rw [MonoidHom.comp_apply, key a _ ha]
    exact hφ0

/-- The point of parameter `0` of the trefoil is the one of the circle. -/
theorem bridgeKnot_zero : bridgeKnot 0 0 = circleKnot 0 0 := by
  apply Subtype.ext
  rw [bridgeKnot_apply, circleKnot_apply, bridgeVector_inner (by norm_num)]
  obtain ⟨h2, hl, -⟩ := side_spec
  have hs : (√2 : ℝ)⁻¹ = side := by
    rw [side, ← Real.sqrt_div_self]
  ext i
  fin_cases i <;>
    simp [doubledPoint, doubledVec, circleFnVec, show (1 : ℝ) + 1 = 2 by norm_num, hs]

/-- The coordinates of the trefoil. -/
theorem bridgeKnot_coords (t : ℝ) :
    (bridgeKnot 0 t).1 0 = (√((bridgeVector t).1 ^ 2 + (bridgeVector t).2 ^ 2 + 1))⁻¹ *
        (bridgeVector t).1 ∧
      (bridgeKnot 0 t).1 1 = (√((bridgeVector t).1 ^ 2 + (bridgeVector t).2 ^ 2 + 1))⁻¹ *
        (bridgeVector t).2 ∧
      (bridgeKnot 0 t).1 2 = (√((bridgeVector t).1 ^ 2 + (bridgeVector t).2 ^ 2 + 1))⁻¹ *
        Real.cos (2 * t) ∧
      (bridgeKnot 0 t).1 3 = (√((bridgeVector t).1 ^ 2 + (bridgeVector t).2 ^ 2 + 1))⁻¹ *
        Real.sin (2 * t) := by
  rw [bridgeKnot_apply]
  simp [doubledPoint, doubledVec]

/-- On the rim the height is `1`, and past the tunnel it is less than `1/2`. -/
theorem bridgeVector_rim {t : ℝ} :
    (Real.cos t = 1 / 2 → bridgeVector t = (0, 1)) ∧
      (Real.cos t = -1 → (bridgeVector t).1 = 0 ∧ 0 < (bridgeVector t).2 ∧
        (bridgeVector t).2 < 1 / 2) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h3 : Real.cos (3 * t) = -1 := by rw [Real.cos_three_mul, h]; norm_num
    refine Prod.ext (bridgeVector_outer h3).1 ?_
    have hR : bridgeRadius (-Real.cos t) = 1 := by
      rw [bridgeRadius_eq, h3, bridgeEnvelope, h]; ring
    simp only [bridgeVector, hR]
    have hd : denom (1 ^ 2) = 1 - holeCentre ^ 2 := by unfold denom offset; ring
    rw [hd, one_pow, div_self]
    nlinarith [holeCentre_bounds.1, holeCentre_bounds.2]
  · have h3 : Real.cos (3 * t) = -1 := by rw [Real.cos_three_mul, h]; norm_num
    obtain ⟨ho1, ho2⟩ := bridgeVector_outer h3
    refine ⟨ho1, ho2, ?_⟩
    have hR : bridgeRadius (-Real.cos t) = highEnd := by
      rw [bridgeRadius_eq, h3, bridgeEnvelope, h]; ring
    simp only [bridgeVector, hR]
    obtain ⟨⟨s1, s2⟩, c1, c2⟩ := slope_bounds, holeCentre_bounds
    obtain ⟨e1, e2⟩ := highEnd_bounds
    have hd := denom_pos_of_le_one (show highEnd ^ 2 ≤ 1 by nlinarith)
    rw [div_lt_iff₀ hd, denom, offset]
    have : 2 / 10 * (1 - (89 / 100) ^ 2) ≤ -slope * (1 - highEnd ^ 2) :=
      mul_le_mul (by linarith) (by nlinarith) (by norm_num) (by linarith)
    nlinarith [pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ holeCentre) c2.le 2,
      pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ highEnd) e2.le 2,
      pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 795 / 1000) c1.le 2]

/-! ### The image on the second side -/

/-- The image of the trefoil in the plane without two points, on the second side. -/
theorem outerMap_bridgeKnot (t : ℝ) (h : bridgeKnot 0 t ∈ sideTwo) :
    ((outerMap ⟨bridgeKnot 0 t, h⟩ : ↥twicePuncturedPlane) : ℂ) =
      ((1 + (bridgeKnot 0 t).1 1 * side : ℝ) : ℂ) * Complex.exp ((2 * t : ℝ) * Complex.I) := by
  obtain ⟨-, -, e2, e3⟩ := bridgeKnot_coords t
  show outerValue _ = _
  set N := (√((bridgeVector t).1 ^ 2 + (bridgeVector t).2 ^ 2 + 1))⁻¹
  have hN : 0 < N := inv_pos.2 (Real.sqrt_pos.2 (by positivity))
  have hR : √((bridgeKnot 0 t).1 2 ^ 2 + (bridgeKnot 0 t).1 3 ^ 2) = N := by
    rw [e2, e3, show (N * Real.cos (2 * t)) ^ 2 + (N * Real.sin (2 * t)) ^ 2 = N ^ 2 by
      linear_combination N ^ 2 * Real.cos_sq_add_sin_sq (2 * t), Real.sqrt_sq hN.le]
  rw [outerValue, hR]
  apply Complex.ext <;>
    simp only [exp_mul_I_re_im, Complex.add_re,
      Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, e2, e3] <;>
    field_simp <;> ring

/-- The factor in that image: positive, `1/2` at the centred hole and more than `1` past the
tunnel. -/
theorem outerScale_spec (t : ℝ) :
    0 < 1 + (bridgeKnot 0 t).1 1 * side ∧
      (Real.cos (3 * t) = 1 → 1 + (bridgeKnot 0 t).1 1 * side = 1 / 2) ∧
      (Real.cos (3 * t) = -1 → 1 < 1 + (bridgeKnot 0 t).1 1 * side) := by
  obtain ⟨h2, hl, hu⟩ := side_spec
  obtain ⟨-, e1, -, -⟩ := bridgeKnot_coords t
  refine ⟨?_, fun h => ?_, fun h => ?_⟩
  · have hy : (bridgeKnot 0 t).1 1 ^ 2 ≤ 1 := by
      have hsum := EuclideanSpace.real_norm_sq_eq (bridgeKnot 0 t).1
      rw [norm_eq_of_mem_sphere, Fin.sum_univ_four] at hsum
      nlinarith
    obtain ⟨hy0, -⟩ := abs_le.1 ((sq_le_one_iff_abs_le_one _).1 hy)
    nlinarith
  · rw [e1, bridgeVector_inner h]
    simp only [show ((0 : ℝ) ^ 2 + (-1) ^ 2 + 1) = 2 by norm_num]
    rw [← Real.sqrt_div_self, ← side]
    linarith
  · rw [e1]
    have := (bridgeVector_outer h).2
    have : 0 < (√((bridgeVector t).1 ^ 2 + (bridgeVector t).2 ^ 2 + 1))⁻¹ :=
      inv_pos.2 (Real.sqrt_pos.2 (by positivity))
    have := mul_pos (mul_pos this ‹0 < (bridgeVector t).2›) (show 0 < side by linarith)
    linarith

/-- The parameters on the second side: the crossings of the real line correspond. -/
def outerTiming (u : ℝ) : ℝ := max (max (min u (2 * u / 3 + 1 / 12)) (u - 1 / 8)) (2 * u - 1)

/-- The values of the timing. -/
theorem outerTiming_eq (u : ℝ) :
    (u ≤ 1 / 4 → outerTiming u = u) ∧
      (1 / 4 ≤ u → u ≤ 5 / 8 → outerTiming u = 2 * u / 3 + 1 / 12) ∧
      (5 / 8 ≤ u → u ≤ 7 / 8 → outerTiming u = u - 1 / 8) ∧
      (7 / 8 ≤ u → outerTiming u = 2 * u - 1) := by
  refine ⟨fun h => ?_, fun h h' => ?_, fun h h' => ?_, fun h => ?_⟩ <;> unfold outerTiming
  · rw [min_eq_left (by linarith), max_eq_left (a := u) (by linarith),
      max_eq_left (a := u) (by linarith)]
  · rw [min_eq_right (by linarith), max_eq_left (b := u - 1 / 8) (by linarith),
      max_eq_left (by linarith)]
  · rw [min_eq_right (by linarith), max_eq_right (b := u - 1 / 8) (by linarith),
      max_eq_left (by linarith)]
  · rw [max_eq_right]
    exact max_le ((min_le_right _ _).trans (by linarith)) (by linarith)

/-- The value of a product of three loops. -/
theorem trans_trans_apply {a b c : Path pantsBase pantsBase} (u : I) :
    (∃ (v : I), (v : ℝ) = 2 * u ∧ (u : ℝ) ≤ 1 / 2 ∧ (a.trans (b.trans c)) u = a v) ∨
      (∃ (v : I), (v : ℝ) = 4 * u - 2 ∧ (1 / 2 : ℝ) ≤ u ∧ (u : ℝ) ≤ 3 / 4 ∧
        (a.trans (b.trans c)) u = b v) ∨
      ∃ (v : I), (v : ℝ) = 4 * u - 3 ∧ (3 / 4 : ℝ) ≤ u ∧ (a.trans (b.trans c)) u = c v := by
  rw [Path.trans_apply]
  split_ifs with h
  · exact Or.inl ⟨_, rfl, h, rfl⟩
  · rw [Path.trans_apply]
    split_ifs with h'
    · refine Or.inr (Or.inl ⟨_, ?_, (not_le.1 h).le, ?_, rfl⟩)
      · show 2 * (2 * (u : ℝ) - 1) = _
        ring
      · have : 2 * (u : ℝ) - 1 ≤ 1 / 2 := h'
        linarith
    · refine Or.inr (Or.inr ⟨_, ?_, ?_, rfl⟩)
      · show 2 * (2 * (u : ℝ) - 1) - 1 = _
        ring
      · have : ¬ (2 * (u : ℝ) - 1 ≤ 1 / 2) := h'
        linarith

/-- The two coordinates of the standard loops. -/
theorem pantsLoop_coords (v : I) :
    ((pantsLoopZero v : ↥twicePuncturedPlane) : ℂ).re = Real.cos (2 * Real.pi * v) / 2 ∧
      ((pantsLoopZero v : ↥twicePuncturedPlane) : ℂ).im = Real.sin (2 * Real.pi * v) / 2 ∧
      ((pantsLoopOne v : ↥twicePuncturedPlane) : ℂ).re = 1 - Real.cos (2 * Real.pi * v) / 2 ∧
      ((pantsLoopOne v : ↥twicePuncturedPlane) : ℂ).im = -(Real.sin (2 * Real.pi * v) / 2) := by
  rw [coe_pantsLoopZero, coe_pantsLoopOne]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [-Complex.ofReal_mul] <;> ring

/-- Two angles `a π`, `b π` with `a`, `b` in one unit interval have sines of one sign, and if
the first sine vanishes, `a` is an end of the interval. -/
theorem halfTurn_pair {a b : ℝ} (n : ℕ) (ha : n ≤ a) (ha' : a ≤ n + 1) (hb : n ≤ b)
    (hb' : b ≤ n + 1) :
    0 ≤ Real.sin (a * Real.pi) * Real.sin (b * Real.pi) ∧
      (Real.sin (a * Real.pi) = 0 → a = n ∨ a = n + 1) := by
  have hπ := Real.pi_pos
  have e : ∀ c : ℝ, Real.sin (c * Real.pi) = (-1) ^ n * Real.sin ((c - n) * Real.pi) := fun c => by
    conv_lhs => rw [show c * Real.pi = (c - n) * Real.pi + n * Real.pi by ring]
    rw [Real.sin_add_nat_mul_pi]
  have hs : ((-1 : ℝ) ^ n) * (-1) ^ n = 1 := by rw [← mul_pow]; norm_num
  have hnn : ∀ c : ℝ, n ≤ c → c ≤ n + 1 → 0 ≤ Real.sin ((c - n) * Real.pi) := fun c h h' =>
    Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg (by linarith) hπ.le)
      (mul_le_of_le_one_left hπ.le (by linarith))
  refine ⟨?_, fun h => ?_⟩
  · rw [e a, e b, mul_mul_mul_comm, hs, one_mul]
    exact mul_nonneg (hnn a ha ha') (hnn b hb hb')
  · by_contra hc
    rw [not_or] at hc
    have h0 : 0 < a - n := sub_pos.2 (lt_of_le_of_ne ha (Ne.symm hc.1))
    have h1 : a - n < 1 := by linarith [lt_of_le_of_ne ha' hc.2]
    have : 0 < Real.sin ((a - n) * Real.pi) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos h0 hπ) (mul_lt_of_lt_one_left hπ h1)
    rw [e] at h
    exact this.ne' ((mul_eq_zero.1 h).resolve_left (pow_ne_zero n (by norm_num)))

/-- The image on the second side is homotopic to `a b a`. -/
theorem homotopic_outerMap_bridgeKnot (hk : ∀ t, bridgeKnot 0 t ∈ sideTwo)
    (hx : outerMap ⟨bridgeKnot 0 0, hk 0⟩ = pantsBase) :
    (((curveLoop sideTwo bridgeKnot hk).map outerMap.continuous).cast hx.symm hx.symm).Homotopic
      (pantsLoopZero.trans (pantsLoopOne.trans pantsLoopZero)) := by
  have hI : ∀ u : I, outerTiming u ∈ I := fun u => by
    constructor <;> unfold outerTiming
    · exact le_max_of_le_left (le_max_of_le_left
        (le_min u.2.1 (by linarith [u.2.1])))
    · exact max_le (max_le ((min_le_left _ _).trans u.2.2) (by linarith [u.2.2]))
        (by linarith [u.2.2])
  have hval : ∀ u : I, ∃ m : ℝ, 0 < m ∧
      (Real.cos (3 * (2 * Real.pi * outerTiming u)) = 1 → m = 1 / 2) ∧
      (Real.cos (3 * (2 * Real.pi * outerTiming u)) = -1 → 1 < m) ∧
      ((((curveLoop sideTwo bridgeKnot hk).map outerMap.continuous).cast hx.symm hx.symm)
        ⟨outerTiming u, hI u⟩ : ↥twicePuncturedPlane).1.re =
          m * Real.cos (4 * Real.pi * outerTiming u) ∧
      ((((curveLoop sideTwo bridgeKnot hk).map outerMap.continuous).cast hx.symm hx.symm)
        ⟨outerTiming u, hI u⟩ : ↥twicePuncturedPlane).1.im =
          m * Real.sin (4 * Real.pi * outerTiming u) := fun u => by
    obtain ⟨m0, m1, m2⟩ := outerScale_spec (2 * Real.pi * outerTiming u)
    refine ⟨_, m0, m1, m2, ?_, ?_⟩ <;>
      rw [show 4 * Real.pi * outerTiming u = 2 * (2 * Real.pi * outerTiming u) by ring]
    · exact (congrArg Complex.re (outerMap_bridgeKnot _ _)).trans
        (by simp [-Complex.ofReal_mul])
    · exact (congrArg Complex.im (outerMap_bridgeKnot _ _)).trans
        (by simp [-Complex.ofReal_mul])
  have main : ∀ u : I, 0 ≤ Real.sin (4 * Real.pi * outerTiming u) *
      ((pantsLoopZero.trans (pantsLoopOne.trans pantsLoopZero)) u : ℂ).im ∧
      (Real.sin (4 * Real.pi * outerTiming u) = 0 →
        ((pantsLoopZero.trans (pantsLoopOne.trans pantsLoopZero)) u : ℂ).im = 0 →
        (outerTiming u = 0 ∨ outerTiming u = 1) ∧
            ((pantsLoopZero.trans (pantsLoopOne.trans pantsLoopZero)) u : ℂ).re = 1 / 2 ∨
          (outerTiming u = 1 / 4 ∨ outerTiming u = 3 / 4) ∧
            ((pantsLoopZero.trans (pantsLoopOne.trans pantsLoopZero)) u : ℂ).re = -(1 / 2) ∨
          outerTiming u = 1 / 2 ∧
            ((pantsLoopZero.trans (pantsLoopOne.trans pantsLoopZero)) u : ℂ).re = 3 / 2) := by
    intro u
    obtain ⟨q1, q2, q3, q4⟩ := outerTiming_eq u
    have hπ := Real.pi_pos
    have hu0 := u.2.1
    have hu1 := u.2.2
    rcases trans_trans_apply (a := pantsLoopZero) (b := pantsLoopOne) (c := pantsLoopZero) u with
      ⟨v, hv, hu, e⟩ | ⟨v, hv, hu, hu', e⟩ | ⟨v, hv, hu, e⟩ <;>
      rw [e] <;> obtain ⟨c1, c2, c3, c4⟩ := pantsLoop_coords v <;>
      simp only [c1, c2, c3, c4, hv]
    · rw [show 2 * Real.pi * (2 * (u : ℝ)) = 4 * u * Real.pi by ring]
      rcases le_total (u : ℝ) (1 / 4) with h | h
      · rw [q1 h, show 4 * Real.pi * (u : ℝ) = 4 * u * Real.pi by ring]
        obtain ⟨hsign, hzero⟩ := halfTurn_pair (a := 4 * u) (b := 4 * u) 0 (by simp; linarith)
          (by norm_num; linarith) (by simp; linarith) (by norm_num; linarith)
        refine ⟨by linarith, fun hs _ => ?_⟩
        rcases hzero hs with h' | h' <;> rw [h'] <;> push_cast at h' ⊢
        · exact Or.inl ⟨Or.inl (by linarith), by norm_num⟩
        · exact Or.inr (Or.inl ⟨Or.inl (by linarith), by norm_num⟩)
      · rw [q2 h (by linarith), show 4 * Real.pi * (2 * (u : ℝ) / 3 + 1 / 12) =
          4 * (2 * u / 3 + 1 / 12) * Real.pi by ring]
        obtain ⟨hsign, hzero⟩ := halfTurn_pair (a := 4 * (2 * u / 3 + 1 / 12)) (b := 4 * u) 1
          (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith)
          (by norm_num; linarith)
        refine ⟨by linarith, fun hs _ => ?_⟩
        rcases hzero hs with h' | h' <;> push_cast at h'
        · refine Or.inr (Or.inl ⟨Or.inl (by linarith), ?_⟩)
          rw [show 4 * (u : ℝ) = 1 by linarith]
          norm_num
        · linarith
    · have ei : -(Real.sin (2 * Real.pi * (4 * (u : ℝ) - 2)) / 2) =
          Real.sin ((8 * u - 3) * Real.pi) / 2 := by
        rw [show (8 * (u : ℝ) - 3) * Real.pi = 2 * Real.pi * (4 * u - 2) + Real.pi by ring,
          Real.sin_add_pi, neg_div]
      rw [ei]
      rcases le_total (u : ℝ) (5 / 8) with h | h
      · rw [q2 (by linarith) h, show 4 * Real.pi * (2 * (u : ℝ) / 3 + 1 / 12) =
          4 * (2 * u / 3 + 1 / 12) * Real.pi by ring]
        obtain ⟨hsign, hzero⟩ := halfTurn_pair (a := 4 * (2 * u / 3 + 1 / 12)) (b := 8 * u - 3) 1
          (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith)
          (by norm_num; linarith)
        refine ⟨by linarith, fun hs _ => ?_⟩
        rcases hzero hs with h' | h' <;> push_cast at h'
        · linarith
        · refine Or.inr (Or.inr ⟨by linarith, ?_⟩)
          rw [show (u : ℝ) = 5 / 8 by linarith]
          norm_num [Real.cos_pi, show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring]
      · rw [q3 h (by linarith), show 4 * Real.pi * ((u : ℝ) - 1 / 8) =
          4 * (u - 1 / 8) * Real.pi by ring]
        obtain ⟨hsign, hzero⟩ := halfTurn_pair (a := 4 * (u - 1 / 8)) (b := 8 * u - 3) 2
          (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith)
          (by norm_num; linarith)
        refine ⟨by linarith, fun hs _ => ?_⟩
        rcases hzero hs with h' | h' <;> push_cast at h'
        · refine Or.inr (Or.inr ⟨by linarith, ?_⟩)
          rw [show (u : ℝ) = 5 / 8 by linarith]
          norm_num [Real.cos_pi, show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring]
        · linarith
    · have ei : Real.sin (2 * Real.pi * (4 * (u : ℝ) - 3)) =
          Real.sin ((8 * u - 4) * Real.pi) := by
        rw [show (8 * (u : ℝ) - 4) * Real.pi = 2 * Real.pi * (4 * u - 3) + 2 * Real.pi by ring,
          Real.sin_add_two_pi]
      have er : Real.cos (2 * Real.pi * (4 * (u : ℝ) - 3)) =
          Real.cos ((8 * u - 4) * Real.pi) := by
        rw [show (8 * (u : ℝ) - 4) * Real.pi = 2 * Real.pi * (4 * u - 3) + 2 * Real.pi by ring,
          Real.cos_add_two_pi]
      rw [ei, er]
      rcases le_total (u : ℝ) (7 / 8) with h | h
      · rw [q3 (by linarith) h, show 4 * Real.pi * ((u : ℝ) - 1 / 8) =
          4 * (u - 1 / 8) * Real.pi by ring]
        obtain ⟨hsign, hzero⟩ := halfTurn_pair (a := 4 * (u - 1 / 8)) (b := 8 * u - 4) 2
          (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith)
          (by norm_num; linarith)
        refine ⟨by linarith, fun hs _ => ?_⟩
        rcases hzero hs with h' | h' <;> push_cast at h'
        · linarith
        · refine Or.inr (Or.inl ⟨Or.inr (by linarith), ?_⟩)
          rw [show 8 * (u : ℝ) - 4 = (3 : ℕ) by push_cast; linarith, Real.cos_nat_mul_pi]
          norm_num
      · rw [q4 h, show 4 * Real.pi * (2 * (u : ℝ) - 1) = (8 * u - 4) * Real.pi by ring]
        obtain ⟨hsign, hzero⟩ := halfTurn_pair (a := 8 * u - 4) (b := 8 * u - 4) 3
          (by norm_num; linarith) (by norm_num; linarith) (by norm_num; linarith)
          (by norm_num; linarith)
        refine ⟨by linarith, fun hs _ => ?_⟩
        rcases hzero hs with h' | h'
        · rw [h', Real.cos_nat_mul_pi]
          push_cast at h'
          exact Or.inr (Or.inl ⟨Or.inr (by linarith), by norm_num⟩)
        · rw [h', show ((3 : ℕ) : ℝ) + 1 = (4 : ℕ) by norm_num, Real.cos_nat_mul_pi]
          push_cast at h'
          exact Or.inl ⟨Or.inr (by linarith), by norm_num⟩
  refine homotopic_of_segments outerTiming (by unfold outerTiming; fun_prop)
    (by norm_num [outerTiming]) (by norm_num [outerTiming]) hI (fun u => ?_) fun u hz hw => ?_
  · obtain ⟨m, hm, -, -, -, hi⟩ := hval u
    rw [hi, mul_assoc]
    exact mul_nonneg hm.le (main u).1
  · obtain ⟨m, hm, m1, m2, hr, hi⟩ := hval u
    rw [hi] at hz
    rw [hr]
    rcases (main u).2 ((mul_eq_zero.1 hz).resolve_left hm.ne') hw with
      ⟨ht, hp⟩ | ⟨ht, hp⟩ | ⟨ht, hp⟩ <;> rw [hp]
    · have hc : ∀ n : ℕ, Real.cos (n * (2 * Real.pi)) = 1 := Real.cos_nat_mul_two_pi
      rcases ht with ht | ht
      · rw [m1 (by rw [ht]; simp), ht]
        norm_num
      · rw [m1 (by rw [ht]; simpa [mul_comm, mul_assoc, mul_left_comm] using hc 3), ht,
          show 4 * Real.pi * (1 : ℝ) = (2 : ℕ) * (2 * Real.pi) by push_cast; ring, hc]
        norm_num
    · have hc : Real.cos (4 * Real.pi * outerTiming u) = -1 := by
        rcases ht with ht | ht <;> rw [ht]
        · rw [show 4 * Real.pi * (1 / 4 : ℝ) = Real.pi by ring, Real.cos_pi]
        · rw [show 4 * Real.pi * (3 / 4 : ℝ) = Real.pi + 2 * Real.pi by ring, Real.cos_add_two_pi,
            Real.cos_pi]
      rw [hc]
      constructor <;> nlinarith
    · have h3 : 1 < m := m2 (by
        rw [ht, show 3 * (2 * Real.pi * (1 / 2 : ℝ)) = Real.pi + 2 * Real.pi by ring,
          Real.cos_add_two_pi, Real.cos_pi])
      rw [ht, show 4 * Real.pi * (1 / 2 : ℝ) = 2 * Real.pi by ring, Real.cos_two_pi]
      constructor <;> nlinarith

/-! ### The image on the first side -/

/-- The image of the trefoil in the plane without two points, on the first side. -/
theorem innerMap_bridgeKnot (t : ℝ) (h : bridgeKnot 0 t ∈ sideOne) :
    (∃ c : ℝ, 0 < c ∧ ((innerMap ⟨bridgeKnot 0 t, h⟩ : ↥twicePuncturedPlane) : ℂ).im =
      c * Real.sin (3 * t)) ∧
      (Real.cos (3 * t) = 1 → ((innerMap ⟨bridgeKnot 0 t, h⟩ : ↥twicePuncturedPlane) : ℂ) =
        1 / 2) ∧
      (Real.cos t = 1 / 2 → ((innerMap ⟨bridgeKnot 0 t, h⟩ : ↥twicePuncturedPlane) : ℂ) = -1) ∧
      (Real.cos t = -1 →
        1 < ((innerMap ⟨bridgeKnot 0 t, h⟩ : ↥twicePuncturedPlane) : ℂ).re) := by
  obtain ⟨e0, e1, -, -⟩ := bridgeKnot_coords t
  obtain ⟨h2, hl, hu⟩ := side_spec
  set N := (√((bridgeVector t).1 ^ 2 + (bridgeVector t).2 ^ 2 + 1))⁻¹ with hNdef
  have hN : 0 < N := inv_pos.2 (Real.sqrt_pos.2 (by positivity))
  set x := innerArg (bridgeKnot 0 t)
  have hxre : x.re = -(N * (bridgeVector t).2) := by simp [x, innerArg, e1]
  have hxim : x.im = -(N * (bridgeVector t).1) := by simp [x, innerArg, e0]
  have hreal : ∀ (r : ℝ), (bridgeVector t) = (0, r) → x = ((-(N * r) : ℝ) : ℂ) := fun r hr => by
    rw [hr] at hxre hxim
    apply Complex.ext <;> simp [hxre, hxim]
  have hN2 : ∀ r : ℝ, r ^ 2 = 1 → bridgeVector t = (0, r) → N = side := fun r hr hb => by
    rw [hNdef, hb, side, ← Real.sqrt_div_self]
    simp [hr, show (1 : ℝ) + 1 = 2 by norm_num]
  refine ⟨⟨stretch ‖x‖ * N * √(bridgeHeightSq t) / normSq (innerPoint x), ?_, ?_⟩, fun hc => ?_,
    fun hc => ?_, fun hc => ?_⟩
  · have hp : 0 < normSq (innerPoint x) := normSq_pos.2 fun h0 =>
      (mem_twicePuncturedPlane.1 (innerMap_mem h)).1 (by rw [show innerArg _ = x from rfl, h0,
        inv_zero])
    exact div_pos (mul_pos (mul_pos (by linarith [(stretch_spec ‖x‖).1]) hN)
      (Real.sqrt_pos.2 (bridgeHeightSq_pos t))) hp
  · show ((innerPoint x)⁻¹).im = _
    rw [Complex.inv_im, show (innerPoint x).im = stretch ‖x‖ * x.im by simp [innerPoint], hxim,
      bridgeVector]
    ring
  · have hb := bridgeVector_inner hc
    show (innerPoint x)⁻¹ = _
    rw [innerPoint, hreal _ hb, hN2 _ (by norm_num) hb, Complex.norm_real,
      show -(side * -1) = side by ring, Real.norm_of_nonneg (by linarith), ← Complex.ofReal_mul,
      (stretch_spec side).2]
    norm_num
  · have hb := bridgeVector_rim.1 hc
    show (innerPoint x)⁻¹ = _
    rw [innerPoint, hreal _ hb, hN2 _ (by norm_num) hb, Complex.norm_real,
      mul_one, norm_neg, Real.norm_of_nonneg (by linarith), ← Complex.ofReal_mul, mul_neg,
      (stretch_spec side).2]
    norm_num
  · obtain ⟨h1, h0, hlt⟩ := bridgeVector_rim.2 hc
    show 1 < ((innerPoint x)⁻¹).re
    have hb : bridgeVector t = (0, (bridgeVector t).2) := Prod.ext h1 rfl
    have hN1 : N ≤ 1 := inv_le_one_of_one_le₀
      (Real.one_le_sqrt.2
        (by linarith [sq_nonneg (bridgeVector t).1, sq_nonneg (bridgeVector t).2]))
    have hy := mul_pos hN h0
    have hy' : N * (bridgeVector t).2 < 1 / 2 := by
      linarith [mul_le_mul_of_nonneg_right hN1 h0.le]
    rw [innerPoint, hreal _ hb, Complex.norm_real, norm_neg, Real.norm_of_nonneg hy.le, stretch,
      max_eq_left (by linarith), mul_zero, add_zero, Complex.ofReal_one, one_mul,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_add,
      ← Complex.ofReal_inv, Complex.ofReal_re, one_lt_inv_iff₀]
    constructor <;> linarith

/-- The parameters on the first side. -/
def innerTiming (u : ℝ) : ℝ := max (2 * u / 3) (4 * u / 3 - 1 / 3)

/-- The image on the first side is homotopic to `a b⁻¹ a`. -/
theorem homotopic_innerMap_bridgeKnot (hk : ∀ t, bridgeKnot 0 t ∈ sideOne)
    (hx : innerMap ⟨bridgeKnot 0 0, hk 0⟩ = pantsBase) :
    (((curveLoop sideOne bridgeKnot hk).map innerMap.continuous).cast hx.symm hx.symm).Homotopic
      (pantsLoopZero.trans (pantsLoopOne.symm.trans pantsLoopZero)) := by
  have hI : ∀ u : I, innerTiming u ∈ I := fun u => by
    constructor <;> unfold innerTiming
    · exact le_max_of_le_left (by linarith [u.2.1])
    · exact max_le (by linarith [u.2.2]) (by linarith [u.2.2])
  -- the angle of the value of the product and three times the parameter agree
  have main : ∀ u : I, ∃ (θ : ℝ) (n : ℕ), 3 * (2 * Real.pi * innerTiming u) =
      θ + n * (2 * Real.pi) ∧ 0 ≤ θ ∧ θ ≤ 2 * Real.pi ∧
      ((pantsLoopZero.trans (pantsLoopOne.symm.trans pantsLoopZero)) u : ℂ).im = Real.sin θ / 2 ∧
      ((n ≠ 1 ∧ n ≤ 2 ∧ ((pantsLoopZero.trans (pantsLoopOne.symm.trans pantsLoopZero)) u : ℂ).re =
          Real.cos θ / 2) ∨
        (n = 1 ∧ ((pantsLoopZero.trans (pantsLoopOne.symm.trans pantsLoopZero)) u : ℂ).re =
          1 - Real.cos θ / 2)) := by
    intro u
    have hπ := Real.pi_pos
    rcases trans_trans_apply (a := pantsLoopZero) (b := pantsLoopOne.symm) (c := pantsLoopZero) u
      with ⟨v, hv, hu, e⟩ | ⟨v, hv, hu, hu', e⟩ | ⟨v, hv, hu, e⟩ <;> rw [e] <;>
      refine ⟨2 * Real.pi * v, ?_⟩
    · obtain ⟨c1, c2, -, -⟩ := pantsLoop_coords v
      refine ⟨0, ?_, by nlinarith [v.2.1], by nlinarith [v.2.2], c2,
        Or.inl ⟨by norm_num, by norm_num, c1⟩⟩
      rw [innerTiming, max_eq_left (by linarith), hv]
      push_cast
      ring
    · obtain ⟨-, -, c3, c4⟩ := pantsLoop_coords (unitInterval.symm v)
      have hsy : 2 * Real.pi * (unitInterval.symm v : ℝ) =
          -(2 * Real.pi * v) + 2 * Real.pi := by
        rw [unitInterval.coe_symm_eq]; ring
      rw [hsy, Real.cos_add_two_pi, Real.cos_neg] at c3
      rw [hsy, Real.sin_add_two_pi, Real.sin_neg, neg_div, neg_neg] at c4
      refine ⟨1, ?_, by nlinarith [v.2.1], by nlinarith [v.2.2], c4, Or.inr ⟨rfl, c3⟩⟩
      rw [innerTiming, max_eq_right (by linarith), hv]
      push_cast
      ring
    · obtain ⟨c1, c2, -, -⟩ := pantsLoop_coords v
      refine ⟨2, ?_, by nlinarith [v.2.1], by nlinarith [v.2.2], c2,
        Or.inl ⟨by norm_num, le_rfl, c1⟩⟩
      rw [innerTiming, max_eq_right (by linarith), hv]
      push_cast
      ring
  refine homotopic_of_segments innerTiming (by unfold innerTiming; fun_prop)
    (by norm_num [innerTiming]) (by norm_num [innerTiming]) hI (fun u => ?_) fun u hz hw => ?_
  · obtain ⟨⟨c, hc, hi⟩, -⟩ := innerMap_bridgeKnot (2 * Real.pi * innerTiming u) (hk _)
    obtain ⟨θ, n, h3, -, -, hp, -⟩ := main u
    refine le_of_le_of_eq ?_ (congrArg₂ (· * ·) hi.symm hp.symm)
    rw [h3, Real.sin_add_nat_mul_two_pi]
    nlinarith [mul_nonneg hc.le (mul_self_nonneg (Real.sin θ))]
  · obtain ⟨-, hv1, hv2, hv3⟩ := innerMap_bridgeKnot (2 * Real.pi * innerTiming u) (hk _)
    obtain ⟨θ, n, h3, hθ0, hθ1, hp, hcase⟩ := main u
    rw [hp] at hw
    have hs : Real.sin θ = 0 := by linarith
    have hπ := Real.pi_pos
    have h3c : Real.cos (3 * (2 * Real.pi * innerTiming u)) = Real.cos θ := by
      rw [h3, Real.cos_add_nat_mul_two_pi]
    have hhalf : Real.cos θ = -1 → θ = Real.pi := fun h => by
      obtain ⟨k, hk⟩ := Real.cos_eq_neg_one_iff.1 h
      have h1 : (k : ℝ) = 0 := by
        have a : (-1 : ℝ) < k := by
          by_contra hc
          nlinarith [mul_le_mul_of_nonneg_right (not_lt.1 hc) (by linarith : 0 ≤ 2 * Real.pi)]
        have b : (k : ℝ) < 1 := by
          by_contra hc
          nlinarith [mul_le_mul_of_nonneg_right (not_lt.1 hc) (by linarith : 0 ≤ 2 * Real.pi)]
        have a' : (-1 : ℤ) < k := by exact_mod_cast a
        have b' : k < 1 := by exact_mod_cast b
        exact_mod_cast (show k = 0 by omega)
      rw [h1] at hk
      linarith
    show 0 < ((innerMap ⟨_, hk _⟩ : ↥twicePuncturedPlane) : ℂ).re * _ ∧
      0 < (((innerMap ⟨_, hk _⟩ : ↥twicePuncturedPlane) : ℂ).re - 1) * _
    rcases Real.sin_eq_zero_iff_cos_eq.1 hs with hc | hc
    · rw [hv1 (h3c.trans hc)]
      rcases hcase with ⟨-, -, hre⟩ | ⟨-, hre⟩ <;> rw [hre, hc] <;> norm_num
    · have hθ := hhalf hc
      rcases hcase with ⟨hn1, hn2, hre⟩ | ⟨hn, hre⟩
      · have hcos : Real.cos (2 * Real.pi * innerTiming u) = 1 / 2 := by
          obtain rfl | rfl : n = 0 ∨ n = 2 := by omega
          · rw [show 2 * Real.pi * innerTiming u = Real.pi / 3 by
              push_cast at h3; linarith, Real.cos_pi_div_three]
          · rw [show 2 * Real.pi * innerTiming u = -(Real.pi / 3) + 2 * Real.pi by
              push_cast at h3; linarith, Real.cos_add_two_pi, Real.cos_neg, Real.cos_pi_div_three]
        rw [hv2 hcos, hre, hc]
        norm_num
      · have h := hv3 (by rw [show 2 * Real.pi * innerTiming u = Real.pi by
          rw [hn] at h3; push_cast at h3; linarith, Real.cos_pi])
        rw [hre, hc]
        constructor <;> nlinarith

/-- The circle is a loop at the point of parameter `0` of the trefoil. -/
theorem circleLoop_based {H : Set S3} (h : bridgeKnot 0 0 ∈ H) (hc : ∀ t, circleKnot 0 t ∈ H) :
    (⟨bridgeKnot 0 0, h⟩ : H) = ⟨circleKnot 0 0, hc 0⟩ :=
  Subtype.ext bridgeKnot_zero

/-- **The trefoil is primitive on the first side.** -/
theorem isPrimitiveCurve_bridgeKnot_one : IsPrimitiveCurve sideOne bridgeKnot := by
  have hk := fun t => (bridgeKnot_mem t).1
  have e := circleLoop_based (hk 0) fun t => (circleKnot_mem t).1
  have hx : innerMap ⟨bridgeKnot 0 0, hk 0⟩ = pantsBase := by rw [e]; exact innerMap_base
  refine ⟨hk, isPrimitiveElement_of_aca isSmoothHandlebody_sideOne innerMap hx _
    ((circleLoop sideOne fun t => (circleKnot_mem t).1).cast e e) (Or.inr rfl)
    (homotopic_innerMap_bridgeKnot hk hx) ?_⟩
  exact homotopic_innerMap_circleLoop

/-- **The trefoil is primitive on the second side.** -/
theorem isPrimitiveCurve_bridgeKnot_two : IsPrimitiveCurve sideTwo bridgeKnot := by
  have hk := fun t => (bridgeKnot_mem t).2
  have e := circleLoop_based (hk 0) fun t => (circleKnot_mem t).2
  have hx : outerMap ⟨bridgeKnot 0 0, hk 0⟩ = pantsBase := by rw [e]; exact outerMap_base
  refine ⟨hk, isPrimitiveElement_of_aca isSmoothHandlebody_sideTwo outerMap hx _
    ((circleLoop sideTwo fun t => (circleKnot_mem t).2).cast e e) (Or.inl rfl)
    (homotopic_outerMap_bridgeKnot hk hx) ?_⟩
  exact homotopic_outerMap_circleLoop

end Manifold3.TunnelOne

namespace Knot

open Manifold3.TunnelOne

/-- **The torus knot `T(2, 3)` is doubly primitive.** -/
theorem isDoublyPrimitive_torusKnot_two_three :
    IsDoublyPrimitive (torusKnot 2 3 (by decide)) := by
  refine ⟨sideOne, sideTwo, bridgeKnot, isSmoothHeegaardSplitting_sides, ?_,
    isPrimitiveCurve_bridgeKnot_one, isPrimitiveCurve_bridgeKnot_two⟩
  exact bridgeKnot_isotopicB.equivalent.unorientedEquivalent.symm

end Knot

end
