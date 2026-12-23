/-
Lemmas only: the lines of the levels of a folded lattice loop are slid onto two skew lines.
-/
import Canon.Lemmas.Grid.CubicalKnot.Fold

/-!
# Stretching a folded lattice loop along two skew lines

After folding, the vertices of a level lie on one line, in the straightening order, and the lines
of successive levels make right angles.  They are kept short, tilted out of their planes and
pushed apart, turned until those of even level and those of odd level are parallel, and slid along
their directions until all even levels lie on one line and all odd levels on a skew one.  Along
each motion the drawing is an embedding.

## Main results

* `Grid.Cubical.joinVertex`: the drawing on two skew lines with given positions.
* `Grid.Cubical.exists_nearIso_latticePoint_iff_joinVertex`: a lattice loop has the class of a
  polygon through points of two skew lines whose positions follow the straightening order.
-/

open Set

open scoped Manifold

namespace Grid.Cubical


/-- The vertices of even level on the first axis raised to height one, those of odd level on the
second axis lowered to height minus one, at the positions `A`. -/
noncomputable def joinVertex (A : Vertex → ℝ) (v : Vertex) : EuclideanSpace ℝ (Fin 3) :=
  if v.level % 2 = 0 then !₂[A v, 0, 1] else !₂[0, A v, -1]

/-- The centre of the line of the level `k`: pushed out by `s`, at turn `τ`, slid by `r`. -/
noncomputable def stretchCentre (s τ r : ℝ) (k : ℤ) : ℂ × ℝ :=
  (⟨-((-1 : ℝ) ^ k * s * Real.sin (Real.pi * τ * k / 2)) - (-1 : ℝ) ^ k * (8 * r) * k,
    (-1 : ℝ) ^ k * s * Real.cos (Real.pi * τ * k / 2)⟩, k)

/-- The direction of the line of the level `k`: tilted by `s`, at turn `τ`. -/
noncomputable def stretchDir (s τ : ℝ) (k : ℤ) : ℂ × ℝ :=
  (⟨-((-1 : ℝ) ^ k * Real.cos (Real.pi * τ * k / 2)),
    -((-1 : ℝ) ^ k * Real.sin (Real.pi * τ * k / 2))⟩, s / 8)

/-- The drawing with the vertex `v` at the position `κ v` on the line of its level. -/
noncomputable def stretchPoint (κ : Vertex → ℝ) (s τ r : ℝ) (v : Vertex) : ℂ × ℝ :=
  stretchCentre s τ r v.level + κ v • stretchDir s τ v.level

/-- The linear form with the given coefficients in the plane and coefficient one in height. -/
noncomputable def tiltForm (a b : ℝ) : ℂ × ℝ →ₗ[ℝ] ℝ :=
  LinearMap.snd ℝ ℂ ℝ + a • Complex.reLm.comp (LinearMap.fst ℝ ℂ ℝ) +
    b • Complex.imLm.comp (LinearMap.fst ℝ ℂ ℝ)

/-- The value of a linear form of this kind. -/
@[simp]
theorem tiltForm_apply (a b : ℝ) (p : ℂ × ℝ) : tiltForm a b p = p.2 + a * p.1.re + b * p.1.im := by
  simp [tiltForm]

/-- The sign changes from one level to the next. -/
theorem neg_one_zpow_succ (k : ℤ) : (-1 : ℝ) ^ (k + 1) = -(-1 : ℝ) ^ k := by
  rw [zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_one, mul_neg_one]

/-- The square of the sign is one. -/
theorem neg_one_zpow_mul_self (k : ℤ) : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by
  rw [← mul_zpow]
  norm_num

/-- The height of a point of a line is close to its level. -/
theorem abs_mul_stretchDir_snd_le {κ s : ℝ} (hκ : |κ| ≤ 1) (hs : s ∈ Icc (0 : ℝ) 1) :
    |κ * (s / 8)| ≤ 1 / 4 := by
  rw [abs_mul, abs_of_nonneg (div_nonneg hs.1 (by norm_num))]
  calc |κ| * (s / 8) ≤ 1 * (s / 8) := by
        gcongr
        linarith [hs.1]
    _ ≤ 1 / 4 := by linarith [hs.2]

/-- **Turning keeps an embedding.**  The lines are turned to right angles, or they are pushed
apart. -/
theorem isEdgeEmbedding_stretchPoint_turn {S : Set Vertex} {κ : Vertex → ℝ}
    (hκ : ∀ v ∈ S, |κ v| ≤ 1) (hinj : ∀ a ∈ S, ∀ b ∈ S, a.level = b.level → κ a = κ b → a = b)
    {s τ : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hτ : τ ∈ Icc (0 : ℝ) 1) (h : τ = 1 ∨ s = 1) :
    IsEdgeEmbedding S (stretchPoint κ s τ 0) := by
  have hπ := Real.pi_pos
  have hS : 0 ≤ Real.sin (Real.pi * τ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [hτ.1]) (by nlinarith [hτ.2])
  have hC : 0 ≤ Real.cos (Real.pi * τ / 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [hτ.1], by nlinarith [hτ.2]⟩
  have hC1 := Real.cos_le_one (Real.pi * τ / 2)
  have hS1 := Real.sin_le_one (Real.pi * τ / 2)
  have hang : ∀ k : ℤ, Real.pi * τ * ((k : ℝ) + 1) / 2 =
      Real.pi * τ * k / 2 + Real.pi * τ / 2 := fun k => by ring
  have hang' : ∀ k : ℤ, Real.pi * τ * ((k : ℝ) - 1) / 2 =
      Real.pi * τ * k / 2 - Real.pi * τ / 2 := fun k => by ring
  refine isEdgeEmbedding_of_cluster κ (stretchCentre s τ 0) (stretchDir s τ) hinj ?_
    (LinearMap.snd ℝ ℂ ℝ) (fun k => rfl) (fun v hv => ?_)
    (fun k => tiltForm (s / 8 * (-1 : ℝ) ^ k * Real.cos (Real.pi * τ * k / 2))
      (s / 8 * (-1 : ℝ) ^ k * Real.sin (Real.pi * τ * k / 2))) (fun k => ?_) ?_ ?_
  · intro k x y z e
    have e₀ := congrArg (fun p : ℂ × ℝ => p.1.re) e
    have e₁ := congrArg (fun p : ℂ × ℝ => p.1.im) e
    have e₂ := congrArg (fun p : ℂ × ℝ => p.2) e
    simp [stretchCentre, stretchDir, hang, Real.sin_add, Real.cos_add,
      neg_one_zpow_succ] at e₀ e₁ e₂
    set σ := (-1 : ℝ) ^ k
    set a := Real.pi * τ * k / 2
    have hσ : σ * σ = 1 := neg_one_zpow_mul_self k
    have ha := Real.sin_sq_add_cos_sq a
    have r₀ : -x + y * Real.cos (Real.pi * τ / 2) + z * s * Real.sin (Real.pi * τ / 2) = 0 := by
      linear_combination σ * Real.cos a * e₀ + σ * Real.sin a * e₁ -
        (-x + y * Real.cos (Real.pi * τ / 2) + z * s * Real.sin (Real.pi * τ / 2)) * hσ -
        σ * σ * (-x + y * Real.cos (Real.pi * τ / 2) + z * s * Real.sin (Real.pi * τ / 2)) * ha
    have r₁ : y * Real.sin (Real.pi * τ / 2) -
        z * s * (1 + Real.cos (Real.pi * τ / 2)) = 0 := by
      linear_combination σ * Real.cos a * e₁ - σ * Real.sin a * e₀ -
        (y * Real.sin (Real.pi * τ / 2) - z * s * (1 + Real.cos (Real.pi * τ / 2))) * hσ -
        σ * σ * (y * Real.sin (Real.pi * τ / 2) -
          z * s * (1 + Real.cos (Real.pi * τ / 2))) * ha
    set C := Real.cos (Real.pi * τ / 2) with hCdef
    set N := Real.sin (Real.pi * τ / 2) with hNdef
    have hD : 0 < N * (1 + s * s / 8 * N) + s * s / 8 * (1 + C) ^ 2 := by
      rcases h with rfl | rfl
      · have : N = 1 := by rw [hNdef, mul_one, Real.sin_pi_div_two]
        rw [this]
        have := mul_self_nonneg s
        have := sq_nonneg (1 + C)
        positivity
      · have : 0 ≤ N * (1 + 1 * 1 / 8 * N) := mul_nonneg hS (by positivity)
        nlinarith
    have hy : y = 0 := by
      refine (mul_eq_zero.1 (?_ : y * (N * (1 + s * s / 8 * N) +
        s * s / 8 * (1 + C) ^ 2) = 0)).resolve_right hD.ne'
      linear_combination (1 + s * s / 8 * N) * r₁ + s * (1 + C) * e₂ +
        s * s / 8 * (1 + C) * r₀
    have hz : z = 0 := by
      refine (mul_eq_zero.1 (?_ : z * (1 + s * s / 8 * N) = 0)).resolve_right ?_
      · rw [hy] at r₀ e₂
        linear_combination e₂ + s / 8 * r₀
      · have := mul_nonneg (mul_self_nonneg s) hS
        linarith
    refine ⟨?_, hy, hz⟩
    rw [hy, hz] at r₀
    linarith
  · simpa [stretchDir] using abs_mul_stretchDir_snd_le (hκ v hv) hs
  · simp only [tiltForm_apply, stretchDir]
    linear_combination -(s / 8 * (Real.sin (Real.pi * τ * k / 2) ^ 2 +
        Real.cos (Real.pi * τ * k / 2) ^ 2)) * neg_one_zpow_mul_self k -
      s / 8 * Real.sin_sq_add_cos_sq (Real.pi * τ * k / 2)
  · intro v hv k hk
    have e : tiltForm (s / 8 * (-1 : ℝ) ^ k * Real.cos (Real.pi * τ * k / 2))
        (s / 8 * (-1 : ℝ) ^ k * Real.sin (Real.pi * τ * k / 2))
        (stretchCentre s τ 0 (k + 1) - stretchCentre s τ 0 k + κ v • stretchDir s τ (k + 1)) =
        1 + s * s / 8 * Real.sin (Real.pi * τ / 2) +
          κ v * (s / 8) * (1 + Real.cos (Real.pi * τ / 2)) := by
      simp [stretchCentre, stretchDir, hang, Real.sin_add, Real.cos_add, neg_one_zpow_succ]
      linear_combination
        (s * s / 8 * Real.sin (Real.pi * τ / 2) + κ v * (s / 8) * Real.cos (Real.pi * τ / 2)) *
          ((Real.sin (Real.pi * τ * k / 2) ^ 2 + Real.cos (Real.pi * τ * k / 2) ^ 2) *
            neg_one_zpow_mul_self k + Real.sin_sq_add_cos_sq (Real.pi * τ * k / 2))
    rw [hk, e]
    have hA := abs_le.1 (abs_mul_stretchDir_snd_le (hκ v hv) hs)
    have : 0 ≤ s * s / 8 * Real.sin (Real.pi * τ / 2) :=
      mul_nonneg (by have := mul_self_nonneg s; positivity) hS
    nlinarith
  · intro v hv k hk
    have e : tiltForm (s / 8 * (-1 : ℝ) ^ k * Real.cos (Real.pi * τ * k / 2))
        (s / 8 * (-1 : ℝ) ^ k * Real.sin (Real.pi * τ * k / 2))
        (stretchCentre s τ 0 (k - 1) - stretchCentre s τ 0 k + κ v • stretchDir s τ (k - 1)) =
        -1 - s * s / 8 * Real.sin (Real.pi * τ / 2) +
          κ v * (s / 8) * (1 + Real.cos (Real.pi * τ / 2)) := by
      have hσ : (-1 : ℝ) ^ (k - 1) = -(-1 : ℝ) ^ k := by
        have := neg_one_zpow_succ (k - 1)
        rw [sub_add_cancel] at this
        linarith
      simp [stretchCentre, stretchDir, hang', Real.sin_sub, Real.cos_sub, hσ]
      linear_combination
        (-(s * s / 8 * Real.sin (Real.pi * τ / 2)) +
          κ v * (s / 8) * Real.cos (Real.pi * τ / 2)) *
          ((Real.sin (Real.pi * τ * k / 2) ^ 2 + Real.cos (Real.pi * τ * k / 2) ^ 2) *
            neg_one_zpow_mul_self k + Real.sin_sq_add_cos_sq (Real.pi * τ * k / 2))
    rw [hk, e]
    have hA := abs_le.1 (abs_mul_stretchDir_snd_le (hκ v hv) hs)
    have : 0 ≤ s * s / 8 * Real.sin (Real.pi * τ / 2) :=
      mul_nonneg (by have := mul_self_nonneg s; positivity) hS
    nlinarith

/-- **Sliding keeps an embedding.**  The lines are pushed apart and parallel by parity. -/
theorem isEdgeEmbedding_stretchPoint_slide {S : Set Vertex} {κ : Vertex → ℝ}
    (hκ : ∀ v ∈ S, |κ v| ≤ 1) (hinj : ∀ a ∈ S, ∀ b ∈ S, a.level = b.level → κ a = κ b → a = b)
    {r : ℝ} (hr : 0 ≤ r) :
    IsEdgeEmbedding S (stretchPoint κ 1 0 r) := by
  refine isEdgeEmbedding_of_cluster κ (stretchCentre 1 0 r) (stretchDir 1 0) hinj ?_
    (LinearMap.snd ℝ ℂ ℝ) (fun k => rfl) (fun v hv => ?_)
    (fun k => tiltForm (1 / 8 * (-1 : ℝ) ^ k) ((-1 : ℝ) ^ k * k * r)) (fun k => ?_) ?_ ?_
  · intro k x y z e
    have e₀ := congrArg (fun p : ℂ × ℝ => p.1.re) e
    have e₁ := congrArg (fun p : ℂ × ℝ => p.1.im) e
    have e₂ := congrArg (fun p : ℂ × ℝ => p.2) e
    simp [stretchCentre, stretchDir, neg_one_zpow_succ] at e₀ e₁ e₂
    have hσ := neg_one_zpow_mul_self k
    obtain rfl : z = 0 := e₁.resolve_right fun h => by nlinarith
    have : -x + y = 0 := by linear_combination (-1 : ℝ) ^ k * e₀ - (-x + y) * hσ
    exact ⟨by linarith, by linarith, rfl⟩
  · simpa [stretchDir] using abs_mul_stretchDir_snd_le (hκ v hv) (right_mem_Icc.2 zero_le_one)
  · simp [stretchDir]
    linear_combination -(1 / 8 : ℝ) * neg_one_zpow_mul_self k
  · intro v hv k hk
    have e : tiltForm (1 / 8 * (-1 : ℝ) ^ k) ((-1 : ℝ) ^ k * k * r)
        (stretchCentre 1 0 r (k + 1) - stretchCentre 1 0 r k + κ v • stretchDir 1 0 (k + 1)) =
        1 + r + κ v * (1 / 8) * 2 := by
      simp [stretchCentre, stretchDir, neg_one_zpow_succ]
      linear_combination (r + κ v * (1 / 8)) * neg_one_zpow_mul_self k
    rw [hk, e]
    have hA := abs_le.1 (abs_mul_stretchDir_snd_le (hκ v hv) (right_mem_Icc.2 zero_le_one))
    linarith
  · intro v hv k hk
    have e : tiltForm (1 / 8 * (-1 : ℝ) ^ k) ((-1 : ℝ) ^ k * k * r)
        (stretchCentre 1 0 r (k - 1) - stretchCentre 1 0 r k + κ v • stretchDir 1 0 (k - 1)) =
        -(1 + r) + κ v * (1 / 8) * 2 := by
      have hσ : (-1 : ℝ) ^ (k - 1) = -(-1 : ℝ) ^ k := by
        have := neg_one_zpow_succ (k - 1)
        rw [sub_add_cancel] at this
        linarith
      simp [stretchCentre, stretchDir, hσ]
      linear_combination (-r + κ v * (1 / 8)) * neg_one_zpow_mul_self k
    rw [hk, e]
    have hA := abs_le.1 (abs_mul_stretchDir_snd_le (hκ v hv) (right_mem_Icc.2 zero_le_one))
    linarith

/-- The transverse coordinates scaled. -/
noncomputable def scalePlane (c : ℝ) : ℂ × ℝ →ₗ[ℝ] ℂ × ℝ where
  toFun p := (c • p.1, p.2)
  map_add' p q := by simp
  map_smul' a p := by simp [mul_left_comm]

/-- The change to the coordinates in which the two lines are parallel to the axes. -/
noncomputable def axesMap (s : ℝ) : ℂ × ℝ →ₗ[ℝ] (EuclideanSpace ℝ (Fin 3)) where
  toFun p := !₂[(1 - 2 * s) * p.1.re + s * (((1 - s) + 8 * s) * p.2),
    s * p.1.re + (1 - s) * p.1.im + s * (((1 - s) + 8 * s) * p.2),
    s * p.1.im + (1 - s) * (((1 - s) + 8 * s) * p.2)]
  map_add' p q := by ext i; fin_cases i <;> simp <;> ring
  map_smul' a p := by ext i; fin_cases i <;> simp <;> ring

/-- The change of coordinates is injective. -/
theorem axesMap_injective {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : Function.Injective (axesMap s) := by
  refine (injective_iff_map_eq_zero _).2 fun p h => ?_
  have e₀ := congrArg (fun v : (EuclideanSpace ℝ (Fin 3)) => v 0) h
  have e₁ := congrArg (fun v : (EuclideanSpace ℝ (Fin 3)) => v 1) h
  have e₂ := congrArg (fun v : (EuclideanSpace ℝ (Fin 3)) => v 2) h
  simp [axesMap] at e₀ e₁ e₂
  obtain ⟨h0, h1⟩ := hs
  set w := ((1 - s) + 8 * s) * p.2 with hw
  have hd : 0 < (1 - 2 * s) ^ 2 + s ^ 3 := by
    rcases h0.eq_or_lt with rfl | h0'
    · norm_num
    · positivity
  have k₀ : ((1 - 2 * s) ^ 2 + s ^ 3) * p.1.re = 0 := by
    linear_combination ((1 - s) ^ 2 - s ^ 2) * e₀ - (-s ^ 2) * e₁ + (-(s * (1 - s))) * e₂
  have k₁ : ((1 - 2 * s) ^ 2 + s ^ 3) * p.1.im = 0 := by
    linear_combination -(s * (1 - s)) * e₀ + ((1 - 2 * s) * (1 - s)) * e₁ +
      (-(s * (1 - 3 * s))) * e₂
  have k₂ : ((1 - 2 * s) ^ 2 + s ^ 3) * w = 0 := by
    linear_combination s ^ 2 * e₀ - ((1 - 2 * s) * s) * e₁ + ((1 - 2 * s) * (1 - s)) * e₂
  have hp : ((1 - s) + 8 * s) * p.2 = 0 := (mul_eq_zero.1 k₂).resolve_left hd.ne'
  refine Prod.ext (Complex.ext ?_ ?_) ?_
  · simpa using (mul_eq_zero.1 k₀).resolve_left hd.ne'
  · simpa using (mul_eq_zero.1 k₁).resolve_left hd.ne'
  · simpa using (mul_eq_zero.1 hp).resolve_left (by linarith)

/-- At the start the drawing is the folded one, shrunk. -/
theorem stretchPoint_start (κ : Vertex → ℝ) (v : Vertex) :
    stretchPoint κ 0 1 0 v = (foldTurn 1 v.level * (κ v : ℂ), (v.level : ℝ)) := by
  have hc : (-1 : ℝ) ^ v.level * Real.cos (Real.pi * 1 * v.level / 2) =
      Real.cos (Real.pi * 1 * v.level / 2) := by
    have := Real.cos_int_mul_pi_sub (Real.pi * 1 * v.level / 2) v.level
    rwa [show (v.level : ℝ) * Real.pi - Real.pi * 1 * v.level / 2 = Real.pi * 1 * v.level / 2
      by ring, eq_comm] at this
  have hn : (-1 : ℝ) ^ v.level * Real.sin (Real.pi * 1 * v.level / 2) =
      -Real.sin (Real.pi * 1 * v.level / 2) := by
    have := Real.sin_int_mul_pi_sub (Real.pi * 1 * v.level / 2) v.level
    rw [show (v.level : ℝ) * Real.pi - Real.pi * 1 * v.level / 2 = Real.pi * 1 * v.level / 2
      by ring] at this
    linarith
  have ha : -(Real.pi * ((v.level : ℝ) / 2 + 1)) =
      -(Real.pi * v.level / 2) - Real.pi := by ring
  simp only [mul_one] at hc hn
  refine Prod.ext (Complex.ext ?_ ?_) ?_
  · simp only [stretchPoint, stretchCentre, stretchDir, foldTurn, ha, mul_one, hc, hn,
      Prod.fst_add, Prod.smul_fst, Complex.add_re, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re, Real.cos_sub_pi,
      Real.cos_neg]
    ring
  · simp only [stretchPoint, stretchCentre, stretchDir, foldTurn, ha, mul_one, hc, hn,
      Prod.fst_add, Prod.smul_fst, Complex.add_im, Complex.real_smul, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_im, Real.sin_sub_pi,
      Real.sin_neg]
    ring
  · simp [stretchPoint, stretchCentre, stretchDir]

/-- At the end the vertices lie on the two axes. -/
theorem axesMap_stretchPoint (κ : Vertex → ℝ) (v : Vertex) :
    axesMap 1 (stretchPoint κ 1 0 1 v) =
      joinVertex (fun w => 2 * (κ w + 8 * w.level)) v := by
  rcases Int.emod_two_eq_zero_or_one v.level with h | h
  · ext i
    fin_cases i <;> simp [axesMap, stretchPoint, stretchCentre, stretchDir, joinVertex, h,
      Even.neg_one_zpow (Int.even_iff.2 h)] <;> ring
  · ext i
    fin_cases i <;> simp [axesMap, stretchPoint, stretchCentre, stretchDir, joinVertex, h,
      Odd.neg_one_zpow (Int.odd_iff.2 h)] <;> ring

/-- **A lattice loop has the class of a polygon through two skew lines** whose positions follow
the straightening order. -/
theorem exists_nearIso_latticePoint_iff_joinVertex (S : Finset Vertex) :
    ∃ A : Vertex → ℝ, (∀ v ∈ S, ∀ w ∈ S, Precedes v w → A v < A w) ∧
      ∀ {m : ℕ} {u : Fin (m + 1) → Vertex}, Function.Injective u → (∀ r, u r ∈ S) →
        (∀ r, Adjacent (u r) (u (r + 1))) → 2 ≤ m → ∀ L : Knot.Link 𝓘(ℝ, (EuclideanSpace ℝ (Fin 3)))
            (EuclideanSpace ℝ (Fin 3)) 1,
        (Knot.NearIso (fun _ : Fin 1 => Diagram.polygonLoop fun r => latticePoint (u r)) L ↔
          Knot.NearIso (fun _ : Fin 1 => Diagram.polygonLoop fun r => joinVertex A (u r)) L) := by
  obtain ⟨ε, hε⟩ := exists_isSmallFor S
  set K := 1 + ∑ v ∈ S, |foldKey ε v| with hK
  have hK0 : 0 < K := by positivity
  set κ : Vertex → ℝ := fun v => foldKey ε v / K with hκdef
  have hκ : ∀ v ∈ (S : Set Vertex), |κ v| ≤ 1 := fun v hv => by
    rw [hκdef, abs_div, abs_of_pos hK0, div_le_one hK0, hK]
    linarith [Finset.single_le_sum (f := fun w => |foldKey ε w|)
      (fun w _ => abs_nonneg _) hv]
  have hlt : ∀ v ∈ (S : Set Vertex), ∀ w ∈ (S : Set Vertex), PrecedesInLevel v w → κ v < κ w :=
    fun v hv w hw h => div_lt_div_of_pos_right (foldKey_lt hε hv hw h) hK0
  have hinj : ∀ a ∈ (S : Set Vertex), ∀ b ∈ (S : Set Vertex), a.level = b.level → κ a = κ b →
      a = b := by
    intro a ha b hb hl he
    rcases precedes_or_eq_or_precedes a b with (h | ⟨-, h⟩) | h | (h | ⟨-, h⟩)
    · omega
    · exact absurd he (hlt a ha b hb h).ne
    · exact h
    · omega
    · exact absurd he (hlt b hb a ha h).ne'
  refine ⟨fun w => 2 * (κ w + 8 * w.level), fun v hv w hw h => ?_, fun hu hS hadj hm L => ?_⟩
  · rcases h with h | ⟨hl, h⟩
    · have h' : (v.level : ℝ) + 1 ≤ w.level := by exact_mod_cast h
      have := abs_le.1 (hκ v hv)
      have := abs_le.1 (hκ w hw)
      linarith
    · simp only [hl]
      linarith [hlt v hv w hw h]
  have hS' : ∀ r, _ ∈ (S : Set Vertex) := hS
  have hfold := nearIso_latticePoint_iff_foldPoint hε hu hS' hadj hm (L := L)
  have hbase : IsEdgeEmbedding (S : Set Vertex)
      (fun v => (foldTurn 1 v.level * (foldKey ε v : ℂ), (v.level : ℝ))) := by
    have e : foldPoint ε 1 (fun k => foldTurn 1 k) =
        fun v => (foldTurn 1 v.level * (foldKey ε v : ℂ), (v.level : ℝ)) := funext fun v => by
      rw [foldPoint, foldValue_one, sub_add_cancel]
    exact e ▸ isEdgeEmbedding_foldPoint hε ⟨zero_le_one, le_rfl⟩ fun k => foldTurn 1 k
  have hscale : ∀ c : ℝ, 0 < c → Function.Injective (scalePlane c) := fun c hc p q e => by
    simp [scalePlane, Prod.ext_iff, hc.ne'] at e
    exact Prod.ext e.1 e.2
  have hpos : ∀ s ∈ Icc (0 : ℝ) 1, 0 < (1 - s) + s / K := by
    rintro s ⟨h0, h1⟩
    rcases h0.eq_or_lt with rfl | h0'
    · norm_num
    · have := div_pos h0' hK0
      linarith
  -- shrink
  have h₁ := nearIso_iff_of_forall_isEdgeEmbedding
    (fun s v => spacePoint
      (scalePlane ((1 - s) + s / K) (foldTurn 1 v.level * (foldKey ε v : ℂ), (v.level : ℝ))))
    (fun v => by
      apply Continuous.continuousOn
      refine spacePoint.continuous_of_finiteDimensional.comp ?_
      simp only [scalePlane, LinearMap.coe_mk, AddHom.coe_mk]
      fun_prop)
    (fun s hs => ((hbase.map _ (hscale _ (hpos s hs))).map _ spacePoint_injective)) hu hS' hadj hm
    (L := L)
  have e₁ : ∀ v, scalePlane (0 + 1 / K) (foldTurn 1 v.level * (foldKey ε v : ℂ),
      (v.level : ℝ)) = stretchPoint κ 0 1 0 v := fun v => by
    rw [stretchPoint_start]
    simp [scalePlane, hκdef, Complex.real_smul]
    ring
  -- push apart
  have h₂ := nearIso_iff_of_forall_isEdgeEmbedding
    (fun s v => spacePoint (stretchPoint κ s 1 0 v))
    (fun v => by
      apply Continuous.continuousOn
      refine spacePoint.continuous_of_finiteDimensional.comp ?_
      simp only [stretchPoint, stretchCentre, stretchDir, Complex.mk_eq_add_mul_I]
      fun_prop)
    (fun s hs => (isEdgeEmbedding_stretchPoint_turn hκ hinj hs ⟨zero_le_one, le_rfl⟩
      (Or.inl rfl)).map _ spacePoint_injective) hu hS' hadj hm (L := L)
  -- turn
  have h₃ := nearIso_iff_of_forall_isEdgeEmbedding
    (fun s v => spacePoint (stretchPoint κ 1 (1 - s) 0 v))
    (fun v => by
      apply Continuous.continuousOn
      refine spacePoint.continuous_of_finiteDimensional.comp ?_
      simp only [stretchPoint, stretchCentre, stretchDir, Complex.mk_eq_add_mul_I]
      fun_prop)
    (fun s hs => (isEdgeEmbedding_stretchPoint_turn hκ hinj ⟨zero_le_one, le_rfl⟩
      ⟨by linarith [hs.2], by linarith [hs.1]⟩ (Or.inr rfl)).map _ spacePoint_injective)
    hu hS' hadj hm (L := L)
  -- slide
  have h₄ := nearIso_iff_of_forall_isEdgeEmbedding
    (fun s v => spacePoint (stretchPoint κ 1 0 s v))
    (fun v => by
      apply Continuous.continuousOn
      refine spacePoint.continuous_of_finiteDimensional.comp ?_
      simp only [stretchPoint, stretchCentre, stretchDir, Complex.mk_eq_add_mul_I]
      fun_prop)
    (fun s hs => (isEdgeEmbedding_stretchPoint_slide hκ hinj hs.1).map _ spacePoint_injective)
    hu hS' hadj hm (L := L)
  -- change coordinates
  have h₅ := nearIso_iff_of_forall_isEdgeEmbedding
    (fun s v => axesMap s (stretchPoint κ 1 0 1 v))
    (fun v => by
      apply Continuous.continuousOn
      simp only [axesMap, LinearMap.coe_mk, AddHom.coe_mk]
      fun_prop)
    (fun s hs => (isEdgeEmbedding_stretchPoint_slide hκ hinj zero_le_one).map _
      (axesMap_injective hs)) hu hS' hadj hm (L := L)
  have e₀ : ∀ p, scalePlane (1 + 0 / K) p = p := fun p => by simp [scalePlane]
  have e₅ : ∀ p, axesMap 0 p = spacePoint p := fun p => by
    ext i; fin_cases i <;> simp [axesMap, spacePoint]
  simp only [e₀, e₁, e₅, axesMap_stretchPoint, sub_zero, sub_self] at h₁ h₂ h₃ h₄ h₅
  exact hfold.trans (h₁.trans (h₂.trans (h₃.trans (h₄.trans h₅))))

end Grid.Cubical
