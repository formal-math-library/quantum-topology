/-
The conical chart of the quadruples of quaternions at an abelian one that is not central.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Coplanar
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.QuadChart
import Mathlib.Analysis.Normed.Module.Connected

/-!
# The chart at an abelian representation

Near a quadruple of unit complex numbers whose first member is not real, a quadruple of unit
quaternions with vanishing sum of the vector products is conjugate to a coplanar one whose first
member is complex.  The coordinates are four angles and the third coordinates of the last two
members, and the sign of the latter can be changed.

## Main definitions

* `FurtherTheory.Faithful.Tip.abelianFamily`: the coplanar quadruples.

## Main results

* `FurtherTheory.Faithful.Tip.exists_isQuadChart_abelian`: the conical chart.
-/

open Quaternion Filter Topology Set Metric
open scoped ContDiff

noncomputable section

namespace FurtherTheory.Faithful.Tip

/-- The second coordinate of the point of the unit sphere with coordinates `t`, `e` near
`c + s i`. -/
def side (c s t e : ℝ) : ℝ := √(1 - t ^ 2 - e ^ 2) * s + t * c

/-- The point of the unit sphere with coordinates `t`, `e` near `c + s i`. -/
def arcPoint (c s t e : ℝ) : ℍ[ℝ] := flat (√(1 - t ^ 2 - e ^ 2) * c - t * s, side c s t e, e)

/-- The coordinates: angles, and third coordinates of the last two members. -/
abbrev AbelianCoord : Type := (Fin 2 × Fin 2 → ℝ) × (Fin 2 → ℝ)

variable (c s : Fin 2 × Fin 2 → ℝ)

/-- The third coordinate of the second member. -/
def secondHeight (y : AbelianCoord) : ℝ :=
  -(side (c (1, 0)) (s (1, 0)) (y.1 (1, 0)) (y.2 0) * y.2 1 -
    y.2 0 * side (c (1, 1)) (s (1, 1)) (y.1 (1, 1)) (y.2 1)) /
      side (c (0, 0)) (s (0, 0)) (y.1 (0, 0)) 0

/-- The third coordinates of the members. -/
def heights (y : AbelianCoord) (x : Fin 2 × Fin 2) : ℝ :=
  ![![0, secondHeight c s y], ![y.2 0, y.2 1]] x.1 x.2

/-- The coplanar quadruple with given coordinates. -/
def abelianFamily (y : AbelianCoord) : Quadruple := fun x =>
  arcPoint (c x) (s x) (y.1 x) (heights c s y x)

/-- The points where the third coordinates do not vanish. -/
def abelianCone : Set AbelianCoord := {y | y.2 ≠ 0}

theorem smoothCone_abelianCone : SmoothCone abelianCone := by
  have hU : IsOpen abelianCone := isOpen_ne_fun continuous_snd continuous_const
  have hc : IsPreconnected abelianCone := by
    have h1 := (isPreconnected_univ (α := Fin 2 × Fin 2 → ℝ)).prod
      (isConnected_compl_singleton_of_one_lt_rank (E := Fin 2 → ℝ) (by simp) 0).isPreconnected
    refine (congrArg IsPreconnected (?_ : _ = _)).mp h1
    ext y
    simp [abelianCone]
  have h := smoothCone_image (f := id) (g := id) contDiff_id hU convex_univ
    (by rwa [inter_univ]) (fun v _ => ⟨rfl, continuousAt_id⟩) fun r hr v hv =>
      ⟨r • v, ⟨smul_ne_zero hr.ne' hv.1, mem_univ _⟩, rfl⟩
  rwa [inter_univ, image_id] at h

section Point

variable {c s t e : ℝ} (hcs : c ^ 2 + s ^ 2 = 1)
include hcs

theorem norm_arcPoint (h : 0 ≤ 1 - t ^ 2 - e ^ 2) : ‖arcPoint c s t e‖ = 1 := by
  refine (norm_flat_eq_one_iff _).2 ?_
  have h1 := Real.sq_sqrt h
  simp only [side]
  linear_combination (√(1 - t ^ 2 - e ^ 2) ^ 2 + t ^ 2) * hcs + h1

/-- The coordinates of a point of the sphere. -/
theorem arcPoint_eq {q : ℍ[ℝ]} (hK : q.imK = 0) (hq : ‖q‖ = 1) (h : 0 < q.re * c + q.imI * s) :
    arcPoint c s (q.imI * c - q.re * s) q.imJ = q := by
  have h1 := Quaternion.normSq_eq_norm_mul_self q
  rw [hq, Quaternion.normSq_def', hK] at h1
  have h2 : 1 - (q.imI * c - q.re * s) ^ 2 - q.imJ ^ 2 = (q.re * c + q.imI * s) ^ 2 := by
    linear_combination -h1 - (q.re ^ 2 + q.imI ^ 2) * hcs
  have h3 : (q.re * c + q.imI * s) * c - (q.imI * c - q.re * s) * s = q.re := by
    linear_combination q.re * hcs
  have h4 : (q.re * c + q.imI * s) * s + (q.imI * c - q.re * s) * c = q.imI := by
    linear_combination q.imI * hcs
  rw [arcPoint, side, h2, Real.sqrt_sq h.le, h3, h4, flat_eq hK]

end Point

variable {c s}

/-- The part of the coordinates where the quadruple is defined. -/
def IsRegularCoord (c s : Fin 2 × Fin 2 → ℝ) (y : AbelianCoord) : Prop :=
  (∀ x, 0 < 1 - y.1 x ^ 2 - heights c s y x ^ 2) ∧
    0 < side (c (0, 0)) (s (0, 0)) (y.1 (0, 0)) 0

theorem altSum_abelianFamily {y : AbelianCoord} (h : IsRegularCoord c s y) :
    altSum (abelianFamily c s y) = 0 := by
  refine (altSum_flat_eq_zero_iff fun x => (√(1 - y.1 x ^ 2 - heights c s y x ^ 2) * c x -
    y.1 x * s x, side (c x) (s x) (y.1 x) (heights c s y x), heights c s y x)).2 ?_
  have h1 := h.2.ne'
  simp [heights, secondHeight]
  field_simp
  ring

theorem isCommuting_of_eq_zero {y : AbelianCoord} (h : y.2 = 0) :
    IsCommuting (abelianFamily c s y) := fun x x' => by
  have h2 : ∀ x, heights c s y x = 0 := by
    rintro ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> simp [heights, secondHeight, h]
  exact (commute_flat_iff _ _).2 (by simp [h2])

theorem isCommuting_abelianFamily_iff {y : AbelianCoord} (h : IsRegularCoord c s y) :
    IsCommuting (abelianFamily c s y) ↔ y.2 = 0 := by
  constructor
  · intro h1
    have h2 : ∀ j, y.2 j = 0 := fun j => by
      have h3 := (commute_flat_iff _ _).1 (h1 (0, 0) (1, j))
      have h4 : side (c (0, 0)) (s (0, 0)) (y.1 (0, 0)) 0 * y.2 j = 0 := by
        fin_cases j <;> simpa [heights] using h3
      exact (mul_eq_zero.1 h4).resolve_left h.2.ne'
    exact funext h2
  · exact isCommuting_of_eq_zero

theorem contDiffAt_side {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (c s : ℝ) {t e : E → ℝ}
    {p : E} (ht : ContDiffAt ℝ ∞ t p) (he : ContDiffAt ℝ ∞ e p) (h : 0 < 1 - t p ^ 2 - e p ^ 2) :
    ContDiffAt ℝ ∞ (fun y => side c s (t y) (e y)) p :=
  ((((contDiffAt_const.sub (ht.pow 2)).sub (he.pow 2)).sqrt h.ne').mul contDiffAt_const).add
    (ht.mul contDiffAt_const)

section Smooth

variable {y : AbelianCoord} (h : IsRegularCoord c s y)
include h

theorem contDiffAt_firstSide : ContDiffAt ℝ ∞
    (fun y : AbelianCoord => side (c (0, 0)) (s (0, 0)) (y.1 (0, 0)) 0) y :=
  contDiffAt_side _ _ (by fun_prop) contDiffAt_const (h.1 (0, 0))

theorem contDiffAt_heights (x : Fin 2 × Fin 2) :
    ContDiffAt ℝ ∞ (fun y => heights c s y x) y := by
  have h1 : ∀ j, ContDiffAt ℝ ∞ (fun y : AbelianCoord => y.2 j) y := fun j => by fun_prop
  have h2 : ∀ j, ContDiffAt ℝ ∞ (fun y : AbelianCoord =>
      side (c (1, j)) (s (1, j)) (y.1 (1, j)) (y.2 j)) y := fun j =>
    contDiffAt_side _ _ (by fun_prop) (h1 j) (by
      have h3 := h.1 (1, j)
      fin_cases j <;> exact h3)
  obtain ⟨i, j⟩ := x
  fin_cases i <;> fin_cases j
  · exact contDiffAt_const
  · exact (((h2 0).mul (h1 1)).sub ((h1 0).mul (h2 1))).neg.div (contDiffAt_firstSide h) h.2.ne'
  · exact h1 0
  · exact h1 1

theorem contDiffAt_abelianFamily : ContDiffAt ℝ ∞ (abelianFamily c s) y :=
  contDiffAt_pi.2 fun x => by
    have h1 : ContDiffAt ℝ ∞ (fun y : AbelianCoord => y.1 x) y := by fun_prop
    have h2 := contDiffAt_heights h x
    exact flat.contDiff.contDiffAt.comp y (((((contDiffAt_const.sub (h1.pow 2)).sub
      (h2.pow 2)).sqrt (h.1 x).ne').mul contDiffAt_const |>.sub (h1.mul contDiffAt_const)).prodMk
        ((contDiffAt_side _ _ h1 h2 (h.1 x)).prodMk h2))

end Smooth

theorem heights_zero (x : Fin 2 × Fin 2) : heights c s 0 x = 0 := by
  obtain ⟨i, j⟩ := x
  fin_cases i <;> fin_cases j <;> simp [heights, secondHeight]

theorem isRegularCoord_zero (hs : 0 < s (0, 0)) : IsRegularCoord c s 0 :=
  ⟨fun x => by simp [heights_zero], by simpa [side] using hs⟩

theorem eventually_isRegularCoord (hs : 0 < s (0, 0)) : ∀ᶠ y in 𝓝 0, IsRegularCoord c s y := by
  have h := isRegularCoord_zero (c := c) hs
  refine (eventually_all.2 fun x => ?_).and
    ((contDiffAt_firstSide h).continuousAt.eventually_const_lt h.2)
  have h1 : ContinuousAt (fun y : AbelianCoord => y.1 x) 0 := by fun_prop
  exact ((continuousAt_const.sub (h1.pow 2)).sub
    ((contDiffAt_heights h x).continuousAt.pow 2)).eventually_const_lt (h.1 x)

theorem heights_neg (t : Fin 2 × Fin 2 → ℝ) (η : Fin 2 → ℝ) (x : Fin 2 × Fin 2) :
    heights c s (t, -η) x = -heights c s (t, η) x := by
  obtain ⟨i, j⟩ := x
  fin_cases i <;> fin_cases j <;> simp [heights, secondHeight, side]
  ring

/-- Changing the sign of the third coordinates is a conjugation. -/
theorem abelianFamily_neg (t : Fin 2 × Fin 2 → ℝ) (η : Fin 2 → ℝ) :
    conjQuad (flat (0, 1, 0)) (abelianFamily c s (t, η)) = abelianFamily c s (t, -η) :=
  funext fun x => by
    rw [abelianFamily, heights_neg, conjQuad, abelianFamily]
    ext <;> simp [arcPoint, side]

/-- A quaternion that commutes with a complex number that is not real is a complex number. -/
theorem imJ_imK_eq_zero {k : ℍ[ℝ]} {f g : ℝ} (hg : g ≠ 0) (h : Commute k (flat (f, g, 0))) :
    k.imJ = 0 ∧ k.imK = 0 := by
  have h1 := congrArg (·.imJ) h.eq
  have h2 := congrArg (·.imK) h.eq
  simp only [Quaternion.imJ_mul, Quaternion.imK_mul, re_flat, imI_flat, imJ_flat, imK_flat] at h1 h2
  exact ⟨(mul_eq_zero.1 (by linarith : k.imJ * g = 0)).resolve_right hg,
    (mul_eq_zero.1 (by linarith : k.imK * g = 0)).resolve_right hg⟩

/-- Conjugate members of the family have the same coordinates up to the sign. -/
theorem eq_or_eq_of_conjQuad (hcs : ∀ x, c x ^ 2 + s x ^ 2 = 1) {y z : AbelianCoord}
    (hy : IsRegularCoord c s y) (hz : IsRegularCoord c s z) (h0 : y.2 ≠ 0) {k : ℍ[ℝ]} (hk : ‖k‖ = 1)
    (h : conjQuad k (abelianFamily c s y) = abelianFamily c s z) : z = y ∨ z = (y.1, -y.2) := by
  have hnk := Quaternion.normSq_eq_norm_mul_self k
  rw [hk, Quaternion.normSq_def'] at hnk
  -- the first members agree
  have hside : side (c (0, 0)) (s (0, 0)) (z.1 (0, 0)) 0 =
      side (c (0, 0)) (s (0, 0)) (y.1 (0, 0)) 0 := by
    have h1 := congrArg (·.re) (congrFun h (0, 0))
    simp only [conjQuad, re_conj hk] at h1
    have h2 := (norm_flat_eq_one_iff _).1 (norm_arcPoint (hcs (0, 0)) (hy.1 (0, 0)).le)
    have h3 := (norm_flat_eq_one_iff _).1 (norm_arcPoint (hcs (0, 0)) (hz.1 (0, 0)).le)
    refine (sq_eq_sq₀ hz.2.le hy.2.le).1 ?_
    simp only [abelianFamily, arcPoint, re_flat] at h1
    simp only [h1] at h2
    simp only [heights, Matrix.cons_val_zero] at h2 h3
    linarith
  have hk0 : k.imJ = 0 ∧ k.imK = 0 := by
    have h1 : abelianFamily c s z (0, 0) = abelianFamily c s y (0, 0) := by
      have h2 := congrArg (·.re) (congrFun h (0, 0))
      simp only [conjQuad, re_conj hk] at h2
      ext
      · exact h2.symm
      · exact hside
      · rfl
      · rfl
    refine imJ_imK_eq_zero hy.2.ne' (f := (abelianFamily c s y (0, 0)).re) ?_
    have h3 : k * abelianFamily c s y (0, 0) * star k = abelianFamily c s y (0, 0) :=
      (congrFun h (0, 0)).trans h1
    have h4 : k * abelianFamily c s y (0, 0) = abelianFamily c s y (0, 0) * k := by
      have h5 := congrArg (· * k) h3
      simpa only [mul_assoc, star_mul_of_norm hk, mul_one] using h5
    exact h4
  rw [hk0.1, hk0.2] at hnk
  have key : ∀ x, (abelianFamily c s z x).re = (abelianFamily c s y x).re ∧
      (abelianFamily c s z x).imI = (abelianFamily c s y x).imI ∧
      heights c s z x = (k.re ^ 2 - k.imI ^ 2) * heights c s y x ∧
      2 * (k.re * k.imI) * heights c s y x = 0 := fun x => by
    have h1 := congrFun h x
    have e0 := congrArg (·.re) h1
    have e1 := congrArg (·.imI) h1
    have e2 := congrArg (·.imJ) h1
    have e3 := congrArg (·.imK) h1
    simp only [conjQuad, abelianFamily, arcPoint, Quaternion.re_mul, Quaternion.imI_mul,
      Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_star, Quaternion.imI_star,
      Quaternion.imJ_star, Quaternion.imK_star, re_flat, imI_flat, imJ_flat, imK_flat, hk0.1,
      hk0.2] at e0 e1 e2 e3 ⊢
    refine ⟨?_, ?_, ?_, ?_⟩
    · linear_combination -e0 + (√(1 - y.1 x ^ 2 - heights c s y x ^ 2) * c x - y.1 x * s x) * hnk
    · linear_combination -e1 + side (c x) (s x) (y.1 x) (heights c s y x) * hnk
    · linear_combination -e2
    · linear_combination e3
  have ht : z.1 = y.1 := funext fun x => by
    obtain ⟨h1, h2, -, -⟩ := key x
    have h3 (y : AbelianCoord) : (abelianFamily c s y x).imI * c x -
        (abelianFamily c s y x).re * s x = y.1 x := by
      simp only [abelianFamily, arcPoint, side, re_flat, imI_flat]
      linear_combination y.1 x * hcs x
    rw [← h3 z, h1, h2, h3]
  have hη : ∀ j, z.2 j = (k.re ^ 2 - k.imI ^ 2) * y.2 j ∧
      2 * (k.re * k.imI) * y.2 j = 0 := fun j => by
    have h1 := (key (1, j)).2.2
    fin_cases j <;> exact h1
  obtain ⟨j, hj⟩ := Function.ne_iff.1 h0
  have h1 := (mul_eq_zero.1 (hη j).2).resolve_right hj
  have h2 : k.re = 0 ∨ k.imI = 0 := mul_eq_zero.1 (by linarith)
  rcases h2 with h2 | h2
  · refine Or.inr (Prod.ext ht (funext fun j => ?_))
    show z.2 j = -y.2 j
    rw [(hη j).1]
    rw [h2] at hnk ⊢
    linear_combination -y.2 j * hnk
  · refine Or.inl (Prod.ext ht (funext fun j => ?_))
    rw [(hη j).1]
    rw [h2] at hnk ⊢
    linear_combination y.2 j * hnk

/-- A coplanar quadruple is conjugate to one with complex first member. -/
theorem exists_conj_imJ_eq_zero {b : Quadruple} (hK : ∀ x, (b x).imK = 0)
    (h0 : 0 < (b (0, 0)).imI ^ 2 + (b (0, 0)).imJ ^ 2) :
    ∃ k, ‖k‖ = 1 ∧ (∀ x, (conjQuad k b x).imK = 0) ∧ (conjQuad k b (0, 0)).imJ = 0 ∧
      0 < (conjQuad k b (0, 0)).imI := by
  have hN := Real.sq_sqrt h0.le
  have hN0 := Real.sqrt_pos.2 h0
  set I := (b (0, 0)).imI
  set J := (b (0, 0)).imJ
  set N := √(I ^ 2 + J ^ 2)
  -- half of the angle between the vector and the first axis
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (⟨I / N, -J / N⟩ : ℂ) two_pos
  have h1 : z.re ^ 2 - z.im ^ 2 = I / N := by
    have h := congrArg Complex.re hz
    simp only [pow_two, Complex.mul_re] at h
    linarith
  have h2 : 2 * z.re * z.im = -J / N := by
    have h := congrArg Complex.im hz
    simp only [pow_two, Complex.mul_im] at h
    linarith
  have h3 : z.re ^ 2 + z.im ^ 2 = 1 := by
    have h : (z.re ^ 2 + z.im ^ 2) ^ 2 = 1 := by
      have h4 : (I / N) ^ 2 + (-J / N) ^ 2 = 1 := by
        field_simp
        linarith
      rw [← h4, ← h1, ← h2]
      ring
    exact (pow_eq_one_iff_of_nonneg (by positivity) two_ne_zero).1 h
  obtain ⟨k, k0, k1, k2, k3⟩ : ∃ k : ℍ[ℝ], k.re = z.re ∧ k.imI = 0 ∧ k.imJ = 0 ∧ k.imK = z.im :=
    ⟨⟨_, _, _, _⟩, rfl, rfl, rfl, rfl⟩
  have hk : ‖k‖ = 1 := by
    have h := Quaternion.normSq_eq_norm_mul_self k
    rw [Quaternion.normSq_def', k0, k1, k2, k3] at h
    exact (mul_self_eq_one_iff.1 (by linarith)).resolve_right fun h4 => by linarith [norm_nonneg k]
  refine ⟨k, hk, fun x => ?_, ?_, ?_⟩
  · simp [conjQuad, k0, k1, k2, k3, hK x]
    ring
  · have h4 : (conjQuad k b (0, 0)).imJ = (z.re ^ 2 - z.im ^ 2) * J + 2 * z.re * z.im * I := by
      simp [conjQuad, k0, k1, k2, k3, hK, I, J]
      ring
    rw [h4, h1, h2]
    field_simp
    ring
  · have h4 : (conjQuad k b (0, 0)).imI = (z.re ^ 2 - z.im ^ 2) * I - 2 * z.re * z.im * J := by
      simp [conjQuad, k0, k1, k2, k3, hK, I, J]
      ring
    have h5 : I / N * I - -J / N * J = N := by
      field_simp
      linarith
    rwa [h4, h1, h2, h5]

/-- The second coordinate of a member, as an invariant of the quadruple. -/
def invSide (b : Quadruple) (x : Fin 2 × Fin 2) : ℝ :=
  ((b (0, 0)).re * (b x).re - (b (0, 0) * b x).re) / √(1 - (b (0, 0)).re ^ 2)

theorem invSide_eq {b b' : Quadruple} (hb : IsUnitary b') (hJ : (b' (0, 0)).imJ = 0)
    (hK : ∀ x, (b' x).imK = 0) (hI : 0 < (b' (0, 0)).imI) {k : ℍ[ℝ]} (hk : ‖k‖ = 1)
    (h : conjQuad k b = b') (x : Fin 2 × Fin 2) : invSide b x = (b' x).imI := by
  have h1 : ∀ x, (b x).re = (b' x).re := fun x => by rw [← h, conjQuad, re_conj hk]
  have h2 : (b (0, 0) * b x).re = (b' (0, 0) * b' x).re := by
    rw [← h, conjQuad, conjQuad, conj_mul_conj hk, re_conj hk]
  have h3 : 1 - (b' (0, 0)).re ^ 2 = (b' (0, 0)).imI ^ 2 := by
    have h := Quaternion.normSq_eq_norm_mul_self (b' (0, 0))
    rw [hb, Quaternion.normSq_def', hJ, hK] at h
    linarith
  rw [invSide, h1, h1, h2, h3, Real.sqrt_sq hI.le, Quaternion.re_mul, hJ, hK]
  field_simp
  ring

/-- Quadruples near the given one are conjugate to members of the family. -/
theorem eventually_exists_abelianFamily (hcs : ∀ x, c x ^ 2 + s x ^ 2 = 1) (hs : 0 < s (0, 0))
    {N : Set AbelianCoord} (hN : N ∈ 𝓝 0) : ∀ᶠ b in 𝓝 fun x => flat (c x, s x, 0), IsUnitary b →
      altSum b = 0 → ∃ y ∈ N, ∃ k, ‖k‖ = 1 ∧ conjQuad k (abelianFamily c s y) = b := by
  obtain ⟨ε, hε, hεN⟩ := Metric.mem_nhds_iff.1 hN
  set a₀ : Quadruple := fun x => flat (c x, s x, 0) with ha₀
  have hσ : √(1 - (a₀ (0, 0)).re ^ 2) = s (0, 0) := by
    rw [ha₀, re_flat, show 1 - c (0, 0) ^ 2 = s (0, 0) ^ 2 by linarith [hcs (0, 0)],
      Real.sqrt_sq hs.le]
  have hinv : ∀ x, invSide a₀ x = s x := fun x => by
    rw [invSide, hσ, Quaternion.re_mul]
    simp only [ha₀, re_flat, imI_flat, imJ_flat, imK_flat]
    field_simp
    ring
  have hre : ∀ x, Continuous fun b : Quadruple => (b x).re := fun x =>
    Quaternion.continuous_re.comp (continuous_apply x)
  have hcont : ∀ x, ContinuousAt (fun b => invSide b x) a₀ := fun x =>
    ((((hre (0, 0)).mul (hre x)).sub (Quaternion.continuous_re.comp
      ((continuous_apply (0, 0)).mul (continuous_apply x)))).continuousAt).div
        ((continuous_const.sub ((hre (0, 0)).pow 2)).sqrt.continuousAt) (by rw [hσ]; exact hs.ne')
  have h1 : ∀ᶠ b in 𝓝 a₀, 0 < 1 - (b (0, 0)).re ^ 2 ∧ ∀ x,
      |invSide b x * c x - (b x).re * s x| < ε ∧ 0 < (b x).re * c x + invSide b x * s x ∧
        1 - (b x).re ^ 2 - invSide b x ^ 2 < ε ^ 2 := by
    refine ((continuous_const.sub ((hre (0, 0)).pow 2)).continuousAt.eventually_const_lt ?_).and
      (eventually_all.2 fun x => ?_)
    · show 0 < 1 - c (0, 0) ^ 2
      nlinarith [hcs (0, 0)]
    · have h2 := (hre x).continuousAt (x := a₀)
      refine ((((hcont x).mul continuousAt_const).sub
        (h2.mul continuousAt_const)).abs.eventually_lt_const ?_).and
          ((((h2.mul continuousAt_const).add
            ((hcont x).mul continuousAt_const)).eventually_const_lt ?_).and
              (((continuousAt_const.sub (h2.pow 2)).sub
                ((hcont x).pow 2)).eventually_lt_const ?_))
      · show |invSide a₀ x * c x - c x * s x| < ε
        rwa [hinv, mul_comm, sub_self, abs_zero]
      · show 0 < c x * c x + invSide a₀ x * s x
        rw [hinv]
        nlinarith [hcs x]
      · show 1 - c x ^ 2 - invSide a₀ x ^ 2 < ε ^ 2
        rw [hinv]
        nlinarith [hcs x, sq_pos_of_pos hε]
  filter_upwards [h1] with b hb hu ha
  -- the coplanar quadruple with complex first member
  obtain ⟨k₁, hk₁, hK₁⟩ := exists_conj_imK_eq_zero ha
  obtain ⟨k₂, hk₂, hK, hJ, hI⟩ := exists_conj_imJ_eq_zero hK₁ (by
    have h := Quaternion.normSq_eq_norm_mul_self (conjQuad k₁ b (0, 0))
    rw [hu.conjQuad hk₁, Quaternion.normSq_def', hK₁, conjQuad, re_conj hk₁] at h
    rw [conjQuad]
    linarith [hb.1])
  rw [conjQuad_conjQuad] at hK hJ hI
  have hk : ‖k₂ * k₁‖ = 1 := by rw [norm_mul, hk₁, hk₂, mul_one]
  set k := k₂ * k₁
  set b' := conjQuad k b with hb'
  have hu' : IsUnitary b' := hu.conjQuad hk
  have hre' : ∀ x, (b x).re = (b' x).re := fun x => by rw [hb', conjQuad, re_conj hk]
  have him : ∀ x, invSide b x = (b' x).imI := invSide_eq hu' hJ hK hI hk rfl
  simp only [him, hre'] at hb
  have ha' : altSum b' = 0 := by rw [hb', altSum_conjQuad hk, ha, mul_zero, zero_mul]
  let y : AbelianCoord := (fun x => (b' x).imI * c x - (b' x).re * s x, fun j => (b' (1, j)).imJ)
  have harc : ∀ x, arcPoint (c x) (s x) (y.1 x) (b' x).imJ = b' x := fun x =>
    arcPoint_eq (hcs x) (hK x) (hu' x) (hb.2 x).2.1
  have hsd : ∀ x, side (c x) (s x) (y.1 x) (b' x).imJ = (b' x).imI := fun x =>
    congrArg (·.imI) (harc x)
  have hh : ∀ x, heights c s y x = (b' x).imJ := by
    have h2 := congrArg (·.imK) ha'
    simp only [altSum, Quaternion.imK_add, (alt_parts _ _).2.2, Quaternion.imK_zero, hJ] at h2
    have h3 := hsd (0, 0)
    rw [hJ] at h3
    rintro ⟨i, j⟩
    fin_cases i <;> fin_cases j
    · exact hJ.symm
    · refine (div_eq_iff (h3.trans_ne hI.ne')).2 ?_
      rw [h3]
      have h4 := hsd (1, 0)
      have h5 := hsd (1, 1)
      show -(side (c (1, 0)) (s (1, 0)) (y.1 (1, 0)) (b' (1, 0)).imJ * (b' (1, 1)).imJ -
        (b' (1, 0)).imJ * side (c (1, 1)) (s (1, 1)) (y.1 (1, 1)) (b' (1, 1)).imJ) =
          (b' (0, 1)).imJ * (b' (0, 0)).imI
      rw [h4, h5]
      linarith
    · rfl
    · rfl
  have hy : abelianFamily c s y = b' := funext fun x => by rw [abelianFamily, hh, harc]
  refine ⟨y, hεN ?_, star k, by rwa [norm_star],
    (congrArg _ hy).trans (conjQuad_star_conjQuad hk b)⟩
  rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff, pi_norm_lt_iff hε, pi_norm_lt_iff hε]
  refine ⟨fun x => (hb.2 x).1, fun j => abs_lt_of_sq_lt_sq ?_ hε.le⟩
  have h := Quaternion.normSq_eq_norm_mul_self (b' (1, j))
  rw [hu', Quaternion.normSq_def', hK] at h
  have h2 := (hb.2 (1, j)).2.2
  simp only [y]
  linarith

/-- **The conical chart at an abelian quadruple** whose first member is not real. -/
theorem exists_isQuadChart_abelian (hcs : ∀ x, c x ^ 2 + s x ^ 2 = 1) (hs : 0 < s (0, 0)) :
    ∃ r, IsQuadChart (fun x => flat (c x, s x, 0)) abelianCone r (abelianFamily c s) := by
  obtain ⟨r, hr, hreg⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_isRegularCoord (c := c) hs)
  refine ⟨r, smoothCone_abelianCone, ⟨(0, fun _ => 1), fun h => one_ne_zero (congrFun h 0)⟩, hr,
    fun y hy => contDiffAt_abelianFamily (hreg y hy),
    fun y hy x => norm_arcPoint (hcs x) ((hreg y hy.2).1 x).le,
    fun y hy => altSum_abelianFamily (hreg y hy.2),
    fun y hy => (isCommuting_abelianFamily_iff (hreg y hy.2)).trans not_not.symm, ?_,
    fun N hN => (eventually_exists_abelianFamily hcs hs hN).mono fun b hb hu ha hc => ?_,
    fun y hy z hz k hk h t ht => ?_⟩
  · funext x
    rw [abelianFamily, heights_zero]
    simp [arcPoint, side]
  · obtain ⟨y, hy, k, hk, rfl⟩ := hb hu ha
    exact ⟨y, ⟨hy, fun h0 => hc ((isCommuting_of_eq_zero h0).conjQuad hk)⟩, k, hk, rfl⟩
  · rcases eq_or_eq_of_conjQuad hcs (hreg y hy.2) (hreg z hz.2) hy.1 hk h with rfl | rfl
    · exact ⟨1, norm_one, funext fun x => by simp [conjQuad]⟩
    · refine ⟨flat (0, 1, 0), (norm_flat_eq_one_iff _).2 (by simp), ?_⟩
      have h1 := abelianFamily_neg (c := c) (s := s) (t • y.1) (t • y.2)
      rwa [← smul_neg] at h1

end FurtherTheory.Faithful.Tip

end
