/-
The closure of a vertical strand shrunk onto a meridian of a line that passes through it.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Sliding.Meridian
import Canon.Lemmas.RibbonDiagram.UnknotLoop.Course
import Canon.Lemmas.RibbonGraph.CurveCalculus

/-!
# The closed strand about a line

The line of the points `(u, 1 / 2, 9 / 16)` of the cube runs through the closure of a vertical
strand. The straightening of the closure to a round circle, taken without its last tilt and
followed by the inverse of its linear part at that height and, at the last stage, by a contraction
and a lowering of the centre from the height `5 / 8` to `9 / 16`, keeps the loop off this line.
So the closure is deformed off the line to a small round meridian of it.

## Main definitions

* `LatticeConjectures.Skein.meridianPlace`: the round annulus about the vertical axis placed about
  the horizontal line.

## Main results

* `LatticeConjectures.Skein.exists_isDeformationWithin_meridian`: the deformation.
-/

open CategoryTheory MonoidalCategory Set Function RibbonGraphB
open RibbonDiagramB RibbonDiagramB.UnknotLoop
open scoped ContDiff

universe v u

noncomputable section

namespace LatticeConjectures.Skein

/-- The affine map that carries the middle plane and vertical axis of the cube to the plane
`u = 1 / 2` and the line through `(1 / 2, 1 / 2, 9 / 16)` along the first coordinate, at half the
size. -/
def meridianPlace (y : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2 - (y.2.2 - 1 / 2) / 2, 1 / 2 - (y.1 - 1 / 2) / 2, 9 / 16 + (y.2.1 - 1 / 2) / 2)

/-- The linear map that undoes the tilt of proportion `a`, makes the straightened line through the
loop the first axis again, and multiplies by `k`. -/
def untwist (c a k : ℝ) : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v =>
        (k * (((1 - c) * v.1 + c * (Real.cos (Real.pi * a / 2) * v.2.1 -
            Real.sin (Real.pi * a / 2) * v.2.2)) / ((1 - c) ^ 2 + c ^ 2 / 2)),
          k * ((-(c / 2) * v.1 + (1 - c) * (Real.cos (Real.pi * a / 2) * v.2.1 -
            Real.sin (Real.pi * a / 2) * v.2.2)) / ((1 - c) ^ 2 + c ^ 2 / 2)),
          k * (Real.sin (Real.pi * a / 2) * v.2.1 + Real.cos (Real.pi * a / 2) * v.2.2))
      map_add' := fun v w => by
        refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp <;> ring
      map_smul' := fun r v => by
        refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp <;> ring }

/-- The value of the untwisting map. -/
theorem untwist_apply (c a k : ℝ) (v : ℝ × ℝ × ℝ) : untwist c a k v =
    (k * (((1 - c) * v.1 + c * (Real.cos (Real.pi * a / 2) * v.2.1 -
        Real.sin (Real.pi * a / 2) * v.2.2)) / ((1 - c) ^ 2 + c ^ 2 / 2)),
      k * ((-(c / 2) * v.1 + (1 - c) * (Real.cos (Real.pi * a / 2) * v.2.1 -
        Real.sin (Real.pi * a / 2) * v.2.2)) / ((1 - c) ^ 2 + c ^ 2 / 2)),
      k * (Real.sin (Real.pi * a / 2) * v.2.1 + Real.cos (Real.pi * a / 2) * v.2.2)) :=
  rfl

/-- The denominator of the untwisting map is positive. -/
theorem untwist_den_pos (c : ℝ) : 0 < (1 - c) ^ 2 + c ^ 2 / 2 := by
  nlinarith [sq_nonneg (3 * c - 2)]

/-- The untwisting map of a tilted vector forgets the tilt. -/
theorem untwist_tilt (c a k : ℝ) (v : ℝ × ℝ × ℝ) : untwist c a k (tilt a v) =
    (k * (((1 - c) * v.1 + c * v.2.1) / ((1 - c) ^ 2 + c ^ 2 / 2)),
      k * ((-(c / 2) * v.1 + (1 - c) * v.2.1) / ((1 - c) ^ 2 + c ^ 2 / 2)), k * v.2.2) := by
  have h := Real.sin_sq_add_cos_sq (Real.pi * a / 2)
  rw [untwist_apply]
  simp only [tilt]
  set S := Real.sin (Real.pi * a / 2)
  set K := Real.cos (Real.pi * a / 2)
  have e1 : K * (K * v.2.1 + S * v.2.2) - S * (-S * v.2.1 + K * v.2.2) = v.2.1 := by
    linear_combination v.2.1 * h
  have e2 : S * (K * v.2.1 + S * v.2.2) + K * (-S * v.2.1 + K * v.2.2) = v.2.2 := by
    linear_combination v.2.2 * h
  rw [e1, e2]

/-- The untwisting map is injective. -/
theorem injective_untwist (c a : ℝ) {k : ℝ} (hk : k ≠ 0) : Function.Injective (untwist c a k) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  rw [untwist_apply, Prod.mk_eq_zero, Prod.mk_eq_zero] at hv
  have hD := untwist_den_pos c
  simp only [mul_eq_zero, hk, div_eq_zero_iff, hD.ne', or_false, false_or] at hv
  obtain ⟨h1, h2, h3⟩ := hv
  have h := Real.sin_sq_add_cos_sq (Real.pi * a / 2)
  set S := Real.sin (Real.pi * a / 2)
  set K := Real.cos (Real.pi * a / 2)
  have hw : K * v.2.1 - S * v.2.2 = 0 := by
    refine (mul_eq_zero.1 ?_).resolve_left hD.ne'
    linear_combination (c / 2) * h1 + (1 - c) * h2
  have hx : v.1 = 0 := by
    refine (mul_eq_zero.1 ?_).resolve_left hD.ne'
    linear_combination (1 - c) * h1 - c * h2
  exact Prod.ext hx (Prod.ext
    (show v.2.1 = 0 by linear_combination K * hw + S * h3 - v.2.1 * h)
    (show v.2.2 = 0 by linear_combination K * h3 - S * hw - v.2.2 * h))

/-- The size of the loop at the time `t` of its deformation to a meridian of size `ε`. -/
def ringSize (ε t : ℝ) : ℝ :=
  1 - stage 4 t * (1 - ε / 2)

/-- The affine map that follows the straightening of the loop at the time `t`. -/
def ringStage (ε t : ℝ) (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  ((1 / 2, 1 / 2, 5 / 8 - stage 4 t / 16) : ℝ × ℝ × ℝ) +
    untwist (stage 0 t) (stage 4 t) (ringSize ε t)
      (q - ((1 / 2, 1 / 2, 5 / 8 - stage 4 t / 8) : ℝ × ℝ × ℝ))

/-- The size of the loop lies between that of the meridian and one. -/
theorem ringSize_mem {ε : ℝ} (hε : ε ∈ Ioc (0 : ℝ) 1) (t : ℝ) :
    ringSize ε t ∈ Ioc (0 : ℝ) 1 := by
  have h := stage_mem 4 t
  constructor <;> simp only [ringSize] <;> nlinarith [h.1, h.2, hε.1, hε.2]

/-- The affine map is injective. -/
theorem injective_ringStage {ε : ℝ} (hε : ε ∈ Ioc (0 : ℝ) 1) (t : ℝ) :
    Function.Injective (ringStage ε t) :=
  fun _ _ h => sub_left_injective
    (injective_untwist _ _ (ringSize_mem hε t).1.ne' (add_left_cancel h))

/-- The derivative of a curve followed by the affine map. -/
theorem deriv_ringStage_comp (ε t : ℝ) {f : ℝ → ℝ × ℝ × ℝ} (hf : Differentiable ℝ f) (s : ℝ) :
    deriv (fun s => ringStage ε t (f s)) s =
      untwist (stage 0 t) (stage 4 t) (ringSize ε t) (deriv f s) :=
  (((untwist _ _ _).hasFDerivAt.comp_hasDerivAt s
    ((hf s).hasDerivAt.sub_const _)).const_add _).deriv

/-- A point of the loop, straightened and untwisted. -/
theorem ringStage_placeAt (ε t : ℝ) (p : ℝ × ℝ × ℝ) : ringStage ε t (placeAt t p) =
    let c := stage 0 t
    let X := radial c (stage 3 t) p * flatX c p
    (1 / 2 + ringSize ε t * (((1 - c) * X + c * flatY c p) / ((1 - c) ^ 2 + c ^ 2 / 2)),
      1 / 2 + ringSize ε t *
        ((-(c / 2) * X + (1 - c) * flatY c p) / ((1 - c) ^ 2 + c ^ 2 / 2)),
      5 / 8 - stage 4 t / 16 + ringSize ε t * (radial c (stage 3 t) p * (p.2.2 - 5 / 8))) := by
  simp only [ringStage, placeAt, target, add_sub_cancel_left, untwist_tilt, Prod.mk_add_mk]

/-- A point with small offsets from the axis, contracted by `k`, stays in the open cube and off
the line if the height `k * Z` avoids one value on the middle plane. -/
theorem contracted_mem {k a : ℝ} (hk0 : 0 < k) (hk1 : k ≤ 1) (ha : a ∈ Icc (0 : ℝ) 1) {A B Z : ℝ}
    (hA : |A| < 1 / 2) (hB : |B| < 1 / 2) (hZ : Z ∈ Icc (-3 / 8 : ℝ) (5 / 16))
    (hne : B = 0 → k * Z ≠ (a - 1) / 16) :
    (((0 < 1 / 2 + k * A ∧ 1 / 2 + k * A < 1) ∧ 0 < 1 / 2 + k * B ∧ 1 / 2 + k * B < 1) ∧
      0 < 5 / 8 - a / 16 + k * Z ∧ 5 / 8 - a / 16 + k * Z < 1) ∧
      (1 / 2 + k * B = 1 / 2 → ¬5 / 8 - a / 16 + k * Z = 9 / 16) := by
  obtain ⟨hA1, hA2⟩ := abs_lt.1 hA
  obtain ⟨hB1, hB2⟩ := abs_lt.1 hB
  refine ⟨⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩, fun h1 h2 => hne ?_ ?_⟩
  · nlinarith
  · nlinarith
  · nlinarith
  · nlinarith
  · nlinarith [hZ.1, ha.2]
  · nlinarith [hZ.2, ha.1]
  · exact (mul_eq_zero.1 (by linarith : k * B = 0)).resolve_left hk0.ne'
  · linarith

/-- A point of the loop in the middle plane of the circle is rounded to height at least `1 / 8`
from the centre. -/
theorem eighth_le_abs_radial_height {p : ℝ × ℝ × ℝ} (hp : OnLoop p) {b : ℝ}
    (hb : b ∈ Icc (0 : ℝ) 1) (hF : flatX 1 p = 0) :
    1 / 8 ≤ |radial 1 b p * (p.2.2 - 5 / 8)| := by
  have hr := radial_pos 1 hb p
  have hsq := hp.le_radius_sq
  have hrad := hp.radial_eq b
  rw [hF, show (0 : ℝ) ^ 2 + (p.2.2 - 5 / 8) ^ 2 = (p.2.2 - 5 / 8) ^ 2 by ring,
    Real.sqrt_sq_eq_abs] at hrad
  rw [hF] at hsq
  have habs : 1 / 8 ≤ |p.2.2 - 5 / 8| := by
    rw [show (1 / 8 : ℝ) = |(1 / 8 : ℝ)| by norm_num]
    exact sq_le_sq.1 (by linarith)
  rw [abs_mul, abs_of_pos hr, hrad, add_mul,
    show b / (4 * |p.2.2 - 5 / 8|) * |p.2.2 - 5 / 8| = b / 4 by
      rw [div_mul_eq_mul_div, mul_div_mul_right _ _ (by linarith : |p.2.2 - 5 / 8| ≠ 0)]]
  nlinarith [mul_le_mul_of_nonneg_left habs (sub_nonneg.2 hb.2), hb.1]

/-- The denominator of the untwisting dominates the offsets of the loop. -/
theorem untwist_den_bounds (c : ℝ) :
    (1 - c) * (1 - c) / 4 + 3 * ((1 - c) * c) / 8 < ((1 - c) ^ 2 + c ^ 2 / 2) / 2 ∧
      (1 - c) * (1 - c) / 4 + (1 - c) * c / 8 + c * c / 16 < ((1 - c) ^ 2 + c ^ 2 / 2) / 2 := by
  constructor
  · nlinarith only [sq_nonneg (7 * c - 2), sq_nonneg (3 * c - 2)]
  · nlinarith only [sq_nonneg (9 * c - 5), sq_nonneg (3 * c - 2)]

/-- At the height of the line the straightened loop is beside it. -/
theorem straightened_ne_zero {p : ℝ × ℝ × ℝ} (hp : OnLoop p) (hz : p.2.2 = 9 / 16) (c : ℝ) :
    -(c / 2) * ((1 - c) * (p.1 - 1 / 2) + c * flatX 1 p) +
      (1 - c) * ((1 - c) * (p.2.1 - 1 / 2)) ≠ 0 := fun hB => by
  have hlow : p.2.2 ≤ 3 / 4 := by linarith
  have hF : flatX 1 p = -((p.2.1 - 1 / 2) / 2) := by
    simp only [flatX, mulRe_low 1 hlow, mulIm_low 1 hlow]
    ring
  have hx0 : p.1 - 1 / 2 = 0 := by
    have h := hp.flatY_one
    simp only [flatY, mulRe_low 1 hlow, mulIm_low 1 hlow] at h
    linarith
  have hy0 : p.2.1 - 1 / 2 ≠ 0 := fun h => by
    have := hp.le_radius_sq
    rw [hF, h, hz] at this
    norm_num at this
  rw [hF, hx0] at hB
  have hpos : 0 < (1 - c) ^ 2 + c ^ 2 / 4 := by nlinarith only [sq_nonneg (5 * c - 4)]
  exact hy0 ((mul_eq_zero.1 (show ((1 - c) ^ 2 + c ^ 2 / 4) * (p.2.1 - 1 / 2) = 0 by
    linear_combination hB)).resolve_left hpos.ne')

/-- The straightened, untwisted and contracted loop stays in the open cube and off the line. -/
theorem ringStage_placeAt_mem {ε : ℝ} (hε : ε ∈ Ioc (0 : ℝ) 1) {p : ℝ × ℝ × ℝ} (hp : OnLoop p)
    (t : ℝ) :
    ringStage ε t (placeAt t p) ∈ {q | q ∈ openCube ∧ q.2 ≠ (1 / 2, 9 / 16)} := by
  obtain ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩, hz1, hz2⟩ := hp.mem_box
  obtain ⟨hk0, hk1⟩ := ringSize_mem hε t
  have hc := stage_mem 0 t
  have hb := stage_mem 3 t
  have hD := untwist_den_pos (stage 0 t)
  have key : stage 3 t = 0 ∧ stage 4 t = 0 ∨ stage 0 t = 1 := by
    rcases stage_cases t with ⟨-, -, h3, h4⟩ | ⟨-, -, h3, h4⟩ | ⟨h0, -⟩
    · exact Or.inl ⟨h3, h4⟩
    · exact Or.inl ⟨h3, h4⟩
    · exact Or.inr h0
  have ha := stage_mem 4 t
  have hka : 1 - stage 4 t ≤ ringSize ε t := by
    simp only [ringSize]
    nlinarith [mul_nonneg ha.1 hε.1.le]
  have hk' : stage 4 t = 0 → ringSize ε t = 1 := fun h => by simp [ringSize, h]
  rw [ringStage_placeAt]
  simp only [mem_ofPred_eq, ne_eq, Prod.mk.injEq, not_and, openCube, openSquare, mem_prod,
    mem_Ioo]
  set c := stage 0 t
  set k := ringSize ε t
  set a := stage 4 t
  set D := (1 - c) ^ 2 + c ^ 2 / 2 with hDdef
  -- the three coordinates before the contraction
  suffices h : ∀ A B Z : ℝ, |A| < 1 / 2 → |B| < 1 / 2 → Z ∈ Icc (-3 / 8 : ℝ) (5 / 16) →
      (B = 0 → k * Z ≠ (a - 1) / 16) →
      (((0 < 1 / 2 + k * A ∧ 1 / 2 + k * A < 1) ∧ 0 < 1 / 2 + k * B ∧ 1 / 2 + k * B < 1) ∧
        0 < 5 / 8 - a / 16 + k * Z ∧ 5 / 8 - a / 16 + k * Z < 1) ∧
        (1 / 2 + k * B = 1 / 2 → ¬5 / 8 - a / 16 + k * Z = 9 / 16) by
    rcases key with ⟨h3, h4⟩ | h0
    · have hr : radial c (stage 3 t) p = 1 := by rw [h3]; exact radial_zero c p
      rw [hr, one_mul, one_mul, flatX_eq_combination, flatY_eq_combination c p, hp.flatY_one,
        mul_zero, add_zero]
      obtain ⟨hX1, hX2⟩ := abs_le.1 hp.abs_flatX_le
      set u := 1 - c
      have hu : 0 ≤ u := by simp only [u]; linarith [hc.2]
      have hx : p.1 - 1 / 2 ∈ Icc (-(1 / 4) : ℝ) (1 / 4) := ⟨by linarith, by linarith⟩
      have hy : p.2.1 - 1 / 2 ∈ Icc (-(1 / 4) : ℝ) (1 / 4) := ⟨by linarith, by linarith⟩
      set x := p.1 - 1 / 2
      set y := p.2.1 - 1 / 2
      set F := flatX 1 p
      have huc := mul_nonneg hu hc.1
      have t1 := mul_le_mul_of_nonneg_left hx.1 (mul_nonneg hu hu)
      have t2 := mul_le_mul_of_nonneg_left hx.2 (mul_nonneg hu hu)
      have t3 := mul_le_mul_of_nonneg_left hy.1 (mul_nonneg hu hu)
      have t4 := mul_le_mul_of_nonneg_left hy.2 (mul_nonneg hu hu)
      have t5 := mul_le_mul_of_nonneg_left hx.1 huc
      have t6 := mul_le_mul_of_nonneg_left hx.2 huc
      have t7 := mul_le_mul_of_nonneg_left hy.1 huc
      have t8 := mul_le_mul_of_nonneg_left hy.2 huc
      have t9 := mul_le_mul_of_nonneg_left hX1 huc
      have t10 := mul_le_mul_of_nonneg_left hX2 huc
      have t11 := mul_le_mul_of_nonneg_left hX1 (mul_nonneg hc.1 hc.1)
      have t12 := mul_le_mul_of_nonneg_left hX2 (mul_nonneg hc.1 hc.1)
      obtain ⟨d1, d2⟩ := untwist_den_bounds c
      refine h _ _ _ ?_ ?_ ⟨by linarith, by linarith⟩ fun hB hZ => ?_
      · rw [abs_div, abs_of_pos hD, div_lt_iff₀ hD, abs_lt]
        constructor <;> linarith
      · rw [abs_div, abs_of_pos hD, div_lt_iff₀ hD, abs_lt]
        constructor <;> linarith
      · exact straightened_ne_zero hp (by rw [h4, hk' h4, one_mul] at hZ; linarith) c
          ((div_eq_zero_iff.1 hB).resolve_right hD.ne')
    · obtain ⟨hX, hZ⟩ := hp.round_bounds hb
      have hr := radial_pos 1 hb p
      have hD1 : D = 1 / 2 := by rw [hDdef, h0]; norm_num
      rw [h0, hp.flatY_one, hD1]
      obtain ⟨hX1, hX2⟩ := abs_le.1 hX
      refine h _ _ _ ?_ ?_ hZ fun hB hZ0 => ?_
      · norm_num
      · rw [abs_lt]
        constructor <;> linarith
      · -- the circle is too large to reach the line
        have hF : flatX 1 p = 0 := (mul_eq_zero.1
          (show radial 1 (stage 3 t) p * flatX 1 p = 0 by linarith)).resolve_left hr.ne'
        have hZabs := eighth_le_abs_radial_height hp hb hF
        have h1 : |k * (radial 1 (stage 3 t) p * (p.2.2 - 5 / 8))| = (1 - a) / 16 := by
          rw [hZ0, abs_of_nonpos (by linarith [ha.2])]
          ring
        rw [abs_mul, abs_of_pos hk0] at h1
        nlinarith [mul_le_mul_of_nonneg_left hZabs hk0.le]
  exact fun A B Z => contracted_mem hk0 hk1 ha

/-- A course of the loop, untwisted and contracted, is at every time a system of one framed closed
curve. -/
theorem isLoopSystem_ringStage {γ : ℝ → ℝ × ℝ × ℝ} (hγ : IsCourse γ) {ε : ℝ}
    (hε : ε ∈ Ioc (0 : ℝ) 1) (t : ℝ) :
    IsLoopSystem (fun _ : Fin 1 => fun s => ringStage ε t (moved γ (t, s)))
      fun _ s => untwist (stage 0 t) (stage 4 t) (ringSize ε t) (movedFraming γ (t, s)) := by
  have h := hγ.isLoopSystem t
  refine ⟨fun r => ?_, fun r => (untwist _ _ _).contDiff.comp (h.framing_contDiff r),
    fun r => ⟨fun s => congrArg (ringStage ε t) ((h.periodic r).1 s),
      fun s => congrArg (untwist (stage 0 t) (stage 4 t) (ringSize ε t)) ((h.periodic r).2 s)⟩,
        fun r s hs => ?_,
    fun r r' s hs s' hs' e => h.injective r r' s hs s' hs' (injective_ringStage hε t e),
    fun r s _ => (ringStage_placeAt_mem hε (hγ.onLoop s) t).1⟩
  · exact contDiff_const.add ((untwist _ _ _).contDiff.comp
      ((h.strand_contDiff r).sub contDiff_const))
  · rw [deriv_ringStage_comp ε t ((h.strand_contDiff r).differentiable (by simp))]
    have hi := (h.independent r s hs).map'
      ((untwist (stage 0 t) (stage 4 t) (ringSize ε t) : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ) :
        (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ)
      (LinearMap.ker_eq_bot.2 (injective_untwist _ _ (ringSize_mem hε t).1.ne'))
    refine (linearIndependent_equiv' (Equiv.refl (Fin 2)) ?_).2 hi
    funext i
    fin_cases i <;> rfl

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The closure of a vertical strand is the figure of a course of the loop. -/
theorem exists_isCourse (V : C) : ∃ γ : ℝ → ℝ × ℝ × ℝ, IsCourse γ ∧
    (RibbonDiagramB.id (FreeMonoidalCategory.of (V, true)) :
      RibbonDiagramB C _ _).closure.figure =
      ((curveFigure γ (fun s => framing (γ s)) 1 V).1, ∅) := by
  obtain ⟨D, hD⟩ : ∃ D : Diagram (Boundary.empty : Boundary C) Boundary.empty,
      D.figure = (RibbonDiagramB.id (FreeMonoidalCategory.of (V, true)) :
        RibbonDiagramB C _ _).closure.figure := isDrawn_closure_id V
  have hnc := figure_closure_snd (T := (RibbonDiagramB.id (FreeMonoidalCategory.of (V, true)) :
    RibbonDiagramB C _ _)) (figure_id_snd _)
  obtain ⟨m, γ, ν, h, col, e⟩ := Diagram.exists_ofLoops_figure_eq D (hD ▸ hnc)
  rw [hD] at e
  have hsub : Subsingleton (Fin m) := subsingleton_ribbons_of_figure_eq_closure _ (figure_id_snd _)
    (horizontal_figure_id _) (Diagram.ofLoops h col) e
  obtain ⟨r⟩ : Nonempty (Fin m) :=
    nonempty_ribbons_of_figure_eq_closure _ (Diagram.ofLoops h col) e
  rw [Diagram.figure_ofLoops] at e
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, IsLoopElem (γ r s) ((1 * 1 : ℝ) • deriv (γ r) s)
      ((1 : ℝ) • ν r s + (0 : ℝ) • deriv (γ r) s) ∧ col r = V := fun s hs => by
    have hz : (γ r s, (1 * 1 : ℝ) • deriv (γ r) s, (1 : ℝ) • ν r s + (0 : ℝ) • deriv (γ r) s,
        col r) ∈ (⋃ r, (curveFigure (γ r) (ν r) 1 (col r)).1) :=
      mem_iUnion.2 ⟨r, s, hs, 1, one_pos, 1, one_pos, 0, rfl⟩
    have e' : (⋃ r, (curveFigure (γ r) (ν r) 1 (col r)).1) = _ := congrArg Prod.fst e
    rw [e'] at hz
    exact ⟨isLoopElem_of_mem hz, colours_figure_closure_id_subset V ⟨_, hz, rfl⟩⟩
  have hcol : col r = V := (hmem 0 (left_mem_Icc.2 zero_le_one)).2
  have hdir : ∀ s, IsDirection (γ r s) (deriv (γ r) s) := fun s => by
    have hs : Int.fract s ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩
    have e1 : γ r (Int.fract s) = γ r s := by
      simpa using (h.periodic r).1.sub_int_mul_eq (x := s) ⌊s⌋
    have e2 : deriv (γ r) (Int.fract s) = deriv (γ r) s := by
      simpa using (periodic_deriv (h.periodic r).1).sub_int_mul_eq (x := s) ⌊s⌋
    simpa [e1, e2] using (hmem _ hs).1.1
  refine ⟨γ r, ⟨h.strand_contDiff r, (h.periodic r).1, hdir,
    fun s hs s' hs' e => (h.injective r r s hs s' hs' e).2⟩, ?_⟩
  rw [← e]
  refine Prod.ext (Subset.antisymm (fun z hz => ?_) fun z hz => ?_) rfl
  · obtain ⟨r', hz⟩ := mem_iUnion.1 hz
    obtain rfl : r' = r := Subsingleton.elim _ _
    rw [hcol] at hz
    rwa [← curveFigure_congr_framing fun s hs => by
      obtain ⟨-, β, hβ, η, hn⟩ := (hmem s hs).1
      exact ⟨β, hβ, η, by simpa using hn⟩]
  · refine mem_iUnion.2 ⟨r, ?_⟩
    rw [hcol]
    rwa [curveFigure_congr_framing fun s hs => by
      obtain ⟨-, β, hβ, η, hn⟩ := (hmem s hs).1
      exact ⟨β, hβ, η, by simpa using hn⟩]

/-- The figure of the round annulus is that of one framed closed curve. -/
theorem figure_roundAnnulus (V : C) : (Diagram.roundAnnulus V true).figure =
    ((curveFigure roundStrand (fun _ => ((0 : ℝ), (0 : ℝ), (1 : ℝ))) 1 V).1, ∅) := by
  refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) (eq_empty_of_forall_notMem ?_)
  · rintro ⟨r, s, hs, a, ha, b, hb, e, rfl⟩
    exact ⟨s, hs, a, ha, b, hb, e, by simp [Diagram.roundAnnulus, annulusGraph, outward]⟩
  · rintro ⟨s, hs, a, ha, b, hb, e, rfl⟩
    exact ⟨(0 : Fin 1), s, hs, a, ha, b, hb, e,
      by simp [Diagram.roundAnnulus, annulusGraph, outward]⟩
  · rintro _ ⟨c, -⟩
    exact c.elim0

/-- **The closed strand becomes a meridian.** The closure of a vertical strand is deformed, inside
the open cube and off the line of the points `(u, 1 / 2, 9 / 16)`, to a round meridian of this
line of any size at most one. -/
theorem exists_isDeformationWithin_meridian {ε : ℝ} (hε : ε ∈ Ioc (0 : ℝ) 1) (V : C) :
    ∃ D₀ D₁ : Diagram (Boundary.empty : Boundary C) Boundary.empty,
      D₀.figure = (RibbonDiagramB.id (FreeMonoidalCategory.of (V, true)) :
        RibbonDiagramB C _ _).closure.figure ∧
      D₁.figure = (Diagram.roundAnnulus V true).figure.map (meridianPlace ∘ shrinkCube ε) ∧
      D₀.IsDeformationWithin {p | p ∈ openCube ∧ p.2 ≠ (1 / 2, 9 / 16)} D₁ := by
  obtain ⟨γ, hγ, hfig⟩ := exists_isCourse V
  let G : ℝ × ℝ → ℝ × ℝ × ℝ := fun z => ringStage ε z.1 (moved γ z)
  let N : ℝ × ℝ → ℝ × ℝ × ℝ := fun z =>
    untwist (stage 0 z.1) (stage 4 z.1) (ringSize ε z.1) (movedFraming γ z)
  have hu : ∀ {f : ℝ × ℝ → ℝ × ℝ × ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ fun z : ℝ × ℝ =>
      untwist (stage 0 z.1) (stage 4 z.1) (ringSize ε z.1) (f z) := fun {f} hf => by
    have h0 := (contDiff_stage 0).comp (contDiff_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))
    have h4 := (contDiff_stage 4).comp (contDiff_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))
    simp only [untwist_apply, ringSize]
    simp only [Function.comp_def] at h0 h4
    have hD : ∀ z : ℝ × ℝ, (1 - stage 0 z.1) ^ 2 + stage 0 z.1 ^ 2 / 2 ≠ 0 := fun z =>
      (untwist_den_pos _).ne'
    fun_prop (disch := assumption)
  have hG : ContDiff ℝ ∞ G :=
    (contDiff_const.prodMk (contDiff_const.prodMk (contDiff_const.sub
      (((contDiff_stage 4).comp contDiff_fst).div_const _)))).add (hu (hγ.contDiff_moved.sub
        (contDiff_const.prodMk (contDiff_const.prodMk
          (contDiff_const.sub (((contDiff_stage 4).comp contDiff_fst).div_const _))))))
  have hN : ContDiff ℝ ∞ N := hu hγ.contDiff_movedFraming
  have hsys : ∀ t, IsLoopSystem (fun _ : Fin 1 => fun s => G (t, s)) fun _ s => N (t, s) :=
    isLoopSystem_ringStage hγ hε
  refine ⟨Diagram.ofLoops (hsys 0) fun _ => V, Diagram.ofLoops (hsys 1) fun _ => V, ?_, ?_,
    fun _ => G, fun _ => N, fun c => c.elim0, fun _ => hG.contDiffOn, fun _ => hN.contDiffOn,
    fun c => c.elim0, fun t _ => ⟨Diagram.ofLoops (hsys t) fun _ => V, ?_, ?_⟩, ?_, ?_⟩
  · rw [Diagram.figure_ofLoops, hfig, iUnion_const]
    have e0 : ∀ p, ringStage ε 0 (placeAt 0 p) = p := fun p => by
      rw [placeAt_zero, ringStage, ringSize, stage_eq_zero (by norm_num),
        stage_eq_zero (by norm_num), untwist_apply]
      simp
    have e0' : ∀ v, untwist (stage 0 0) (stage 4 0) (ringSize ε 0) v = v := fun v => by
      rw [ringSize, stage_eq_zero (by norm_num), stage_eq_zero (by norm_num), untwist_apply]
      simp
    have e0'' : ∀ s, movedFraming γ (0, s) = framing (γ s) := fun s => by
      rw [movedFraming, stage_eq_zero (by norm_num), stage_eq_zero (by norm_num),
        stage_eq_zero (by norm_num), stage_eq_zero (by norm_num), newFraming_zero]
    simp only [G, N, moved, e0, e0', e0'']
  · rw [Diagram.figure_ofLoops, iUnion_const]
    set M : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := meridianPlace ∘ shrinkCube ε
    have hround := figure_roundAnnulus V
    have hM : Differentiable ℝ M := by
      unfold M meridianPlace shrinkCube
      fun_prop
    have e1 : ringSize ε 1 = ε / 2 ∧ stage 0 1 = 1 ∧ stage 4 1 = 1 := by
      rw [ringSize, stage_eq_one (by norm_num), stage_eq_one (by norm_num)]
      exact ⟨by ring, rfl, rfl⟩
    have hpoint : ∀ q : ℝ × ℝ × ℝ, q.2.2 = 1 / 2 → ringStage ε 1 q = M q := fun q hq => by
      simp only [ringStage, e1.1, e1.2.1, e1.2.2, untwist_apply, M, Function.comp_apply,
        meridianPlace, shrinkCube, Prod.sub_def, hq, mul_one, Real.cos_pi_div_two,
        Real.sin_pi_div_two]
      norm_num
      constructor <;> ring
    have hround' : ∀ s, (moved γ (1, s)).2.2 = 1 / 2 := fun s => by
      obtain ⟨x, -, hx⟩ := (hγ.onLoop s).exists_eq_roundStrand
      rw [moved, placeAt_one, hx]
      rfl
    have hMlin : ∀ p, fderiv ℝ M p (0, 0, 1) = ((-(ε / 2) : ℝ), (0 : ℝ), (0 : ℝ)) := fun p => by
      have hf : HasDerivAt (fun τ : ℝ => p + τ • ((0 : ℝ), (0 : ℝ), (1 : ℝ))) (0, 0, 1) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((0 : ℝ), (0 : ℝ), (1 : ℝ))).const_add p
      have h1 := (hM _).hasFDerivAt.comp_hasDerivAt 0 hf
      have h2 : HasDerivAt (fun τ : ℝ => M (p + τ • ((0 : ℝ), (0 : ℝ), (1 : ℝ))))
          ((-(ε / 2) : ℝ), (0 : ℝ), (0 : ℝ)) 0 := by
        simp only [M, Function.comp_apply, meridianPlace, shrinkCube, Prod.smul_mk, smul_eq_mul,
          mul_zero, mul_one, Prod.fst_add, Prod.snd_add, add_zero]
        refine HasDerivAt.prodMk ?_ ((hasDerivAt_const _ _).prodMk (hasDerivAt_const _ _))
        convert ((((((hasDerivAt_id (0 : ℝ)).const_add p.2.2).sub_const (1 / 2)).const_mul ε
          ).const_add (1 / 2)).sub_const (1 / 2)).div_const 2 |>.const_sub (1 / 2) using 1
        · rfl
        · simp
      simpa using h1.unique h2
    refine Prod.ext ?_ (by simp [hround, Figure.map])
    rw [hround]
    change (curveFigure (fun s => G (1, s)) (fun s => N (1, s)) 1 V).1 =
      (Figure.map M (curveFigure roundStrand (fun _ => ((0 : ℝ), (0 : ℝ), (1 : ℝ))) 1 V)).1
    have hmd : Differentiable ℝ fun s => moved γ (1, s) :=
      ((hγ.isLoopSystem 1).strand_contDiff 0).differentiable (by simp)
    have hN1 : ∀ s, N (1, s) = fderiv ℝ M (moved γ (1, s)) ((2 : ℝ) • (0, 0, 1)) := fun s => by
      simp only [N, map_smul, hMlin, movedFraming_one, e1.1, e1.2.1, e1.2.2, untwist_apply,
        mul_one, Real.cos_pi_div_two, Real.sin_pi_div_two]
      simp
      ring
    rw [show (fun s => G (1, s)) = M ∘ fun s => moved γ (1, s) from
        funext fun s => hpoint _ (hround' s), funext hN1, curveFigure,
      ← curveFigureOn_map hM hmd (Icc 0 1) (fun _ => (2 : ℝ) • ((0 : ℝ), (0 : ℝ), (1 : ℝ))) 1 V]
    refine congrArg (fun F => (Figure.map M F).1) (Prod.ext ?_ rfl)
    refine Eq.trans ?_ (hγ.curveFigure_moved_one V)
    rw [← curveFigure, curveFigure_congr_framing (ν := fun s => movedFraming γ (1, s)) fun s _ =>
      ⟨(2 : ℝ), two_pos, 0, by rw [movedFraming_one, zero_smul, add_zero]⟩]
  · rintro p (hp | hp)
    · obtain ⟨r, s, hs, rfl⟩ := mem_iUnion.1 hp
      exact ringStage_placeAt_mem hε (hγ.onLoop s) t
    · obtain ⟨c, -⟩ := mem_iUnion.1 hp
      exact c.elim0
  all_goals exact congrArg (Shape.mk _ _ _ _) (funext fun c => c.elim0)

end LatticeConjectures.Skein
