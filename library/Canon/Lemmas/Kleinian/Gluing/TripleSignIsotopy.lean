/-
Deformations of three half-turns keep the orientation of the three planes.
-/
import Canon.Lemmas.Hyperbolic.Reflection.LinearCoordinates
import Canon.Lemmas.Hyperbolic.Reflection.TileBoundary
import Canon.Lemmas.Kleinian.Gluing.HalfTurnDisc
import Canon.Lemmas.Manifold3.Pattern.Piece

/-!
# The orientation of three planes under a deformation

Three orthogonal planes `u, v, w` meet at a point `T` of the hyperboloid, and the products of two
of their reflections are half-turns about the axes through `T`.  The axis of `u v` ends at
`T ∓ w`; with the ends `T - u`, `T - v` of the two other axes these four null directions span a
determinant whose sign is the orientation of the planes.  Half-turns conjugate to Möbius
transformations keep four such points off a common circle, so the sign is constant along a
deformation.

## Main results

* `Kleinian.Gluing.tripleSign_eq_of_isotopy`: deformations keep the orientation of three
  orthogonal planes.
-/

noncomputable section

open Complex Function Hyperbolic Hyperbolic.UpperHalfSpace Set Topology
open scoped MatrixGroups OnePoint
open Kleinian.Deformation

namespace Kleinian.Gluing

/-- The null vector of a point of the sphere with time coordinate one. -/
private def unitNull (x : OnePoint ℂ) : Fin 4 → ℝ := (nullLift x 0)⁻¹ • nullLift x

private theorem of_row (E : Fin 4 → Fin 4 → ℝ) (i : Fin 4) : Matrix.of E i = E i := rfl

/-- The determinant of the null vectors of four points of the sphere. -/
private def quadDet (x : Fin 4 → OnePoint ℂ) : ℝ := (Matrix.of fun i => unitNull (x i)).det

private theorem unitNull_nullPoint {y : Fin 4 → ℝ} (hy : lorentz y y = 0) (h0 : 0 < y 0) :
    unitNull (nullPoint y) = (y 0)⁻¹ • y := by
  obtain ⟨c, hc, h⟩ := exists_smul_nullLift hy h0
  rw [unitNull]
  have hL := nullLift_zero_pos (nullPoint y)
  generalize nullLift (nullPoint y) = L at h hL ⊢
  subst h
  rw [Pi.smul_apply, smul_eq_mul, smul_smul]
  congr 1
  field_simp

private theorem sphereMap_nullPoint (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) {y : Fin 4 → ℝ}
    (hy : lorentz y y = 0) (h0 : 0 < y 0) :
    sphereMap g (nullPoint y) = nullPoint (lorentzMap g y) := by
  obtain ⟨c, hc, h⟩ := exists_smul_nullLift hy h0
  conv_rhs => rw [h, map_smul, nullPoint_smul hc.ne', nullPoint_lorentzMap]

private theorem exists_lorentzMap_unitNull (g : UpperHalfSpace ≃ᵢ UpperHalfSpace)
    (x : OnePoint ℂ) :
    ∃ k : ℝ, k ≠ 0 ∧ lorentzMap g (unitNull x) = k • unitNull (sphereMap g x) := by
  obtain ⟨c, hc, h⟩ := exists_nullLift_sphereMap g x
  have hx := (nullLift_zero_pos x).ne'
  have hy := (nullLift_zero_pos (sphereMap g x)).ne'
  refine ⟨(nullLift x 0)⁻¹ * c * nullLift (sphereMap g x) 0,
    mul_ne_zero (mul_ne_zero (inv_ne_zero hx) hc.ne') hy, ?_⟩
  rw [unitNull, unitNull, map_smul, h, smul_smul, smul_smul]
  congr 1
  field_simp

private theorem continuous_unitNull : Continuous unitNull := by
  let S : SL(2, ℂ) := ⟨!![0, 1; -1, 0], by simp [Matrix.det_fin_two_of]⟩
  refine continuous_iff_continuousAt.2 fun x => ?_
  induction x using OnePoint.rec with
  | coe z =>
    rw [OnePoint.continuousAt_coe]
    exact (Continuous.smul (((continuous_apply 0).comp continuous_nullLift_coe).inv₀
      fun w => (nullLift_zero_pos _).ne') continuous_nullLift_coe).continuousAt
  | infty =>
    have hS : moebiusHomeomorph S ((0 : ℂ) : OnePoint ℂ) = ∞ := by
      rw [moebiusHomeomorph_apply, moebiusAtInfinity_coe, if_pos (by simp [S])]
    rw [← hS, ← (moebiusHomeomorph S).comp_continuousAt_iff', OnePoint.continuousAt_coe]
    set L := lorentzMap (moebius S)
    have hL : Continuous fun z : ℂ => L (nullLift (z : OnePoint ℂ)) :=
      (LinearMap.continuous_of_finiteDimensional
        (L : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ))).comp continuous_nullLift_coe
    have h0 : ∀ z : ℂ, L (nullLift (z : OnePoint ℂ)) 0 ≠ 0 := fun z =>
      (lorentzMap_nullLift_zero_pos _ _).ne'
    refine ((((continuous_apply 0).comp hL).inv₀ h0).smul hL).continuousAt.congr
      (Filter.Eventually.of_forall fun z => ?_)
    show _ = unitNull (moebiusHomeomorph S z)
    rw [moebiusHomeomorph_apply, ← sphereMap_moebius, ← nullPoint_lorentzMap, unitNull_nullPoint
      (lorentz_lorentzMap_nullLift _ _) (lorentzMap_nullLift_zero_pos _ _)]
    rfl

private theorem quadDet_ne_zero_of_map (g : UpperHalfSpace ≃ᵢ UpperHalfSpace)
    {x : Fin 4 → OnePoint ℂ} (h : quadDet (fun i => sphereMap g (x i)) ≠ 0) : quadDet x ≠ 0 := by
  intro h0
  obtain ⟨c, hc, e⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
  choose k hk hL using fun i => exists_lorentzMap_unitNull g (x i)
  refine h (Matrix.exists_vecMul_eq_zero_iff.1 ⟨fun i => c i * k i, fun e' => hc (funext fun i =>
    (mul_eq_zero.1 (congrFun e' i)).resolve_right (hk i)), ?_⟩)
  rw [Matrix.vecMul_eq_sum] at e ⊢
  have := congrArg (lorentzMap g) e
  simpa [map_sum, map_smul, Matrix.row, of_row, hL, smul_smul] using this

/-- Four points in the position of the ends of the axes of three half-turns are not on a
circle. -/
private theorem quadDet_ne_zero {A B : SL(2, ℂ)} {p p' q r : OnePoint ℂ} (hpp' : p ≠ p')
    (hAp : moebiusAtInfinity A p = p) (hAp' : moebiusAtInfinity A p' = p')
    (hBp : moebiusAtInfinity B p = p') (hBp' : moebiusAtInfinity B p' = p)
    (hBq : moebiusAtInfinity B q = q) (hAq : moebiusAtInfinity A q ≠ q)
    (hAAq : moebiusAtInfinity A (moebiusAtInfinity A q) = q)
    (hABr : moebiusAtInfinity A (moebiusAtInfinity B r) = r) :
    quadDet ![p, p', q, r] ≠ 0 := by
  obtain ⟨N, hp, hq, hp'⟩ := exists_moebiusAtInfinity_three (p := p) (q := q) (r := p')
    (fun e => hAq (e ▸ hAp)) hpp' (fun e => hAq (e ▸ hAp'))
  refine quadDet_ne_zero_of_map (moebius N) ?_
  have conj : ∀ (M : SL(2, ℂ)) (x : OnePoint ℂ),
      moebiusAtInfinity (N * M * N⁻¹) (moebiusAtInfinity N x) =
        moebiusAtInfinity N (moebiusAtInfinity M x) := fun M x => by
    simp only [moebiusAtInfinity_mul, moebiusAtInfinity_inv_apply]
  set A' := N * A * N⁻¹
  set B' := N * B * N⁻¹
  have hA : ∀ z : ℂ, moebiusAtInfinity A' (z : OnePoint ℂ) = ((-z : ℂ) : OnePoint ℂ) := by
    refine moebiusAtInfinity_eq_neg ?_ ?_ ?_ ?_
    · rw [← hp, conj, hAp]
    · rw [← hp', conj, hAp']
    · rw [← hq, conj, conj, hAAq]
    · rw [← hq, conj]
      exact fun e => hAq ((moebiusHomeomorph N).injective e)
  have hAi : moebiusAtInfinity A' ∞ = ∞ := by rw [← hp', conj, hAp']
  have B0 : moebiusAtInfinity B' ((0 : ℂ) : OnePoint ℂ) = ∞ := by rw [← hp, conj, hBp, hp']
  have Bi : moebiusAtInfinity B' ∞ = ((0 : ℂ) : OnePoint ℂ) := by rw [← hp', conj, hBp', hp]
  have B1 : moebiusAtInfinity B' ((1 : ℂ) : OnePoint ℂ) = ((1 : ℂ) : OnePoint ℂ) := by
    rw [← hq, conj, hBq]
  have b11 : B' 1 1 = 0 := by
    by_contra h
    rw [moebiusAtInfinity_coe_of_ne (by simpa using h)] at B0
    exact OnePoint.coe_ne_infty _ B0
  have b10 : B' 1 0 ≠ 0 := fun h => by
    have := det_entries B'
    simp [h, b11] at this
  have b00 : B' 0 0 = 0 := by
    rw [moebiusAtInfinity_infty, if_neg b10, OnePoint.coe_eq_coe, div_eq_zero_iff] at Bi
    exact Bi.resolve_right b10
  have b01 : B' 0 1 = B' 1 0 := by
    rw [moebiusAtInfinity_coe_of_ne (by simpa [b11] using b10), OnePoint.coe_eq_coe] at B1
    simp only [moebiusMap, b00, b11, zero_add, add_zero, mul_one] at B1
    exact (div_eq_one_iff_eq b10).1 B1
  obtain ⟨z, hz, hr⟩ : ∃ z : ℂ, (z = I ∨ z = -I) ∧ moebiusAtInfinity N r = (z : OnePoint ℂ) := by
    have hR : moebiusAtInfinity A' (moebiusAtInfinity B' (moebiusAtInfinity N r)) =
        moebiusAtInfinity N r := by rw [conj, conj, hABr]
    induction h : moebiusAtInfinity N r using OnePoint.rec with
    | infty =>
      rw [h, Bi, hA, neg_zero] at hR
      exact absurd hR (OnePoint.coe_ne_infty _)
    | coe z =>
      rcases eq_or_ne z 0 with rfl | hz
      · rw [h, B0, hAi] at hR
        exact absurd hR (OnePoint.infty_ne_coe _)
      · rw [h, moebiusAtInfinity_coe_of_ne (by simp [b11, b10, hz]), hA, OnePoint.coe_eq_coe] at hR
        simp only [moebiusMap, b00, b01, b11, zero_mul, zero_add, add_zero] at hR
        field_simp at hR
        refine ⟨z, mul_self_eq_mul_self_iff.1 ?_, rfl⟩
        linear_combination -hR - I_sq
  have e : (fun i => sphereMap (moebius N) (![p, p', q, r] i)) =
      ![((0 : ℂ) : OnePoint ℂ), ∞, ((1 : ℂ) : OnePoint ℂ), (z : OnePoint ℂ)] := by
    funext i
    fin_cases i <;> simp [sphereMap_moebius, hp, hp', hq, hr]
  rw [e]
  rcases hz with rfl | rfl <;>
    simp [quadDet, unitNull, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove,
      normSq_apply] <;> norm_num

section Frame

variable {u v w : Wall} {T : Fin 4 → ℝ}

/-- The unit future vector orthogonal to three orthogonal planes. -/
private structure IsFrame (u v w : Wall) (T : Fin 4 → ℝ) : Prop where
  self : lorentz T T = -1
  pos : 0 < T 0
  uv : lorentz u.normalVector v.normalVector = 0
  vw : lorentz v.normalVector w.normalVector = 0
  wu : lorentz w.normalVector u.normalVector = 0
  tu : lorentz u.normalVector T = 0
  tv : lorentz v.normalVector T = 0
  tw : lorentz w.normalVector T = 0

private theorem lorentz_comm (x y : Fin 4 → ℝ) : lorentz x y = lorentz y x := by
  simp only [lorentz_apply]
  ring

private theorem IsFrame.rotate (h : IsFrame u v w T) : IsFrame v w u T :=
  ⟨h.self, h.pos, h.vw, h.wu, h.uv, h.tv, h.tw, h.tu⟩

private theorem det_ne_zero_of_orthogonal {E : Fin 4 → Fin 4 → ℝ}
    (hE : ∀ i j, i ≠ j → lorentz (E i) (E j) = 0) (hself : ∀ i, lorentz (E i) (E i) ≠ 0) :
    (Matrix.of E).det ≠ 0 := by
  intro h0
  obtain ⟨c, hc, e⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
  refine hc (funext fun j => ?_)
  have := congrArg (fun x => lorentz x (E j)) e
  rw [Matrix.vecMul_eq_sum, map_sum, LinearMap.sum_apply, Finset.sum_eq_single j
    (fun i _ hi => by simp [of_row, hE i j hi]) (by simp)] at this
  simpa [of_row, hself j] using this

/-- The orthonormal basis of a frame, with the third plane second. -/
private def basisMatrix (u v w : Wall) (T : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![T, w.normalVector, u.normalVector, v.normalVector]

private theorem IsFrame.det_ne_zero (h : IsFrame u v w T) : (basisMatrix u v w T).det ≠ 0 := by
  unfold basisMatrix
  refine det_ne_zero_of_orthogonal (fun i j hij => ?_) fun i => ?_
  · fin_cases i <;> fin_cases j <;>
      first | exact absurd rfl hij | simp [h.uv, h.vw, h.wu, h.tu, h.tv, h.tw,
        lorentz_comm T, lorentz_comm v.normalVector u.normalVector,
        lorentz_comm w.normalVector v.normalVector, lorentz_comm u.normalVector w.normalVector]
  · fin_cases i <;> simp [h.self, Wall.lorentz_normalVector_self]

private theorem IsFrame.expand (h : IsFrame u v w T) (x : Fin 4 → ℝ) :
    x = (-lorentz T x) • T + lorentz w.normalVector x • w.normalVector +
      lorentz u.normalVector x • u.normalVector + lorentz v.normalVector x • v.normalVector := by
  set d := x - ((-lorentz T x) • T + lorentz w.normalVector x • w.normalVector +
      lorentz u.normalVector x • u.normalVector + lorentz v.normalVector x • v.normalVector) with hd
  have hE : ∀ i, lorentz (basisMatrix u v w T i) d = 0 := fun i => by
    have := h.self
    fin_cases i <;>
      simp [basisMatrix, of_row, hd, map_add, map_sub, map_neg, map_smul, h.self, h.uv, h.vw, h.wu,
        h.tu, h.tv, h.tw, lorentz_comm T, lorentz_comm v.normalVector u.normalVector,
        lorentz_comm w.normalVector v.normalVector, lorentz_comm u.normalVector w.normalVector,
        Wall.lorentz_normalVector_self]
  have h0 : ![-(d 0), d 1, d 2, d 3] = 0 := Matrix.eq_zero_of_mulVec_eq_zero h.det_ne_zero
    (funext fun i => by
      rw [Pi.zero_apply, ← hE i, lorentz_apply]
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, add_assoc])
  have h00 := congrFun h0 0
  have h01 := congrFun h0 1
  have h02 := congrFun h0 2
  have h03 := congrFun h0 3
  refine sub_eq_zero.1 (funext fun i => ?_)
  show d i = 0
  clear_value d
  fin_cases i
  exacts [neg_eq_zero.1 h00, h01, h02, h03]

/-- The orthogonal unit vector of three orthogonal planes exists. -/
private theorem exists_isFrame (huv : u.inner v = 0) (hvw : v.inner w = 0) (hwu : w.inner u = 0) :
    ∃ T, IsFrame u v w T := by
  rw [Wall.inner_eq_lorentz] at huv hvw hwu
  obtain ⟨x, hx0, hu, hv, hw⟩ : ∃ x : Fin 4 → ℝ, x ≠ 0 ∧ lorentz u.normalVector x = 0 ∧
      lorentz v.normalVector x = 0 ∧ lorentz w.normalVector x = 0 := by
    have hker : LinearMap.ker ((lorentz u.normalVector).prod
        ((lorentz v.normalVector).prod (lorentz w.normalVector))) ≠ ⊥ :=
      LinearMap.ker_ne_bot_of_finrank_lt (by simp)
    obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1 hker
    simp only [LinearMap.mem_ker, LinearMap.prod_apply, Function.prod, Prod.mk_eq_zero] at hx
    exact ⟨x, hx0, hx.1, hx.2.1, hx.2.2⟩
  have hneg : lorentz x x < 0 := by
    by_contra hn
    set E := ![u.normalVector, v.normalVector, w.normalVector, x]
    have hdiag : ∀ c : Fin 4 → ℝ, lorentz (Matrix.vecMul c (Matrix.of E))
        (Matrix.vecMul c (Matrix.of E)) = c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2 + c 3 ^ 2 * lorentz x x :=
      fun c => by
        simp [Matrix.vecMul_eq_sum, Fin.sum_univ_four, E, of_row, map_add, map_smul, huv, hvw,
          hwu, hu, hv, hw, lorentz_comm x, lorentz_comm v.normalVector u.normalVector,
          lorentz_comm w.normalVector v.normalVector, lorentz_comm u.normalVector w.normalVector,
          Wall.lorentz_normalVector_self]
        ring
    have hdet : (Matrix.of E).det ≠ 0 := fun h0 => by
      obtain ⟨c, hc, e⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
      have := hdiag c
      rw [e] at this
      simp only [map_zero] at this
      have h3 : 0 ≤ c 3 ^ 2 * lorentz x x := mul_nonneg (sq_nonneg _) (not_lt.1 hn)
      have e0 : c 0 = 0 := by nlinarith [sq_nonneg (c 1), sq_nonneg (c 2)]
      have e1 : c 1 = 0 := by nlinarith [sq_nonneg (c 0), sq_nonneg (c 2)]
      have e2 : c 2 = 0 := by nlinarith [sq_nonneg (c 0), sq_nonneg (c 1)]
      rw [Matrix.vecMul_eq_sum] at e
      simp [Fin.sum_univ_four, E, of_row, e0, e1, e2] at e
      refine hc (funext fun i => ?_)
      fin_cases i <;> simp [e0, e1, e2, e.resolve_right hx0]
    have hu' : IsUnit (Matrix.of E) := (Matrix.isUnit_iff_isUnit_det _).2
      (isUnit_iff_ne_zero.2 hdet)
    obtain ⟨c, hc⟩ := Matrix.vecMul_surjective_iff_isUnit.2 hu' ![1, 0, 0, 0]
    have := hdiag c
    rw [show Matrix.vecMul c (Matrix.of E) = ![1, 0, 0, 0] from hc] at this
    have h3 : 0 ≤ c 3 ^ 2 * lorentz x x := mul_nonneg (sq_nonneg _) (not_lt.1 hn)
    simp [lorentz_apply] at this
    nlinarith [sq_nonneg (c 0), sq_nonneg (c 1), sq_nonneg (c 2), lorentz_apply x x]
  have hx00 : x 0 ≠ 0 := fun e => by
    rw [lorentz_apply, e] at hneg
    nlinarith [sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]
  have key : ∀ k : ℝ, k ^ 2 * -lorentz x x = 1 → 0 < k * x 0 → IsFrame u v w (k • x) :=
    fun k hk hpos => ⟨by simp [map_smul]; linarith, by simpa using hpos, huv, hvw, hwu,
      by simp [hu], by simp [hv], by simp [hw]⟩
  have hs : 0 < √(-lorentz x x) := Real.sqrt_pos.2 (by linarith)
  rcases lt_or_gt_of_ne hx00 with h | h
  · refine ⟨_, key (-(√(-lorentz x x))⁻¹) ?_ (by nlinarith [inv_pos.2 hs])⟩
    rw [neg_sq, inv_pow, Real.sq_sqrt (by linarith), inv_mul_cancel₀ (by linarith)]
  · refine ⟨_, key (√(-lorentz x x))⁻¹ ?_ (by positivity)⟩
    rw [inv_pow, Real.sq_sqrt (by linarith), inv_mul_cancel₀ (by linarith)]

private theorem lorentzMap_refl (u : Wall) (x : Fin 4 → ℝ) :
    lorentzMap u.refl x = x - (2 * lorentz u.normalVector x) • u.normalVector := by
  refine lorentzMap_eq_of_forall (T := LinearMap.id -
    (lorentz u.normalVector).smulRight ((2 : ℝ) • u.normalVector)) (fun p => ?_) x |>.trans ?_
  · have hco : ∀ q : UpperHalfSpace, toHyperboloid q = ![(Wall.coordN q + Wall.coordD q) / 2,
        (Wall.coordW q).re, (Wall.coordW q).im, (Wall.coordN q - Wall.coordD q) / 2] := fun q => by
      funext i
      fin_cases i <;> simp [toHyperboloid, Wall.coordN, Wall.coordW, Wall.coordD]
      all_goals field_simp
      all_goals ring
    have hv := u.value_eq_lorentz p
    simp only [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smulRight_apply, smul_smul]
    rw [show lorentz u.normalVector (toHyperboloid p) * 2 = u.value p by rw [hv]; ring, hco, hco,
      Wall.coordN_refl, Wall.coordW_refl, Wall.coordD_refl]
    funext i
    fin_cases i <;> simp [Wall.normalVector] <;> ring
  · simp [smul_smul, mul_comm]

private theorem lorentzMap_refl_mul (huv : lorentz u.normalVector v.normalVector = 0)
    (x : Fin 4 → ℝ) :
    lorentzMap (u.refl * v.refl) x = x - (2 * lorentz v.normalVector x) • v.normalVector -
      (2 * lorentz u.normalVector x) • u.normalVector := by
  rw [lorentzMap_mul, lorentzMap_refl, lorentzMap_refl, map_sub, map_smul, smul_eq_mul, huv,
    mul_zero, sub_zero]

private theorem IsFrame.null (h : IsFrame u v w T) {s : ℝ} (hs : s ^ 2 = 1) :
    lorentz (T + s • w.normalVector) (T + s • w.normalVector) = 0 ∧
      0 < (T + s • w.normalVector) 0 := by
  have h1 : lorentz (T + s • w.normalVector) (T + s • w.normalVector) = 0 := by
    simp [map_add, map_smul, h.self, h.tw, lorentz_comm T, Wall.lorentz_normalVector_self]
    linarith
  refine ⟨h1, ?_⟩
  obtain ⟨o, ho⟩ := exists_toHyperboloid_eq h.self h.pos
  have h2 : lorentz (T + s • w.normalVector) (toHyperboloid o) = -1 := by
    simp [ho, map_add, map_smul, h.self, h.tw]
  set y := T + s • w.normalVector
  rcases lt_trichotomy 0 (y 0) with h0 | h0 | h0
  · exact h0
  · rw [lorentz_apply, ← h0] at h1 h2
    rw [show y 1 = 0 by nlinarith [sq_nonneg (y 2), sq_nonneg (y 3)],
      show y 2 = 0 by nlinarith [sq_nonneg (y 1), sq_nonneg (y 3)],
      show y 3 = 0 by nlinarith [sq_nonneg (y 1), sq_nonneg (y 2)]] at h2
    norm_num at h2
  · have := lorentz_toHyperboloid_neg (x := o) (u := -y) (by simpa using h1) (by simpa using h0)
    simp only [map_neg, lorentz_comm (toHyperboloid o), LinearMap.neg_apply, h2] at this
    linarith

/-- The end `T + s w` of the axis of the half-turn `u v`. -/
private def axisEnd (T : Fin 4 → ℝ) (w : Wall) (s : ℝ) : OnePoint ℂ :=
  nullPoint (T + s • w.normalVector)

private theorem IsFrame.idealValue_axisEnd (h : IsFrame u v w T) {s : ℝ} (hs : s ^ 2 = 1) :
    ∃ c > 0, u.idealValue (axisEnd T w s) = 0 ∧ v.idealValue (axisEnd T w s) = 0 ∧
      w.idealValue (axisEnd T w s) = c * s := by
  obtain ⟨c, hc, e⟩ := exists_smul_nullLift (h.null hs).1 (h.null hs).2
  refine ⟨2 / c, by positivity, ?_⟩
  have he : nullLift (axisEnd T w s) = c⁻¹ • (T + s • w.normalVector) := by
    rw [axisEnd]
    nth_rw 2 [e]
    rw [smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
  simp [Wall.idealValue_eq_lorentz, he, map_add, map_smul, h.tu, h.tv, h.tw, h.vw,
    lorentz_comm u.normalVector w.normalVector, h.wu, Wall.lorentz_normalVector_self]
  field_simp

private theorem IsFrame.apply_axisEnd (h : IsFrame u v w T) {s : ℝ} (hs : s ^ 2 = 1) :
    sphereMap (u.refl * v.refl) (axisEnd T w s) = axisEnd T w s ∧
      sphereMap (v.refl * w.refl) (axisEnd T w s) = axisEnd T w (-s) ∧
      sphereMap (w.refl * u.refl) (axisEnd T w s) = axisEnd T w (-s) := by
  obtain ⟨h1, h2⟩ := h.null hs
  simp only [axisEnd, sphereMap_nullPoint _ h1 h2, lorentzMap_refl_mul h.uv,
    lorentzMap_refl_mul h.vw, lorentzMap_refl_mul h.wu]
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [map_add, map_smul, h.tu, h.tv, h.tw, h.vw, h.wu,
      lorentz_comm u.normalVector w.normalVector, Wall.lorentz_normalVector_self] <;>
    · congr 1
      module

private theorem IsFrame.eq_axisEnd (h : IsFrame u v w T) {x : OnePoint ℂ}
    (hx : sphereMap (u.refl * v.refl) x = x) (hcap : x ∈ w.cap) : x = axisEnd T w (-1) := by
  obtain ⟨c, hc, e⟩ := exists_nullLift_sphereMap (u.refl * v.refl) x
  rw [hx, lorentzMap_refl_mul h.uv] at e
  have hu : lorentz u.normalVector (nullLift x) = 0 := by
    have := congrArg (lorentz u.normalVector) e
    simp [map_sub, map_smul, h.uv, Wall.lorentz_normalVector_self] at this
    nlinarith
  have hv : lorentz v.normalVector (nullLift x) = 0 := by
    have := congrArg (lorentz v.normalVector) e
    simp [map_sub, map_smul, hu, Wall.lorentz_normalVector_self] at this
    nlinarith
  set α := -lorentz T (nullLift x)
  set β := lorentz w.normalVector (nullLift x)
  have hex : nullLift x = α • T + β • w.normalVector := by
    conv_lhs => rw [h.expand (nullLift x), hu, hv, zero_smul, zero_smul, add_zero, add_zero]
  have hβ : β < 0 := by
    have : w.idealValue x < 0 := hcap
    rw [Wall.idealValue_eq_lorentz] at this
    linarith
  have hnull := lorentz_nullLift_self x
  rw [hex] at hnull
  simp [map_add, map_smul, h.self, h.tw, lorentz_comm T, Wall.lorentz_normalVector_self] at hnull
  have hαβ : α = -β := by
    rcases mul_self_eq_mul_self_iff.1 (show α * α = β * β by linarith) with h' | h'
    · have h0 := congrFun hex 0
      simp at h0
      have hy := (h.null (s := 1) (by norm_num)).2
      simp at hy
      rw [h'] at h0
      nlinarith [nullLift_zero_pos x, mul_neg_of_neg_of_pos hβ hy]
    · exact h'
  rw [← nullPoint_nullLift x, hex, hαβ, axisEnd,
    show (-β) • T + β • w.normalVector = (-β) • (T + (-1 : ℝ) • w.normalVector) by module,
    nullPoint_smul (neg_ne_zero.2 hβ.ne)]

/-- The orientation is the sign of the determinant of the ends of the axes. -/
private theorem IsFrame.tripleSign_eq (h : IsFrame u v w T) :
    Manifold3.Pattern.tripleSign u v w = SignType.sign
      (quadDet ![axisEnd T w (-1), axisEnd T w 1, axisEnd T u (-1), axisEnd T v (-1)]) := by
  set e : Fin 4 → ℝ := ![-1, 0, 0, 0]
  set E := basisMatrix u v w T
  have hcoef : (!![u.a, u.b.re, u.b.im, u.d; v.a, v.b.re, v.b.im, v.d;
      w.a, w.b.re, w.b.im, w.d; 1, 0, 0, 1] : Matrix (Fin 4) (Fin 4) ℝ) =
      (!![0, 0, 1, 0; 0, 0, 0, 1; 0, 1, 0, 0; -lorentz T e, lorentz w.normalVector e,
        lorentz u.normalVector e, lorentz v.normalVector e] * E) *
      !![-1, 0, 0, -1; 0, 1, 0, 0; 0, 0, 1, 0; 1, 0, 0, -1] := by
    rw [show !![0, 0, 1, 0; 0, 0, 0, 1; 0, 1, 0, 0; -lorentz T e, lorentz w.normalVector e,
        lorentz u.normalVector e, lorentz v.normalVector e] * E =
        Matrix.of ![u.normalVector, v.normalVector, w.normalVector, e] from ?_]
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_four, e, Wall.normalVector] <;> ring
    · ext i j
      have := congrFun (h.expand e) j
      fin_cases i <;> simp [Matrix.mul_apply, Fin.sum_univ_four, E, basisMatrix] at this ⊢
      linarith
  set Y : Fin 4 → Fin 4 → ℝ := ![T + (-1 : ℝ) • w.normalVector, T + (1 : ℝ) • w.normalVector,
    T + (-1 : ℝ) • u.normalVector, T + (-1 : ℝ) • v.normalVector]
  have hY : ∀ i, lorentz (Y i) (Y i) = 0 ∧ 0 < Y i 0 := by
    intro i
    fin_cases i
    exacts [h.null (by norm_num), h.null (by norm_num), h.rotate.null (by norm_num),
      h.rotate.rotate.null (by norm_num)]
  have hquad : quadDet ![axisEnd T w (-1), axisEnd T w 1, axisEnd T u (-1), axisEnd T v (-1)] =
      (∏ i, (Y i 0)⁻¹) * (Matrix.of Y).det := by
    rw [quadDet, ← Matrix.det_mul_column]
    congr 1
    ext i j
    rw [Matrix.of_apply, show ![axisEnd T w (-1), axisEnd T w 1, axisEnd T u (-1),
      axisEnd T v (-1)] i = nullPoint (Y i) by fin_cases i <;> rfl,
      unitNull_nullPoint (hY i).1 (hY i).2]
    rfl
  have hYE : Matrix.of Y = !![1, -1, 0, 0; 1, 1, 0, 0; 1, 0, -1, 0; 1, 0, 0, -1] * E := by
    ext i j
    fin_cases i <;> simp [Y, Matrix.mul_apply, Fin.sum_univ_four, E, basisMatrix]
  rw [Manifold3.Pattern.tripleSign, hcoef, hquad, hYE, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_mul]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove, e, lorentz_apply, E]
  norm_num
  have hp : 0 < ∏ i, Y i 0 := Finset.prod_pos fun i _ => (hY i).2
  simp [sign_mul, sign_pos h.pos, sign_pos (inv_pos.2 hp)]

end Frame

/-- **Deformations keep the orientation of triangles.**  If homeomorphisms starting at the
identity conjugate the half-turns of three orthogonal planes into Möbius transformations and
carry them to those of three other orthogonal planes, each fixed point going to the corresponding
one, the orientations of the two triples agree. -/
theorem tripleSign_eq_of_isotopy {u v w u' v' w' : Wall}
    (huv : u.inner v = 0) (hvw : v.inner w = 0) (hwu : w.inner u = 0)
    (huv' : u'.inner v' = 0) (hvw' : v'.inner w' = 0) (hwu' : w'.inner u' = 0)
    (ψ : ℝ → (OnePoint ℂ ≃ₜ OnePoint ℂ)) (hψ : ∀ x, Continuous fun t => ψ t x)
    (hψ0 : ∀ x, ψ 0 x = x)
    (hA : ∀ t ∈ Icc (0 : ℝ) 1, ∃ A : SL(2, ℂ), ∀ x,
      ψ t (sphereMap (u.refl * v.refl) x) = moebiusAtInfinity A (ψ t x))
    (hB : ∀ t ∈ Icc (0 : ℝ) 1, ∃ B : SL(2, ℂ), ∀ x,
      ψ t (sphereMap (v.refl * w.refl) x) = moebiusAtInfinity B (ψ t x))
    (hA' : ∀ x, ψ 1 (sphereMap (u.refl * v.refl) x) = sphereMap (u'.refl * v'.refl) (ψ 1 x))
    (hB' : ∀ x, ψ 1 (sphereMap (v.refl * w.refl) x) = sphereMap (v'.refl * w'.refl) (ψ 1 x))
    (hw : ∀ p, sphereMap (u.refl * v.refl) p = p → p ∈ w.cap → ψ 1 p ∈ w'.cap)
    (hu : ∀ p, sphereMap (v.refl * w.refl) p = p → p ∈ u.cap → ψ 1 p ∈ u'.cap)
    (hv : ∀ p, sphereMap (w.refl * u.refl) p = p → p ∈ v.cap → ψ 1 p ∈ v'.cap) :
    Manifold3.Pattern.tripleSign u' v' w' = Manifold3.Pattern.tripleSign u v w := by
  obtain ⟨T, h⟩ := exists_isFrame huv hvw hwu
  obtain ⟨T', h'⟩ := exists_isFrame huv' hvw' hwu'
  have n1 : (-1 : ℝ) ^ 2 = 1 := by norm_num
  set p := axisEnd T w (-1)
  set p' := axisEnd T w 1
  set q := axisEnd T u (-1)
  set r := axisEnd T v (-1)
  obtain ⟨hap, hbp, -⟩ := h.apply_axisEnd n1
  rw [neg_neg] at hbp
  obtain ⟨hap', hbp', -⟩ := h.apply_axisEnd (s := 1) (by norm_num)
  obtain ⟨hbq, -, haq⟩ := h.rotate.apply_axisEnd n1
  obtain ⟨-, -, haaq⟩ := h.rotate.apply_axisEnd (s := - -1) (by norm_num)
  obtain ⟨hcr, -, hbr⟩ := h.rotate.rotate.apply_axisEnd n1
  obtain ⟨-, har, -⟩ := h.rotate.rotate.apply_axisEnd (s := - -1) (by norm_num)
  rw [neg_neg] at haq hbr haaq har
  -- distinctness
  have hne : ∀ {a b c : Wall}, IsFrame a b c T → axisEnd T c (-1) ≠ axisEnd T c 1 := by
    intro a b c hc e
    obtain ⟨k, hk, -, -, e1⟩ := hc.idealValue_axisEnd n1
    obtain ⟨l, hl, -, -, e2⟩ := hc.idealValue_axisEnd (s := 1) (by norm_num)
    rw [e, e2] at e1
    linarith
  have hcap : ∀ {a b c : Wall}, IsFrame a b c T → axisEnd T c (-1) ∈ c.cap := fun hc => by
    obtain ⟨k, hk, -, -, e1⟩ := hc.idealValue_axisEnd n1
    exact show _ < (0 : ℝ) by rw [e1]; linarith
  -- the determinant along the deformation
  set g : ℝ → ℝ := fun t => quadDet ![ψ t p, ψ t p', ψ t q, ψ t r]
  have hg : Continuous g := by
    refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
    refine (continuous_apply j).comp (continuous_unitNull.comp ?_)
    fin_cases i <;> exact hψ _
  have hg0 : ∀ t ∈ Icc (0 : ℝ) 1, g t ≠ 0 := fun t ht => by
    obtain ⟨A, hA⟩ := hA t ht
    obtain ⟨B, hB⟩ := hB t ht
    refine quadDet_ne_zero (A := A) (B := B) ((ψ t).injective.ne (hne h))
      (by rw [← hA, hap]) (by rw [← hA, hap']) (by rw [← hB, hbp]) (by rw [← hB, hbp'])
      (by rw [← hB, hbq]) ?_ (by rw [← hA, ← hA, haq, haaq]) (by rw [← hB, ← hA, hbr, har])
    rw [← hA, haq]
    exact (ψ t).injective.ne (hne h.rotate).symm
  have hsign : SignType.sign (g 0) = SignType.sign (g 1) := by
    have h01 : (0 : ℝ) ≤ 1 := zero_le_one
    rcases lt_or_gt_of_ne (hg0 0 (left_mem_Icc.2 h01)) with a | a <;>
      rcases lt_or_gt_of_ne (hg0 1 (right_mem_Icc.2 h01)) with b | b
    · rw [sign_neg a, sign_neg b]
    · obtain ⟨t, ht, e⟩ := intermediate_value_Icc h01 hg.continuousOn ⟨a.le, b.le⟩
      exact absurd e (hg0 t ht)
    · obtain ⟨t, ht, e⟩ := intermediate_value_Icc' h01 hg.continuousOn ⟨b.le, a.le⟩
      exact absurd e (hg0 t ht)
    · rw [sign_pos a, sign_pos b]
  -- the two ends
  have e0 : ψ 1 p = axisEnd T' w' (-1) :=
    h'.eq_axisEnd (by rw [← hA', hap]) (hw p hap (hcap h))
  have e0' : ψ 1 p' = axisEnd T' w' 1 := by
    have := (h'.apply_axisEnd n1).2.1
    rwa [neg_neg, ← e0, ← hB', hbp] at this
  have e1 : ψ 1 q = axisEnd T' u' (-1) :=
    h'.rotate.eq_axisEnd (by rw [← hB', hbq]) (hu q hbq (hcap h.rotate))
  have e2 : ψ 1 r = axisEnd T' v' (-1) := by
    refine h'.rotate.rotate.eq_axisEnd ?_ (hv r hcr (hcap h.rotate.rotate))
    have hmul : ∀ a b c : Wall, a.inner c = 0 → a.refl * b.refl * (b.refl * c.refl) =
        c.refl * a.refl := fun a b c hac => by
      rw [mul_assoc, ← mul_assoc b.refl, Wall.refl_mul_refl, one_mul, Wall.refl_comm hac]
    rw [← hmul u' v' w' (by rw [Wall.inner_comm, hwu']), sphereMap_mul, ← hB', ← hA', hbr, har]
  rw [h.tripleSign_eq, h'.tripleSign_eq, ← e0, ← e0', ← e1, ← e2]
  simp only [g, hψ0] at hsign
  exact hsign.symm

end Kleinian.Gluing
