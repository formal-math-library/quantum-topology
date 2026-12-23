/-
Rotations of complex structures about an axis, before and after a change of the frame.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Fourfold.FieldPath
import Canon.Lemmas.FurtherProofs.PropertyP.Fourfold.HalfRotation
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.TurnDeterminant
import Mathlib.LinearAlgebra.CrossProduct

/-!
# Rotations about an axis

A change of the frame by a matrix acts on complex structures.  If it carries the complex lines of
the imaginary units `p` and `m` to each other, then the rotations about `p` before the change and the
rotations about `m` after it are homotopic, as long as the directions of the rotations agree.

## Main definition

* `FurtherProofs.PropertyP.axisRotation p z s`: the rotations of three-space.

## Main results

* `FurtherProofs.PropertyP.segment_axisRotation_ne_zero`: the homotopy in three-space.
* `FurtherProofs.PropertyP.IsConjField.of_axisRotation`: the homotopy of complex structures.
-/

open scoped Quaternion Matrix Manifold ContDiff
open Manifold

noncomputable section

namespace FurtherProofs.PropertyP

/-! ### Three-space -/

/-- The rotation of three-space about the unit vector `p` by the angle of the complex number `z`. -/
def axisRotation (p : Fin 3 → ℝ) (z : ℂ) (s : Fin 3 → ℝ) : Fin 3 → ℝ :=
  z.re • s + z.im • (p ⨯₃ s) + ((1 - z.re) * (p ⬝ᵥ s)) • p

theorem dotProduct_axisRotation {p : Fin 3 → ℝ} (hp : p ⬝ᵥ p = 1) (z : ℂ) (s : Fin 3 → ℝ) :
    p ⬝ᵥ axisRotation p z s = p ⬝ᵥ s := by
  simp only [axisRotation, dotProduct_add, dotProduct_smul, dot_self_cross, smul_eq_mul, hp]
  ring

/-- The orientation of the image of a plane. -/
theorem mul_cross_dotProduct {S : Matrix (Fin 3) (Fin 3) ℝ} {p m s : Fin 3 → ℝ} {c : ℝ}
    (h : m ᵥ* S = c • p) (hs : p ⬝ᵥ s = 0) :
    c * ((m ⨯₃ (S *ᵥ s)) ⬝ᵥ (S *ᵥ (p ⨯₃ s))) = S.det * (m ⬝ᵥ m) * (s ⬝ᵥ s) := by
  have h1 : c * ((m ⨯₃ (S *ᵥ s)) ⬝ᵥ (S *ᵥ (p ⨯₃ s))) =
      (m ⨯₃ (S *ᵥ s)) ⬝ᵥ (S *ᵥ ((m ᵥ* S) ⨯₃ s)) := by
    rw [h, map_smul, LinearMap.smul_apply, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
  have h2 : (m ᵥ* S) ⬝ᵥ s = 0 := by rw [h, smul_dotProduct, hs, smul_zero]
  have h3 : (m ⨯₃ (S *ᵥ s)) ⬝ᵥ (S *ᵥ ((m ᵥ* S) ⨯₃ s)) =
      S.det * (m ⬝ᵥ m) * (s ⬝ᵥ s) - (m ᵥ* S.adjugateᵀ) ⬝ᵥ s * ((m ᵥ* S) ⬝ᵥ s) := by
    rw [Matrix.det_fin_three]
    simp only [Matrix.vecMul, Matrix.mulVec, dotProduct, cross_apply, Fin.sum_univ_three,
      Matrix.adjugate_fin_three, Matrix.transpose_apply]
    simp
    ring
  rw [h1, h3, h2, mul_zero, sub_zero]

/-- The segments between the two compositions of a linear map and a rotation avoid zero, if the
linear map carries the planes of the rotations to each other. -/
theorem segment_axisRotation_ne_zero {S : Matrix (Fin 3) (Fin 3) ℝ} (hS : 0 < S.det)
    {p m s : Fin 3 → ℝ} {c ε : ℝ} (h : m ᵥ* S = c • p) (hp : p ⬝ᵥ p = 1) (hm : m ⬝ᵥ m = 1)
    (hs : s ≠ 0) {z z' : ℂ} (hz : ‖z‖ = 1) (hε : ε * ε = 1) (hεc : 0 < ε * c) (hzr : z'.re = z.re)
    (hzi : z'.im = ε * z.im) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a • (S *ᵥ axisRotation p z s) + b • axisRotation m z' (S *ᵥ s) ≠ 0 := by
  intro h0
  have hmS : ∀ v, m ⬝ᵥ (S *ᵥ v) = c * (p ⬝ᵥ v) := fun v => by
    rw [Matrix.dotProduct_mulVec, h, smul_dotProduct, smul_eq_mul]
  have hc : c ≠ 0 := fun hc => by simp [hc] at hεc
  have hpos : ∀ v : Fin 3 → ℝ, v ≠ 0 → 0 < v ⬝ᵥ v := fun v hv =>
    (Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)).lt_of_ne'
      (dotProduct_self_eq_zero.not.2 hv)
  -- the vector is orthogonal to the axis
  have h1 := congrArg (m ⬝ᵥ ·) h0
  simp only [dotProduct_add, dotProduct_smul, hmS, dotProduct_axisRotation hp,
    dotProduct_axisRotation hm, dotProduct_zero, smul_eq_mul, ← add_mul, hab, one_mul,
    mul_eq_zero, hc, false_or] at h1
  have hSs : S *ᵥ s ≠ 0 := fun h2 => hs (Matrix.eq_zero_of_mulVec_eq_zero hS.ne' h2)
  have h2 : 0 < c * ((m ⨯₃ (S *ᵥ s)) ⬝ᵥ (S *ᵥ (p ⨯₃ s))) := by
    rw [mul_cross_dotProduct h h1, hm, mul_one]
    exact mul_pos hS (hpos s hs)
  have h3 : m ⬝ᵥ (S *ᵥ s) = 0 := by rw [hmS, h1, mul_zero]
  have h4 : (m ⨯₃ (S *ᵥ s)) ⬝ᵥ (m ⨯₃ (S *ᵥ s)) = (S *ᵥ s) ⬝ᵥ (S *ᵥ s) := by
    rw [cross_dot_cross, hm, h3]
    ring
  -- the part which is orthogonal to the image
  have h5 : (m ⨯₃ (S *ᵥ s)) ⬝ᵥ (S *ᵥ s) = 0 := by rw [dotProduct_comm, dot_cross_self]
  have h6 := congrArg ((m ⨯₃ (S *ᵥ s)) ⬝ᵥ ·) h0
  simp only [axisRotation, h1, h3, mul_zero, zero_smul, add_zero, Matrix.mulVec_add,
    Matrix.mulVec_smul, dotProduct_add, dotProduct_smul, h5, h4, smul_eq_mul, zero_add,
    dotProduct_zero, hzi] at h6
  have h7 : z.im = 0 := by
    have h8 : z.im * (a * (ε * ((m ⨯₃ (S *ᵥ s)) ⬝ᵥ (S *ᵥ (p ⨯₃ s)))) +
        b * ((S *ᵥ s) ⬝ᵥ (S *ᵥ s))) = 0 := by
      linear_combination ε * h6 - b * z.im * ((S *ᵥ s) ⬝ᵥ (S *ᵥ s)) * hε
    refine (mul_eq_zero.1 h8).resolve_right (ne_of_gt ?_)
    have h9 : 0 < ε * ((m ⨯₃ (S *ᵥ s)) ⬝ᵥ (S *ᵥ (p ⨯₃ s))) := by
      have := mul_pos hεc h2
      have h10 : 0 < c * c := mul_self_pos.2 hc
      nlinarith
    have h11 := hpos _ hSs
    rcases ha.eq_or_lt with h12 | h12
    · rw [← h12, zero_add] at hab
      rw [← h12, hab, zero_mul, zero_add, one_mul]
      exact h11
    · exact add_pos_of_pos_of_nonneg (mul_pos h12 h9) (mul_nonneg hb h11.le)
  -- the part in the direction of the image
  have h8 := h0
  simp only [axisRotation, h1, h3, hzi, h7, hzr, mul_zero, zero_smul, add_zero, Matrix.mulVec_smul,
    ← add_smul, smul_smul, ← add_mul, hab, one_mul, smul_eq_zero, hSs, or_false] at h8
  have h9 := Complex.normSq_eq_norm_sq z
  rw [Complex.normSq_apply, h7, h8, hz] at h9
  norm_num at h9

/-! ### Quaternions -/

/-- The conjugation by a square root as a rotation of three-space. -/
theorem angleTurn_eq {p s : ℍ[ℝ]} (hp : p * p = -1) (hs : s.re = 0) (z : ℂ) :
    (angleTurn p p z s).re = 0 ∧
      ![(angleTurn p p z s).imI, (angleTurn p p z s).imJ, (angleTurn p p z s).imK] =
        axisRotation ![p.imI, p.imJ, p.imK] z ![s.imI, s.imJ, s.imK] := by
  obtain ⟨h0, h1⟩ := im_of_mul_self hp
  refine ⟨?_, ?_⟩
  · simp [angleTurn, h0, hs]
    ring
  · ext i
    fin_cases i <;>
      simp [angleTurn, axisRotation, cross_apply, h0, hs, Fin.sum_univ_three, dotProduct]
    exacts [by linear_combination (-(1 - z.re) / 2 * s.imI) * h1,
      by linear_combination (-(1 - z.re) / 2 * s.imJ) * h1,
      by linear_combination (-(1 - z.re) / 2 * s.imK) * h1]

/-- A matrix which carries the first vector and a combination `m` of the others to the plane of `1`
and `p` carries the axis `p` to the axis `m`. -/
theorem vecMul_selfDualTurn {B : Matrix (Fin 4) (Fin 4) ℝ} {p m : Fin 3 → ℝ} {a b : ℂ}
    (h0 : B 0 = Fin.cons a.re (a.im • p)) (h1 : ∑ i, m i • B i.succ = Fin.cons b.re (b.im • p)) :
    m ᵥ* selfDualTurn B = (a.re * b.im - a.im * b.re) • p := by
  have h2 : ∀ k l, ∑ i, m i * minor (B 0) (B i.succ) k l =
      minor (B 0) (∑ i, m i • B i.succ) k l := fun k l => by
    simp only [minor, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  ext k
  simp only [Matrix.vecMul, dotProduct, selfDualTurn, Matrix.of_apply, mul_add,
    Finset.sum_add_distrib, h2, h1]
  simp only [h0, minor, Fin.cons_zero, Fin.cons_succ, Pi.smul_apply, smul_eq_mul]
  ring

theorem angleTurn_smul (s d : ℍ[ℝ]) (z : ℂ) (r : ℝ) (q : ℍ[ℝ]) :
    angleTurn s d z (r • q) = r • angleTurn s d z q := by
  simp only [angleTurn, mul_smul_comm, smul_mul_assoc]
  module

/-- The segments between the two compositions of a change of the frame and a rotation avoid zero. -/
theorem segment_angleTurn_ne_zero {B : Matrix (Fin 4) (Fin 4) ℝ} (hB : 0 < B.det) {p m s : ℍ[ℝ]}
    {c ε : ℝ} (h : ![m.imI, m.imJ, m.imK] ᵥ* selfDualTurn B = c • ![p.imI, p.imJ, p.imK])
    (hp : p * p = -1) (hm : m * m = -1) (hs : s * s = -1) {z z' : ℂ} (hz : ‖z‖ = 1)
    (hε : ε * ε = 1) (hεc : 0 < ε * c) (hzr : z'.re = z.re) (hzi : z'.im = ε * z.im) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a • quaternionTurn B (angleTurn p p z s) + b • angleTurn m m z' (quaternionTurn B s) ≠ 0 := by
  have hs0 := im_of_mul_self hs
  have hB0 : 0 < (selfDualTurn B).det := by
    rw [det_selfDualTurn]
    refine mul_pos ((Finset.sum_nonneg fun i _ => mul_self_nonneg (B 0 i)).lt_of_ne' fun h0 => ?_) hB
    exact hB.ne' (Matrix.det_eq_zero_of_row_eq_zero 0 (congrFun (dotProduct_self_eq_zero.1 h0)))
  have hu : ∀ {p : ℍ[ℝ]}, p * p = -1 → ![p.imI, p.imJ, p.imK] ⬝ᵥ ![p.imI, p.imJ, p.imK] = 1 :=
    fun hp => by simpa [dotProduct, Fin.sum_univ_three] using (im_of_mul_self hp).2
  have hv : ∀ q : ℍ[ℝ], ![(quaternionTurn B q).imI, (quaternionTurn B q).imJ,
      (quaternionTurn B q).imK] = selfDualTurn B *ᵥ ![q.imI, q.imJ, q.imK] := fun q => by
    ext i
    fin_cases i <;> rfl
  intro h0
  refine segment_axisRotation_ne_zero hB0 h (hu hp) (hu hm) (s := ![s.imI, s.imJ, s.imK])
    (fun h1 => ?_) hz hε hεc hzr hzi ha hb hab ?_
  · have h2 := hu hs
    rw [h1, dotProduct_zero] at h2
    exact zero_ne_one h2
  · rw [← (angleTurn_eq hp hs0.1 z).2, ← hv, ← hv, ← (angleTurn_eq hm (s := quaternionTurn B s)
      hs0.1 z').2]
    ext i
    fin_cases i
    exacts [congrArg QuaternionAlgebra.imI h0, congrArg QuaternionAlgebra.imJ h0,
      congrArg QuaternionAlgebra.imK h0]

section Degree

open FarTopology.InstantonClosed
open InstantonFloer.Closed (OrientedFrame)

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [MeasurableSpace N] [BorelSpace N] {o : Manifold.Orientation (𝓡 3) N}
  {f : OrientedFrame o} {G : Type*} [Group G] [MulAction G N] {u : N → ℍ[ℝ]} {d : ℍ[ℝ]}
  [CompactSpace N] [T2Space N]

/-- **Rotations about the axis `p` before a change of the frame** are homotopic to rotations about
the axis `m` after it. -/
theorem IsConjField.of_axisRotation {B : N → Matrix (Fin 4) (Fin 4) ℝ} {p m : N → ℍ[ℝ]}
    {z z' : N → ℂ} {c : N → ℝ} {ε : ℝ}
    (h : IsConjField f G d u fun y => angleTurn (m y) (m y) (z' y) (unitTurn (B y) d))
    (hd : d * d = -1) (hB : ∀ i j, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun y => B y i j)
    (hB0 : ∀ y, 0 < (B y).det) (hp : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ p) (hp1 : ∀ y, p y * p y = -1)
    (hm : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ m) (hm1 : ∀ y, m y * m y = -1)
    (hz : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ z) (hz1 : ∀ y, ‖z y‖ = 1)
    (hz' : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ z') (hε : ε * ε = 1) (hzr : ∀ y, (z' y).re = (z y).re)
    (hzi : ∀ y, (z' y).im = ε * (z y).im) (hεc : ∀ y, 0 < ε * c y)
    (hc : ∀ y, ![(m y).imI, (m y).imJ, (m y).imK] ᵥ* selfDualTurn (B y) =
      c y • ![(p y).imI, (p y).imJ, (p y).imK])
    (hG : ∀ (g : G) y, B (g • y) = B y ∧ p (g • y) = p y ∧ m (g • y) = m y ∧ z (g • y) = z y ∧
      z' (g • y) = z' y) :
    IsConjField f G d u fun y => unitTurn (B y) (angleTurn (p y) (p y) (z y) d) := by
  have hd0 := im_of_mul_self hd
  have hχ : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ fun p : ℝ × N => Real.smoothTransition p.1 :=
    Real.smoothTransition.contDiff.comp_contMDiff contMDiff_fst
  let Q : ℝ × N → ℍ[ℝ] := fun x => Real.smoothTransition x.1 •
    quaternionTurn (B x.2) (angleTurn (p x.2) (p x.2) (z x.2) d) +
      (1 - Real.smoothTransition x.1) • angleTurn (m x.2) (m x.2) (z' x.2) (quaternionTurn (B x.2) d)
  have hQ0 : ∀ x, Q x ≠ 0 := fun x => segment_angleTurn_ne_zero (hB0 _) (hc _) (hp1 _) (hm1 _) hd
    (hz1 _) hε (hεc _) (hzr _) (hzi _) (Real.smoothTransition.nonneg _)
      (sub_nonneg.2 (Real.smoothTransition.le_one _)) (add_sub_cancel _ _)
  have hz1' : ∀ y, ‖z' y‖ = 1 := fun y => by
    have h1 := Complex.normSq_eq_norm_sq (z y)
    have h2 := Complex.normSq_eq_norm_sq (z' y)
    rw [Complex.normSq_apply] at h1 h2
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← h2, hzr, hzi, one_pow]
    rw [hz1] at h1
    linear_combination h1 + (z y).im * (z y).im * hε
  have hQr : ∀ x, (Q x).re = 0 := fun x => by
    have h1 : (quaternionTurn (B x.2) (angleTurn (p x.2) (p x.2) (z x.2) d)).re = 0 :=
      (angleTurn_eq (hp1 _) hd0.1 _).1
    simp only [Q, Quaternion.re_add, Quaternion.re_smul, h1,
      (angleTurn_eq (hm1 _) (s := quaternionTurn (B x.2) d) hd0.1 _).1, smul_zero, add_zero]
  have hQ : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ Q := by
    have h1 := fun i j => (hB i j).comp (contMDiff_snd (I := 𝓘(ℝ)) (M := ℝ))
    have h2 := hp.comp (contMDiff_snd (I := 𝓘(ℝ)) (M := ℝ))
    have h3 := hm.comp (contMDiff_snd (I := 𝓘(ℝ)) (M := ℝ))
    exact (hχ.smul (contMDiff_quaternionTurn h1 (contMDiff_angleTurn h2 h2 (hz.comp contMDiff_snd)
      contMDiff_const))).add ((contMDiff_const.sub hχ).smul (contMDiff_angleTurn h3 h3
        (hz'.comp contMDiff_snd) (contMDiff_quaternionTurn h1 contMDiff_const)))
  have h0 : (fun y => ‖Q (0, y)‖⁻¹ • Q (0, y)) =
      fun y => angleTurn (m y) (m y) (z' y) (unitTurn (B y) d) := funext fun y => by
    simp only [Q, Real.smoothTransition.zero, zero_smul, zero_add, sub_zero, one_smul, unitTurn,
      norm_angleTurn (hm1 y) (hm1 y) (hz1' y), angleTurn_smul]
  have h1 : (fun y => ‖Q (1, y)‖⁻¹ • Q (1, y)) =
      fun y => unitTurn (B y) (angleTurn (p y) (p y) (z y) d) := funext fun y => by
    simp only [Q, Real.smoothTransition.one, sub_self, zero_smul, add_zero, one_smul, unitTurn]
  rw [← h1]
  refine IsConjField.of_path (q := fun x => ‖Q x‖⁻¹ • Q x) (h0 ▸ h) (contMDiff_normalize hQ hQ0)
    (fun x => normalize_mul_self (hQr x) (hQ0 x)) fun t g y => ?_
  obtain ⟨h2, h3, h4, h5, h6⟩ := hG g y
  simp only [Q, h2, h3, h4, h5, h6]

end Degree

end FurtherProofs.PropertyP
