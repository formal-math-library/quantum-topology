/-
The angle sums of the pieces of a truncated tetrahedron.
-/
import Canon.Lemmas.Hyperbolic.TruncatedTetrahedron.PiecePicture
import Mathlib.Geometry.Euclidean.Triangle
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# The angles of the pieces around their common edges

With the signs of the faces seen from the ideal point, the angles of the three pieces around the
line from the ideal point to a vertex have a sum that depends only on these signs, and the two
angles at an edge of the tetrahedron add up to its dihedral angle modulo `2π`.

## Main results

* `UpperHalfSpace.TruncatedTetrahedron.vertex_angle_sum`.
* `UpperHalfSpace.TruncatedTetrahedron.cos_edge_angle_sum`.
-/

noncomputable section

open Real Matrix ComplexConjugate InnerProductGeometry

namespace UpperHalfSpace.TruncatedTetrahedron

/-- The angle of the piece at the face `k` between its planes through the edges `ku` and `kv`. -/
def pieceAngleFn (α : Fin 6 → ℝ) (ν : Fin 4 → ℝ) (k u v : Fin 4) : ℝ :=
  arccos (-pieceForm α ν k u v / √(pieceForm α ν k u u * pieceForm α ν k v v))

/-- The angle of the piece at the face `k` at the edge `kt`. -/
def pieceBottomFn (α : Fin 6 → ℝ) (ν : Fin 4 → ℝ) (k t : Fin 4) : ℝ :=
  arccos (Real.sign (idealPairing α ν k) * (pieceRatio α ν k t - gramMatrix α k t) /
    √(pieceForm α ν k t t))

/-- The angle of a piece in terms of the two further vertices of its face. -/
theorem pieceAngle_eq (α : Fin 6 → ℝ) (ν : Fin 4 → ℝ) (k : Fin 4) (i : Fin 3) :
    pieceAngle α ν k i = pieceAngleFn α ν k (k.succAbove (i + 1)) (k.succAbove (i + 2)) := rfl

/-- The form of a piece is symmetric. -/
theorem pieceForm_comm (α : Fin 6 → ℝ) (ν : Fin 4 → ℝ) (k u v : Fin 4) :
    pieceForm α ν k u v = pieceForm α ν k v u := by
  simp only [pieceForm, (gramMatrix_isSymm α).apply u v, (gramMatrix_isSymm α).apply k v,
    (gramMatrix_isSymm α).apply k u]
  ring

/-- The angle of a piece is symmetric in the two vertices. -/
theorem pieceAngleFn_comm (α : Fin 6 → ℝ) (ν : Fin 4 → ℝ) (k u v : Fin 4) :
    pieceAngleFn α ν k u v = pieceAngleFn α ν k v u := by
  simp only [pieceAngleFn, pieceForm_comm α ν k u v, mul_comm]

variable {α : Fin 6 → ℝ} {ν : Fin 4 → ℝ} {n : Fin 4 → Fin 4 → ℝ}

/-- Around the line from the ideal point to the vertex `t`, the signed sum of the angles of the
three pieces depends only on the signs. -/
theorem vertex_angle_sum (hdet : (gramMatrix α).det ≠ 0)
    (hn : ∀ i j, minkowskiPairing (n i) (n j) = -gramMatrix α i j) (hν : IsIdealPoint α ν)
    (hfut : 0 < (∑ j, ν j • n j) 0) {k u v : Fin 4} (hku : k ≠ u) (huv : u ≠ v) (hkv : k ≠ v) :
    Real.sign (idealPairing α ν k) * pieceAngleFn α ν k u v +
      Real.sign (idealPairing α ν u) * pieceAngleFn α ν u v k +
      Real.sign (idealPairing α ν v) * pieceAngleFn α ν v k u =
    π / 2 * (Real.sign (idealPairing α ν k) + Real.sign (idealPairing α ν u) +
      Real.sign (idealPairing α ν v) + Real.sign (idealPairing α ν k) *
        Real.sign (idealPairing α ν u) * Real.sign (idealPairing α ν v)) := by
  set c := idealPairing α ν with hcdef
  have hc : ∀ i, c i ≠ 0 := fun i => neg_ne_zero.2 (hν.2.2 i)
  set p := ∑ j, ν j • n j with hpdef
  obtain ⟨e, he, -, he0, he3⟩ := exists_frame (minkowskiPairing_sum_smul_self hn hν) hfut
    (show minkowskiPairing (n k) (n k) = -1 by rw [hn]; simp [gramMatrix])
    (by rw [minkowskiPairing_sum_smul_normal hn]; exact hc k)
  rw [minkowskiPairing_sum_smul_normal hn, ← hcdef] at he0 he3
  rw [← hpdef] at he0
  -- the plane orthogonal to the time and last vectors
  set P : (Fin 4 → ℝ) → ℂ := fun y => ⟨-minkowskiPairing y (e 1), -minkowskiPairing y (e 2)⟩
    with hPdef
  have hP : ∀ y z, minkowskiPairing y p = 0 → minkowskiPairing z p = 0 →
      inner ℝ (P y) (P z) = -minkowskiPairing y z := fun y z hy hz => by
    rw [Complex.inner, minkowskiPairing_frame e he y z, he0, he3]
    simp only [minkowskiPairing_add_right, minkowskiPairing_smul_right, hy, hz, hPdef,
      Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  set E := fun k t => n t - pieceRatio α ν k t • n k with hE
  have hEp : ∀ k t, minkowskiPairing (E k t) p = 0 := fun k t => by
    rw [minkowskiPairing_comm]; exact minkowskiPairing_pieceNormal_ideal hn hν k t
  set Y : Fin 4 → Fin 4 → Fin 4 → ℂ := fun k u v =>
    c k • P (c v • n u - c u • n v) with hY
  have hlin : ∀ a b : ℝ, ∀ i j, P (a • n i - b • n j) = a • P (n i) - b • P (n j) :=
    fun a b i j => by
      refine Complex.ext ?_ ?_ <;>
        simp [P, minkowskiPairing_sub_left, minkowskiPairing_smul_left] <;> ring
  have hPE : ∀ k t, P (E k t) = P (n t) - pieceRatio α ν k t • P (n k) := fun k t => by
    simpa [E] using hlin 1 (pieceRatio α ν k t) t k
  have hEY : ∀ a b d, Y a b d = (c a * c d) • P (E d b) ∧ Y a b d = (-(c a * c b)) • P (E b d) :=
    fun a b d => by
      have := hc b; have := hc d
      simp only [hY, hlin, hPE, pieceRatio, ← hcdef, Complex.real_smul, Complex.ofReal_mul,
        Complex.ofReal_neg, Complex.ofReal_div]
      have h1 : (c b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hc b)
      have h2 : (c d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hc d)
      constructor
      · field_simp
      · field_simp; ring
  have hq : ∀ a b, b ≠ a → 0 < pieceForm α ν a b b := fun a b hab =>
    pieceForm_self_pos hdet hn hν hab
  have hEE : ∀ a b d, inner ℝ (P (E a b)) (P (E a d)) = pieceForm α ν a b d := fun a b d => by
    rw [hP _ _ (hEp a b) (hEp a d), minkowskiPairing_pieceNormal hn, neg_neg]
  have hnorm : ∀ a b, b ≠ a → ‖P (E a b)‖ = √(pieceForm α ν a b b) := fun a b hab => by
    rw [← hEE, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  set σ := fun i => Real.sign (c i) with hσ
  have hσc : ∀ i, σ i * |c i| = c i := fun i => by
    rcases (hc i).lt_or_gt with h | h
    · simp [hσ, Real.sign_of_neg h, abs_of_neg h]
    · simp [hσ, Real.sign_of_pos h, abs_of_pos h]
  have hσ2 : ∀ i, σ i = 1 ∨ σ i = -1 := fun i => by
    rcases Real.sign_apply_eq_of_ne_zero _ (hc i) with h | h <;> simp [hσ, h]
  -- the angle of a piece from the angle of two sides
  have hangle : ∀ a b d, b ≠ a → d ≠ a →
      pieceAngleFn α ν a b d = π * (1 + σ b * σ d) / 2 -
        σ b * σ d * angle (Y b d a) (-Y d a b) := by
    intro a b d hba hda
    have hpb := hq a b hba; have hpd := hq a d hda
    have hval : cos (angle (Y b d a) (-Y d a b)) = σ b * σ d *
        (pieceForm α ν a b d / √(pieceForm α ν a b b * pieceForm α ν a d d)) := by
      rw [cos_angle, (hEY b d a).1, (hEY d a b).2, ← neg_smul, neg_neg, real_inner_smul_left,
        real_inner_smul_right, norm_smul, norm_smul, hnorm a d hda, hnorm a b hba,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, hEE, pieceForm_comm α ν a d b,
        Real.sqrt_mul hpb.le]
      have := abs_pos.2 (hc a); have := abs_pos.2 (hc b); have := abs_pos.2 (hc d)
      have := Real.sqrt_pos.2 hpb; have := Real.sqrt_pos.2 hpd
      field_simp
      linear_combination (-(pieceForm α ν a b d) * c d * c a ^ 2) * hσc b -
        (σ b * |c b| * pieceForm α ν a b d * c a ^ 2) * hσc d +
        (σ b * |c b| * σ d * |c d| * pieceForm α ν a b d) * (-(sq_abs (c a)))
    have harg : -pieceForm α ν a b d / √(pieceForm α ν a b b * pieceForm α ν a d d) =
        -(σ b * σ d) * cos (angle (Y b d a) (-Y d a b)) := by
      rw [hval]
      rcases hσ2 b with h | h <;> rcases hσ2 d with h' | h' <;> rw [h, h'] <;> ring
    rw [pieceAngleFn, harg]
    have h0 := angle_nonneg (Y b d a) (-Y d a b)
    have h1 := angle_le_pi (Y b d a) (-Y d a b)
    rcases hσ2 b with h | h <;> rcases hσ2 d with h' | h' <;> rw [h, h'] <;>
      simp only [mul_neg, mul_one, neg_mul, neg_neg, one_mul, Real.arccos_neg,
        Real.arccos_cos h0 h1] <;> ring
  have hYne : ∀ a b d, b ≠ d → Y a b d ≠ 0 := fun a b d hbd => by
    rw [(hEY a b d).1]
    refine smul_ne_zero (mul_ne_zero (hc a) (hc d)) fun h0 => ?_
    have := hq d b hbd
    rw [← hEE, h0, inner_zero_left] at this
    exact lt_irrefl _ this
  -- the triangle of the three sides
  have hsum : Y k u v + Y u v k + Y v k u = 0 := by
    simp only [hY, hlin]
    module
  set Y1 := Y k u v with hY1
  set Y2 := Y u v k with hY2
  set Y3 := Y v k u with hY3
  have hy2 : -Y2 ≠ 0 := neg_ne_zero.2 (hYne u v k hkv.symm)
  have htri := angle_add_angle_sub_add_angle_sub_eq_pi Y1 hy2
  have e3 : Y1 - -Y2 = -Y3 := by linear_combination (norm := module) hsum
  rw [e3, show -Y2 - Y1 = Y3 by linear_combination (norm := module) -hsum] at htri
  rw [hangle k u v hku.symm hkv.symm, hangle u v k huv.symm hku, hangle v k u hkv huv]
  show σ k * (π * (1 + σ u * σ v) / 2 - σ u * σ v * angle Y2 (-Y3)) +
    σ u * (π * (1 + σ v * σ k) / 2 - σ v * σ k * angle Y3 (-Y1)) +
    σ v * (π * (1 + σ k * σ u) / 2 - σ k * σ u * angle Y1 (-Y2)) = _
  have e1 : angle (-Y2) Y3 = angle Y2 (-Y3) := by
    rw [← angle_neg_neg, neg_neg]
  have e2 : angle Y1 (-Y3) = angle Y3 (-Y1) := by
    rw [angle_comm, ← angle_neg_neg, neg_neg]
  rw [e1, e2] at htri
  linear_combination (-(σ k * σ u * σ v)) * htri

/-- At an edge, the cosine of the signed sum of the two angles less the dihedral angle is `1`. -/
theorem cos_edge_angle_sum {k m : Fin 4} (hkm : k ≠ m) (hν : IsIdealPoint α ν)
    (hq : 0 < pieceForm α ν k m m) (hs : 0 ≤ sin (α (edgeIndex k m))) :
    cos (Real.sign (idealPairing α ν k) * pieceBottomFn α ν k m +
      Real.sign (idealPairing α ν m) * pieceBottomFn α ν m k - α (edgeIndex k m)) = 1 := by
  set c := idealPairing α ν with hcdef
  have hck : c k ≠ 0 := neg_ne_zero.2 (hν.2.2 k)
  have hcm : c m ≠ 0 := neg_ne_zero.2 (hν.2.2 m)
  set θ := α (edgeIndex k m) with hθ
  set σk := Real.sign (c k) with hσk
  set σm := Real.sign (c m) with hσm
  set ρ := pieceRatio α ν k m with hρ
  have hρ' : pieceRatio α ν m k = ρ⁻¹ := by simp [hρ, pieceRatio, ← hcdef]
  have hρ0 : ρ ≠ 0 := div_ne_zero hcm hck
  have hk2 : σk * σk = 1 := by
    rcases Real.sign_apply_eq_of_ne_zero _ hck with h | h <;> simp [hσk, h]
  have hm2 : σm * σm = 1 := by
    rcases Real.sign_apply_eq_of_ne_zero _ hcm with h | h <;> simp [hσm, h]
  have hg : gramMatrix α k m = -cos θ ∧ gramMatrix α m k = -cos θ := by
    constructor
    · simp [gramMatrix, hkm, hθ]
    · simp [gramMatrix, hkm.symm, hθ, edgeIndex_comm m k]
  have hd : ∀ i, gramMatrix α i i = 1 := fun i => by simp [gramMatrix]
  have hform : pieceForm α ν k m m = 1 + 2 * ρ * cos θ + ρ ^ 2 := by
    rw [pieceForm, hd, hg.1, hg.2, ← hρ]; ring
  rw [hform] at hq
  have hform' : pieceForm α ν m k k = (1 + 2 * ρ * cos θ + ρ ^ 2) / ρ ^ 2 := by
    rw [pieceForm, hd, hg.1, hg.2, hρ']; field_simp; ring
  set w := √(1 + 2 * ρ * cos θ + ρ ^ 2) with hw
  have hw0 : 0 < w := Real.sqrt_pos.2 hq
  have hw2 : w ^ 2 = 1 + 2 * ρ * cos θ + ρ ^ 2 := Real.sq_sqrt hq.le
  have habs : |ρ| = σk * σm * ρ := by
    rw [hρ, pieceRatio, ← hcdef, abs_div, hσk, hσm]
    rcases hck.lt_or_gt with h | h <;> rcases hcm.lt_or_gt with h' | h' <;>
      simp [Real.sign_of_neg, Real.sign_of_pos, abs_of_neg, abs_of_pos, h, h'] <;> ring
  -- the cosine and sine of an arccosine of this form
  have arc : ∀ σ x y : ℝ, σ * σ = 1 → 0 ≤ y → x ^ 2 + y ^ 2 = w ^ 2 →
      cos (arccos (σ * x / w)) = σ * x / w ∧ sin (arccos (σ * x / w)) = y / w := by
    intro σ x y hσ hy hxy
    have hsq : (σ * x / w) ^ 2 = 1 - (y / w) ^ 2 := by
      field_simp
      linear_combination x ^ 2 * hσ + hxy
    have := sq_nonneg (y / w)
    refine ⟨Real.cos_arccos (by nlinarith) (by nlinarith), ?_⟩
    rw [Real.sin_arccos, hsq, sub_sub_cancel, Real.sqrt_sq (div_nonneg hy hw0.le)]
  obtain ⟨C1, S1⟩ := arc σk (ρ + cos θ) (sin θ) hk2 hs
    (by rw [hw2]; linear_combination Real.sin_sq_add_cos_sq θ)
  obtain ⟨C2, S2⟩ := arc σk (1 + ρ * cos θ) (|ρ| * sin θ) hk2 (mul_nonneg (abs_nonneg _) hs)
    (by rw [mul_pow, sq_abs, hw2]; linear_combination ρ ^ 2 * Real.sin_sq_add_cos_sq θ)
  have b1 : pieceBottomFn α ν k m = arccos (σk * (ρ + cos θ) / w) := by
    rw [pieceBottomFn, ← hcdef, ← hσk, hform, hg.1, ← hρ, sub_neg_eq_add]
  have b2 : pieceBottomFn α ν m k = arccos (σk * (1 + ρ * cos θ) / w) := by
    rw [pieceBottomFn, ← hcdef, ← hσm, hform', hg.2, hρ', Real.sqrt_div hq.le, Real.sqrt_sq_eq_abs,
      ← hw, sub_neg_eq_add, habs]
    congr 1
    field_simp
    linear_combination (σk * (1 + ρ * cos θ)) * hm2
  have hc1 : ∀ σ x : ℝ, σ * σ = 1 → cos (σ * x) = cos x ∧ sin (σ * x) = σ * sin x := by
    intro σ x h
    rcases mul_self_eq_one_iff.1 h with rfl | rfl <;> simp
  rw [b1, b2, Real.cos_sub, Real.cos_add, Real.sin_add, (hc1 _ _ hk2).1, (hc1 _ _ hk2).2,
    (hc1 _ _ hm2).1, (hc1 _ _ hm2).2, C1, S1, C2, S2, habs]
  field_simp
  linear_combination ((ρ + cos θ) * (1 + ρ * cos θ) * cos θ - cos θ * σm ^ 2 * sin θ ^ 2 * ρ +
      sin θ ^ 2 * (1 + ρ * cos θ) + σm ^ 2 * ρ * (ρ + cos θ) * sin θ ^ 2) * hk2 +
    (-ρ * cos θ * sin θ ^ 2 + ρ * (ρ + cos θ) * sin θ ^ 2) * hm2 - hw2 +
    (1 + ρ * cos θ + ρ ^ 2) * Real.sin_sq_add_cos_sq θ

end UpperHalfSpace.TruncatedTetrahedron
