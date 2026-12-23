/-
Traces of the matrices of the two translations of the square.
-/
import Canon.Lemmas.Teichmuller.Penner.Rigidity

/-!
# Traces on the once-punctured torus

Horocycle vectors at the corners of the square with given lambda lengths determine the traces of
the matrices of its two translations.

## Main statements

* `FurtherTheory.TorusTwist.exists_normal_matrices`: the traces.
-/

open Matrix Teichmuller
open scoped MatrixGroups

noncomputable section

namespace FurtherTheory.TorusTwist

/-- The other sign of a matrix turns the vectors. -/
theorem mobVec_neg_matrix (N : SL(2, ℝ)) (u : ℝ × ℝ) : mobVec (-N) u = -mobVec N u := by
  simp [mobVec, add_comm]

/-- A sign of one vector turns the determinant. -/
theorem vecDet_neg (u v : ℝ × ℝ) : vecDet (-u) v = -vecDet u v ∧ vecDet u (-v) = -vecDet u v := by
  constructor <;> simp only [vecDet, Prod.fst_neg, Prod.snd_neg] <;> ring

/-- A sign of one vector keeps the product of the three determinants. -/
theorem vecDet3_neg (u v w : ℝ × ℝ) :
    vecDet3 u (-v) w = vecDet3 u v w ∧ vecDet3 u v (-w) = vecDet3 u v w := by
  simp only [vecDet3, (vecDet_neg _ _).1, (vecDet_neg _ _).2]
  constructor <;> ring

/-- A vector in the basis of two others. -/
theorem vecDet_mul_eq (u v x : ℝ × ℝ) :
    vecDet v x • u = vecDet u x • v + vecDet v u • x := by
  ext <;> simp [vecDet] <;> ring

/-- The trace through two independent vectors. -/
theorem vecDet_mobVec_add (N : SL(2, ℝ)) (v w : ℝ × ℝ) :
    vecDet (mobVec N v) w + vecDet v (mobVec N w) = (N 0 0 + N 1 1) * vecDet v w := by
  simp only [mobVec, vecDet]
  ring

variable {v x y w : ℝ × ℝ} {a b c : ℝ} {NA NB : SL(2, ℝ)}

/-- **The traces**, with the signs chosen. -/
theorem traces_of_normalised (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hvx : vecDet v x = a)
    (hxy : vecDet x y = -b) (hvy : vecDet v y = c) (hyw : vecDet y w = -a) (hvw : vecDet v w = b)
    (hAv : mobVec NA v = -x) (hAw : mobVec NA w = y) (hBv : mobVec NB v = w)
    (hBx : mobVec NB x = y) :
    NA 0 0 + NA 1 1 = (a ^ 2 + b ^ 2 + c ^ 2) / (a * b * c) * a ∧
      NB 0 0 + NB 1 1 = (a ^ 2 + b ^ 2 + c ^ 2) / (a * b * c) * b ∧
      (NA * NB) 0 0 + (NA * NB) 1 1 = (a ^ 2 + b ^ 2 + c ^ 2) / (a * b * c) * c := by
  have hxw : c * vecDet x w = -(a ^ 2 + b ^ 2) := by
    have h : vecDet v y * vecDet x w = vecDet v x * vecDet y w + vecDet v w * vecDet x y := by
      simp only [vecDet]; ring
    rw [hvy, hvx, hyw, hvw, hxy] at h
    linarith
  have e1 := vecDet_mobVec_add NA v w
  rw [hAv, hAw, hvy, hvw, show vecDet (-x) w = -vecDet x w by simp [vecDet]; ring] at e1
  have e2 := vecDet_mobVec_add NB v x
  rw [hBv, hBx, hvy, hvx, vecDet_swap x w] at e2
  -- the image of `w` under the product
  have e3 := vecDet_mobVec_add (NA * NB) v w
  have hlin : ∀ (N : SL(2, ℝ)) (r s : ℝ) (p q : ℝ × ℝ),
      mobVec N (r • p + s • q) = r • mobVec N p + s • mobVec N q := fun N r s p q => by
    ext <;> simp [mobVec] <;> ring
  have hBw : a • mobVec NB w = vecDet w x • w + b • y := by
    have := congrArg (mobVec NB) (vecDet_mul_eq w v x)
    rw [hlin, hBv, hBx, hvx, hvw] at this
    rwa [show mobVec NB (a • w) = a • mobVec NB w by ext <;> simp [mobVec] <;> ring] at this
  have hy : b • y = (-a) • v + c • w := by
    rw [← hvw, ← hyw, ← hvy]
    exact vecDet_mul_eq y v w
  have hAy : b • mobVec NA y = (-a) • (-x) + c • y := by
    have := congrArg (mobVec NA) hy
    rw [hlin, hAv, hAw] at this
    rwa [show mobVec NA (b • y) = b • mobVec NA y by ext <;> simp [mobVec] <;> ring] at this
  have hABw : a • mobVec NA (mobVec NB w) = vecDet w x • y + b • mobVec NA y := by
    have := congrArg (mobVec NA) hBw
    rw [hlin, hAw] at this
    rwa [show mobVec NA (a • mobVec NB w) = a • mobVec NA (mobVec NB w) by
      ext <;> simp [mobVec] <;> ring] at this
  rw [mobVec_mul, mobVec_mul, hBv, hAw] at e3
  rw [hAy] at hABw
  have e4 : a * vecDet v (mobVec NA (mobVec NB w)) =
      vecDet w x * vecDet v y + (a * vecDet v x + c * vecDet v y) := by
    have := congrArg (vecDet v) hABw
    simp only [vecDet, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_neg,
      Prod.snd_neg, smul_eq_mul] at this ⊢
    linarith
  rw [hvx, hvy, vecDet_swap x w] at e4
  rw [hyw, hvw] at e3
  refine ⟨?_, ?_, ?_⟩ <;> field_simp
  · linear_combination (-c) * e1 - hxw
  · linear_combination (-c) * e2 - hxw
  · linear_combination (-a) * e3 + e4 - hxw

/-- **The traces**: matrices of the two translations can be taken with the three positive traces;
then the first moves the lower left corner clockwise and its upper neighbour counterclockwise. -/
theorem exists_normal_matrices (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hvx : |vecDet v x| = a)
    (hxy : |vecDet x y| = b) (hyv : |vecDet y v| = c) (hyw : |vecDet y w| = a)
    (hwv : |vecDet w v| = b) (h1 : 0 < vecDet3 v x y) (h2 : 0 < vecDet3 v y w)
    (hAv : mobVec NA v = x ∨ mobVec NA v = -x) (hAw : mobVec NA w = y ∨ mobVec NA w = -y)
    (hBv : mobVec NB v = w ∨ mobVec NB v = -w) (hBx : mobVec NB x = y ∨ mobVec NB x = -y) :
    ∃ MA MB : SL(2, ℝ), (MA = NA ∨ MA = -NA) ∧ (MB = NB ∨ MB = -NB) ∧
      MA 0 0 + MA 1 1 = (a ^ 2 + b ^ 2 + c ^ 2) / (a * b * c) * a ∧
      MB 0 0 + MB 1 1 = (a ^ 2 + b ^ 2 + c ^ 2) / (a * b * c) * b ∧
      (MA * MB) 0 0 + (MA * MB) 1 1 = (a ^ 2 + b ^ 2 + c ^ 2) / (a * b * c) * c ∧
      vecDet v (mobVec MA v) < 0 ∧ 0 < vecDet (mobVec MB v) (mobVec MA (mobVec MB v)) := by
  wlog hx : vecDet v x = a generalizing x
  · have hx' := ((abs_eq ha.le).1 hvx).resolve_left hx
    exact this (x := -x) (by rw [(vecDet_neg v x).2, abs_neg, hvx])
      (by rw [(vecDet_neg x y).1, abs_neg, hxy]) (by rwa [(vecDet3_neg v x y).1])
      (by rw [neg_neg, or_comm]; exact hAv) (by rcases hBx with e | e <;> simp [mobVec_neg, e])
      (by rw [(vecDet_neg v x).2, hx', neg_neg])
  wlog hy : vecDet v y = c generalizing y
  · have hy' := ((abs_eq hc.le).1
      (by rw [vecDet_swap y v, abs_neg, hyv] : |vecDet v y| = c)).resolve_left hy
    exact this (y := -y) (by rw [(vecDet_neg y v).1, abs_neg, hyv])
      (by rw [(vecDet_neg y w).1, abs_neg, hyw]) (by rwa [(vecDet3_neg v y w).1])
      (by rw [neg_neg, or_comm]; exact hAw) (by rw [(vecDet_neg x y).2, abs_neg, hxy])
      (by rwa [(vecDet3_neg v x y).2]) (by rw [neg_neg, or_comm]; exact hBx)
      (by rw [(vecDet_neg v y).2, hy', neg_neg])
  wlog hw : vecDet v w = b generalizing w
  · have hw' := ((abs_eq hb.le).1
      (by rw [vecDet_swap w v, abs_neg, hwv] : |vecDet v w| = b)).resolve_left hw
    exact this (w := -w) (by rw [(vecDet_neg w v).1, abs_neg, hwv])
      (by rw [neg_neg, or_comm]; exact hBv) (by rw [(vecDet_neg y w).2, abs_neg, hyw])
      (by rwa [(vecDet3_neg v y w).2]) (by rcases hAw with e | e <;> simp [mobVec_neg, e])
      (by rw [(vecDet_neg v w).2, hw', neg_neg])
  have hxy' : vecDet x y = -b := ((abs_eq hb.le).1 hxy).resolve_left fun e => by
    rw [vecDet3, hx, e, vecDet_swap v y, hy] at h1
    nlinarith [mul_pos (mul_pos ha hb) hc]
  have hyw' : vecDet y w = -a := ((abs_eq ha.le).1 hyw).resolve_left fun e => by
    rw [vecDet3, hy, e, vecDet_swap v w, hw] at h2
    nlinarith [mul_pos (mul_pos ha hb) hc]
  obtain ⟨MA, hMA, hMAv⟩ : ∃ M, (M = NA ∨ M = -NA) ∧ mobVec M v = -x := hAv.elim
    (fun e => ⟨-NA, Or.inr rfl, by rw [mobVec_neg_matrix, e]⟩) fun e => ⟨NA, Or.inl rfl, e⟩
  obtain ⟨MB, hMB, hMBv⟩ : ∃ M, (M = NB ∨ M = -NB) ∧ mobVec M v = w := hBv.elim
    (fun e => ⟨NB, Or.inl rfl, e⟩) fun e => ⟨-NB, Or.inr rfl, by rw [mobVec_neg_matrix, e, neg_neg]⟩
  have hMAw : mobVec MA w = y := by
    have h : mobVec MA w = y ∨ mobVec MA w = -y := by
      rcases hMA with rfl | rfl
      exacts [hAw, by rcases hAw with e | e <;> simp [mobVec_neg_matrix, e]]
    refine h.resolve_right fun e => ?_
    have := vecDet_mobVec MA v w
    rw [hMAv, e, hw, show vecDet (-x) (-y) = vecDet x y by simp [vecDet], hxy'] at this
    linarith
  have hMBx : mobVec MB x = y := by
    have h : mobVec MB x = y ∨ mobVec MB x = -y := by
      rcases hMB with rfl | rfl
      exacts [hBx, by rcases hBx with e | e <;> simp [mobVec_neg_matrix, e]]
    refine h.resolve_right fun e => ?_
    have := vecDet_mobVec MB v x
    rw [hMBv, e, hx, show vecDet w (-y) = vecDet y w by simp [vecDet]; ring, hyw'] at this
    linarith
  obtain ⟨t1, t2, t3⟩ := traces_of_normalised ha hb hc hx hxy' hy hyw' hw hMAv hMAw hMBv hMBx
  refine ⟨MA, MB, hMA, hMB, t1, t2, t3, ?_, ?_⟩
  · rw [hMAv, show vecDet v (-x) = -vecDet v x by simp [vecDet]; ring, hx]
    linarith
  · rw [hMBv, hMAw, vecDet_swap y w, hyw']
    linarith

end FurtherTheory.TorusTwist

end
