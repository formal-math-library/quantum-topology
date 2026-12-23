/-
The intersection form of a triple whose last two families differ in one circle.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Maslov.TripleSignature
import Canon.Lemmas.FloerTheory.GradingAgreement.Proofs.Intersection
import Canon.Lemmas.HeegaardFloer.SmallTranslateTriple.Periodic
import Canon.Lemmas.NegativeDefiniteFilling.Lattice.Signature
import Canon.Lemmas.NegativeDefiniteFilling.SpinC.IntersectionSymmetry
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# The intersection form of a triple of a two-handle has rank one

Let the second and third families of a pointed triple have, next to the first, the same
intersection numbers but at one circle `l`, and let them cross algebraically only there.  The
boundary of a triply periodic domain has intersection number zero with every circle of the first
family, so by Cramer's rule its coefficients at the two circles `l` are in the ratio of the two
determinants, and the intersection number of two domains is a fixed multiple of the product of
their coefficients at the third circle `l`.  When this multiple is negative the signature is `-1`
(Ozsváth and Szabó, Section 9 of *Holomorphic disks and three-manifold invariants: properties and
applications*).

## Main results

* `FloerTheory.NegativeDefinite.pairing_mul_det`: **rank one**, with no assumption on signs.
* `FloerTheory.NegativeDefinite.pairing_mul_square`: the form is that of one class of nonzero
  square.
* `FloerTheory.NegativeDefinite.square_neg_of_pos`: the square is negative.
* `FloerTheory.NegativeDefinite.isTripleSignature_neg_one`: the signature is `-1`.
-/

open scoped Manifold Matrix
open Set Function HeegaardFloer Manifold3 FloerAnalysis Matrix
  FloerTheory.GradingAgreement

noncomputable section

namespace FloerTheory.NegativeDefinite

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b c : Fin d → Circle → S} {z : S} {l : Fin d}

omit [Nonempty S] in
/-- **Cramer's rule for a periodic domain**: the coefficients of its boundary at the circles `l`
of the second and third families, each times the determinant of that family, sum to zero. -/
theorem jump_mul_det_add (hT : IsPointedTriple a b c z)
    (hlike : ∀ i j, j ≠ l → algebraicIntersection (a i) (c j) = algebraicIntersection (a i) (b j))
    {P : S → ℤ} {ja jb jc : Fin d → ℤ} (hP : HasPeriodicBoundary a b c z P ja jb jc) :
    jb l * (intersectionMatrix a b).det + jc l * (intersectionMatrix a c).det = 0 := by
  classical
  obtain ⟨-, ha, hb, hc, tab, tac, -, htri⟩ := hT
  set B := intersectionMatrix a b
  set C := intersectionMatrix a c
  set w : Fin d → ℤ := fun j => if j = l then jb j else jb j + jc j with hw
  have hbal : B *ᵥ w = -jc l • fun i => C i l := funext fun i => by
    have h := CurveBalance.boundary_balance ha.isCurveFamily hb.isCurveFamily hc.isCurveFamily
      tab.crosses tac.crosses htri hP.1 hP.2.2.2.1 hP.2.2.2.2 i
    have hc' : ∑ j ∈ Finset.univ.erase l, jc j * algebraicIntersection (a i) (c j) =
        ∑ j ∈ Finset.univ.erase l, jc j * algebraicIntersection (a i) (b j) :=
      Finset.sum_congr rfl fun j hj => by rw [hlike i j (Finset.ne_of_mem_erase hj)]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ l), hc', add_add_add_comm,
      ← Finset.sum_add_distrib] at h
    have hs : ∑ j ∈ Finset.univ.erase l, B i j * w j = ∑ j ∈ Finset.univ.erase l,
        (jb j * algebraicIntersection (a i) (b j) + jc j * algebraicIntersection (a i) (b j)) :=
      Finset.sum_congr rfl fun j hj => by
        simp only [B, hw, intersectionMatrix_apply, if_neg (Finset.ne_of_mem_erase hj)]
        ring
    rw [mulVec, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ l), hs]
    simp only [B, C, hw, intersectionMatrix_apply, if_pos, Pi.smul_apply, smul_eq_mul]
    linarith
  have hup : B.updateCol l (fun i => C i l) = C := by
    ext i j
    rcases eq_or_ne j l with rfl | hj
    · rw [updateCol_self]
    · rw [updateCol_ne hj]
      exact (hlike i j hj).symm
  have h1 := congrFun (congrArg (cramer B) hbal) l
  rw [cramer_eq_adjugate_mulVec, mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec,
    map_smul] at h1
  simp only [Pi.smul_apply, smul_eq_mul, cramer_apply, hup, hw, if_pos] at h1
  linarith

/-- **Rank one.**  The intersection number of two domains, times the determinant of the first two
families, is a fixed multiple of the product of their coefficients at the third circle `l`. -/
theorem pairing_mul_det (hT : IsPointedTriple a b c z)
    (hlike : ∀ i j, j ≠ l → algebraicIntersection (a i) (c j) = algebraicIntersection (a i) (b j))
    (hbc : ∀ i j, (i ≠ l ∨ j ≠ l) → algebraicIntersection (b i) (c j) = 0)
    {P R : S → ℤ} {q : ℤ} (h : HasIntersectionPairing a b c z P R q)
    {ja jb jc ja' jb' jc' : Fin d → ℤ} (hP : HasPeriodicBoundary a b c z P ja jb jc)
    (hR : HasPeriodicBoundary a b c z R ja' jb' jc') :
    q * (intersectionMatrix a b).det =
      -(algebraicIntersection (b l) (c l) * (intersectionMatrix a c).det) * jc l * jc' l := by
  rw [h.eq_sum (AbsoluteGrading.hasFreeSides_of_isPointedTriple hT) hP hR (fun _ _ => rfl)
      fun _ _ => rfl,
    Finset.sum_eq_single_of_mem l (Finset.mem_univ _) fun i _ hi =>
      Finset.sum_eq_zero fun j _ => by rw [hbc i j (Or.inl hi), mul_zero],
    Finset.sum_eq_single_of_mem l (Finset.mem_univ _) fun j _ hj => by
      rw [hbc l j (Or.inr hj), mul_zero]]
  linear_combination jc' l * algebraicIntersection (b l) (c l) * jump_mul_det_add hT hlike hP

/-- **The form is that of one class**: the intersection number of two domains times the square
of a third is the product of their intersection numbers with the third. -/
theorem pairing_mul_square (hT : IsPointedTriple a b c z)
    (hlike : ∀ i j, j ≠ l → algebraicIntersection (a i) (c j) = algebraicIntersection (a i) (b j))
    (hbc : ∀ i j, (i ≠ l ∨ j ≠ l) → algebraicIntersection (b i) (c j) = 0)
    (hab : (intersectionMatrix a b).det ≠ 0) {P R R' : S → ℤ} {qP q qR qR' : ℤ}
    (hqP : HasIntersectionPairing a b c z P P qP) (hq : HasIntersectionPairing a b c z R R' q)
    (hR : HasIntersectionPairing a b c z P R qR) (hR' : HasIntersectionPairing a b c z P R' qR') :
    q * qP = qR * qR' := by
  obtain ⟨_, _, pc, _, _, _, hP, -, -⟩ := id hqP
  obtain ⟨_, _, rc, _, _, rc', h₁, h₂, -⟩ := id hq
  have e := pairing_mul_det hT hlike hbc hqP hP hP
  have e₀ := pairing_mul_det hT hlike hbc hq h₁ h₂
  have e₁ := pairing_mul_det hT hlike hbc hR hP h₁
  have e₂ := pairing_mul_det hT hlike hbc hR' hP h₂
  refine mul_right_cancel₀ (mul_ne_zero hab hab) ?_
  linear_combination (qP * (intersectionMatrix a b).det) * e₀ +
    (-(algebraicIntersection (b l) (c l) * (intersectionMatrix a c).det) * rc l * rc' l) * e -
    (qR' * (intersectionMatrix a b).det) * e₁ -
    (-(algebraicIntersection (b l) (c l) * (intersectionMatrix a c).det) * pc l * rc l) * e₂

/-- **The square is negative** when the multiple is. -/
theorem square_neg_of_pos (hT : IsPointedTriple a b c z)
    (hlike : ∀ i j, j ≠ l → algebraicIntersection (a i) (c j) = algebraicIntersection (a i) (b j))
    (hbc : ∀ i j, (i ≠ l ∨ j ≠ l) → algebraicIntersection (b i) (c j) = 0)
    (hpos : 0 < algebraicIntersection (b l) (c l) * (intersectionMatrix a c).det *
      (intersectionMatrix a b).det) {P : S → ℤ} {qP : ℤ}
    (hqP : HasIntersectionPairing a b c z P P qP) (hne : qP ≠ 0) : qP < 0 := by
  obtain ⟨_, _, pc, _, _, _, hP, -, -⟩ := id hqP
  have e := pairing_mul_det hT hlike hbc hqP hP hP
  have hsq : qP * (intersectionMatrix a b).det ^ 2 =
      -(algebraicIntersection (b l) (c l) * (intersectionMatrix a c).det *
        (intersectionMatrix a b).det) * pc l ^ 2 := by
    linear_combination (intersectionMatrix a b).det * e
  have h0 : (0 : ℤ) ≤ (intersectionMatrix a b).det ^ 2 := sq_nonneg _
  by_contra hq
  have hq' : 0 < qP := lt_of_le_of_ne (not_lt.1 hq) hne.symm
  have hd : (intersectionMatrix a b).det ≠ 0 := right_ne_zero_of_mul hpos.ne'
  nlinarith [mul_pos hq' (pow_two_pos_of_ne_zero hd), mul_nonneg hpos.le (sq_nonneg (pc l))]

/-- **The signature is `-1`** when the multiple is negative and some square is not zero. -/
theorem isTripleSignature_neg_one (hT : IsPointedTriple a b c z)
    (hlike : ∀ i j, j ≠ l → algebraicIntersection (a i) (c j) = algebraicIntersection (a i) (b j))
    (hbc : ∀ i j, (i ≠ l ∨ j ≠ l) → algebraicIntersection (b i) (c j) = 0)
    (hpos : 0 < algebraicIntersection (b l) (c l) * (intersectionMatrix a c).det *
      (intersectionMatrix a b).det) {P : S → ℤ} {qP : ℤ}
    (hqP : HasIntersectionPairing a b c z P P qP) (hne : qP ≠ 0) :
    IsTripleSignature a b c z (-1) := by
  classical
  have hS := AbsoluteGrading.hasFreeSides_of_isPointedTriple hT
  obtain ⟨N, D, hD, hspan⟩ := hT.exists_spanning
  choose ja jb jc hb using id hD
  set M : Matrix (Fin N) (Fin N) ℤ :=
    Matrix.of fun i j => ∑ p, ∑ r, jb i p * jc j r * algebraicIntersection (b p) (c r) with hMdef
  have hM : ∀ i j, HasIntersectionPairing a b c z (D i) (D j) (M i j) := fun i j =>
    ⟨_, _, _, _, _, _, hb i, hb j, rfl⟩
  refine ⟨N, D, M, hD, fun R hR => ⟨1, ?_⟩, hM, ?_⟩
  · obtain ⟨r, hr⟩ := hspan R hR
    exact ⟨r, one_ne_zero, fun p hp => by rw [one_mul, hr p hp]⟩
  set k : ℝ := ((algebraicIntersection (b l) (c l) * (intersectionMatrix a c).det : ℤ) : ℝ) /
    ((intersectionMatrix a b).det : ℤ) with hk
  have hd : ((intersectionMatrix a b).det : ℝ) ≠ 0 :=
    Int.cast_ne_zero.2 (right_ne_zero_of_mul hpos.ne')
  have hk0 : 0 < k := by
    rw [hk, div_pos_iff]
    have h' : (0 : ℝ) < ((algebraicIntersection (b l) (c l) * (intersectionMatrix a c).det : ℤ) :
        ℝ) * ((intersectionMatrix a b).det : ℤ) := by exact_mod_cast hpos
    exact mul_pos_iff.1 h'
  set v : Fin N → ℝ := fun i => (jc i l : ℝ) with hv
  have hMv : M.map (Int.cast : ℤ → ℝ) = -(k • vecMulVec v v) := by
    ext i j
    have e : ((M i j : ℤ) : ℝ) * ((intersectionMatrix a b).det : ℤ) =
        -((algebraicIntersection (b l) (c l) * (intersectionMatrix a c).det : ℤ) : ℝ) * jc i l *
          jc j l := by
      exact_mod_cast pairing_mul_det hT hlike hbc (hM i j) (hb i) (hb j)
    simp only [map_apply, Matrix.neg_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, hk,
      hv]
    field_simp
    linarith
  have hne0 : M.map (Int.cast : ℤ → ℝ) ≠ 0 := by
    intro h0
    have hM0 : M = 0 := by
      ext i j
      simpa using congrFun (congrFun h0 i) j
    obtain ⟨pa, pb, pc, -, -, -, hP, -⟩ := id hqP
    obtain ⟨r, hr⟩ := hspan P ⟨pa, pb, pc, hP⟩
    have := HasIntersectionPairing.eq_linearCombination hS hD hM r r (m := 1) (m' := 1) hqP
      (fun p hp => by rw [one_mul, hr p hp]) fun p hp => by rw [one_mul, hr p hp]
    simp [hM0] at this
    exact hne this
  have hps : (-M.map (Int.cast : ℤ → ℝ)).PosSemidef := by
    rw [hMv, neg_neg]
    exact (posSemidef_vecMulVec_self_star v).smul hk0.le
  rw [signature_eq_neg_rank_of_negSemidef hps]
  suffices (M.map (Int.cast : ℤ → ℝ)).rank = 1 by simp [this]
  refine le_antisymm ?_ (Nat.one_le_iff_ne_zero.2 fun h0 => hne0 ?_)
  · rw [hMv, show -(k • vecMulVec v v) = vecMulVec (-k • v) v by
      rw [← neg_smul, smul_vecMulVec]]
    exact rank_vecMulVec_le _ _
  · rw [Matrix.rank, Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at h0
    exact Matrix.toLin'.injective (by rw [map_zero, Matrix.toLin'_apply']; exact h0)

end FloerTheory.NegativeDefinite

end
