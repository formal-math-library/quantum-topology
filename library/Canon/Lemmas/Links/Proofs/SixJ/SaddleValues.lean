import Canon.Lemmas.Checks.CayleyMenger
import Canon.Lemmas.Links.Proofs.SixJ.EdgePolynomials
import Canon.Published.SixJ.EuclideanTetrahedron
import Canon.Published.SixJ.SaddlePoint

/-!
# Euclidean tetrahedra and their saddle points from six lengths

The six edge lengths of a Euclidean tetrahedron can be recognised by inequalities, and its volume
and the saddle point of Racah's sum have formulas in the lengths. These descriptions agree with the
ones by the vertices of the tetrahedron and by the equation of the saddle point.

## Main results

* `Published.Links.SaddleValues.isTetrahedral_iff`: the inequalities hold exactly for the edge
  lengths of Euclidean tetrahedra.
* `Published.Links.SaddleValues.gramRoot_dist`: the normalised root of the Gram determinant is six
  times the volume.
* `Published.Links.SaddleValues.gramRoot_eq`: it is a root of the Cayley–Menger determinant.
* `Published.Links.SaddleValues.isSaddlePoint_iff`: the formula gives the only saddle point.
* `Published.Links.SaddleValues.isSaddlePoint_saddle_iff`: the six numbers for which it gives one.
-/

open SixJ Tetrahedron Published.SixJ

namespace Published.Links.SaddleValues

/-- The vertices of a tetrahedron of positive volume are different. -/
theorem dist_pos_of_volume_pos {p : Fin 4 → EuclideanSpace ℝ (Fin 3)} (h : 0 < euclideanVolume p)
    (e : Fin 6) : 0 < dist (p (edgeEnds e).1) (p (edgeEnds e).2) := by
  refine dist_pos.2 fun he => h.ne' ?_
  rw [euclideanVolume_eq fun _ => rfl, gramRoot, div_eq_zero_iff]
  refine Or.inl (Real.sqrt_eq_zero'.2 (le_of_eq ?_))
  rw [gramDet, twiceDotUX, twiceDotUY, twiceDotXY]
  fin_cases e <;> simp [edgeEnds] at he ⊢ <;> simp [he, dist_comm] <;> ring

/-- Six real numbers satisfy `SixJ.IsTetrahedral` if and only if they are the edge lengths of a
tetrahedron of positive volume in space, as in `Published.SixJ.IsEuclidean`. -/
theorem isTetrahedral_iff {l : Fin 6 → ℝ} : IsTetrahedral l ↔ IsEuclidean l := by
  constructor
  · intro h
    have h0 := h.face_lt_pair 1 2
    have h1 := h.face_lt_pair 2 1
    have h2 := h.face_lt_pair 3 0
    simp only [_root_.SixJ.faceSum, pairSum, Matrix.cons_val] at h0 h1 h2
    refine (Checks.exists_volume_pos_iff (fun e => (h.pos e).le) (by linarith) (by linarith)
      (by linarith)).2 ?_
    rw [Checks.det_cayleyMenger]
    exact h.gram_pos
  · rintro ⟨p, hp, hv⟩
    exact isTetrahedral_of_volume_pos (fun e => hp e ▸ dist_pos_of_volume_pos hv e) hp hv

/-- The number `SixJ.gramRoot` of the six mutual distances of four points in space is six times the
volume `Tetrahedron.euclideanVolume` of the tetrahedron with these vertices. -/
theorem gramRoot_dist (p : Fin 4 → EuclideanSpace ℝ (Fin 3)) :
    gramRoot (fun e => dist (p (edgeEnds e).1) (p (edgeEnds e).2)) = 6 * euclideanVolume p := by
  rw [euclideanVolume_eq fun _ => rfl]
  ring

/-- For all six real numbers, `SixJ.gramRoot` is the square root of an eighth of the determinant
`Published.SixJ.cayleyMengerDet`. -/
theorem gramRoot_eq (l : Fin 6 → ℝ) : gramRoot l = √(cayleyMengerDet l / 8) := by
  rw [gramRoot, EdgePolynomials.gramDet_eq_cayleyMengerDet]

/-- The value of the saddle point polynomial. -/
theorem aeval_saddlePolynomial (l : Fin 6 → ℝ) (z : ℂ) :
    Polynomial.aeval z (saddlePolynomial l) =
      saddlePoly (_root_.SixJ.faceSum l) (pairSum l) z := by
  have hq (b : Fin 3) : quadSum l b = pairSum l b := by
    fin_cases b <;> simp only [quadSum, pairSum] <;> simp <;> ring
  have hf : Published.SixJ.faceSum l = _root_.SixJ.faceSum l := rfl
  simp [saddlePolynomial, saddlePoly, hq, hf]

/-- The saddle point polynomial is quadratic. -/
theorem saddlePoly_eq (l : Fin 6 → ℝ) (z : ℂ) :
    saddlePoly (_root_.SixJ.faceSum l) (pairSum l) z =
      (quadA l : ℝ) * z ^ 2 + (quadB l : ℝ) * z + (∏ a, _root_.SixJ.faceSum l a : ℝ) := by
  simp [saddlePoly, quadA, quadB, _root_.SixJ.faceSum, pairSum, Fin.prod_univ_four,
    Fin.prod_univ_three]
  ring

/-- The imaginary part of the complex number `SixJ.saddle`. -/
theorem saddle_im (l : Fin 6 → ℝ) : (saddle l).im = 4 * gramRoot l / (2 * quadA l) := by
  rw [saddle]
  norm_cast
  rw [Complex.div_ofReal_im]
  simp

/-- If the saddle point polynomial has a positive leading coefficient and no real root, then
`SixJ.saddle` is the only saddle point in the sense of `Published.SixJ.IsSaddlePoint`. -/
theorem isSaddlePoint_iff_of_pos {l : Fin 6 → ℝ} (hA : 0 < quadA l) (hG : 0 < gramDet l) {z : ℂ} :
    IsSaddlePoint l z ↔ z = saddle l := by
  have hr : 0 < gramRoot l := Real.sqrt_pos.2 (by positivity)
  have hA' : ((quadA l : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hA.ne'
  have hd : discrim ((quadA l : ℝ) : ℂ) (quadB l : ℝ) (∏ a, _root_.SixJ.faceSum l a : ℝ) =
      ((4 * gramRoot l : ℝ) * Complex.I) * ((4 * gramRoot l : ℝ) * Complex.I) := by
    have h1 := two_mul_discriminant l
    have h2 : gramRoot l ^ 2 = gramDet l / 8 := Real.sq_sqrt (by positivity)
    have h3 : quadB l ^ 2 - 4 * quadA l * ∏ a, _root_.SixJ.faceSum l a = -(4 * gramRoot l) ^ 2 := by
      linear_combination h1 / 2 + 16 * h2
    rw [mul_mul_mul_comm, Complex.I_mul_I, discrim, mul_neg_one, ← sq]
    exact_mod_cast h3
  rw [IsSaddlePoint, aeval_saddlePolynomial, saddlePoly_eq, sq z, quadratic_eq_zero_iff hA' hd]
  constructor
  · rintro ⟨rfl | rfl, hz⟩
    · simp [saddle]
    · refine absurd hz (not_lt.2 ?_)
      norm_cast
      rw [Complex.div_ofReal_im]
      have : 0 < 4 * gramRoot l / (2 * quadA l) := by positivity
      simp [neg_div, this.le]
  · rintro rfl
    refine ⟨Or.inl (by simp [saddle]), ?_⟩
    rw [saddle_im]
    positivity

/-- The complex number `SixJ.saddle` is a saddle point in the sense of
`Published.SixJ.IsSaddlePoint` if and only if the saddle point polynomial has a positive leading
coefficient and no real root. -/
theorem isSaddlePoint_saddle_iff {l : Fin 6 → ℝ} :
    IsSaddlePoint l (saddle l) ↔ 0 < quadA l ∧ 0 < gramDet l := by
  refine ⟨fun ⟨_, h⟩ => ?_, fun h => (isSaddlePoint_iff_of_pos h.1 h.2).2 rfl⟩
  rw [saddle_im] at h
  have h0 : 0 ≤ gramRoot l := Real.sqrt_nonneg _
  have hA : 0 < quadA l := by
    by_contra hA
    exact h.not_ge (div_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith))
  refine ⟨hA, ?_⟩
  by_contra hG
  rw [gramRoot, Real.sqrt_eq_zero'.2 (by linarith)] at h
  simp at h

/-- The edge lengths of a Euclidean tetrahedron have exactly one saddle point in the sense of
`Published.SixJ.IsSaddlePoint`, the complex number `SixJ.saddle`. -/
theorem isSaddlePoint_iff {l : Fin 6 → ℝ} (h : IsEuclidean l) {z : ℂ} :
    IsSaddlePoint l z ↔ z = saddle l :=
  have h := isTetrahedral_iff.2 h
  isSaddlePoint_iff_of_pos h.quadA_pos h.gram_pos

/-- Six zeros have every point of the upper half plane as a saddle point in the sense of
`Published.SixJ.IsSaddlePoint`, and not only `SixJ.saddle`. -/
theorem isSaddlePoint_zero {z : ℂ} : IsSaddlePoint 0 z ↔ 0 < z.im := by
  have h : saddlePolynomial (0 : Fin 6 → ℝ) = 0 := by
    simp [saddlePolynomial, Published.SixJ.faceSum, quadSum, Fin.prod_univ_four,
      Fin.prod_univ_three]
    ring
  simp [IsSaddlePoint, h]

end Published.Links.SaddleValues
