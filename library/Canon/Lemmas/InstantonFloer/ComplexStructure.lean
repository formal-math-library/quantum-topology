/-
The complex structure on pairs of forms that a vector field of length one defines: its square
is minus the identity.
-/
import Canon.InstantonFloer.Orientation

/-!
# The square of the complex structure of a unit vector field

For a symmetric Gram matrix `G` with positive determinant and a vector `v` with
`∑ G_{bc} v_b v_c = 1`, the map `I(γ, b) = (-b(v), γ v♭ + * (v♭ ∧ b))` on pairs of a function and
a 1-form satisfies `I² = -1` at that point.  The proof is the identity
`G ((G v) × G ((G v) × b)) = det G ((G v) (v · b) - (v · G v) b)` for symmetric `3 × 3` matrices.
-/

open scoped Quaternion

namespace SingularInstanton

/-- The identity behind `I² = -1`, for real numbers: `g` is the symmetric matrix with the
entries `g00, …, g22`, `t` is the inverse of the square root of its determinant, and `w` has
length one for `g`. -/
theorem complexStructure_sq_aux (g00 g01 g02 g11 g12 g22 t w0 w1 w2 γ b0 b1 b2 : ℝ)
    (ht : t * t * (g00 * g11 * g22 - g00 * g12 * g12 - g01 * g01 * g22 + g01 * g12 * g02 +
      g02 * g01 * g12 - g02 * g11 * g02) = 1)
    (hw : (g00 * w0 + g01 * w1 + g02 * w2) * w0 + (g01 * w0 + g11 * w1 + g12 * w2) * w1 +
      (g02 * w0 + g12 * w1 + g22 * w2) * w2 = 1) :
    let p0 := g00 * w0 + g01 * w1 + g02 * w2
    let p1 := g01 * w0 + g11 * w1 + g12 * w2
    let p2 := g02 * w0 + g12 * w1 + g22 * w2
    let γ' := -(w0 * b0 + w1 * b1 + w2 * b2)
    let c0 := p1 * b2 - p2 * b1
    let c1 := p2 * b0 - p0 * b2
    let c2 := p0 * b1 - p1 * b0
    let b'0 := p0 * γ + t * (g00 * c0 + g01 * c1 + g02 * c2)
    let b'1 := p1 * γ + t * (g01 * c0 + g11 * c1 + g12 * c2)
    let b'2 := p2 * γ + t * (g02 * c0 + g12 * c1 + g22 * c2)
    let c'0 := p1 * b'2 - p2 * b'1
    let c'1 := p2 * b'0 - p0 * b'2
    let c'2 := p0 * b'1 - p1 * b'0
    w0 * b'0 + w1 * b'1 + w2 * b'2 = γ ∧
      p0 * γ' + t * (g00 * c'0 + g01 * c'1 + g02 * c'2) = -b0 ∧
      p1 * γ' + t * (g01 * c'0 + g11 * c'1 + g12 * c'2) = -b1 ∧
      p2 * γ' + t * (g02 * c'0 + g12 * c'1 + g22 * c'2) = -b2 := by
  intro p0 p1 p2 γ' c0 c1 c2 b'0 b'1 b'2 c'0 c'1 c'2
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination γ * hw
  · linear_combination (p0 * (w0 * b0 + w1 * b1 + w2 * b2) - b0) * ht -
      b0 * (t * t * (g00 * g11 * g22 - g00 * g12 * g12 - g01 * g01 * g22 + g01 * g12 * g02 +
        g02 * g01 * g12 - g02 * g11 * g02)) * hw
  · linear_combination (p1 * (w0 * b0 + w1 * b1 + w2 * b2) - b1) * ht -
      b1 * (t * t * (g00 * g11 * g22 - g00 * g12 * g12 - g01 * g01 * g22 + g01 * g12 * g02 +
        g02 * g01 * g12 - g02 * g11 * g02)) * hw
  · linear_combination (p2 * (w0 * b0 + w1 * b1 + w2 * b2) - b2) * ht -
      b2 * (t * t * (g00 * g11 * g22 - g00 * g12 * g12 - g01 * g01 * g22 + g01 * g12 * g02 +
        g02 * g01 * g12 - g02 * g11 * g02)) * hw

/-- At a point where the Gram matrix is symmetric with positive determinant and the vector field
has length one, the complex structure on pairs of forms has square `-1`. -/
theorem complexStructure_complexStructure (G : Gram) (v : Fin 3 → ℍ[ℝ] → ℝ) (u : Pair) (x : ℍ[ℝ])
    (hG : (G x).IsSymm) (hdet : 0 < (G x).det) (hv : ∑ b, ∑ c, G x b c * v b x * v c x = 1) :
    (complexStructure G v (complexStructure G v u)).1 x = -u.1 x ∧
      ∀ a, (complexStructure G v (complexStructure G v u)).2 a x = -u.2 a x := by
  have h10 : G x 1 0 = G x 0 1 := hG.apply 0 1
  have h20 : G x 2 0 = G x 0 2 := hG.apply 0 2
  have h21 : G x 2 1 = G x 1 2 := hG.apply 1 2
  have hd : (G x).det = G x 0 0 * G x 1 1 * G x 2 2 - G x 0 0 * G x 1 2 * G x 1 2 -
      G x 0 1 * G x 0 1 * G x 2 2 + G x 0 1 * G x 1 2 * G x 0 2 + G x 0 2 * G x 0 1 * G x 1 2 -
      G x 0 2 * G x 1 1 * G x 0 2 := by
    rw [Matrix.det_fin_three, h10, h20, h21]
  have hs0 : Real.sqrt (G x).det ≠ 0 := (Real.sqrt_pos.2 hdet).ne'
  have htt : (Real.sqrt (G x).det)⁻¹ * (Real.sqrt (G x).det)⁻¹ *
      (G x 0 0 * G x 1 1 * G x 2 2 - G x 0 0 * G x 1 2 * G x 1 2 -
        G x 0 1 * G x 0 1 * G x 2 2 + G x 0 1 * G x 1 2 * G x 0 2 + G x 0 2 * G x 0 1 * G x 1 2 -
        G x 0 2 * G x 1 1 * G x 0 2) = 1 := by
    rw [← hd]
    nth_rewrite 3 [← Real.mul_self_sqrt hdet.le]
    field_simp
  have hw : (G x 0 0 * v 0 x + G x 0 1 * v 1 x + G x 0 2 * v 2 x) * v 0 x +
      (G x 0 1 * v 0 x + G x 1 1 * v 1 x + G x 1 2 * v 2 x) * v 1 x +
      (G x 0 2 * v 0 x + G x 1 2 * v 1 x + G x 2 2 * v 2 x) * v 2 x = 1 := by
    simp only [Fin.sum_univ_three, h10, h20, h21] at hv
    linear_combination hv
  have comp : ∀ c : ℍ[ℝ] →ₗ[ℝ] ℝ,
      c ((complexStructure G v (complexStructure G v u)).1 x) = -c (u.1 x) ∧
        ∀ a, c ((complexStructure G v (complexStructure G v u)).2 a x) = -c (u.2 a x) := by
    intro c
    have k := complexStructure_sq_aux (G x 0 0) (G x 0 1) (G x 0 2) (G x 1 1) (G x 1 2) (G x 2 2)
      (Real.sqrt (G x).det)⁻¹ (v 0 x) (v 1 x) (v 2 x) (c (u.1 x)) (c (u.2 0 x)) (c (u.2 1 x))
      (c (u.2 2 x)) htt hw
    simp only at k
    refine ⟨?_, fun a => ?_⟩
    · simp only [complexStructure, starTwo, Fin.sum_univ_three, map_neg, map_add, map_sub,
        map_smul, smul_eq_mul, h10, h20, h21, Fin.isValue, zero_add, Fin.reduceAdd]
      linear_combination (-1 : ℝ) * k.1
    · fin_cases a
      · simp only [complexStructure, starTwo, Fin.sum_univ_three, map_neg, map_add, map_sub,
          map_smul, smul_eq_mul, h10, h20, h21, Fin.isValue, zero_add, Fin.reduceAdd,
          Fin.zero_eta]
        linear_combination k.2.1
      · simp only [complexStructure, starTwo, Fin.sum_univ_three, map_neg, map_add, map_sub,
          map_smul, smul_eq_mul, h10, h20, h21, Fin.isValue, zero_add, Fin.reduceAdd,
          Fin.mk_one]
        linear_combination k.2.2.1
      · simp only [complexStructure, starTwo, Fin.sum_univ_three, map_neg, map_add, map_sub,
          map_smul, smul_eq_mul, h10, h20, h21, Fin.isValue, zero_add, Fin.reduceAdd,
          Fin.reduceFinMk]
        linear_combination k.2.2.2
  have hre := comp (IsLinearMap.mk' (fun q : ℍ[ℝ] => q.re) ⟨fun _ _ => rfl, fun _ _ => by simp⟩)
  have hi := comp (IsLinearMap.mk' (fun q : ℍ[ℝ] => q.imI) ⟨fun _ _ => rfl, fun _ _ => by simp⟩)
  have hj := comp (IsLinearMap.mk' (fun q : ℍ[ℝ] => q.imJ) ⟨fun _ _ => rfl, fun _ _ => by simp⟩)
  have hk := comp (IsLinearMap.mk' (fun q : ℍ[ℝ] => q.imK) ⟨fun _ _ => rfl, fun _ _ => by simp⟩)
  exact ⟨Quaternion.ext _ _ (by simpa using hre.1) (by simpa using hi.1) (by simpa using hj.1)
      (by simpa using hk.1),
    fun a => Quaternion.ext _ _ (by simpa using hre.2 a) (by simpa using hi.2 a)
      (by simpa using hj.2 a) (by simpa using hk.2 a)⟩

end SingularInstanton
