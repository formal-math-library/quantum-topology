/-
Bases of the root data of the types G(3) and F(4).
-/
import Canon.Lemmas.LieSuper.Kac.ExceptionalRoots
import Canon.Lemmas.LieSuper.Kac.GramDet
import Canon.Lemmas.LieSuper.Kac.RootDatumBase

/-!
# Bases of the root data of `G(3)` and `F(4)`

A root datum whose roots are those of `G(3)`, respectively of `F(4)`, has a base whose Gram
matrix is a multiple of `gramG`, respectively of `gramF`, with the first simple root odd and the
others even.  The simple roots are those of
`LieSuperalgebraB.exists_isReached_gramG` and `LieSuperalgebraB.exists_isReached_gramF`; the
work here is to pass from the description of the roots by signs to their integer coordinates.

## Main results

* `LieSuperalgebraB.linearIndependent_of_gram_eq_smul`: a family whose Gram matrix is a non-zero
  multiple of an invertible matrix is linearly independent.
* `LieSuperalgebraB.SuperRootDatum.IsTypeG.exists_isBase`,
  `LieSuperalgebraB.SuperRootDatum.IsTypeF.exists_isBase`: the bases of `G(3)` and `F(4)`.
-/

namespace LieSuperalgebraB

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

/-- A sign is the image of the integer `1` or `-1`. -/
theorem IsSign.exists_intCast {s : K} (hs : IsSign s) : ∃ z ∈ [(1 : ℤ), -1], s = (z : K) := by
  rcases hs with rfl | rfl
  · exact ⟨1, by decide, by simp⟩
  · exact ⟨-1, by decide, by simp⟩

/-- The image of the integer `1` or `-1` is a sign. -/
theorem isSign_intCast {z : ℤ} (hz : z ∈ [(1 : ℤ), -1]) : IsSign (z : K) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
  rcases hz with rfl | rfl
  · exact Or.inl (by simp)
  · exact Or.inr (by simp)

/-- The coefficients in `w`, `e₁`, `e₂`, `e₃` of the three vectors `e₁`, `e₂`, `e₃` of the root
set of `F(4)`. -/
def ExceptionalRoots.fFourUnit : Fin 3 → ℤ × ℤ × ℤ × ℤ :=
  ![(0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1)]

/-- A family whose Gram matrix for a bilinear form is a non-zero multiple of a matrix of
non-zero determinant is linearly independent. -/
theorem linearIndependent_of_gram_eq_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : LinearMap.BilinForm K V) {α : ι → V} {G : Matrix ι ι K} {s : K} (hs : s ≠ 0)
    (hG : G.det ≠ 0) (hgram : ∀ i j, F (α i) (α j) = s * G i j) : LinearIndependent K α := by
  refine linearIndependent_of_det_gram_ne_zero F ?_
  have h : (Matrix.of fun i j => F (α i) (α j)) = s • G := by
    ext i j
    simp [hgram]
  rw [h, Matrix.det_smul]
  exact mul_ne_zero (pow_ne_zero _ hs) hG

open ExceptionalRoots in
/-- The even roots of `G(3)`, given by signs, are the combinations of `d`, `x`, `y` with the
coefficients `gThreeEven`. -/
theorem ExceptionalRoots.exists_isSign_iff_mem_gThreeEven [CharZero K] (d x y v : V) :
    (∃ s : K, IsSign s ∧ (v = s • (2 : K) • d ∨ v = s • x ∨ v = s • y ∨ v = s • (x - y) ∨
      v = s • (x + y) ∨ v = s • ((2 : K) • x - y) ∨ v = s • ((2 : K) • y - x))) ↔
      ∃ c ∈ gThreeEven, v = triple d x y c := by
  constructor
  · rintro ⟨s, hs, hv⟩
    obtain ⟨z, hz, rfl⟩ := hs.exists_intCast
    have key : ∀ z ∈ [(1 : ℤ), -1], ∀ b ∈ gThreeEven, z • b ∈ gThreeEven := by decide
    have hv' : ∃ b ∈ gThreeEven, v = (z : K) • triple d x y b := by
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact ⟨(2, 0, 0), by decide, by simp only [triple_apply]; module⟩
      · exact ⟨(0, 1, 0), by decide, by simp only [triple_apply]; module⟩
      · exact ⟨(0, 0, 1), by decide, by simp only [triple_apply]; module⟩
      · exact ⟨(0, 1, -1), by decide, by simp only [triple_apply]; module⟩
      · exact ⟨(0, 1, 1), by decide, by simp only [triple_apply]; module⟩
      · exact ⟨(0, 2, -1), by decide, by simp only [triple_apply]; module⟩
      · exact ⟨(0, -1, 2), by decide, by simp only [triple_apply]; module⟩
    obtain ⟨b, hb, rfl⟩ := hv'
    exact ⟨z • b, key z hz b hb, by rw [map_zsmul, Int.cast_smul_eq_zsmul]⟩
  · rintro ⟨c, hc, rfl⟩
    have key : ∀ c ∈ gThreeEven, ∃ z ∈ [(1 : ℤ), -1],
        ∃ b ∈ [((2 : ℤ), (0 : ℤ), (0 : ℤ)), (0, 1, 0), (0, 0, 1), (0, 1, -1), (0, 1, 1),
          (0, 2, -1), (0, -1, 2)], c = z • b := by
      decide
    obtain ⟨z, hz, b, hb, rfl⟩ := key c hc
    refine ⟨(z : K), isSign_intCast hz, ?_⟩
    rw [map_zsmul, ← Int.cast_smul_eq_zsmul K]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (by simp only [triple_apply]; module)
    · exact Or.inr (Or.inl (by simp only [triple_apply]; module))
    · exact Or.inr (Or.inr (Or.inl (by simp only [triple_apply]; module)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (by simp only [triple_apply]; module))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by simp only [triple_apply]; module)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        (by simp only [triple_apply]; module))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (by simp only [triple_apply]; module))))))

open ExceptionalRoots in
/-- The odd roots of `G(3)`, given by signs, are the combinations of `d`, `x`, `y` with the
coefficients `gThreeOdd`. -/
theorem ExceptionalRoots.exists_isSign_iff_mem_gThreeOdd [CharZero K] (d x y v : V) :
    (∃ s : K, IsSign s ∧ (v = s • d ∨ ∃ t : K, IsSign t ∧
      (v = s • d + t • x ∨ v = s • d + t • y ∨ v = s • d + t • (x - y)))) ↔
      ∃ c ∈ gThreeOdd, v = triple d x y c := by
  have hd : triple d x y (1, 0, 0) = d := by simp [triple_apply]
  constructor
  · rintro ⟨s, hs, hv⟩
    obtain ⟨z, hz, rfl⟩ := hs.exists_intCast
    have key : ∀ z ∈ [(1 : ℤ), -1], z • ((1 : ℤ), (0 : ℤ), (0 : ℤ)) ∈ gThreeOdd ∧
        ∀ z' ∈ [(1 : ℤ), -1], ∀ b ∈ [((0 : ℤ), (1 : ℤ), (0 : ℤ)), (0, 0, 1), (0, 1, -1)],
          z • ((1 : ℤ), (0 : ℤ), (0 : ℤ)) + z' • b ∈ gThreeOdd := by
      decide
    rcases hv with rfl | ⟨t, ht, hv⟩
    · exact ⟨z • (1, 0, 0), (key z hz).1, by rw [map_zsmul, Int.cast_smul_eq_zsmul, hd]⟩
    · obtain ⟨z', hz', rfl⟩ := ht.exists_intCast
      have hv' : ∃ b ∈ [((0 : ℤ), (1 : ℤ), (0 : ℤ)), (0, 0, 1), (0, 1, -1)],
          v = (z : K) • d + (z' : K) • triple d x y b := by
        rcases hv with rfl | rfl | rfl
        · exact ⟨(0, 1, 0), by decide, by simp only [triple_apply]; module⟩
        · exact ⟨(0, 0, 1), by decide, by simp only [triple_apply]; module⟩
        · exact ⟨(0, 1, -1), by decide, by simp only [triple_apply]; module⟩
      obtain ⟨b, hb, rfl⟩ := hv'
      exact ⟨z • (1, 0, 0) + z' • b, (key z hz).2 z' hz' b hb, by
        rw [map_add, map_zsmul, map_zsmul, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul, hd]⟩
  · rintro ⟨c, hc, rfl⟩
    have key : ∀ c ∈ gThreeOdd, ∃ z ∈ [(1 : ℤ), -1], c = z • ((1 : ℤ), (0 : ℤ), (0 : ℤ)) ∨
        ∃ z' ∈ [(1 : ℤ), -1], ∃ b ∈ [((0 : ℤ), (1 : ℤ), (0 : ℤ)), (0, 0, 1), (0, 1, -1)],
          c = z • ((1 : ℤ), (0 : ℤ), (0 : ℤ)) + z' • b := by
      decide
    obtain ⟨z, hz, rfl | ⟨z', hz', b, hb, rfl⟩⟩ := key c hc
    · exact ⟨(z : K), isSign_intCast hz, Or.inl (by
        rw [map_zsmul, Int.cast_smul_eq_zsmul, hd])⟩
    · refine ⟨(z : K), isSign_intCast hz, Or.inr ⟨(z' : K), isSign_intCast hz', ?_⟩⟩
      rw [map_add, map_zsmul, map_zsmul, hd, ← Int.cast_smul_eq_zsmul K z,
        ← Int.cast_smul_eq_zsmul K z']
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl
      · exact Or.inl (by simp only [triple_apply]; module)
      · exact Or.inr (Or.inl (by simp only [triple_apply]; module))
      · exact Or.inr (Or.inr (by simp only [triple_apply]; module))

namespace SuperRootDatum

open ExceptionalRoots

variable [CharZero K]

/-- **The base of `G(3)`.** A root datum whose roots are those of `G(3)` has a base whose Gram
matrix is a multiple of `gramG`, the first simple root being odd and the two others even. -/
theorem IsTypeG.exists_isBase {D : SuperRootDatum K V} {d x y : V} {a : K}
    (h : D.IsTypeG d x y a) : ∃ α : Fin 3 → V, D.IsBase α (gramG K) (parityAt 3 0) := by
  have h0 : ∀ v, v ∈ D.even ↔ ∃ c ∈ gThreeEven, v = triple d x y c := fun v =>
    (h.mem_even_iff v).trans (exists_isSign_iff_mem_gThreeEven d x y v)
  have h1 : ∀ v, v ∈ D.odd ↔ ∃ c ∈ gThreeOdd, v = triple d x y c := fun v =>
    (h.mem_odd_iff v).trans (exists_isSign_iff_mem_gThreeOdd d x y v)
  obtain ⟨α, hp, hgram, hreach⟩ := exists_isReached_gramG D.form (-a / 2) d x y D.form_symm
    (by rw [h.form_d_d]; ring) h.form_d_x h.form_d_y (by rw [h.form_x_x]; ring)
    (by rw [h.form_y_y]; ring) (by rw [h.form_x_y]; ring)
    (fun j => if j = 0 then D.even else D.odd) h0 h1
  have hs : -a / 2 ≠ 0 := div_ne_zero (neg_ne_zero.2 h.ne_zero) two_ne_zero
  exact ⟨α, IsBase.of_isReached (E := fun j => if j = 0 then D.even else D.odd) (if_pos rfl)
    (if_neg one_ne_zero) hp hs hgram
    (linearIndependent_of_gram_eq_smul D.form hs (det_gramG_ne_zero K) hgram) hreach⟩

/-- **The base of `F(4)`.** A root datum whose roots are those of `F(4)` has a base whose Gram
matrix is a multiple of `gramF`, the first simple root being odd and the three others even. -/
theorem IsTypeF.exists_isBase {D : SuperRootDatum K V} {d : V} {e : Fin 3 → V} {s : K}
    (h : D.IsTypeF d e s) : ∃ α : Fin 4 → V, D.IsBase α (gramF K) (parityAt 4 0) := by
  obtain ⟨w, hw⟩ : ∃ w : V, w = (2 : K)⁻¹ • (d + e 0 + e 1 + e 2) := ⟨_, rfl⟩
  have h2w : 2 • w = d + e 0 + e 1 + e 2 := by
    rw [hw]
    module
  have hd : quadruple w (e 0) (e 1) (e 2) (2, -1, -1, -1) = d := by
    simp only [quadruple_apply, hw]
    module
  have he : ∀ i, quadruple w (e 0) (e 1) (e 2) (fFourUnit i) = e i := by
    intro i
    fin_cases i <;> simp [quadruple_apply, fFourUnit]
  have h0 : ∀ v, v ∈ D.even ↔ ∃ c ∈ fFourEven, v = quadruple w (e 0) (e 1) (e 2) c := by
    intro v
    rw [h.mem_even_iff]
    constructor
    · have key : ∀ z ∈ [(1 : ℤ), -1],
          z • ((2 : ℤ), (-1 : ℤ), (-1 : ℤ), (-1 : ℤ)) ∈ fFourEven ∧
          ∀ i : Fin 3, z • fFourUnit i ∈ fFourEven ∧ ∀ j : Fin 3, i ≠ j →
            ∀ z' ∈ [(1 : ℤ), -1], z • fFourUnit i + z' • fFourUnit j ∈ fFourEven := by
        decide
      rintro (⟨t, ht, rfl⟩ | ⟨i, t, ht, rfl⟩ | ⟨i, j, t, u, hij, ht, hu, rfl⟩)
      · obtain ⟨z, hz, rfl⟩ := ht.exists_intCast
        exact ⟨z • (2, -1, -1, -1), (key z hz).1, by
          rw [map_zsmul, Int.cast_smul_eq_zsmul, hd]⟩
      · obtain ⟨z, hz, rfl⟩ := ht.exists_intCast
        exact ⟨z • fFourUnit i, ((key z hz).2 i).1, by
          rw [map_zsmul, Int.cast_smul_eq_zsmul, he]⟩
      · obtain ⟨z, hz, rfl⟩ := ht.exists_intCast
        obtain ⟨z', hz', rfl⟩ := hu.exists_intCast
        exact ⟨z • fFourUnit i + z' • fFourUnit j, ((key z hz).2 i).2 j hij z' hz', by
          rw [map_add, map_zsmul, map_zsmul, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul,
            he, he]⟩
    · rintro ⟨c, hc, rfl⟩
      have key : ∀ c ∈ fFourEven, ∃ z ∈ [(1 : ℤ), -1],
          c = z • ((2 : ℤ), (-1 : ℤ), (-1 : ℤ), (-1 : ℤ)) ∨ ∃ i : Fin 3, c = z • fFourUnit i ∨
            ∃ j : Fin 3, i ≠ j ∧ ∃ z' ∈ [(1 : ℤ), -1],
              c = z • fFourUnit i + z' • fFourUnit j := by
        decide
      obtain ⟨z, hz, rfl | ⟨i, rfl | ⟨j, hij, z', hz', rfl⟩⟩⟩ := key c hc
      · exact Or.inl ⟨(z : K), isSign_intCast hz, by
          rw [map_zsmul, Int.cast_smul_eq_zsmul, hd]⟩
      · exact Or.inr (Or.inl ⟨i, (z : K), isSign_intCast hz, by
          rw [map_zsmul, Int.cast_smul_eq_zsmul, he]⟩)
      · exact Or.inr (Or.inr ⟨i, j, (z : K), (z' : K), hij, isSign_intCast hz,
          isSign_intCast hz', by
            rw [map_add, map_zsmul, map_zsmul, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul,
              he, he]⟩)
  have h1 : ∀ v, v ∈ D.odd ↔ ∃ c ∈ fFourOdd, v = quadruple w (e 0) (e 1) (e 2) c := by
    intro v
    rw [h.mem_odd_iff]
    have htwo : ∀ (c : ℤ × ℤ × ℤ × ℤ) (z z₀ z₁ z₂ : ℤ),
        2 • c = z • ((2 : ℤ), (-1 : ℤ), (-1 : ℤ), (-1 : ℤ)) + z₀ • fFourUnit 0 +
          z₁ • fFourUnit 1 + z₂ • fFourUnit 2 →
        quadruple w (e 0) (e 1) (e 2) c =
          (2 : K)⁻¹ • ((z : K) • d + (z₀ : K) • e 0 + (z₁ : K) • e 1 + (z₂ : K) • e 2) := by
      intro c z z₀ z₁ z₂ hc
      have h := congrArg (quadruple w (e 0) (e 1) (e 2)) hc
      rw [map_nsmul, map_add, map_add, map_add, map_zsmul, map_zsmul, map_zsmul, map_zsmul,
        hd, he, he, he] at h
      rw [Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul,
        Int.cast_smul_eq_zsmul, ← h]
      module
    constructor
    · rintro ⟨t, u₀, u₁, u₂, ht, h₀, h₁, h₂, rfl⟩
      obtain ⟨z, hz, rfl⟩ := ht.exists_intCast
      obtain ⟨z₀, hz₀, rfl⟩ := h₀.exists_intCast
      obtain ⟨z₁, hz₁, rfl⟩ := h₁.exists_intCast
      obtain ⟨z₂, hz₂, rfl⟩ := h₂.exists_intCast
      have key : ∀ z ∈ [(1 : ℤ), -1], ∀ z₀ ∈ [(1 : ℤ), -1], ∀ z₁ ∈ [(1 : ℤ), -1],
          ∀ z₂ ∈ [(1 : ℤ), -1], ∃ c ∈ fFourOdd,
            2 • c = z • ((2 : ℤ), (-1 : ℤ), (-1 : ℤ), (-1 : ℤ)) + z₀ • fFourUnit 0 +
              z₁ • fFourUnit 1 + z₂ • fFourUnit 2 := by
        decide
      obtain ⟨c, hc, hc2⟩ := key z hz z₀ hz₀ z₁ hz₁ z₂ hz₂
      exact ⟨c, hc, (htwo c z z₀ z₁ z₂ hc2).symm⟩
    · rintro ⟨c, hc, rfl⟩
      have key : ∀ c ∈ fFourOdd, ∃ z ∈ [(1 : ℤ), -1], ∃ z₀ ∈ [(1 : ℤ), -1],
          ∃ z₁ ∈ [(1 : ℤ), -1], ∃ z₂ ∈ [(1 : ℤ), -1],
            2 • c = z • ((2 : ℤ), (-1 : ℤ), (-1 : ℤ), (-1 : ℤ)) + z₀ • fFourUnit 0 +
              z₁ • fFourUnit 1 + z₂ • fFourUnit 2 := by
        decide
      obtain ⟨z, hz, z₀, hz₀, z₁, hz₁, z₂, hz₂, hc2⟩ := key c hc
      exact ⟨(z : K), (z₀ : K), (z₁ : K), (z₂ : K), isSign_intCast hz, isSign_intCast hz₀,
        isSign_intCast hz₁, isSign_intCast hz₂, htwo c z z₀ z₁ z₂ hc2⟩
  have hs : s / 2 ≠ 0 := div_ne_zero h.ne_zero two_ne_zero
  obtain ⟨α, hp, hgram, hreach⟩ := exists_isReached_gramF D.form (s / 2) w d (e 0) (e 1) (e 2)
    D.form_symm h2w (by rw [h.form_d_d]; ring) (h.form_d_e 0) (h.form_d_e 1) (h.form_d_e 2)
    (by rw [h.form_e, if_pos rfl]; ring) (by rw [h.form_e, if_pos rfl]; ring)
    (by rw [h.form_e, if_pos rfl]; ring) (by rw [h.form_e, if_neg (by decide)])
    (by rw [h.form_e, if_neg (by decide)]) (by rw [h.form_e, if_neg (by decide)])
    (fun j => if j = 0 then D.even else D.odd) h0 h1
  exact ⟨α, IsBase.of_isReached (E := fun j => if j = 0 then D.even else D.odd) (if_pos rfl)
    (if_neg one_ne_zero) hp hs hgram
    (linearIndependent_of_gram_eq_smul D.form hs (det_gramF_ne_zero K) hgram) hreach⟩

end SuperRootDatum

end LieSuperalgebraB
