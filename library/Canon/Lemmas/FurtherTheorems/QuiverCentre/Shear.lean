/-
Quantum matrices with one entry off the diagonal.
-/
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.Columns
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.Gauge
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.RankOne

/-!
# Quantum shears

Let `x` be invertible with inverse `y` and let `y e = q e y`.  The matrix with the entries `x`, `e`,
`y` in two neighbouring rows and columns and ones on the rest of the diagonal is exchanged with
itself by the R-matrix, as the coordinates of the quantum group are.

* `FurtherTheorems.QuiverCentre.shear`: the matrix.
* `FurtherTheorems.QuiverCentre.exch_shear`: it is exchanged with itself.
-/

noncomputable section

open Matrix

namespace FurtherTheorems.QuiverCentre

open QuantumGroup QuantumGroup.QuiverFrobenius

variable {k : Type*} [Field k] {q : kˣ} {B : Type*} [Ring B] [Algebra k B] {N : ℕ}

/-- The diagonal of a shear: `x`, `y` at the places `a`, `b` and ones elsewhere. -/
def shearDiag (a b : Fin N) (x y : B) (i : Fin N) : B := if i = a then x else if i = b then y else 1

/-- The matrix with the diagonal `shearDiag a b x y` and the entry `e` at the place `(b, a)`. -/
def shear (a b : Fin N) (x y e : B) : Matrix (Fin N) (Fin N) B :=
  Matrix.diagonal (shearDiag a b x y) + Matrix.single b a e

variable {a b : Fin N} {x y e e' : B}

theorem shear_apply (i j : Fin N) : shear a b x y e i j =
    (if i = j then shearDiag a b x y i else 0) + if b = i ∧ a = j then e else 0 := by
  simp [shear, Matrix.diagonal_apply, Matrix.single_apply]

theorem shear_one : shear a b 1 1 e = 1 + Matrix.single b a e := by
  have h : shearDiag a b (1 : B) 1 = 1 := funext fun i => by simp [shearDiag]
  simp [shear, h]

/-- The product of two shears. -/
theorem shear_mul (hab : a ≠ b) (hxy : x * y = 1) (hyx : y * x = 1) (he : e * y + y * e' = 0) :
    shear a b x y e * shear a b y x e' = 1 := by
  rw [shear, shear, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.diagonal_mul_diagonal,
    Matrix.single_mul_single_of_ne _ _ _ _ hab]
  ext i j
  simp only [Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.single_apply,
    Matrix.diagonal_apply, Matrix.one_apply, shearDiag]
  by_cases hij : i = j
  · subst hij
    by_cases hia : i = a
    · subst hia
      simp [hxy, hab.symm]
    by_cases hib : i = b
    · subst hib
      simp [hyx, hia, Ne.symm hia]
    simp [hia, hib, Ne.symm hib]
  · by_cases h : b = i ∧ a = j
    · obtain ⟨rfl, rfl⟩ := h
      simp [hij, add_comm (y * e'), he]
    · simp [hij, h]

omit [Algebra k B] in
/-- The powers of the entries of a shear. -/
theorem shear_map_pow (hab : a ≠ b) {n : ℕ} (hn : n ≠ 0) :
    (shear a b x y e).map (· ^ n) = shear a b (x ^ n) (y ^ n) (e ^ n) := by
  ext i j
  simp only [Matrix.map_apply, shear_apply, shearDiag]
  by_cases hij : i = j
  · subst hij
    have h : ¬ (b = i ∧ a = i) := fun h => hab (h.2.trans h.1.symm)
    simp only [if_true, if_neg h, add_zero]
    split_ifs <;> simp
  · split_ifs <;> simp [hn]

/-- The entries on the diagonal of a shear commute. -/
theorem commute_shearDiag (hxy : x * y = 1) (hyx : y * x = 1) (i j : Fin N) :
    Commute (shearDiag a b x y i) (shearDiag a b x y j) := by
  have h : Commute x y := hxy.trans hyx.symm
  unfold shearDiag
  split_ifs <;> first | exact h | exact h.symm | exact Commute.refl _ | simp

/-- The relation of the two other entries. -/
theorem mul_eq_smul_of_inverse (hxy : x * y = 1) (hyx : y * x = 1)
    (hye : y * e = (q : k) • (e * y)) : e * x = (q : k) • (x * e) := by
  have := congrArg (fun t => x * t * x) hye
  simp only [mul_smul_comm, smul_mul_assoc] at this
  rwa [← mul_assoc, ← mul_assoc, hxy, one_mul, mul_assoc (x * e), hyx, mul_one] at this

/-- The relations of the entries of a shear. -/
theorem shear_exchange (hab : (b : ℕ) = a + 1) (hxy : x * y = 1) (hyx : y * x = 1)
    (hye : y * e = (q : k) • (e * y)) (i j r s : Fin N) :
    glRDiag q i j • (shear a b x y e j s * shear a b x y e i r) +
        glROff q i j • (shear a b x y e i s * shear a b x y e j r) =
      glRDiag q r s • (shear a b x y e i r * shear a b x y e j s) +
        glROff q s r • (shear a b x y e i s * shear a b x y e j r) := by
  have hne : a ≠ b := fun h => by simp [h] at hab
  have hlt : a < b := Fin.lt_def.2 (by omega)
  have hex : e * x = (q : k) • (x * e) := mul_eq_smul_of_inverse hxy hyx hye
  have hdiag : ∀ i r, i ≠ r → ¬ (b = i ∧ a = r) → shear a b x y e i r = 0 := fun i r h h' => by
    simp [shear_apply, h, h']
  have hself : ∀ i, shear a b x y e i i = shearDiag a b x y i := fun i => by
    rw [shear_apply, if_pos rfl, if_neg (fun h => hne (h.2.trans h.1.symm)), add_zero]
  have hoff : shear a b x y e b a = e := by simp [shear_apply, hne.symm]
  have hda : shearDiag a b x y a = x := by simp [shearDiag]
  have hdb : shearDiag a b x y b = y := by simp [shearDiag, hne.symm]
  have hdc : ∀ c, c ≠ a → c ≠ b → shearDiag a b x y c = 1 := fun c h h' => by
    simp [shearDiag, h, h']
  have hadj : ∀ c, c ≠ a → c ≠ b → (b < c ↔ a < c) ∧ (c < b ↔ c < a) := fun c h h' => by
    have h₁ : (c : ℕ) ≠ a := fun e => h (Fin.ext e)
    have h₂ : (c : ℕ) ≠ b := fun e => h' (Fin.ext e)
    constructor <;> rw [Fin.lt_def, Fin.lt_def] <;> omega
  have hq : (↑q⁻¹ : k) * q = 1 := q.inv_mul
  rcases eq_or_ne i r with rfl | hir
  · rcases eq_or_ne j s with rfl | hjs
    · rw [hself, hself, (commute_shearDiag hxy hyx j i).eq]
      congr 1
      rcases eq_or_ne i j with rfl | hij
      · rfl
      · have h0 : shear a b x y e i j * shear a b x y e j i = 0 := by
          by_cases h : b = i ∧ a = j
          · rw [hdiag j i hij.symm (fun h' => hne (h.2.trans h'.1.symm)), mul_zero]
          · rw [hdiag i j hij h, zero_mul]
        rw [h0, smul_zero, smul_zero]
    · by_cases h : b = j ∧ a = s
      · obtain ⟨rfl, rfl⟩ := h
        rcases eq_or_ne i a with rfl | hia
        · simp [hself, hoff, hda, glRDiag, glROff, hlt.not_gt, hne, hex]
        rcases eq_or_ne i b with rfl | hib
        · simp [hself, hoff, hdb, glRDiag, glROff, hlt.not_gt, hne.symm, hye]
        · simp [hself, hoff, hdc i hia hib, hdiag i a hia (fun h => hib h.1.symm), glRDiag, hia,
            hib]
      · have h0 : shear a b x y e i s * shear a b x y e j i = 0 := by
          rcases eq_or_ne i s with rfl | his
          · rw [hdiag j i hjs h, mul_zero]
          by_cases h' : b = i ∧ a = s
          · rw [hdiag j i (fun e => h ⟨h'.1.trans e.symm, h'.2⟩) (fun e => h ⟨e.1, h'.2⟩), mul_zero]
          · rw [hdiag i s his h', zero_mul]
        rw [h0, hdiag j s hjs h]
        simp
  · by_cases h : b = i ∧ a = r
    · obtain ⟨rfl, rfl⟩ := h
      rcases eq_or_ne j s with rfl | hjs
      · rcases eq_or_ne j a with rfl | hja
        · simp only [hself, hoff, hda, glRDiag, glROff, hlt, hne.symm, if_true, if_false, lt_irrefl,
            one_smul, zero_smul, add_zero]
          rw [hex, smul_smul, smul_smul, sub_mul, hq]
          module
        rcases eq_or_ne j b with rfl | hjb
        · simp only [hself, hoff, hdb, glRDiag, glROff, hlt, hne, if_true, if_false, lt_irrefl,
            one_smul, zero_smul, add_zero]
          rw [hye, smul_smul, smul_smul, sub_mul, hq]
          module
        · simp [hself, hoff, hdc j hja hjb, hdiag j a hja (fun h => hjb h.1.symm), glRDiag,
            Ne.symm hja, Ne.symm hjb]
      · by_cases h : b = j ∧ a = s
        · obtain ⟨rfl, rfl⟩ := h
          simp [glRDiag, glROff]
        · rw [hdiag j s hjs h, zero_mul, mul_zero, smul_zero, smul_zero, zero_add, zero_add]
          rcases eq_or_ne b s with rfl | hbs
          · rcases eq_or_ne j a with rfl | hja
            · rfl
            · rw [hdiag j a hja fun h => hjs h.1.symm, mul_zero, smul_zero, smul_zero]
          · rcases eq_or_ne a s with rfl | has
            · rcases eq_or_ne j b with rfl | hjb
              · exact absurd ⟨rfl, rfl⟩ h
              · rw [hdiag j a hjs fun h => hjb h.1.symm, mul_zero, smul_zero, smul_zero]
            · rw [hdiag b s hbs fun h => has h.2, zero_mul, smul_zero, smul_zero]
    · rw [hdiag i r hir h, zero_mul, mul_zero, smul_zero, smul_zero, zero_add, zero_add]
      by_cases hjr : b = j ∧ a = r
      · obtain ⟨rfl, rfl⟩ := hjr
        rcases eq_or_ne i s with rfl | his
        · simp only [glROff, (hadj i hir fun e => h ⟨e.symm, rfl⟩).1]
        · rw [hdiag i s his fun e => h ⟨e.1, rfl⟩, zero_mul, smul_zero, smul_zero]
      rcases eq_or_ne j r with rfl | hjr'
      · rcases eq_or_ne i s with rfl | his
        · rfl
        by_cases hs : b = i ∧ a = s
        · obtain ⟨rfl, rfl⟩ := hs
          simp only [glROff, (hadj j (fun e => h ⟨rfl, e.symm⟩) hir.symm).2]
        · rw [hdiag i s his hs, zero_mul, smul_zero, smul_zero]
      · rw [hdiag j r hjr' hjr, mul_zero, smul_zero, smul_zero]

/-- **A shear is exchanged with itself** by the R-matrix. -/
theorem exch_shear (hab : (b : ℕ) = a + 1) (hxy : x * y = 1) (hyx : y * x = 1)
    (hye : y * e = (q : k) • (e * y)) :
    Exch (rMat q N) (rMat q⁻¹ N) (shear a b x y e) (shear a b y x (-((↑q⁻¹ : k) • e)))
      (shear a b x y e) (shear a b y x (-((↑q⁻¹ : k) • e))) := by
  have hne : a ≠ b := fun h => by simp [h] at hab
  have hq : (↑q⁻¹ : k) * q = 1 := q.inv_mul
  have h₁ : shear a b x y e * shear a b y x (-((↑q⁻¹ : k) • e)) = 1 := by
    refine shear_mul hne hxy hyx ?_
    rw [mul_neg, mul_smul_comm, hye, smul_smul, hq, one_smul, add_neg_cancel]
  have h₂ : shear a b y x (-((↑q⁻¹ : k) • e)) * shear a b x y e = 1 := by
    refine shear_mul hne hyx hxy ?_
    rw [neg_mul, smul_mul_assoc, mul_eq_smul_of_inverse hxy hyx hye, smul_smul, hq, one_smul,
      neg_add_cancel]
  refine ⟨?_, rMat_mul_inv q N, rMat_inv_mul q N, h₁, h₂, h₁, h₂⟩
  ext ⟨i, j⟩ ⟨r, s⟩
  rw [Matrix.mul_assoc, rMat_mul_apply, mul_rMat_apply, legTwo_mul_legOne_apply,
    legTwo_mul_legOne_apply, legOne_mul_legTwo_apply, legOne_mul_legTwo_apply]
  exact shear_exchange hab hxy hyx hye i j r s

end FurtherTheorems.QuiverCentre

end
