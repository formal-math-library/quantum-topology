/-
Symmetric integer matrices reduced by bordering.
-/
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Bordered symmetric matrices

Bordering a symmetric matrix `A` by a vector `v` and a number `a` gives a determinant linear in
`a` with slope `det A`.  If `det A` does not divide the constant term for some `v`, two
neighbouring borders have smaller determinants which add up to `|det A|`.  If it does for every
`v` and `det A` is no unit, then after bordering by `0` and `2` there are two neighbouring borders
of determinant `± det A` for which a further vector is of the first kind.  So a property which
passes from two such neighbours to the matrix holds for all non-singular symmetric matrices once
it holds for the unimodular ones.

## Main results

* `FloerTheory.UpperBound.det_bordered_mul`: the determinant of a bordered matrix.
* `FloerTheory.UpperBound.forall_of_bordered`: the induction.
-/

open Matrix

noncomputable section

namespace FloerTheory.UpperBound

variable {m : ℕ}

/-- The symmetric matrix `A` bordered by the vector `v` and the number `a`, last. -/
def bordered (A : Matrix (Fin m) (Fin m) ℤ) (v : Fin m → ℤ) (a : ℤ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℤ :=
  Matrix.of (Fin.snoc (fun i => Fin.snoc (A i) (v i)) (Fin.snoc v a))

@[simp]
theorem bordered_castSucc_castSucc (A : Matrix (Fin m) (Fin m) ℤ) (v : Fin m → ℤ) (a : ℤ)
    (i j : Fin m) : bordered A v a i.castSucc j.castSucc = A i j := by
  simp [bordered]

@[simp]
theorem bordered_castSucc_last (A : Matrix (Fin m) (Fin m) ℤ) (v : Fin m → ℤ) (a : ℤ)
    (i : Fin m) : bordered A v a i.castSucc (Fin.last m) = v i := by
  simp [bordered]

@[simp]
theorem bordered_last_castSucc (A : Matrix (Fin m) (Fin m) ℤ) (v : Fin m → ℤ) (a : ℤ)
    (j : Fin m) : bordered A v a (Fin.last m) j.castSucc = v j := by
  simp [bordered]

@[simp]
theorem bordered_last_last (A : Matrix (Fin m) (Fin m) ℤ) (v : Fin m → ℤ) (a : ℤ) :
    bordered A v a (Fin.last m) (Fin.last m) = a := by
  simp [bordered]

/-- A bordered symmetric matrix is symmetric. -/
theorem isSymm_bordered {A : Matrix (Fin m) (Fin m) ℤ} (hA : A.IsSymm) (v : Fin m → ℤ) (a : ℤ) :
    (bordered A v a).IsSymm := by
  refine Matrix.IsSymm.ext fun i j => ?_
  induction i using Fin.lastCases with
  | last => induction j using Fin.lastCases <;> simp
  | cast i =>
    induction j using Fin.lastCases with
    | last => simp
    | cast j => simp [hA.apply i j]

/-- **The determinant of a bordered matrix.**  If `A u = s v` then `s` times the determinant is
`det A * (s a - v u)`. -/
theorem det_bordered_mul {A : Matrix (Fin m) (Fin m) ℤ} {v u : Fin m → ℤ} {s : ℤ}
    (h : A *ᵥ u = s • v) (a : ℤ) :
    s * (bordered A v a).det = A.det * (s * a - v ⬝ᵥ u) := by
  let e : Fin (m + 1) ≃ Fin m ⊕ Fin 1 := finSumFinEquiv.symm
  have hB : (bordered A v a).submatrix e.symm e.symm = fromBlocks A
      (Matrix.of fun i _ => v i) (Matrix.of fun _ j => v j) (Matrix.of fun _ _ => a) := by
    have hl : ∀ i, (finSumFinEquiv (Sum.inl i : Fin m ⊕ Fin 1)) = i.castSucc := fun _ => rfl
    have hr : ∀ k, (finSumFinEquiv (Sum.inr k : Fin m ⊕ Fin 1)) = Fin.last m := fun k => by
      ext; simp
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> simp [e, hl, hr]
  have hprod : fromBlocks A (Matrix.of fun i (_ : Fin 1) => v i)
      (Matrix.of fun (_ : Fin 1) j => v j) (Matrix.of fun (_ _ : Fin 1) => a) *
      fromBlocks 1 (Matrix.of fun i (_ : Fin 1) => -u i) 0 (Matrix.of fun _ _ => s) =
      fromBlocks A 0 (Matrix.of fun _ j => v j) (Matrix.of fun _ _ => s * a - v ⬝ᵥ u) := by
    rw [fromBlocks_multiply]
    have hrow : ∀ i, ∑ j, A i j * u j = s * v i := fun i => congrFun h i
    congr 1
    · simp
    · ext i k
      simp [Matrix.mul_apply, hrow i, mul_comm s]
    · simp
    · ext i k
      simp [Matrix.mul_apply, dotProduct]
      ring
  have := congrArg Matrix.det hprod
  rw [det_mul, det_fromBlocks_zero₂₁, det_fromBlocks_zero₁₂, det_one, one_mul, ← hB,
    det_submatrix_equiv_self, det_fin_one, det_fin_one] at this
  simp only [Matrix.of_apply] at this
  rw [← this, mul_comm]

/-- The determinant of a bordered matrix, with the adjugate. -/
theorem det_bordered {A : Matrix (Fin m) (Fin m) ℤ} (hA : A.det ≠ 0) (v : Fin m → ℤ) (a : ℤ) :
    (bordered A v a).det = A.det * a - v ⬝ᵥ (A.adjugate *ᵥ v) := by
  refine mul_left_cancel₀ hA (det_bordered_mul ?_ a)
  rw [mulVec_mulVec, mul_adjugate, smul_mulVec, one_mulVec]

/-- Bordering by a vector which is not of the second kind gives two smaller neighbours. -/
theorem exists_bordered_split {A : Matrix (Fin m) (Fin m) ℤ} (hA : A.det ≠ 0) {v : Fin m → ℤ}
    {c : ℤ} (hv : ¬ A.det ∣ (bordered A v c).det) :
    ∃ a : ℤ, (bordered A v a).det ≠ 0 ∧ (bordered A v (a + 1)).det ≠ 0 ∧
      (bordered A v a).det.natAbs + (bordered A v (a + 1)).det.natAbs = A.det.natAbs := by
  rw [det_bordered hA] at hv
  have hdvd : ¬ A.det ∣ v ⬝ᵥ (A.adjugate *ᵥ v) := fun h =>
    hv (dvd_sub (dvd_mul_right _ _) h)
  set w := v ⬝ᵥ (A.adjugate *ᵥ v)
  set D := A.det
  have hr : 0 < w % D := lt_of_le_of_ne (Int.emod_nonneg _ hA)
    fun h => hdvd (Int.dvd_of_emod_eq_zero h.symm)
  have hlt : w % D < |D| := Int.emod_lt_abs _ hA
  have hdiv : D * (w / D) + w % D = w := Int.mul_ediv_add_emod w D
  rcases hA.lt_or_gt with hD | hD
  · rw [abs_of_neg hD] at hlt
    refine ⟨w / D - 1, ?_⟩
    rw [det_bordered hA, det_bordered hA,
      show D * (w / D - 1) - w = -D - w % D by linear_combination hdiv,
      show D * (w / D - 1 + 1) - w = -(w % D) by linear_combination hdiv]
    omega
  · rw [abs_of_pos hD] at hlt
    refine ⟨w / D, ?_⟩
    rw [det_bordered hA, det_bordered hA,
      show D * (w / D) - w = -(w % D) by linear_combination hdiv,
      show D * (w / D + 1) - w = D - w % D by linear_combination hdiv]
    omega

/-- A non-unimodular matrix all whose diagonal adjugate entries are multiples of the determinant
has another entry which is not. -/
theorem exists_not_dvd_adjugate {A : Matrix (Fin m) (Fin m) ℤ} (hA : A.det ≠ 0)
    (h1 : A.det.natAbs ≠ 1) : ∃ i j, ¬ A.det ∣ A.adjugate i j := by
  by_contra h
  push Not at h
  choose X hX using h
  refine h1 ?_
  have hAX : A * Matrix.of X = 1 := by
    have := mul_adjugate A
    rw [show A.adjugate = A.det • Matrix.of X from Matrix.ext fun i j => hX i j,
      Matrix.mul_smul] at this
    exact smul_right_injective _ hA this
  have := congrArg Matrix.det hAX
  rw [det_mul, det_one] at this
  exact Int.isUnit_iff_natAbs_eq.1 (IsUnit.of_mul_eq_one _ this)

/-- **Reduction of the second kind.**  If every vector is of the second kind, the matrix bordered
by `0` and `2` has two neighbouring borders with the same determinant as the matrix up to sign,
each with a vector of the first kind. -/
theorem exists_bordered_two_split {A : Matrix (Fin m) (Fin m) ℤ} (hA : A.IsSymm) (h0 : A.det ≠ 0)
    (h1 : A.det.natAbs ≠ 1) (h2 : ∀ v c, A.det ∣ (bordered A v c).det) :
    ∃ (v : Fin (m + 1) → ℤ) (a : ℤ) (x : Fin (m + 1 + 1) → ℤ) (c : ℤ),
      ∀ b ∈ ({a, a + 1} : Set ℤ),
        (bordered (bordered A 0 2) v b).det.natAbs = A.det.natAbs ∧
          ¬ (bordered (bordered A 0 2) v b).det ∣
            (bordered (bordered (bordered A 0 2) v b) x c).det := by
  obtain ⟨i, j, hij⟩ := exists_not_dvd_adjugate h0 h1
  set D := A.det with hD
  set C := A.adjugate with hC
  have hCs : C j i = C i j := (hA.adjugate).apply i j
  have hquad : ∀ v, D ∣ v ⬝ᵥ (C *ᵥ v) := fun v => by
    have := h2 v 0
    rwa [det_bordered h0, mul_zero, zero_sub, dvd_neg] at this
  have hii : ∀ k, D ∣ C k k := fun k => by simpa using hquad (Pi.single k 1)
  obtain ⟨k, hk⟩ := hii i
  obtain ⟨l, hl⟩ := hii j
  obtain ⟨t, ht⟩ : D ∣ 2 * C i j := by
    have h := hquad (Pi.single i 1 + Pi.single j 1)
    rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add] at h
    simp only [single_one_dotProduct, mulVec_single_one] at h
    have h' : D ∣ C i i + C i j + (C j i + C j j) := by simpa using h
    rw [hCs, hk, hl] at h'
    have := dvd_sub h' (dvd_add (dvd_mul_right D k) (dvd_mul_right D l))
    rwa [show D * k + C i j + (C i j + D * l) - (D * k + D * l) = 2 * C i j by ring] at this
  have hAC : ∀ p q, ∑ r, A p r * C r q = if p = q then D else 0 := fun p q => by
    have := congrFun (congrFun (mul_adjugate A) p) q
    simpa [Matrix.mul_apply, Matrix.one_apply] using this
  have h02 : (bordered A 0 2).det = 2 * D := by
    rw [det_bordered h0]
    simp [mul_comm, hD]
  refine ⟨Fin.snoc (Pi.single i 1) 1, k,
    Fin.snoc (Fin.snoc (Pi.single j 1) 0) 0, 0, fun b hb => ?_⟩
  obtain ⟨ε, hε, hbe⟩ : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ 2 * (b - k) - 1 = ε := by
    rcases hb with rfl | rfl
    · exact ⟨-1, Or.inr rfl, by ring⟩
    · exact ⟨1, Or.inl rfl, by ring⟩
  set A₂ := bordered A 0 2
  set B := bordered A₂ (Fin.snoc (Pi.single i 1) 1) b
  have hu₂ : A₂ *ᵥ Fin.snoc (fun p => 2 * C p i) D = (2 * D) • Fin.snoc (Pi.single i 1) 1 := by
    funext p
    induction p using Fin.lastCases with
    | last => simp [A₂, mulVec, dotProduct, Fin.sum_univ_castSucc, mul_comm]
    | cast p =>
      simp [A₂, mulVec, dotProduct, Fin.sum_univ_castSucc, mul_left_comm _ (2 : ℤ),
        ← Finset.mul_sum, hAC, Pi.single_apply]
  have hBdet : B.det = ε * D := by
    have h := det_bordered_mul hu₂ b
    rw [h02] at h
    have hdot : Fin.snoc (Pi.single i 1) 1 ⬝ᵥ Fin.snoc (fun p => 2 * C p i) D = 2 * C i i + D := by
      simp [dotProduct, Fin.sum_univ_castSucc, Pi.single_apply]
    rw [hdot, hk] at h
    refine mul_left_cancel₀ (mul_ne_zero two_ne_zero h0) (h.trans ?_)
    linear_combination 2 * D * D * hbe
  refine ⟨by rw [hBdet]; rcases hε with rfl | rfl <;> simp, fun hdvd => ?_⟩
  have hee : ε * ε = 1 := by rcases hε with rfl | rfl <;> ring
  have hu : B *ᵥ Fin.snoc (Fin.snoc (fun p => C p j + ε * t * C p i) (ε * C i j)) (-(ε * D * t)) =
      D • Fin.snoc (Fin.snoc (Pi.single j 1) 0) 0 := by
    funext p
    induction p using Fin.lastCases with
    | last =>
      simp [B, mulVec, dotProduct, Fin.sum_univ_castSucc, Pi.single_apply]
      rw [hk]
      linear_combination -(C i j) * hee - ε * C i j * hbe + ε * (b - k) * ht
    | cast p =>
      induction p using Fin.lastCases with
      | last =>
        simp [B, A₂, mulVec, dotProduct, Fin.sum_univ_castSucc]
        linear_combination ε * ht
      | cast p =>
        simp [B, A₂, mulVec, dotProduct, Fin.sum_univ_castSucc, mul_add, Finset.sum_add_distrib,
          mul_left_comm _ (ε * t), ← Finset.mul_sum, hAC, Pi.single_apply]
        split_ifs <;> ring
  have h := det_bordered_mul hu 0
  have hdot : Fin.snoc (Fin.snoc (Pi.single j 1) 0) 0 ⬝ᵥ
      Fin.snoc (Fin.snoc (fun p => C p j + ε * t * C p i) (ε * C i j)) (-(ε * D * t)) =
        C j j + ε * t * C j i := by
    simp [dotProduct, Fin.sum_univ_castSucc, Pi.single_apply]
  rw [hdot, hBdet, hCs, hl] at h
  obtain ⟨z, hz⟩ := hdvd
  rw [hBdet] at hz
  rw [hz] at h
  have h' : D * z = -(D * l + ε * t * C i j) := by
    have hne : ε * D ≠ 0 := mul_ne_zero (by rcases hε with rfl | rfl <;> simp) h0
    refine mul_left_cancel₀ hne ?_
    linear_combination h
  have ht2 : t * t = 2 * (-ε * (z + l)) := by
    refine mul_left_cancel₀ h0 ?_
    linear_combination 2 * ε * h' + (-t) * ht - 2 * t * C i j * hee
  have hteven : Even t := (Int.even_mul.1 ⟨-ε * (z + l), by rw [ht2]; ring⟩).elim id id
  obtain ⟨y, hy⟩ := hteven
  refine hij ⟨y, ?_⟩
  refine mul_left_cancel₀ (two_ne_zero (α := ℤ)) ?_
  linear_combination ht + D * hy

/-- **The induction on bordered matrices.**  A property of symmetric integer matrices which holds
for the unimodular ones, passes to a matrix from two neighbouring borders whose determinants add
up to its own, and to a matrix from its border by `0` and `2`, holds for all non-singular ones. -/
theorem forall_of_bordered {R : ∀ m : ℕ, Matrix (Fin m) (Fin m) ℤ → Prop}
    (hunit : ∀ m A, A.IsSymm → A.det.natAbs = 1 → R m A)
    (htri : ∀ m A v a, A.IsSymm → A.det ≠ 0 → (bordered A v a).det ≠ 0 →
      (bordered A v (a + 1)).det ≠ 0 →
      (bordered A v a).det.natAbs + (bordered A v (a + 1)).det.natAbs = A.det.natAbs →
      R (m + 1) (bordered A v a) → R (m + 1) (bordered A v (a + 1)) → R m A)
    (htwo : ∀ m A, A.IsSymm → A.det ≠ 0 → R (m + 1) (bordered A 0 2) → R m A)
    {m : ℕ} {A : Matrix (Fin m) (Fin m) ℤ} (hA : A.IsSymm) (hdet : A.det ≠ 0) : R m A := by
  suffices ∀ h, ∀ m (A : Matrix (Fin m) (Fin m) ℤ), A.IsSymm → A.det ≠ 0 → A.det.natAbs = h →
      R m A from this _ m A hA hdet rfl
  intro h
  induction h using Nat.strong_induction_on with
  | _ h ih =>
  have first : ∀ m (A : Matrix (Fin m) (Fin m) ℤ), A.IsSymm → A.det ≠ 0 → A.det.natAbs = h →
      (∃ v c, ¬ A.det ∣ (bordered A v c).det) → R m A := by
    intro m A hA h0 hh ⟨v, c, hv⟩
    obtain ⟨a, ha, ha', hsum⟩ := exists_bordered_split h0 hv
    exact htri m A v a hA h0 ha ha' hsum
      (ih _ (by have := Int.natAbs_pos.2 ha'; omega) _ _ (isSymm_bordered hA v a) ha rfl)
      (ih _ (by have := Int.natAbs_pos.2 ha; omega) _ _ (isSymm_bordered hA v _) ha' rfl)
  intro m A hA h0 hh
  by_cases h1 : A.det.natAbs = 1
  · exact hunit m A hA h1
  by_cases hv : ∃ v c, ¬ A.det ∣ (bordered A v c).det
  · exact first m A hA h0 hh hv
  push Not at hv
  obtain ⟨v, a, x, c, hB⟩ := exists_bordered_two_split hA h0 h1 hv
  have h02 : (bordered A 0 2).det = 2 * A.det := by
    rw [det_bordered h0]
    simp [mul_comm]
  have hne : ∀ b ∈ ({a, a + 1} : Set ℤ), (bordered (bordered A 0 2) v b).det ≠ 0 := fun b hb =>
    Int.natAbs_ne_zero.1 ((hB b hb).1 ▸ Int.natAbs_ne_zero.2 h0)
  refine htwo m A hA h0 (htri _ _ v a (isSymm_bordered hA _ _) ?_ (hne a (by simp))
    (hne (a + 1) (by simp)) ?_ ?_ ?_)
  · rw [h02]
    exact mul_ne_zero two_ne_zero h0
  · rw [(hB a (by simp)).1, (hB (a + 1) (by simp)).1, h02, Int.natAbs_mul]
    ring
  all_goals
    refine first _ _ (isSymm_bordered (isSymm_bordered hA _ _) _ _) (hne _ (by simp))
      ((hB _ (by simp)).1.trans hh) ⟨x, c, (hB _ (by simp)).2⟩

end FloerTheory.UpperBound

end
