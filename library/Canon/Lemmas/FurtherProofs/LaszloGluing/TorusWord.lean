/-
Words that add columns and words of the torus.
-/
import Canon.Lemmas.QuantisationTheory.ThetaGluing.Rotation

/-!
# Words that change one column

Let `i₀` be a column. The root factors `1 + a sᵐ E_{i i₀}` with `i ≠ i₀` commute, and a word of them
is the unit plus the sum of the terms (`LaszloRoute.loopMatrix_columnFactor`). The torus element
with `s^(-n(N-1))` in the place `i₀` and `sⁿ` in all the others is a word too, since
`diag(t, t⁻¹)` is a product of six elementary matrices (`LaszloRoute.loopMatrix_poleWord`).

## Main results

* `LaszloRoute.loopMatrix_columnFactor`: the loop of a word that changes one column;
* `LaszloRoute.loopMatrix_poleWord`: the loop of the word of a torus element.
-/

noncomputable section

open QuantumRep.SUn QuantisationTheory.ThetaGluing

namespace LaszloRoute

variable {N : ℕ}

/-- The loop of a word has determinant one. -/
theorem det_loopMatrix (w : List (RootFactor N)) (s : ℂ) : (loopMatrix w s).det = 1 := by
  induction w with
  | nil => simp [loopMatrix]
  | cons f w ih =>
    obtain ⟨p, m, a⟩ := f
    rw [loopMatrix, Matrix.det_mul, ih, mul_one]
    exact Matrix.det_transvection_of_ne _ _ p.2 _

variable {i₀ : Fin N}

/-- The root factor that adds a multiple of the column `i` to the column `i₀`. -/
def columnFactor (i : {i // i ≠ i₀}) (m : ℤ) (a : ℂ) : RootFactor N :=
  (⟨(i, i₀), i.2⟩, m, a)

/-- The loop of a word that changes one column is a sum. -/
theorem loopMatrix_columnFactor (l : List ({i // i ≠ i₀} × ℤ × ℂ)) (s : ℂ) :
    loopMatrix (l.map fun f => columnFactor f.1 f.2.1 f.2.2) s =
      1 + (l.map fun f => Matrix.single (f.1 : Fin N) i₀ (f.2.2 * s ^ f.2.1)).sum := by
  induction l with
  | nil => simp [loopMatrix]
  | cons f l ih =>
    have h1 : ∀ a : ℂ, Matrix.single (f.1 : Fin N) i₀ a *
        (l.map fun f => Matrix.single (f.1 : Fin N) i₀ (f.2.2 * s ^ f.2.1)).sum = 0 := fun a => by
      rw [← List.sum_map_mul_left]
      refine List.sum_eq_zero fun M hM => ?_
      obtain ⟨f', -, rfl⟩ := List.mem_map.1 hM
      exact Matrix.single_mul_single_of_ne _ _ _ _ f'.1.2.symm _
    rw [List.map_cons, columnFactor, loopMatrix, ih, List.map_cons, List.sum_cons, mul_add, mul_one,
      add_mul, one_mul, h1, add_zero, add_assoc]

/-- Six factors with the product of a torus element. -/
theorem torus_mul_eq {R : Type*} [Ring R] [Algebra ℂ R] {a b : R} (ha : a * a = 0) (hb : b * b = 0)
    (hab : a * b * a = a) (hba : b * a * b = b) {t : ℂ} (ht : t ≠ 0) :
    (1 + t • a) * ((1 - t⁻¹ • b) * ((1 + t • a) * ((1 - a) * ((1 + b) * (1 - a))))) =
      1 + (t - 1) • (a * b) + (t⁻¹ - 1) • (b * a) := by
  have h1 : ∀ t : ℂ, t ≠ 0 → (1 + t • a) * ((1 - t⁻¹ • b) * (1 + t • a)) =
      1 - a * b - b * a + t • a - t⁻¹ • b := fun t ht => by
    simp only [mul_add, add_mul, mul_sub, sub_mul, mul_one, one_mul, smul_mul_assoc, mul_smul_comm,
      ha, ← mul_assoc, hab, smul_zero]
    match_scalars
    all_goals field_simp
    all_goals ring
  have h2 : (1 - a) * ((1 + b) * (1 - a)) = 1 - a * b - b * a - a + b := by
    simpa [sub_eq_add_neg, inv_neg] using h1 (-1) (by norm_num)
  have h3 : ∀ x, x * a * a = 0 ∧ x * b * b = 0 ∧ x * a * b * a = x * a ∧ x * b * a * b = x * b :=
    fun x => ⟨by rw [mul_assoc, ha, mul_zero], by rw [mul_assoc, hb, mul_zero],
      by rw [mul_assoc, mul_assoc, ← mul_assoc a, hab],
      by rw [mul_assoc, mul_assoc, ← mul_assoc b, hba]⟩
  rw [← mul_assoc (1 - t⁻¹ • b), ← mul_assoc (1 + t • a), h1 t ht, h2]
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_one, one_mul, smul_mul_assoc, ← mul_assoc,
    ha, hb, hab, hba, h3, smul_zero, zero_mul]
  module

/-- The word of the torus element with `sⁿ` in the place `i` and `s⁻ⁿ` in the place `i₀`. -/
def torusWord (n : ℕ) (i : {i // i ≠ i₀}) : List (RootFactor N) :=
  let p : {p : Fin N × Fin N // p.1 ≠ p.2} := ⟨(i, i₀), i.2⟩
  let q : {p : Fin N × Fin N // p.1 ≠ p.2} := ⟨(i₀, i), i.2.symm⟩
  [(p, n, 1), (q, -n, -1), (p, n, 1), (p, 0, -1), (q, 0, 1), (p, 0, -1)]

/-- The loop of the word of a torus element. -/
theorem loopMatrix_torusWord (n : ℕ) (i : {i // i ≠ i₀}) {s : ℂ} (hs : s ≠ 0) :
    loopMatrix (torusWord n i) s = Matrix.diagonal fun k : Fin N =>
      if k = i then s ^ n else if k = i₀ then (s ^ n)⁻¹ else 1 := by
  set a := Matrix.single (i : Fin N) i₀ (1 : ℂ) with ha
  set b := Matrix.single i₀ (i : Fin N) (1 : ℂ) with hb
  have h1 : ∀ c : ℂ, Matrix.single (i : Fin N) i₀ c = c • a := fun c => by simp [ha]
  have h2 : ∀ c : ℂ, Matrix.single i₀ (i : Fin N) c = c • b := fun c => by simp [hb]
  have haa : a * a = 0 := Matrix.single_mul_single_of_ne _ _ _ _ i.2.symm _
  have hbb : b * b = 0 := Matrix.single_mul_single_of_ne _ _ _ _ i.2 _
  have hab : a * b * a = a := by simp [ha, hb]
  have hba : b * a * b = b := by simp [ha, hb]
  have e := torus_mul_eq haa hbb hab hba (pow_ne_zero n hs)
  have e1 : loopMatrix (torusWord n i) s = _ := Eq.trans (by
    simp only [torusWord, loopMatrix, h1, h2]
    simp [sub_eq_add_neg]) e
  have h3 : a * b = Matrix.diagonal (Pi.single (i : Fin N) 1) := by
    rw [Matrix.diagonal_single, ha, hb, Matrix.single_mul_single_same, one_mul]
  have h4 : b * a = Matrix.diagonal (Pi.single i₀ 1) := by
    rw [Matrix.diagonal_single, ha, hb, Matrix.single_mul_single_same, one_mul]
  rw [e1, h3, h4, ← Matrix.diagonal_one, ← Matrix.diagonal_smul, ← Matrix.diagonal_smul,
    Matrix.diagonal_add, Matrix.diagonal_add]
  congr 1
  funext k
  by_cases h5 : k = i
  · simp [h5, i.2]
  · by_cases h6 : k = i₀
    · simp [h6, i.2.symm]
    · simp [h5, h6]

/-- The loop of a concatenation of words is the product of their loops. -/
theorem loopMatrix_flatMap {α : Type*} (l : List α) (f : α → List (RootFactor N)) (s : ℂ) :
    loopMatrix (l.flatMap f) s = (l.map fun x => loopMatrix (f x) s).prod := by
  induction l with
  | nil => simp [loopMatrix]
  | cons x l ih => rw [List.flatMap_cons, loopMatrix_append, ih, List.map_cons, List.prod_cons]

variable (i₀) in
/-- The word of the torus element with `s^(-n(N-1))` in the place `i₀` and `sⁿ` elsewhere. -/
def poleWord (n : ℕ) : List (RootFactor N) :=
  (Finset.univ : Finset {i // i ≠ i₀}).toList.flatMap (torusWord n)

/-- The loop of `poleWord`. -/
theorem loopMatrix_poleWord (n : ℕ) {s : ℂ} (hs : s ≠ 0) :
    loopMatrix (poleWord i₀ n) s = Matrix.diagonal fun k : Fin N =>
      if k = i₀ then ((s ^ n) ^ (N - 1))⁻¹ else s ^ n := by
  let d : {i // i ≠ i₀} → Fin N → ℂ := fun i k =>
    if k = i then s ^ n else if k = i₀ then (s ^ n)⁻¹ else 1
  have h1 : (fun i : {i // i ≠ i₀} => loopMatrix (torusWord n i) s) =
      Matrix.diagonalRingHom (Fin N) ℂ ∘ d := funext fun i => loopMatrix_torusWord n i hs
  rw [poleWord, loopMatrix_flatMap, h1, ← List.map_map, List.prod_hom, Finset.prod_map_toList]
  refine congrArg Matrix.diagonal (funext fun k => ?_)
  rw [Finset.prod_apply]
  by_cases hk : k = i₀
  · have h2 : ∀ i : {i // i ≠ i₀}, d i k = (s ^ n)⁻¹ := fun i => by
      simp [d, hk, i.2.symm]
    refine (Finset.prod_congr rfl fun i _ => h2 i).trans ?_
    rw [if_pos hk, Finset.prod_const, Finset.card_univ, Fintype.card_subtype_compl,
      Fintype.card_fin, Fintype.card_subtype_eq, inv_pow]
  · have h2 : ∀ i : {i // i ≠ i₀}, d i k = if i = ⟨k, hk⟩ then s ^ n else 1 := fun i =>
      if_congr (by rw [Subtype.ext_iff, eq_comm]) rfl (if_neg hk)
    refine (Finset.prod_congr rfl fun i _ => h2 i).trans ?_
    rw [if_neg hk, Finset.prod_ite_eq' Finset.univ, if_pos (Finset.mem_univ _)]

end LaszloRoute

end
