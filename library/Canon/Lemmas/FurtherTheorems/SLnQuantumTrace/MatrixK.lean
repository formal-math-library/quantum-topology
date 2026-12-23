/-
The balanced Fock–Goncharov algebra of ideal triangles by the matrix K.
-/
import Canon.Lemmas.FurtherTheorems.SLnQuantumTrace.TriangleTrace

/-!
# The balanced Fock–Goncharov algebra by the matrix `K`

The rows of the matrix `K` of the `n`-triangulated triangle are a basis of the balanced exponents.
So, for ideal triangles, the balanced Fock–Goncharov algebra is the image of the `A`-version quantum
torus under the embedding that sends its monomials to those of the rows of `K`.

## Main results

* `FurtherTheorems.SLnQuantumTrace.coMatrix_mul_rowMatrix`: the inverse of `K` up to the factor `n`.
* `FurtherTheorems.SLnQuantumTrace.mem_balancedExponents_iff_existsUnique`: the rows are a basis.
* `FurtherTheorems.SLnQuantumTrace.exists_injective_range_eq_balanced`: the embedding.
-/

open Function Surface Skein FurtherNotions.TriangleTrace

namespace FurtherTheorems.SLnQuantumTrace

variable {n : ℕ}

/-- The matrix `K` by minima. -/
theorem matrixK_eq_min {v : Fin 3 → ℕ} (hv : v 0 + v 1 + v 2 = n) (b : SmallVertex n) :
    matrixK v b = n * min (min (v 0 : ℤ) (b.1 0 : ℕ)) ((b.1 0 : ℕ) + (b.1 2 : ℕ) - v 2) -
      v 0 * (b.1 0 : ℕ) + v 2 * (b.1 1 : ℕ) := by
  obtain ⟨b, hb⟩ := b
  have hn : (n : ℤ) = v 0 + v 1 + v 2 := by exact_mod_cast hv.symm
  have hn' : (n : ℤ) = (b 0 : ℕ) + (b 1 : ℕ) + (b 2 : ℕ) := by exact_mod_cast hb.symm
  unfold matrixK
  dsimp only
  split_ifs with h1 h2
  · have : min (min (v 0 : ℤ) (b 0 : ℕ)) ((b 0 : ℕ) + (b 2 : ℕ) - v 2) = (b 0 : ℕ) := by omega
    rw [this]
    linear_combination -((b 0 : ℕ) : ℤ) * hn
  · have : min (min (v 0 : ℤ) (b 0 : ℕ)) ((b 0 : ℕ) + (b 2 : ℕ) - v 2) = v 0 := by omega
    rw [this]
    linear_combination -((v 0 : ℕ) : ℤ) * hn'
  · have : min (min (v 0 : ℤ) (b 0 : ℕ)) ((b 0 : ℕ) + (b 2 : ℕ) - v 2) =
        (b 0 : ℕ) + (b 2 : ℕ) - v 2 := by omega
    rw [this]
    have : (v 1 : ℤ) = n - v 0 - v 2 := by omega
    rw [this]
    linear_combination ((v 2 : ℕ) : ℤ) * hn'

/-- The sum over the small vertices with given coordinates; the rows of the corners vanish. -/
theorem sum_ite_matrixK {p : SmallVertex n → Prop} [DecidablePred p] {x z y : ℕ}
    (e : x + z + y = n) (b : SmallVertex n)
    (h : ∀ u, p u ↔ (u.1 0 : ℕ) = x ∧ (u.1 1 : ℕ) = z ∧ (u.1 2 : ℕ) = y) :
    ∑ u, (if p u then matrixK (fun a => u.1 a) b else 0) = matrixK ![x, z, y] b := by
  by_cases hn : x < n ∧ z < n ∧ y < n
  · have h' : ∀ u, p u ↔ u = ⟨![⟨x, hn.1⟩, ⟨z, hn.2.1⟩, ⟨y, hn.2.2⟩], e⟩ := fun u => by
      rw [h, Subtype.ext_iff, funext_iff, Fin.forall_fin_succ, Fin.forall_fin_two]
      simp [Fin.ext_iff]
    simp only [h', Finset.sum_ite_eq', Finset.mem_univ, if_true]
    congr 1
    ext a
    fin_cases a <;> rfl
  · rw [Finset.sum_eq_zero fun u _ => if_neg fun hu => hn ?_, eq_comm, matrixK_eq_min e]
    · obtain ⟨b, hb⟩ := b
      have hn' : (n : ℤ) = (b 0 : ℕ) + (b 1 : ℕ) + (b 2 : ℕ) := by exact_mod_cast hb.symm
      simp only [Matrix.cons_val]
      obtain ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ :
          x = n ∧ z = 0 ∧ y = 0 ∨ x = 0 ∧ z = n ∧ y = 0 ∨ x = 0 ∧ z = 0 ∧ y = n := by omega
      · rw [show min (min (x : ℤ) (b 0 : ℕ)) ((b 0 : ℕ) + (b 2 : ℕ) - (0 : ℕ)) = (b 0 : ℕ) by omega]
        push_cast
        ring
      · rw [show min (min ((0 : ℕ) : ℤ) (b 0 : ℕ)) ((b 0 : ℕ) + (b 2 : ℕ) - (0 : ℕ)) = 0 by omega]
        push_cast
        ring
      · rw [show min (min ((0 : ℕ) : ℤ) (b 0 : ℕ)) ((b 0 : ℕ) + (b 2 : ℕ) - (y : ℕ)) =
          -(b 1 : ℕ) by omega]
        push_cast
        ring
    · obtain ⟨rfl, rfl, rfl⟩ := (h u).1 hu
      exact ⟨(u.1 0).2, (u.1 1).2, (u.1 2).2⟩

variable (n) in
/-- The matrix `K` of the small vertices. -/
def rowMatrix : Matrix (SmallVertex n) (SmallVertex n) ℤ :=
  .of fun u => matrixK fun a => u.1 a

variable (n) in
/-- The inverse of the matrix `K` up to the factor `n`. -/
def coMatrix : Matrix (SmallVertex n) (SmallVertex n) ℤ :=
  .of fun v u => (if v = u ∧ ∃ a, (v.1 a : ℕ) = 0 then 1 else 0) + ∑ m : Fin 3,
    ((if u.IsArrow m v ∧ (u.1 (m + 2) : ℕ) ≠ 0 then 1 else 0) - if v.IsArrow m u then 1 else 0)

/-- The entries of the matrix `K`. -/
theorem rowMatrix_apply (u b : SmallVertex n) :
    rowMatrix n u b = n * min (min ((u.1 0 : ℕ) : ℤ) (b.1 0 : ℕ))
      ((b.1 0 : ℕ) + (b.1 2 : ℕ) - (u.1 2 : ℕ)) - (u.1 0 : ℕ) * (b.1 0 : ℕ) +
        (u.1 2 : ℕ) * (b.1 1 : ℕ) :=
  matrixK_eq_min (v := fun a => (u.1 a : ℕ)) u.2 b

/-- The quiver of the triangle by the inverse matrix. -/
theorem triangleQuiver_eq (v u : SmallVertex n) :
    triangleQuiver v u = coMatrix n u v - coMatrix n v u := by
  have h : ∀ (m : Fin 3) (v u : SmallVertex n), (if v.IsArrow m u then v.weight m else 0) =
      (if v.IsArrow m u ∧ (v.1 (m + 2) : ℕ) ≠ 0 then 1 else 0) +
        if v.IsArrow m u then 1 else 0 := fun m v u => by
    unfold SmallVertex.weight
    split_ifs <;> simp_all
  have h' : (if v = u ∧ ∃ a, (v.1 a : ℕ) = 0 then (1 : ℤ) else 0) =
      if u = v ∧ ∃ a, (u.1 a : ℕ) = 0 then 1 else 0 := by
    congr 1
    simp only [eq_iff_iff]
    constructor <;> · rintro ⟨rfl, h⟩; exact ⟨rfl, h⟩
  simp only [triangleQuiver, h, coMatrix, Matrix.of_apply, h', add_sub_add_left_eq_sub,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun m _ => by ring

/-- The alternating sum of the minima over the neighbours of an inner vertex. -/
theorem min_hexagon (x y p q : ℤ) :
    min (min (x + 1) p) (p + q - y) + min (min x p) (p + q - (y - 1)) +
      min (min (x - 1) p) (p + q - (y + 1)) - min (min (x - 1) p) (p + q - y) -
      min (min x p) (p + q - (y + 1)) - min (min (x + 1) p) (p + q - (y - 1)) =
    if p = x ∧ q = y then 1 else 0 := by
  split_ifs <;> omega

/-- **The inverse of the matrix `K`** up to the factor `n`. -/
theorem coMatrix_mul_rowMatrix (n : ℕ) : coMatrix n * rowMatrix n = (n : ℤ) • 1 := by
  ext v b
  have hv := v.2
  have hb := b.2
  obtain ⟨g, hg⟩ : ∃ g : ℤ → ℤ → ℤ,
      ∀ x y, g x y = min (min x (b.1 0 : ℕ)) ((b.1 0 : ℕ) + (b.1 2 : ℕ) - y) := ⟨_, fun _ _ => rfl⟩
  have hsum : ∀ {p : SmallVertex n → Prop} [DecidablePred p] (c : Prop) [Decidable c] (x z y : ℕ),
      (c → x + z + y = n) →
      (∀ u, p u ↔ c ∧ (u.1 0 : ℕ) = x ∧ (u.1 1 : ℕ) = z ∧ (u.1 2 : ℕ) = y) →
      ∑ u, (if p u then matrixK (fun a => u.1 a) b else 0) =
        if c then n * g x y - x * (b.1 0 : ℕ) + y * (b.1 1 : ℕ) else 0 := by
    intro p _ c _ x z y e h
    split_ifs with hc
    · rw [sum_ite_matrixK (e hc) b fun u => (h u).trans (and_iff_right hc), matrixK_eq_min (e hc),
        hg]
      rfl
    · exact Finset.sum_eq_zero fun u _ => if_neg fun hu => hc ((h u).1 hu).1
  have heq : ∀ u, v = u ↔ (u.1 0 : ℕ) = v.1 0 ∧ (u.1 1 : ℕ) = v.1 1 ∧ (u.1 2 : ℕ) = v.1 2 :=
    fun u => by
      rw [eq_comm, Subtype.ext_iff, funext_iff, Fin.forall_fin_succ, Fin.forall_fin_two]
      simp [Fin.ext_iff]
  have hex : (∃ a, (v.1 a : ℕ) = 0) ↔ (v.1 0 : ℕ) = 0 ∨ (v.1 1 : ℕ) = 0 ∨ (v.1 2 : ℕ) = 0 := by
    simp [Fin.exists_fin_succ]
  obtain ⟨δ, hδ⟩ : ∃ δ : ℤ, (1 : Matrix (SmallVertex n) (SmallVertex n) ℤ) v b = δ := ⟨_, rfl⟩
  rw [Matrix.smul_apply, hδ]
  rw [Matrix.one_apply] at hδ
  simp only [heq] at hδ
  simp only [Matrix.mul_apply, coMatrix, rowMatrix, Matrix.of_apply, add_mul, heq,
    sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib, Fin.sum_univ_three,
    Finset.sum_sub_distrib]
  rw [hsum ((v.1 0 : ℕ) = 0 ∨ (v.1 1 : ℕ) = 0 ∨ (v.1 2 : ℕ) = 0) (v.1 0) (v.1 1) (v.1 2)
      (fun _ => hv) fun u => by rw [hex, and_comm],
    hsum ((v.1 1 : ℕ) ≠ 0 ∧ (v.1 2 : ℕ) ≠ 0) (v.1 0 + 1) (v.1 1 - 1) (v.1 2) (by omega) ?_,
    hsum ((v.1 2 : ℕ) ≠ 0 ∧ (v.1 0 : ℕ) ≠ 0) (v.1 0) (v.1 1 + 1) (v.1 2 - 1) (by omega) ?_,
    hsum ((v.1 0 : ℕ) ≠ 0 ∧ (v.1 1 : ℕ) ≠ 0) (v.1 0 - 1) (v.1 1) (v.1 2 + 1) (by omega) ?_,
    hsum ((v.1 0 : ℕ) ≠ 0) (v.1 0 - 1) (v.1 1 + 1) (v.1 2) (by omega) ?_,
    hsum ((v.1 1 : ℕ) ≠ 0) (v.1 0) (v.1 1 - 1) (v.1 2 + 1) (by omega) ?_,
    hsum ((v.1 2 : ℕ) ≠ 0) (v.1 0 + 1) (v.1 1) (v.1 2 - 1) (by omega) ?_]
  · have h0 := (v.1 0).2
    have h1 := (v.1 1).2
    have h2 := (v.1 2).2
    clear hsum heq hex
    generalize (v.1 0 : ℕ) = x at *
    generalize (v.1 1 : ℕ) = z at *
    generalize (v.1 2 : ℕ) = y at *
    rw [smul_eq_mul]
    obtain ⟨hz, hx, hy⟩ | ⟨hx, hz, hy⟩ | ⟨hy, hz, hx⟩ | ⟨hx, hy, hz⟩ :
      (z = 0 ∧ x ≠ 0 ∧ y ≠ 0) ∨ (x = 0 ∧ z ≠ 0 ∧ y ≠ 0) ∨ (y = 0 ∧ z ≠ 0 ∧ x ≠ 0) ∨
        (x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0) := by omega
    · obtain ⟨x, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hx
      obtain ⟨y, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hy
      have hk : g (x + 1) (y + 1) + g (x + 1) y - g x (y + 1) - g (x + 1 + 1) y = δ := by
        simp only [hg, ← hδ]
        split_ifs <;> omega
      simp [hz]
      linear_combination (n : ℤ) * hk
    · obtain ⟨z, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hz
      obtain ⟨y, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hy
      have hk : g 0 (y + 1) + g 1 (y + 1) - g 0 (y + 1 + 1) - g 1 y = δ := by
        simp only [hg, ← hδ]
        split_ifs <;> omega
      simp [hx]
      linear_combination (n : ℤ) * hk
    · obtain ⟨x, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hx
      obtain ⟨z, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hz
      have hk : g (x + 1) 0 + g x 1 - g x 0 - g (x + 1) 1 = δ := by
        simp only [hg, ← hδ]
        split_ifs <;> omega
      simp [hy]
      linear_combination (n : ℤ) * hk
    · obtain ⟨x, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hx
      obtain ⟨y, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hy
      obtain ⟨z, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hz
      have hk := min_hexagon (x + 1) (y + 1) (b.1 0 : ℕ) (b.1 2 : ℕ)
      simp only [← hg, add_sub_cancel_right] at hk
      rw [show (if ((b.1 0 : ℕ) : ℤ) = x + 1 ∧ ((b.1 2 : ℕ) : ℤ) = y + 1 then (1 : ℤ) else 0) = δ by
        rw [← hδ]; congr 1; simp only [eq_iff_iff]; omega] at hk
      simp
      linear_combination (n : ℤ) * hk
  all_goals
    intro u
    have := u.2
    simp only [SmallVertex.IsArrow, Fin.isValue, Fin.reduceAdd, zero_add]
    omega

/-- The inverse matrix on the other side. -/
theorem rowMatrix_mul_coMatrix (n : ℕ) : rowMatrix n * coMatrix n = (n : ℤ) • 1 := by
  obtain rfl | hn := eq_or_ne n 0
  · have : IsEmpty (SmallVertex 0) := ⟨fun v => (v.1 0).elim0⟩
    exact Subsingleton.elim _ _
  have hd : (rowMatrix n).det ≠ 0 := fun h0 => by
    have := congrArg Matrix.det (coMatrix_mul_rowMatrix n)
    rw [Matrix.det_mul, h0, mul_zero, Matrix.det_smul, Matrix.det_one, mul_one] at this
    exact pow_ne_zero _ (by exact_mod_cast hn) this.symm
  have h : (rowMatrix n * coMatrix n - (n : ℤ) • 1) * rowMatrix n = 0 := by
    rw [sub_mul, mul_assoc, coMatrix_mul_rowMatrix, mul_smul_comm, mul_one, smul_mul_assoc,
      one_mul, sub_self]
  replace h := congrArg (· * (rowMatrix n).adjugate) h
  simp only [mul_assoc, Matrix.mul_adjugate, zero_mul] at h
  rw [mul_smul_comm, mul_one] at h
  exact sub_eq_zero.1 ((smul_eq_zero.1 h).resolve_left hd)

/-- The matrix `P` of the `A`-version quantum torus of the triangle: invariant under the rotations,
and `n * (u 0 * v 2 - u 2 * v 0)` if the coordinates `0` and `2` compare in the same way. -/
def matrixP (u v : SmallVertex n) : ℤ :=
  n * if u.1 0 ≤ v.1 0 ∧ u.1 2 ≤ v.1 2 ∨ v.1 0 ≤ u.1 0 ∧ v.1 2 ≤ u.1 2 then
    (u.1 0 : ℤ) * (v.1 2 : ℕ) - (u.1 2 : ℕ) * (v.1 0 : ℕ)
  else if u.1 2 ≤ v.1 2 ∧ u.1 1 ≤ v.1 1 ∨ v.1 2 ≤ u.1 2 ∧ v.1 1 ≤ u.1 1 then
    (u.1 2 : ℤ) * (v.1 1 : ℕ) - (u.1 1 : ℕ) * (v.1 2 : ℕ)
  else (u.1 1 : ℤ) * (v.1 0 : ℕ) - (u.1 0 : ℕ) * (v.1 1 : ℕ)

/-- The matrix `P` by the matrix `K`. -/
theorem matrixP_eq (u v : SmallVertex n) :
    matrixP u v = n * (rowMatrix n u v - rowMatrix n v u) := by
  rw [rowMatrix_apply, rowMatrix_apply]
  obtain ⟨u, hu⟩ := u
  obtain ⟨v, hv⟩ := v
  unfold matrixP
  congr 1
  have hu' : (n : ℤ) = (u 0 : ℕ) + (u 1 : ℕ) + (u 2 : ℕ) := by exact_mod_cast hu.symm
  have hv' : (n : ℤ) = (v 0 : ℕ) + (v 1 : ℕ) + (v 2 : ℕ) := by exact_mod_cast hv.symm
  simp only [Fin.le_def]
  generalize (u 0 : ℕ) = i at *
  generalize (u 1 : ℕ) = k at *
  generalize (u 2 : ℕ) = j at *
  generalize (v 0 : ℕ) = i' at *
  generalize (v 1 : ℕ) = k' at *
  generalize (v 2 : ℕ) = j' at *
  have key : ∀ a b : ℤ, min (min (i : ℤ) i') (i' + j' - j) = a →
      min (min (i' : ℤ) i) (i + j - j') = b →
      (n : ℤ) * min (min (i : ℤ) i') (i' + j' - j) - i * i' + j * k' -
        (n * min (min (i' : ℤ) i) (i + j - j') - i' * i + j' * k) =
          n * (a - b) + j * k' - j' * k := by
    rintro a b rfl rfl
    ring
  split_ifs with h1 h2
  · obtain h | h := h1
    · rw [key i (i + j - j') (by omega) (by omega)]
      linear_combination (-j' : ℤ) * hu' + (j : ℤ) * hv'
    · rw [key (i' + j' - j) i' (by omega) (by omega)]
      linear_combination (-j' : ℤ) * hu' + (j : ℤ) * hv'
  · obtain h | h := h2
    · rw [key i' i' (by omega) (by omega)]
      ring
    · rw [key i i (by omega) (by omega)]
      ring
  · obtain h | h : (i ≤ i' ∧ k ≤ k') ∨ (i' ≤ i ∧ k' ≤ k) := by omega
    · rw [key (i' + j' - j) i (by omega) (by omega)]
      linear_combination (n - k : ℤ) * hv' - (n - k' : ℤ) * hu'
    · rw [key i' (i + j - j') (by omega) (by omega)]
      linear_combination (n - k : ℤ) * hv' - (n - k' : ℤ) * hu'

/-- The rows of the matrix `K` are linearly independent. -/
theorem vecMul_rowMatrix_injective (n : ℕ) :
    Injective fun m : SmallVertex n → ℤ => Matrix.vecMul m (rowMatrix n) := by
  intro m m' h
  obtain rfl | hn := eq_or_ne n 0
  · have : IsEmpty (SmallVertex 0) := ⟨fun v => (v.1 0).elim0⟩
    exact Subsingleton.elim _ _
  have := congrArg (fun k => Matrix.vecMul k (coMatrix n)) h
  simp only [Matrix.vecMul_vecMul, rowMatrix_mul_coMatrix, Matrix.vecMul_smul, Matrix.vecMul_one]
    at this
  exact smul_right_injective _ (by exact_mod_cast hn : (n : ℤ) ≠ 0) this

/-- **The rows of the matrix `K` span the balanced exponents** of a triangle. -/
theorem mem_triangleBalancedExponents_iff {k : SmallVertex n → ℤ} :
    k ∈ triangleBalancedExponents n ↔ ∃ m, Matrix.vecMul m (rowMatrix n) = k := by
  have hmul : ∀ g : SmallVertex n → ℤ, (fun b => n * g b) ∈ triangleBalancedExponents n :=
    fun g => AddSubgroup.subset_closure (.inr fun b => dvd_mul_right _ _)
  have hco : ∀ i : Fin 3, (fun b : SmallVertex n => ((b.1 i : ℕ) : ℤ)) ∈
      triangleBalancedExponents n := fun i => AddSubgroup.subset_closure (.inl ⟨i, rfl⟩)
  constructor
  · obtain hn | hn := Nat.lt_or_ge n 2
    · have : IsEmpty (SmallVertex n) := ⟨fun v => by
        have := v.2
        have := (v.1 0).2
        have := (v.1 1).2
        have := (v.1 2).2
        omega⟩
      exact fun _ => ⟨0, Subsingleton.elim _ _⟩
    suffices h : triangleBalancedExponents n ≤
        (LinearMap.range (rowMatrix n).vecMulLinear).toAddSubgroup from fun hk => h hk
    have hmul' : ∀ g : SmallVertex n → ℤ, (fun b => n * g b) ∈
        (LinearMap.range (rowMatrix n).vecMulLinear).toAddSubgroup := fun g =>
      ⟨Matrix.vecMul g (coMatrix n), by
        rw [Matrix.vecMulLinear_apply, Matrix.vecMul_vecMul, coMatrix_mul_rowMatrix,
          Matrix.vecMul_smul, Matrix.vecMul_one]
        rfl⟩
    have hrow : ∀ v, rowMatrix n v ∈
        (LinearMap.range (rowMatrix n).vecMulLinear).toAddSubgroup := fun v =>
      ⟨Pi.single v 1, Matrix.single_one_vecMul v _⟩
    have h0 : (fun b : SmallVertex n => ((b.1 0 : ℕ) : ℤ)) ∈
        (LinearMap.range (rowMatrix n).vecMulLinear).toAddSubgroup := by
      convert sub_mem (hmul' fun b => min (min 1 (b.1 0 : ℕ)) ((b.1 0 : ℕ) + (b.1 2 : ℕ) - 0))
        (hrow ⟨![⟨1, by omega⟩, ⟨n - 1, by omega⟩, ⟨0, by omega⟩], by simp; omega⟩) using 1
      funext b
      rw [Pi.sub_apply, rowMatrix_apply]
      simp
    have h1 : (fun b : SmallVertex n => ((b.1 1 : ℕ) : ℤ)) ∈
        (LinearMap.range (rowMatrix n).vecMulLinear).toAddSubgroup := by
      convert sub_mem (hrow ⟨![⟨0, by omega⟩, ⟨n - 1, by omega⟩, ⟨1, by omega⟩], by simp; omega⟩)
        (hmul' fun b => min (min 0 (b.1 0 : ℕ)) ((b.1 0 : ℕ) + (b.1 2 : ℕ) - 1)) using 1
      funext b
      rw [Pi.sub_apply, rowMatrix_apply]
      simp
    have h2 : (fun b : SmallVertex n => ((b.1 2 : ℕ) : ℤ)) ∈
        (LinearMap.range (rowMatrix n).vecMulLinear).toAddSubgroup := by
      convert sub_mem (sub_mem (hmul' fun _ => 1) h0) h1 using 1
      funext b
      have := b.2
      simp only [Pi.sub_apply]
      omega
    refine (AddSubgroup.closure_le _).2 ?_
    rintro k (⟨i, rfl⟩ | hk)
    · fin_cases i
      exacts [h0, h1, h2]
    · choose g hg using hk
      exact (funext hg : k = _) ▸ hmul' g
  · rintro ⟨m, rfl⟩
    have hrow : ∀ v, rowMatrix n v ∈ triangleBalancedExponents n := fun v => by
      convert add_mem (sub_mem (hmul fun b => min (min ((v.1 0 : ℕ) : ℤ) (b.1 0 : ℕ))
        ((b.1 0 : ℕ) + (b.1 2 : ℕ) - (v.1 2 : ℕ))) (zsmul_mem (hco 0) (v.1 0 : ℕ)))
        (zsmul_mem (hco 1) (v.1 2 : ℕ)) using 1
      exact funext (rowMatrix_apply v)
    rw [Matrix.vecMul_eq_sum]
    exact sum_mem fun v _ => zsmul_mem (hrow v) (m v)

/-- The matrix `K` carries the quiver of the triangle to the matrix `P`. -/
theorem rowMatrix_mul_triangleQuiver (n : ℕ) :
    rowMatrix n * .of triangleQuiver * (rowMatrix n).transpose = .of matrixP := by
  have h : Matrix.of triangleQuiver = (coMatrix n).transpose - coMatrix n :=
    Matrix.ext fun v u => triangleQuiver_eq v u
  rw [h, mul_sub, sub_mul, rowMatrix_mul_coMatrix, mul_assoc, ← Matrix.transpose_mul,
    rowMatrix_mul_coMatrix, Matrix.transpose_smul, Matrix.transpose_one, mul_smul_comm, mul_one,
    smul_mul_assoc, one_mul]
  ext u v
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.transpose_apply, Matrix.of_apply,
    matrixP_eq, mul_sub, smul_eq_mul]

variable {S : Type*} [TopologicalSpace S] {F E : Type*} [Fintype F] {τ : IdealTriangulation S F E}

variable (τ n) in
/-- The exponents of the monomials of the rows of the matrix `K`, one for each small vertex of each
face. -/
noncomputable def rowExponent : (F × SmallVertex n → ℤ) →+ (τ.smallVertices n → ℤ) where
  toFun m := ∑ p, m p • triangleExponent τ p.1 (matrixK fun a => p.2.1 a)
  map_zero' := by simp
  map_add' m m' := by simp [add_smul, Finset.sum_add_distrib]

/-- The exponents on one face. -/
theorem rowExponent_smallVertex (hinj : Injective fun p : F × Fin 3 => τ.side p.1 p.2)
    (m : F × SmallVertex n → ℤ) (g : F) :
    (fun b => rowExponent n τ m (τ.smallVertex g b)) =
      Matrix.vecMul (fun u => m (g, u)) (rowMatrix n) := by
  classical
  funext b
  simp only [rowExponent, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Finset.sum_apply, Pi.smul_apply,
    triangleExponent_smallVertex hinj, smul_eq_mul, mul_ite, mul_zero, Fintype.sum_prod_type_right,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rfl

/-- The rows of all faces are linearly independent. -/
theorem rowExponent_injective (hinj : Injective fun p : F × Fin 3 => τ.side p.1 p.2) :
    Injective (rowExponent n τ) := fun m m' h => funext fun ⟨f, u⟩ =>
  congrFun (vecMul_rowMatrix_injective n (a₁ := fun u => m (f, u)) (a₂ := fun u => m' (f, u))
    (by dsimp only; rw [← rowExponent_smallVertex hinj, h, rowExponent_smallVertex hinj])) u

/-- **The balanced exponents are the combinations of the rows of `K`**, each in one way. -/
theorem mem_balancedExponents_iff_existsUnique
    (hinj : Injective fun p : F × Fin 3 => τ.side p.1 p.2) {k : τ.smallVertices n → ℤ} :
    k ∈ balancedExponents τ n ↔ ∃! m, rowExponent n τ m = k := by
  constructor
  · intro hk
    choose m hm using fun f => mem_triangleBalancedExponents_iff.1 (hk f)
    have h : rowExponent n τ (fun p => m p.1 p.2) = k := by
      funext ⟨_, ⟨f, b⟩, rfl⟩
      exact congrFun ((rowExponent_smallVertex hinj (fun p => m p.1 p.2) f).trans (hm f)) b
    exact ⟨_, h, fun m' h' => rowExponent_injective hinj (h'.trans h.symm)⟩
  · rintro ⟨m, rfl, -⟩ f
    rw [rowExponent_smallVertex hinj]
    exact mem_triangleBalancedExponents_iff.2 ⟨_, rfl⟩

/-- **The form of the `A`-version quantum torus** is that of the exponents. -/
theorem nForm_rowExponent (hinj : Injective fun p : F × Fin 3 => τ.side p.1 p.2)
    (m m' : F × SmallVertex n → ℤ) : τ.nForm n (rowExponent n τ m) (rowExponent n τ m') =
      ∑ f, ∑ u, ∑ v, matrixP u v * m (f, u) * m' (f, v) := by
  refine Finset.sum_congr rfl fun f _ => ?_
  have h := fun b => congrFun (rowExponent_smallVertex hinj m f) b
  have h' := fun b => congrFun (rowExponent_smallVertex hinj m' f) b
  simp only [h, h']
  have hform : ∀ (Q : SmallVertex n → SmallVertex n → ℤ) (a b : SmallVertex n → ℤ),
      ∑ v, ∑ w, Q v w * a v * b w = dotProduct a (Matrix.mulVec (.of Q) b) := fun Q a b => by
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => by ring
  rw [hform, hform, ← rowMatrix_mul_triangleQuiver, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec _ (rowMatrix n), Matrix.mulVec_transpose]

/-- **The `A`-version quantum torus and the balanced algebra.**  For ideal triangles the map that
sends the monomials of the quantum torus with the matrix `P` to those of the rows of the matrix `K`
is an embedding of algebras, and its image is the balanced Fock–Goncharov algebra. -/
theorem exists_injective_range_eq_balanced {R : Type*} [CommRing R] (w : Rˣ)
    (hinj : Injective fun p : F × Fin 3 => τ.side p.1 p.2) :
    ∃ P : (F × SmallVertex n → ℤ) →+ (F × SmallVertex n → ℤ) →+ ℤ,
      (∀ m m', P m m' = ∑ f, ∑ u, ∑ v, matrixP u v * m (f, u) * m' (f, v)) ∧
      ∃ ψ : QuantumTorus R w P →ₐ[R] FockGoncharovTorus R w τ n,
        (∀ m, ψ (QuantumTorus.e w P m) = QuantumTorus.e w (τ.nForm n)
          (∑ p, m p • triangleExponent τ p.1 (matrixK fun a => p.2.1 a))) ∧
        Injective ψ ∧ ψ.range = balanced w τ n := by
  obtain ⟨P, hP⟩ : ∃ P : (F × SmallVertex n → ℤ) →+ (F × SmallVertex n → ℤ) →+ ℤ,
      ∀ m m', τ.nForm n (rowExponent n τ m) (rowExponent n τ m') = P m m' :=
    ⟨((τ.nForm n).compl₂ (rowExponent n τ)).comp (rowExponent n τ), fun _ _ => rfl⟩
  refine ⟨P, fun m m' => (hP m m').symm.trans (nForm_rowExponent hinj m m'),
    QuantumTorus.map (rowExponent n τ) hP, QuantumTorus.map_e _ _,
    QuantumTorus.map_injective _ _ (rowExponent_injective hinj), ?_⟩
  rw [QuantumTorus.range_map, balanced]
  congr 1
  ext k
  exact ⟨fun ⟨m, hm⟩ => (mem_balancedExponents_iff_existsUnique hinj).2
    ⟨m, hm, fun m' h' => rowExponent_injective hinj (h'.trans hm.symm)⟩,
    fun hk => ((mem_balancedExponents_iff_existsUnique hinj).1 hk).exists⟩

end FurtherTheorems.SLnQuantumTrace
