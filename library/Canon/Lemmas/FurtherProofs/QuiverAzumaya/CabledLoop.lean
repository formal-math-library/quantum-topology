import Canon.Lemmas.FurtherProofs.QuiverAzumaya.ParallelWord
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.ReflectionCentre
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.ReflectionInvariance

/-!
# Parallel loops at a root of unity

All of `ℓ` strands go once round a loop of a quiver, whose matrix `A` satisfies the reflection
equation. At a root of unity of order `ℓ` the entries of this word at equal ends are those of the
matrix `C` with `(z A)_j ^ ℓ = ∑ z_i ^ ℓ C_ij` for a plane `z` that is crossed with `A`: a row `z`
on each strand turns into a row `z A` on each strand.

* `FurtherProofs.QuiverAzumaya.orderedRow`: the product of rows, one for each strand.
* `FurtherProofs.QuiverAzumaya.orderedRow_vecMul_cable`: its product with a cabled letter.
* `FurtherProofs.QuiverAzumaya.cabled_loop`: the entries at equal ends.
-/

noncomputable section

universe u

namespace FurtherProofs.QuiverAzumaya

open Matrix QuantumGroup QuantumGroup.QuiverFrobenius TensorProduct
open scoped Kronecker

/-- A product in two parts. -/
theorem down_add {R : Type*} [Ring R] (g : ℕ → R) (m j : ℕ) :
    down g (m + j) = down (fun i => g (i + m)) j * down g m := by
  induction j with
  | zero => rw [down, one_mul, add_zero]
  | succ j ih => rw [← add_assoc, down, ih, down, add_comm m, mul_assoc]

/-- A product depends only on its factors. -/
theorem down_congr {R : Type*} [Ring R] {g g' : ℕ → R} {m : ℕ} (h : ∀ i < m, g i = g' i) :
    down g m = down g' m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [down, down, h m m.lt_succ_self, ih fun i hi => h i (hi.trans m.lt_succ_self)]

/-- A plane and its product with a crossed matrix. -/
theorem row_mul_gen {k : Type*} [Field k] {q : kˣ} {N : ℕ} {B : Type*} [Ring B] [Algebra k B]
    {z : Matrix (Fin 1) (Fin N) B} {A : Matrix (Fin N) (Fin N) B} (hz : IsPlane q z)
    (hc : IsCross q false z A) (a b : Fin N) :
    (z * A) 0 a * z 0 b = (q : k) • (glRDiag q a b • (z 0 b * (z * A) 0 a) +
      glROff q b a • (z 0 a * (z * A) 0 b)) := by
  have hz' := isPlane_iff_exchange.1 hz
  have h : legOne (z * A) 1 * legTwo N z =
      (rMat q 1 : Matrix _ _ B) * (legTwo 1 z * legOne (z * A) N * rMat q N) := by
    have hc' : legOne A 1 * legTwo N z = legTwo N z * (rMat21 q N : Matrix _ _ B) * legOne A N *
      rMat q N := hc
    simp only [legOne, ← kronecker_one_mul, Matrix.mul_assoc] at hz' hc' ⊢
    rw [hc', ← Matrix.mul_assoc (legTwo N z), ← Matrix.mul_assoc (z ⊗ₖ 1), ← hz']
    simp only [Matrix.mul_assoc]
  have e := congrFun (congrFun h ((0 : Fin 1), (0 : Fin 1))) (a, b)
  rw [legOne_mul_legTwo_apply] at e
  rw [e, rMat_one_eq, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_apply, Matrix.mul_apply]
  refine congrArg _ (Eq.trans (Finset.sum_congr rfl fun x _ => ?_) (sum_glRMatrix_col q (a, b)
    fun x => z 0 x.2 * (z * A) 0 x.1))
  rw [legTwo_mul_legOne_apply, Algebra.smul_def]
  exact (Algebra.commutes _ _).symm

set_option backward.isDefEq.respectTransparency false in
/-- The elements of the reflection algebra are determined by their products with the powers of all
crossed planes. -/
theorem eq_zero_of_sum_pow {k : Type u} [Field k] {q : kˣ} {N ℓ : ℕ} (hℓ : ℓ ≠ 0)
    {c : Fin N → ReflectionAlgebra q N}
    (h : ∀ {B : Type u} [Ring B] [Algebra k B] (z : Matrix (Fin 1) (Fin N) B)
      (f : ReflectionAlgebra q N →ₐ[k] B), IsPlane q z → IsCross q false z ((reflGen q N).map f) →
        ∑ i, z 0 i ^ ℓ * f (c i) = 0) (i : Fin N) : c i = 0 := by
  obtain ⟨hA, h₁, h₂⟩ := isReflection_reflGen (N := N) q
  let F := reflectionLift (modelMat (q := q) false (reflGen q N)) _ (isReflection_modelMat hA)
    (modelMat_mul_inv h₁) (modelMat_inv_mul h₂)
  have eF : (reflGen q N).map F = modelMat false (reflGen q N) :=
    Matrix.ext fun a c => reflectionLift_gen _ _ _ a c
  have vF := apply_one_tmul F (AlgHom.id k _) fun a c x => by
    rw [← Matrix.map_apply (f := F), eF]
    exact modelMat_one_tmul false _ a c x
  have e := LinearMap.congr_fun (h (modelGen q N _) F isPlane_modelGen
    (eF ▸ isCross_model false _)) (1 ⊗ₜ 1)
  refine eq_zero_of_sum_pow_tmul hℓ (Eq.trans ?_ e) i
  rw [LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Module.End.mul_apply, vF, show modelGen q N (ReflectionAlgebra q N) 0 i =
    ((opPlane q N _).comp (Algebra.lmul k _)) (planeGen q N 0 i) from rfl, ← map_pow]
  refine Eq.trans ?_ (opPlane_tmul _ _ _).symm
  rw [AlgHom.id_apply, mul_one]
  exact congrArg (· ⊗ₜ c i) (mul_one _).symm

section Strands

variable {k : Type*} [Field k] (q : kˣ) {B : Type*} [Ring B] [Algebra k B] {V : Type*} [Fintype V]
  [DecidableEq V] {d : V → ℕ} {n : ℕ}

/-- The entry of a row at the basis vector on a strand. -/
def strandEntry (u : ℕ → (Σ v, Fin (d v)) → B) (J : Fin n → Σ v, Fin (d v)) (i : ℕ) : B :=
  if h : i < n then u i (J ⟨i, h⟩) else 1

/-- The product of one row for each strand, the last strand first. -/
def orderedRow (u : ℕ → (Σ v, Fin (d v)) → B) (J : Fin n → Σ v, Fin (d v)) : B :=
  down (strandEntry u J) n

omit [Fintype V] [DecidableEq V] in
/-- Two neighbouring factors of an ordered product. -/
theorem orderedRow_eq (u : ℕ → (Σ v, Fin (d v)) → B) (J : Fin n → Σ v, Fin (d v)) {i : ℕ}
    (h : i + 1 < n) : orderedRow u J =
      down (fun j => strandEntry u J (j + (i + 2))) (n - (i + 2)) *
        (u (i + 1) (J ⟨i + 1, h⟩) * u i (J ⟨i, by omega⟩)) * down (strandEntry u J) i := by
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (show i + 2 ≤ n from h)
  have e : down (strandEntry u J) n = down (strandEntry u J) (i + 2 + j) := by rw [← hj]
  rw [orderedRow, e, down_add, show n - (i + 2) = j by omega, down, down, strandEntry, dif_pos h,
    strandEntry, dif_pos (by omega)]
  simp only [mul_assoc]

/-- Braiding two neighbouring rows of an ordered product. -/
theorem orderedRow_vecMul {i : ℕ} (h : i + 1 < n) {u u' : ℕ → (Σ v, Fin (d v)) → B} {c : k}
    (hu : ∀ j, j ≠ i → j ≠ i + 1 → u j = u' j)
    (hl : ∀ a b, (if a = b then (0 : k) else 1) • (u (i + 1) a * u i b) +
      stayCoeff q true a b • (u (i + 1) b * u i a) = c • (u' (i + 1) b * u' i a)) :
    orderedRow u ᵥ* strandBraid q B d n true i = c • orderedRow (n := n) u' := by
  funext J
  have e1 : ∀ j, j ≠ i → j ≠ i + 1 →
      strandEntry u (J ∘ Equiv.swap ⟨i, by omega⟩ ⟨i + 1, h⟩) j = strandEntry u J j :=
    fun j h1 h2 => by
      unfold strandEntry
      split_ifs with hj
      · rw [Function.comp_apply,
          Equiv.swap_apply_of_ne_of_ne (by simpa using h1) (by simpa using h2)]
      · rfl
  have e2 : ∀ j, j ≠ i → j ≠ i + 1 → strandEntry u' J j = strandEntry u J j :=
    fun j h1 h2 => by
      unfold strandEntry
      rw [hu j h1 h2]
  rw [vecMul_strandBraid_apply q true h, Pi.smul_apply, orderedRow_eq u _ h, orderedRow_eq u J h,
    orderedRow_eq u' J h, down_congr (g := fun j => strandEntry u (J ∘ _) (j + (i + 2)))
      (g' := fun j => strandEntry u J (j + (i + 2))) fun j _ => e1 _ (by omega) (by omega),
    down_congr (g := strandEntry u (J ∘ _)) fun j hj => e1 j (by omega) (by omega),
    down_congr (g := fun j => strandEntry u' J (j + (i + 2)))
      (g' := fun j => strandEntry u J (j + (i + 2))) fun j _ => e2 _ (by omega) (by omega),
    down_congr (g := strandEntry u' J) fun j hj => e2 j (by omega) (by omega)]
  have e := congrArg (fun x => down (fun j => strandEntry u J (j + (i + 2))) (n - (i + 2)) * x *
    down (strandEntry u J) i) (hl (J ⟨i, by omega⟩) (J ⟨i + 1, h⟩))
  simpa only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right, mul_add, add_mul,
    mul_smul_comm, smul_mul_assoc] using e

/-- An operator on the first strand acts on the last factor. -/
theorem orderedRow_vecMul_single (P : Matrix (Σ v, Fin (d v)) (Σ v, Fin (d v)) B)
    (u : ℕ → (Σ v, Fin (d v)) → B) :
    orderedRow u ᵥ* SiteMatrix.single (0 : Fin (n + 1)) P =
      orderedRow (Function.update u 0 (u 0 ᵥ* P)) := by
  funext J
  have e : ∀ (u : ℕ → (Σ v, Fin (d v)) → B) (J : Fin (n + 1) → Σ v, Fin (d v)), orderedRow u J =
      down (fun j => strandEntry u J (j + 1)) n * u 0 (J 0) := fun u J => by
    refine (congrArg (down _) (add_comm n 1)).trans ((down_add _ _ _).trans ?_)
    rw [down, down, mul_one]
    rfl
  have e' : ∀ x, down (fun j => strandEntry u (Function.update J 0 x) (j + 1)) n =
      down (fun j => strandEntry (Function.update u 0 (u 0 ᵥ* P)) J (j + 1)) n := fun x =>
    down_congr fun j hj => by
      unfold strandEntry
      rw [dif_pos (by omega), dif_pos (by omega), Function.update_of_ne (Nat.succ_ne_zero j),
        Function.update_of_ne fun e => by simp [Fin.ext_iff] at e]
  rw [e, Function.update_self, ← e' (J 0), Matrix.vecMul, dotProduct]
  refine (Finset.sum_congr rfl fun K _ => ?_).trans
    ((SiteMatrix.sum_agree_eq_sum_update 0 J fun K => orderedRow u K * P (K 0) (J 0)).trans ?_)
  · rw [SiteMatrix.single_apply, mul_ite, mul_zero]
    by_cases h : ∀ l, l ≠ 0 → J l = K l
    · rw [if_pos h, if_pos fun l hl => (h l hl).symm]
    · rw [if_neg h, if_neg fun h' => h fun l hl => (h' l hl).symm]
  · simp only [Function.update_self, e, e', Matrix.vecMul, dotProduct, Finset.mul_sum, mul_assoc]

/-- A crossed row goes up through strands with the same row. -/
theorem orderedRow_vecMul_up {z w : (Σ v, Fin (d v)) → B} {c : k}
    (hzw : ∀ a b, (if a = b then (0 : k) else 1) • (z a * w b) +
      stayCoeff q true a b • (z b * w a) = c • (w b * z a)) {m : ℕ} (hm : m ≤ n)
    {u : ℕ → (Σ v, Fin (d v)) → B} (hu : ∀ i ≤ m, u i = z) :
    orderedRow (Function.update u 0 w) ᵥ* up (strandBraid q B d (n + 1) true) m =
      c ^ m • orderedRow (n := n + 1) (Function.update u m w) := by
  induction m with
  | zero => rw [up, Matrix.vecMul_one, pow_zero, one_smul]
  | succ m ih =>
    rw [up, ← Matrix.vecMul_vecMul, ih (by omega) fun i hi => hu i (by omega), Matrix.smul_vecMul,
      orderedRow_vecMul q (i := m) (c := c) (u' := Function.update u (m + 1) w) (by omega),
      smul_smul, pow_succ]
    · intro j h1 h2
      rw [Function.update_of_ne h1, Function.update_of_ne h2]
    · intro a b
      rw [Function.update_self, Function.update_self, Function.update_of_ne m.succ_ne_self,
        Function.update_of_ne m.succ_ne_self.symm, hu _ le_rfl, hu _ m.le_succ]
      exact hzw a b

/-- The cabled letter makes crossed rows of equal rows. -/
theorem orderedRow_vecMul_cable {P : Matrix (Σ v, Fin (d v)) (Σ v, Fin (d v)) B}
    {z : (Σ v, Fin (d v)) → B} {c : k}
    (hzw : ∀ a b, (if a = b then (0 : k) else 1) • (z a * (z ᵥ* P) b) +
      stayCoeff q true a b • (z b * (z ᵥ* P) a) = c • ((z ᵥ* P) b * z a)) {m : ℕ} (hm : m ≤ n + 1)
    {u : ℕ → (Σ v, Fin (d v)) → B} (hu : ∀ i < m, u i = z) :
    orderedRow u ᵥ* cable (strandBraid q B d (n + 1) true) (SiteMatrix.single 0 P) m =
      c ^ (m * (m - 1) / 2) • orderedRow (n := n + 1) fun i => if i < m then z ᵥ* P else u i := by
  induction m generalizing u with
  | zero => simp [cable]
  | succ m ih =>
    rw [cable_succ' (n := n + 1) (fun i j h _ => commute_strandBraid q true true h)
      (fun i h _ => commute_single_strandBraid q _ true h) (by omega), ← Matrix.vecMul_vecMul,
      ← Matrix.vecMul_vecMul, orderedRow_vecMul_single, hu 0 m.succ_pos,
      orderedRow_vecMul_up q hzw (by omega) fun i hi => hu i (by omega), Matrix.smul_vecMul,
      ih (by omega) fun i hi => ?_, smul_smul, ← pow_add]
    · rw [Nat.triangle_succ, add_comm m]
      refine congrArg (fun u => _ • orderedRow u) (funext fun i => ?_)
      rcases lt_trichotomy i m with h | rfl | h
      · rw [if_pos h, if_pos (h.trans m.lt_succ_self)]
      · rw [if_neg (lt_irrefl i), if_pos i.lt_succ_self, Function.update_self]
      · rw [if_neg h.not_gt, if_neg (by omega), Function.update_of_ne h.ne']
    · rw [Function.update_of_ne hi.ne]
      exact hu i (by omega)

/-- A row at one vertex. -/
def rowAt {v : V} (z : Matrix (Fin 1) (Fin (d v)) B) (x : Σ v, Fin (d v)) : B :=
  if h : x.1 = v then z 0 (Fin.cast (congrArg d h) x.2) else 0

omit [Fintype V] in
/-- The relations of a row at one vertex. -/
theorem rowAt_relation {v : V} {z w z' w' : Matrix (Fin 1) (Fin (d v)) B} {c : k}
    (h : ∀ a b, (if a = b then (0 : k) else 1) • (z 0 a * w 0 b) +
      (if a = b then (q : k) else if b < a then (q : k) - ((q⁻¹ : kˣ) : k) else 0) •
        (z 0 b * w 0 a) = c • (z' 0 b * w' 0 a)) (a b : Σ v, Fin (d v)) :
    (if a = b then (0 : k) else 1) • (rowAt z a * rowAt w b) +
      stayCoeff q true a b • (rowAt z b * rowAt w a) = c • (rowAt z' b * rowAt w' a) := by
  by_cases h' : a.1 = v ∧ b.1 = v
  · obtain ⟨u, i⟩ := a
    obtain ⟨u', j⟩ := b
    obtain ⟨rfl, rfl⟩ : u' = v ∧ u = u' := ⟨h'.2, h'.1.trans h'.2.symm⟩
    have e : (⟨u, i⟩ : Σ v, Fin (d v)) = ⟨u, j⟩ ↔ i = j := by simp
    have e' : stayCoeff q true (⟨u, i⟩ : Σ v, Fin (d v)) ⟨u, j⟩ =
        if i = j then (q : k) else if j < i then (q : k) - ((q⁻¹ : kˣ) : k) else 0 := by
      simp [stayCoeff, Fin.ext_iff]
    have e'' : ∀ (z : Matrix (Fin 1) (Fin (d u)) B) i, rowAt z ⟨u, i⟩ = z 0 i :=
      fun _ _ => dif_pos rfl
    simp only [e, e', e'']
    exact h i j
  · have e : ∀ z w : Matrix (Fin 1) (Fin (d v)) B, rowAt z a * rowAt w b = 0 ∧
        rowAt z b * rowAt w a = 0 := fun z w => by
      unfold rowAt
      split_ifs with h1 h2
      · exact absurd ⟨h1, h2⟩ h'
      · simp
      · simp
      · simp
    rw [(e z w).1, (e z w).2, (e z' w').2, smul_zero, smul_zero, smul_zero, add_zero]

/-- A sum over the basis vectors against a row at one vertex. -/
theorem sum_rowAt_mul {v : V} (z : Matrix (Fin 1) (Fin (d v)) B) (g : (Σ v, Fin (d v)) → B) :
    ∑ x, rowAt z x * g x = ∑ i, z 0 i * g ⟨v, i⟩ := by
  rw [Fintype.sum_sigma, Finset.sum_eq_single v (fun u _ hu => Finset.sum_eq_zero fun i _ => ?_)
    fun h => absurd (Finset.mem_univ v) h]
  · exact Finset.sum_congr rfl fun i _ => congrArg (· * _) (dif_pos rfl)
  · rw [rowAt, dif_neg hu, zero_mul]

/-- A row at one vertex times a matrix there. -/
theorem rowAt_vecMul {v : V} (z : Matrix (Fin 1) (Fin (d v)) B)
    (A : Matrix (Fin (d v)) (Fin (d v)) B) : rowAt z ᵥ* block A = rowAt (z * A) := by
  funext y
  rw [Matrix.vecMul, dotProduct, sum_rowAt_mul, rowAt]
  split_ifs with h
  · rw [Matrix.mul_apply]
    exact Finset.sum_congr rfl fun i _ => congrArg (_ * ·) (dif_pos ⟨rfl, h⟩)
  · exact Finset.sum_eq_zero fun i _ =>
      (congrArg (_ * ·) (dif_neg fun e => h e.2)).trans (mul_zero _)

/-- The cabled letter of a plane crossed with a reflection matrix. -/
theorem sum_pow_mul_cabled (hq : IsPrimitiveRoot (q : k) (n + 1)) (hn : Odd (n + 1)) {v : V}
    {z : Matrix (Fin 1) (Fin (d v)) B} {A : Matrix (Fin (d v)) (Fin (d v)) B} (hz : IsPlane q z)
    (hA : IsReflection q A) (hc : IsCross q false z A) (y : Σ v, Fin (d v)) :
    ∑ i, z 0 i ^ (n + 1) * cabled q n (block A) (fun _ => ⟨v, i⟩) (fun _ => y) =
      rowAt (z * A) y ^ (n + 1) := by
  have hconst : ∀ (w : (Σ v, Fin (d v)) → B) (x : Σ v, Fin (d v)) (m : ℕ),
      down (fun _ => w x) m = w x ^ m := fun w x m => by
    induction m with
    | zero => exact (pow_zero _).symm
    | succ m ih => rw [down, ih, pow_succ']
  have hrow : ∀ (w : (Σ v, Fin (d v)) → B) (u : ℕ → (Σ v, Fin (d v)) → B)
      (_ : ∀ i < n + 1, u i = w) (x : Σ v, Fin (d v)),
      orderedRow (n := n + 1) u (fun _ => x) = w x ^ (n + 1) := fun w u hu x => by
    rw [← hconst, orderedRow]
    refine down_congr fun i hi => ?_
    rw [strandEntry, dif_pos hi, hu i hi]
  have hP : IsSelfExchange q (block A) := by
    have := strand_exchange_loop_self (q := q) (d := d) hA
    rwa [strand_eq] at this
  have hq1 : (q : k) * ((q⁻¹ : kˣ) : k) = 1 := q.mul_inv
  have hplane := rowAt_relation q (z := z) (w := z) (z' := z) (w' := z) (c := q) fun a b => by
    rcases lt_trichotomy a b with h | rfl | h
    · rw [if_neg h.ne, if_neg h.ne, if_neg h.not_gt, one_smul, zero_smul, add_zero, hz a b h]
    · rw [if_pos rfl, if_pos rfl, zero_smul, zero_add]
    · rw [if_neg h.ne', if_neg h.ne', if_pos h, hz b a h]
      linear_combination (norm := module) -hq1 • (z 0 a * z 0 b)
  have hcross := rowAt_relation q (z := z) (w := z * A) (z' := z * A) (w' := z)
    (c := ((q⁻¹ : kˣ) : k)) fun a b => by
      rw [row_mul_gen hz hc, smul_smul, mul_comm, hq1, one_smul]
      unfold glRDiag glROff
      rcases eq_or_ne a b with rfl | h
      · simp
      · rw [if_neg h, if_neg h, if_neg h.symm]
  have h1 := vecMul_cabled q hq hn hP (w := orderedRow fun _ => rowAt z)
    (fun i hi => orderedRow_vecMul q (by omega) (fun _ _ _ => rfl) hplane) y
  rw [← rowAt_vecMul] at hcross ⊢
  have h2 := congrFun (orderedRow_vecMul_cable q hcross (le_refl (n + 1)) (u := fun _ => rowAt z)
    fun _ _ => rfl) fun _ => y
  rw [← cabled, h1, Pi.smul_apply, hrow (rowAt z ᵥ* block A) _ fun i hi => if_pos hi] at h2
  have hpow : ∀ x, rowAt z x ^ (n + 1) = rowAt (z.map (· ^ (n + 1))) x := fun x => by
    unfold rowAt
    split_ifs
    · rfl
    · exact zero_pow n.succ_ne_zero
  simp only [hrow (rowAt z) _ fun _ _ => rfl, hpow, sum_rowAt_mul, Matrix.map_apply] at h2
  rw [h2]
  obtain ⟨m, hm⟩ := hn
  have e : (n + 1) * (n + 1 - 1) / 2 = (n + 1) * m := by
    rw [show n + 1 - 1 = m * 2 by omega, ← mul_assoc, Nat.mul_div_cancel _ two_pos]
  have hq' : q ^ (n + 1) = 1 := Units.ext ((Units.val_pow_eq_pow_val _ _).trans hq.pow_eq_one)
  rw [e, pow_mul, ← Units.val_pow_eq_pow_val, inv_pow, hq', inv_one, Units.val_one, one_pow,
    one_smul]

omit [Fintype V] in
/-- The braidings are kept by homomorphisms. -/
theorem map_strandBraid {C : Type*} [Ring C] [Algebra k C] (f : B →ₐ[k] C) (s : Bool) (i : ℕ) :
    (strandBraid q B d n s i).map f = strandBraid q C d n s i := by
  unfold strandBraid
  split_ifs with h
  · ext b a
    rw [Matrix.map_apply, SiteMatrix.pair_apply, SiteMatrix.pair_apply]
    split_ifs
    · rw [braiding_apply, braiding_apply, map_add]
      split_ifs <;> simp
    · exact map_zero f
  · exact Matrix.map_one f (map_zero f) (map_one f)

/-- The cabled letters are kept by homomorphisms. -/
theorem map_cabled {C : Type*} [Ring C] [Algebra k C] (f : B →ₐ[k] C)
    (P : Matrix (Σ v, Fin (d v)) (Σ v, Fin (d v)) B) :
    (cabled q n P).map f = cabled q n (P.map f) := by
  have h1 : ∀ m, (down (strandBraid q B d (n + 1) true) m).map f =
      down (strandBraid q C d (n + 1) true) m := fun m => by
    induction m with
    | zero => exact Matrix.map_one f (map_zero f) (map_one f)
    | succ m ih => rw [down, down, Matrix.map_mul, ih, map_strandBraid]
  have h2 : (SiteMatrix.single (0 : Fin (n + 1)) P).map f = SiteMatrix.single 0 (P.map f) := by
    ext b a
    rw [Matrix.map_apply, SiteMatrix.single_apply, SiteMatrix.single_apply, apply_ite f, map_zero]
    rfl
  have h3 : ∀ m, (cable (strandBraid q B d (n + 1) true) (SiteMatrix.single 0 P) m).map f =
      cable (strandBraid q C d (n + 1) true) (SiteMatrix.single 0 (P.map f)) m := fun m => by
    induction m with
    | zero => exact Matrix.map_one f (map_zero f) (map_one f)
    | succ m ih => rw [cable, cable, Matrix.map_mul, Matrix.map_mul, ih, h1, h2]
  exact h3 (n + 1)

omit [Fintype V] in
/-- A block of images. -/
theorem map_block {C : Type*} [Ring C] [Algebra k C] (f : B →ₐ[k] C) {r c : V}
    (P : Matrix (Fin (d r)) (Fin (d c)) B) : (block P).map f = block (P.map f) := by
  ext x y
  rw [Matrix.map_apply]
  by_cases h : x.1 = r ∧ y.1 = c
  · refine (congrArg f (dif_pos h)).trans (Eq.trans ?_ (dif_pos h).symm)
    rfl
  · refine (congrArg f (dif_neg h)).trans ((map_zero f).trans (Eq.trans ?_ (dif_neg h).symm))
    rfl

/-- The cabled letter of the reflection algebra. -/
theorem cabled_reflGen (hq : IsPrimitiveRoot (q : k) (n + 1)) (hn : Odd (n + 1)) (hn1 : 0 < n)
    (v : V) (x y : Σ v, Fin (d v)) :
    cabled q n (block (reflGen q (d v))) (fun _ => x) (fun _ => y) =
      block (reflectionCoeff q (d v) (n + 1)) x y := by
  by_cases hx : x.1 = v
  · obtain ⟨v, i⟩ := x
    obtain rfl : v = _ := hx
    refine sub_eq_zero.1 (eq_zero_of_sum_pow (N := d v) n.succ_ne_zero (c := fun i =>
      cabled q n (block (reflGen q (d v))) (fun _ => ⟨v, i⟩) (fun _ => y) -
        block (reflectionCoeff q (d v) (n + 1)) ⟨v, i⟩ y) (fun {B} _ _ z f hz hc => ?_) i)
    have h := sum_pow_mul_cabled q hq hn hz ((isReflection_reflGen q).1.map q f) hc y
    rw [← map_block, ← map_cabled] at h
    simp only [map_sub, mul_sub, Finset.sum_sub_distrib]
    rw [sub_eq_zero]
    refine h.trans ?_
    by_cases hy : y.1 = v
    · obtain ⟨u, j⟩ := y
      obtain rfl : u = v := hy
      have h0 : ∀ i, block (reflectionCoeff q (d u) (n + 1)) ⟨u, i⟩ ⟨u, j⟩ =
        reflectionCoeff q (d u) (n + 1) i j := fun i => dif_pos ⟨rfl, rfl⟩
      simp only [h0]
      exact (congrArg (· ^ (n + 1)) (dif_pos rfl)).trans (row_mul_pow hq hn (by omega) hz f hc j)
    · have h0 : ∀ i, block (reflectionCoeff q (d v) (n + 1)) ⟨v, i⟩ y = 0 := fun i =>
        dif_neg fun h => hy h.2
      simp only [h0, map_zero, mul_zero, Finset.sum_const_zero, rowAt, dif_neg hy,
        zero_pow n.succ_ne_zero]
  · rw [cabled, cable_succ' (n := n + 1) (fun i j h _ => commute_strandBraid q true true h)
      (fun i h _ => commute_single_strandBraid q _ true h) n.lt_succ_self, single_mul_apply]
    have h0 : ∀ (P : Matrix (Fin (d v)) (Fin (d v)) (ReflectionAlgebra q (d v))) z,
        block P x z = 0 := fun P z => dif_neg fun h => hx h.1
    simp only [h0, zero_mul, Finset.sum_const_zero]

/-- A loop: the matrix `C` of the reflection algebra. -/
theorem cabled_loop (hq : IsPrimitiveRoot (q : k) (n + 1)) (hn : Odd (n + 1)) (hn1 : 0 < n) {v : V}
    (f : ReflectionAlgebra q (d v) →ₐ[k] B) (x y : Σ v, Fin (d v)) :
    cabled q n (block ((reflGen q (d v)).map f)) (fun _ => x) (fun _ => y) =
      block ((reflectionCoeff q (d v) (n + 1)).map f) x y := by
  rw [← map_block, ← map_cabled, Matrix.map_apply, cabled_reflGen q hq hn hn1, ← map_block,
    Matrix.map_apply]

end Strands

end FurtherProofs.QuiverAzumaya
