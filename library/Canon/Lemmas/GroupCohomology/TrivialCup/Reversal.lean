/-
Reversing the vertices of inhomogeneous cochains with trivial coefficients.
-/
import Canon.Lemmas.GroupCohomology.TrivialCup
import Canon.Lemmas.SingularCohomology.Reversal

/-!
# The reversal of inhomogeneous cochains

An inhomogeneous `n`-simplex `(x₁, …, xₙ)` of a group has the vertices `1, x₁, x₁x₂, …`, and every
map of vertices gives an inhomogeneous simplex again.  The reversal of the vertices, with the sign
`(-1) ^ (n (n + 1) / 2)`, is a map of cochains with trivial coefficients homotopic to the identity,
and takes a product to the product of the reversals in the other order, up to `(-1) ^ (p q)`.

## Main statements

* `groupCohomology.TrivialCup.reverse_mulAt`: the reversal of a product.
* `groupCohomology.TrivialCup.exists_d_eq_reverse_sub`: a cocycle and its reversal differ by a
  coboundary.
-/

open CategoryTheory SingularSimplex

universe u

namespace groupCohomology.TrivialCup

variable {k G : Type u} [CommRing k] [Group G]

/-- The vertices `1, x₁, x₁x₂, …` of an inhomogeneous simplex, cut off at the last one. -/
def vertexAt {n : ℕ} (x : Fin n → G) (i : ℕ) : G :=
  Fin.partialProd x ⟨min i n, by omega⟩

/-- The inhomogeneous simplex on the vertices selected by `φ`. -/
def select (m : ℕ) (φ : ℕ → ℕ) {n : ℕ} (x : Fin n → G) : Fin m → G :=
  fun r => (vertexAt x (φ r))⁻¹ * vertexAt x (φ (r + 1))

/-- A vertex and the next one differ by the entry between them. -/
theorem vertexAt_succ {n i : ℕ} (x : Fin n → G) (h : i < n) :
    vertexAt x (i + 1) = vertexAt x i * x ⟨i, h⟩ := by
  rw [vertexAt, vertexAt]
  rw [show (⟨min (i + 1) n, by omega⟩ : Fin (n + 1)) = Fin.succ ⟨i, h⟩ from
      Fin.ext (by simp; omega),
    show (⟨min i n, by omega⟩ : Fin (n + 1)) = Fin.castSucc ⟨i, h⟩ from Fin.ext (by simp; omega),
    Fin.partialProd_succ]

/-- All vertices in order give the simplex back. -/
theorem select_id {n : ℕ} (x : Fin n → G) : select n id x = x := by
  funext r
  rw [select, id, id, vertexAt_succ x r.isLt, inv_mul_cancel_left]

/-- Selections that agree on the vertices agree. -/
theorem select_congr {m n : ℕ} {φ χ : ℕ → ℕ} (x : Fin n → G) (h : ∀ i ≤ m, φ i = χ i) :
    select m φ x = select m χ x := by
  funext r
  rw [select, select, h r r.isLt.le, h (r + 1) r.isLt]

/-- The vertices of a selection. -/
theorem vertexAt_select {m n i : ℕ} (φ : ℕ → ℕ) (x : Fin n → G) (hi : i ≤ m) :
    vertexAt (select m φ x) i = (vertexAt x (φ 0))⁻¹ * vertexAt x (φ i) := by
  induction i with
  | zero => simp [vertexAt]
  | succ i ih =>
    rw [vertexAt_succ _ hi, ih (by omega)]
    simp [select, mul_assoc]

/-- Selecting twice selects along the composite. -/
theorem select_select {l m n : ℕ} {φ : ℕ → ℕ} (χ : ℕ → ℕ) (x : Fin n → G)
    (hφ : ∀ i ≤ l, φ i ≤ m) : select l φ (select m χ x) = select l (χ ∘ φ) x := by
  funext r
  have h := hφ r r.isLt.le
  have h' := hφ (r + 1) r.isLt
  simp only [select, Function.comp_apply]
  rw [vertexAt_select χ x h, vertexAt_select χ x h']
  simp [mul_assoc]

/-- A face omits a vertex. -/
theorem face_eq_select {n : ℕ} (i : Fin (n + 2)) (x : Fin (n + 1) → G) :
    face i x = select n (skip i) x := by
  funext r
  have hr := r.isLt
  rw [face_apply, select]
  simp only [skip]
  rcases lt_trichotomy ((r : ℕ) + 1) i with h | h | h
  · rw [if_pos h, if_pos (show (r : ℕ) < i by omega), if_pos h,
      vertexAt_succ x (show (r : ℕ) < n + 1 by omega), inv_mul_cancel_left]
    rfl
  · rw [if_neg (by omega), if_pos h, if_pos (show (r : ℕ) < i by omega), if_neg (by omega),
      vertexAt_succ x (show (r : ℕ) + 1 < n + 1 by omega),
      vertexAt_succ x (show (r : ℕ) < n + 1 by omega), mul_assoc, inv_mul_cancel_left]
    rfl
  · rw [if_neg (by omega), if_neg (by omega), if_neg (show ¬ (r : ℕ) < i by omega),
      if_neg (by omega), vertexAt_succ x (show (r : ℕ) + 1 < n + 1 by omega),
      inv_mul_cancel_left]
    rfl

/-- The differential as a sum over the omitted vertices. -/
theorem d_apply_select {n : ℕ} (f : (Fin n → G) → k) (x : Fin (n + 1) → G) :
    inhomogeneousCochains.d (Rep.trivial k G k) n f x =
      ∑ i ∈ Finset.range (n + 2), (-1 : ℤ) ^ i • f (select n (skip i) x) := by
  refine (d_trivial_apply f x).trans ?_
  rw [← Fin.sum_univ_eq_sum_range (fun i => (-1 : ℤ) ^ i • f (select n (skip i) x)) (n + 2)]
  exact Finset.sum_congr rfl fun i _ => by rw [face_eq_select]

/-- The reversal of an inhomogeneous cochain. -/
def reverse (n : ℕ) (f : (Fin n → G) → k) : (Fin n → G) → k :=
  fun x => revSign n • f (select n (rev n) x)

/-- The homotopy from the reversal to the identity. -/
def reverseHomotopy (n : ℕ) (f : (Fin (n + 1) → G) → k) : (Fin n → G) → k :=
  fun x => ∑ i ∈ Finset.range (n + 1),
    ((-1) ^ i * revSign (n - i)) • f (select (n + 1) (fold n i) x)

/-- A cocycle and its reversal differ by the coboundary of the homotopy. -/
theorem exists_d_eq_reverse_sub {n : ℕ} {f : (Fin (n + 1) → G) → k}
    (hf : inhomogeneousCochains.d (Rep.trivial k G k) (n + 1) f = 0) :
    ∃ h : (Fin n → G) → k,
      ∀ x, inhomogeneousCochains.d (Rep.trivial k G k) n h x = reverse (n + 1) f x - f x := by
  refine ⟨reverseHomotopy n f, fun x => ?_⟩
  have key := sum_fold_skip n (fun φ => f (select (n + 1) φ x))
    fun φ χ h => congrArg f (select_congr x h)
  rw [select_id] at key
  have h2 : ∑ i ∈ Finset.range (n + 2), ∑ j ∈ Finset.range (n + 3),
      ((-1) ^ (i + j) * revSign (n + 1 - i)) •
        f (select (n + 1) (fold (n + 1) i ∘ skip j) x) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    have h0 := congrFun hf (select (n + 1 + 1) (fold (n + 1) i) x)
    rw [show ∀ y, inhomogeneousCochains.d (Rep.trivial k G k) (n + 1) f y = _ from
      d_apply_select f] at h0
    have h1 := congrArg (fun a : k => ((-1) ^ i * revSign (n + 1 - i)) • a) h0
    simp only [Finset.smul_sum, smul_smul] at h1
    refine Eq.trans (Finset.sum_congr rfl fun j hj => ?_) (h1.trans (smul_zero _))
    have hj' := Finset.mem_range.1 hj
    rw [select_select _ x (fun r hr => by simp only [skip]; split_ifs <;> omega), pow_add]
    congr 1
    ring
  rw [h2, add_zero] at key
  show _ = revSign (n + 1) • f (select (n + 1) (rev (n + 1)) x) - f x
  rw [← key, d_apply_select, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [reverseHomotopy, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.1 hi
  rw [select_select _ x (fun r hr => by simp only [fold]; split_ifs <;> omega), smul_smul, pow_add]
  congr 1
  ring

/-- The reversal of a `0`-cochain is the cochain. -/
theorem reverse_zero (f : (Fin 0 → G) → k) : reverse 0 f = f := by
  funext x
  rw [reverse, revSign_zero, one_smul, Subsingleton.elim (select 0 (rev 0) x) x]

/-- The reversal of a product is the signed product of the reversals in the other order. -/
theorem reverse_mulAt {p q n : ℕ} (h : p + q = n) (f : (Fin p → G) → k) (g : (Fin q → G) → k) :
    reverse n (mulAt h f g) =
      (-1 : k) ^ (p * q) • mulAt (show q + p = n by omega) (reverse q g) (reverse p f) := by
  subst h
  funext x
  have hp : (fun i : Fin p => select (p + q) (rev (p + q)) x ⟨i, by omega⟩) =
      select p (rev p) fun i : Fin p => x ⟨q + i, by omega⟩ := by
    funext r
    have hr := r.isLt
    have e : ∀ i ≤ p, vertexAt (fun i : Fin p => x ⟨q + i, by omega⟩) i =
        (vertexAt x q)⁻¹ * vertexAt x (q + i) := by
      intro i hi
      induction i with
      | zero => simp [vertexAt]
      | succ i ih =>
        rw [vertexAt_succ _ (by omega), ih (by omega), ← add_assoc,
          vertexAt_succ x (show q + i < p + q by omega), mul_assoc]
    simp only [select, rev]
    rw [e _ (by omega), e _ (by omega), show p + q - r = q + (p - r) by omega,
      show p + q - (r + 1) = q + (p - (r + 1)) by omega]
    simp [mul_assoc]
  have hq : (fun i : Fin q => select (p + q) (rev (p + q)) x ⟨p + i, by omega⟩) =
      select q (rev q) fun i : Fin q => x ⟨i, by omega⟩ := by
    funext r
    have hr := r.isLt
    have e : ∀ i ≤ q, vertexAt (fun i : Fin q => x ⟨i, by omega⟩) i = vertexAt x i := by
      intro i hi
      induction i with
      | zero => simp [vertexAt]
      | succ i ih =>
        rw [vertexAt_succ _ (by omega), ih (by omega),
          vertexAt_succ x (show i < p + q by omega)]
    simp only [select, rev]
    rw [e _ (by omega), e _ (by omega), show p + q - (p + r) = q - r by omega,
      show p + q - (p + r + 1) = q - (r + 1) by omega]
  show revSign (p + q) • (f _ * g _) = (-1 : k) ^ (p * q) • ((revSign q • g _) * (revSign p • f _))
  rw [hp, hq, revSign_add, zsmul_eq_mul, zsmul_eq_mul, zsmul_eq_mul, smul_eq_mul]
  push_cast
  ring

end groupCohomology.TrivialCup
