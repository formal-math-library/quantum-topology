/-
The numbers of positive and negative squares of an integral symmetric form.
-/
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Order.Bounds.Basic
import Mathlib.Tactic.Linarith

/-!
# Squares of an integral symmetric form

The number of positive squares of a symmetric form on an abelian group is the largest length of a
family whose non-trivial combinations have positive square; no finiteness is asked.  It only sees
the form up to surjections, and it drops by exactly one on the orthogonal of an isotropic vector
which pairs non-trivially.

## Main definitions

* `HandleCalculus.Wall.IsPositiveFamily`: a family spanning a positive definite lattice.
* `HandleCalculus.Wall.HasSquares`: the two numbers of squares of a form.

## Main results

* `HandleCalculus.Wall.hasSquares_iff_of_correspondence`: forms related by a surjection and a
  map which agree have, on the range of the map, the same numbers.
* `HandleCalculus.Wall.hasSquares_succ_iff`: the two numbers across an isotropic vector.
* `HandleCalculus.Wall.HasSquares.pos`: both numbers are then positive.
-/

open Function Matrix

namespace HandleCalculus.Wall

variable {V U A : Type*} [AddCommGroup V] [Module ℤ V] [AddCommGroup U] [Module ℤ U]
  [AddCommGroup A] [Module ℤ A] {n p q : ℕ}

/-- Every non-trivial combination of the family has positive square. -/
def IsPositiveFamily (Q : LinearMap.BilinForm ℤ V) (v : Fin n → V) : Prop :=
  ∀ c : Fin n → ℤ, c ≠ 0 →
    0 < Q (Fintype.linearCombination ℤ v c) (Fintype.linearCombination ℤ v c)

/-- The form has `p` positive and `q` negative squares: these are the largest lengths of
positive families for it and for its opposite. -/
def HasSquares (Q : LinearMap.BilinForm ℤ V) (p q : ℕ) : Prop :=
  IsGreatest {n | ∃ v : Fin n → V, IsPositiveFamily Q v} p ∧
    IsGreatest {n | ∃ v : Fin n → V, IsPositiveFamily (-Q) v} q

/-- The numbers of squares are unique. -/
theorem HasSquares.unique {Q : LinearMap.BilinForm ℤ V} {p' q' : ℕ} (h : HasSquares Q p q)
    (h' : HasSquares Q p' q') : p = p' ∧ q = q' :=
  ⟨h.1.unique h'.1, h.2.unique h'.2⟩

/-- Positive families for one form are those on the range of `f` for the other, when the forms
agree through the surjection `g`. -/
private theorem exists_positive_iff {Q : LinearMap.BilinForm ℤ V} {Q' : LinearMap.BilinForm ℤ U}
    {g : A →ₗ[ℤ] V} (hg : Surjective g) {f : A →ₗ[ℤ] U}
    (h : ∀ a, Q' (f a) (f a) = Q (g a) (g a)) :
    (∃ v : Fin n → V, IsPositiveFamily Q v) ↔
      ∃ w : Fin n → U, (∀ i, w i ∈ LinearMap.range f) ∧ IsPositiveFamily Q' w := by
  have key : ∀ (a : Fin n → A) (c : Fin n → ℤ),
      Q' (Fintype.linearCombination ℤ (f ∘ a) c) (Fintype.linearCombination ℤ (f ∘ a) c) =
        Q (Fintype.linearCombination ℤ (g ∘ a) c) (Fintype.linearCombination ℤ (g ∘ a) c) := by
    intro a c
    have hc := h (∑ i, c i • a i)
    simpa [Fintype.linearCombination_apply] using hc
  constructor
  · rintro ⟨v, hv⟩
    choose a ha using fun i => hg (v i)
    exact ⟨f ∘ a, fun i => ⟨a i, rfl⟩, fun c hc => by
      rw [key, show g ∘ a = v from funext ha]
      exact hv c hc⟩
  · rintro ⟨w, hw, hw'⟩
    choose a ha using hw
    exact ⟨g ∘ a, fun c hc => by
      rw [← key, show f ∘ a = w from funext ha]
      exact hw' c hc⟩

/-- A family has one member too many to be independent of a functional. -/
private theorem exists_positive_ker {Q : LinearMap.BilinForm ℤ V} (l : V →ₗ[ℤ] ℤ)
    {v : Fin (n + 1) → V} (hv : IsPositiveFamily Q v) :
    ∃ w : Fin n → V, (∀ i, l (w i) = 0) ∧ IsPositiveFamily Q w := by
  obtain rfl : ‹Module ℤ V› = AddCommGroup.toIntModule V := Subsingleton.elim _ _
  by_cases h : ∃ j, l (v j) ≠ 0
  · obtain ⟨j, hj⟩ := h
    refine ⟨fun i => l (v j) • v (j.succAbove i) - l (v (j.succAbove i)) • v j, fun i => ?_,
      fun c hc => ?_⟩
    · simp [mul_comm]
    let d : Fin (n + 1) → ℤ :=
      Fin.insertNth j (-∑ i, c i * l (v (j.succAbove i))) fun i => c i * l (v j)
    have e : Fintype.linearCombination ℤ v d = Fintype.linearCombination ℤ
        (fun i => l (v j) • v (j.succAbove i) - l (v (j.succAbove i)) • v j) c := by
      simp [Fintype.linearCombination_apply, Fin.sum_univ_succAbove _ j, d, smul_sub, smul_smul,
        Finset.sum_sub_distrib, ← Finset.sum_smul]
      abel
    rw [← e]
    refine hv d fun hd => hc (funext fun i => ?_)
    simpa [d, hj] using congrFun hd (j.succAbove i)
  · simp only [not_exists, not_not] at h
    refine ⟨v ∘ Fin.castSucc, fun i => h _, fun c hc => ?_⟩
    have e : Fintype.linearCombination ℤ v (Fin.snoc c 0) =
        Fintype.linearCombination ℤ (v ∘ Fin.castSucc) c := by
      simp [Fintype.linearCombination_apply, Fin.sum_univ_castSucc]
    rw [← e]
    exact hv _ fun hd => hc (funext fun i => by simpa using congrFun hd i.castSucc)

/-- A positive family orthogonal to an isotropic vector which pairs non-trivially extends. -/
private theorem exists_positive_succ {Q : LinearMap.BilinForm ℤ V} (hQ : ∀ x y, Q x y = Q y x)
    {a u : V} (ha : Q a a = 0) (hu : Q a u ≠ 0) {v : Fin n → V} (hv : IsPositiveFamily Q v)
    (hva : ∀ i, Q a (v i) = 0) : ∃ w : Fin (n + 1) → V, IsPositiveFamily Q w := by
  obtain rfl : ‹Module ℤ V› = AddCommGroup.toIntModule V := Subsingleton.elim _ _
  let G : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => Q (v i) (v j)
  have hG : G.det ≠ 0 := fun hdet => by
    obtain ⟨c, hc, hGc⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
    refine (hv c hc).ne' ?_
    rw [Fintype.linearCombination_apply, map_sum Q, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    have := congrFun hGc i
    simp only [G, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at this
    simp only [map_sum, map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [Finset.sum_congr rfl fun j _ => show c j * (c i * Q (v i) (v j)) =
      c i * (Q (v i) (v j) * c j) by ring, ← Finset.mul_sum, this, mul_zero]
  let b : Fin n → ℤ := fun i => Q (v i) u
  let c : Fin n → ℤ := -(G.adjugate *ᵥ b)
  let u' := G.det • u + Fintype.linearCombination ℤ v c
  have hperp : ∀ i, Q (v i) u' = 0 := fun i => by
    have e : (G *ᵥ c) i = -(G.det * b i) := by
      simp [c, Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_adjugate]
    simp only [u', map_add, map_smul, Fintype.linearCombination_apply, map_sum, smul_eq_mul]
    rw [show (∑ j, c j * Q (v i) (v j)) = (G *ᵥ c) i from
      Finset.sum_congr rfl fun j _ => mul_comm _ _, e]
    show G.det * b i + _ = 0
    ring
  have hva' : ∀ d, Q a (Fintype.linearCombination ℤ v d) = 0 := fun d => by
    simp [Fintype.linearCombination_apply, hva]
  have hm : Q a u' ≠ 0 := by
    simp only [u', map_add, map_smul, hva', add_zero, smul_eq_mul]
    exact mul_ne_zero hG hu
  let t : ℤ := Q a u' * (|Q u' u'| + 1)
  let w := u' + t • a
  have hw : 0 < Q w w := by
    have e : Q w w = Q u' u' + 2 * (t * Q a u') := by
      simp [w, ha, hQ u' a]
      ring
    have h1 : 1 ≤ Q a u' * Q a u' := by nlinarith [mul_self_pos.2 hm]
    rw [e]
    simp only [t]
    nlinarith [neg_abs_le (Q u' u'), abs_nonneg (Q u' u'),
      mul_le_mul_of_nonneg_right h1 (add_nonneg (abs_nonneg (Q u' u')) one_pos.le)]
  have hwv : ∀ d, Q w (Fintype.linearCombination ℤ v d) = 0 := fun d => by
    have : ∀ i, Q w (v i) = 0 := fun i => by
      simp [w, hva, hQ u' (v i), hperp]
    simp [Fintype.linearCombination_apply, this]
  refine ⟨Fin.cons w v, fun d hd => ?_⟩
  have e : Fintype.linearCombination ℤ (Fin.cons w v) d =
      d 0 • w + Fintype.linearCombination ℤ v (Fin.tail d) := by
    simp [Fintype.linearCombination_apply, Fin.sum_univ_succ, Fin.tail]
  set x := Fintype.linearCombination ℤ v (Fin.tail d)
  have e' : Q (d 0 • w + x) (d 0 • w + x) = d 0 * d 0 * Q w w + Q x x := by
    simp [hQ x w, x, hwv]
    ring
  rw [e, e']
  by_cases hd' : Fin.tail d = 0
  · have h0 : d 0 ≠ 0 := fun h0 => hd (funext fun i => by
      refine Fin.cases h0 (fun j => ?_) i
      exact congrFun hd' j)
    simp only [x, hd', map_zero, add_zero]
    exact mul_pos (mul_self_pos.2 h0) hw
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (mul_self_nonneg _) hw.le) (hv _ hd')

/-- The empty family is positive. -/
private theorem exists_positive_zero (Q : LinearMap.BilinForm ℤ V) :
    ∃ v : Fin 0 → V, IsPositiveFamily Q v :=
  ⟨Fin.elim0, fun c hc => absurd (Subsingleton.elim c 0) hc⟩

/-- An isotropic vector which pairs non-trivially gives squares of both signs. -/
theorem HasSquares.pos {Q : LinearMap.BilinForm ℤ V} (h : HasSquares Q p q)
    (hQ : ∀ x y, Q x y = Q y x) {a u : V} (ha : Q a a = 0) (hu : Q a u ≠ 0) : 0 < p ∧ 0 < q :=
  ⟨h.1.2 (exists_positive_succ hQ ha hu (exists_positive_zero Q).choose_spec fun i => i.elim0),
    h.2.2 (exists_positive_succ (fun x y => by simp [hQ x y]) (a := a) (by simp [ha]) (u := u)
      (by simpa using hu) (exists_positive_zero (-Q)).choose_spec fun i => i.elim0)⟩

/-- One half of `hasSquares_iff_of_correspondence`. -/
private theorem isGreatest_iff_of_correspondence {Q : LinearMap.BilinForm ℤ V}
    {Q' : LinearMap.BilinForm ℤ U} {g : A →ₗ[ℤ] V} (hg : Surjective g) {f : A →ₗ[ℤ] U}
    (hf : Surjective f) (h : ∀ a, Q' (f a) (f a) = Q (g a) (g a)) :
    IsGreatest {n | ∃ v : Fin n → V, IsPositiveFamily Q v} p ↔
      IsGreatest {n | ∃ v : Fin n → U, IsPositiveFamily Q' v} p := by
  have : {n | ∃ v : Fin n → V, IsPositiveFamily Q v} =
      {n | ∃ v : Fin n → U, IsPositiveFamily Q' v} := by
    ext m
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, exists_positive_iff hg h]
    simp [LinearMap.range_eq_top.2 hf]
  rw [this]

/-- Two forms which agree through two surjections have the same numbers of squares. -/
theorem hasSquares_iff_of_correspondence {Q : LinearMap.BilinForm ℤ V}
    {Q' : LinearMap.BilinForm ℤ U} {g : A →ₗ[ℤ] V} (hg : Surjective g) {f : A →ₗ[ℤ] U}
    (hf : Surjective f) (h : ∀ a, Q' (f a) (f a) = Q (g a) (g a)) :
    HasSquares Q p q ↔ HasSquares Q' p q :=
  and_congr (isGreatest_iff_of_correspondence hg hf h)
    (isGreatest_iff_of_correspondence hg hf fun a => by simp [h])

/-- One half of `hasSquares_succ_iff`. -/
private theorem isGreatest_succ_iff {Q : LinearMap.BilinForm ℤ V} {Q' : LinearMap.BilinForm ℤ U}
    (hQ : ∀ x y, Q' x y = Q' y x) {g : A →ₗ[ℤ] V} (hg : Surjective g) {f : A →ₗ[ℤ] U}
    (h : ∀ a, Q' (f a) (f a) = Q (g a) (g a)) {a u : U} (ha : Q' a a = 0) (hu : Q' a u ≠ 0)
    (hf : LinearMap.range f = LinearMap.ker (Q' a)) :
    IsGreatest {n | ∃ v : Fin n → U, IsPositiveFamily Q' v} (p + 1) ↔
      IsGreatest {n | ∃ v : Fin n → V, IsPositiveFamily Q v} p := by
  have key : ∀ {m}, (∃ v : Fin (m + 1) → U, IsPositiveFamily Q' v) ↔
      ∃ v : Fin m → V, IsPositiveFamily Q v := fun {m} => by
    rw [exists_positive_iff hg h]
    constructor
    · rintro ⟨v, hv⟩
      obtain ⟨w, hw, hw'⟩ := exists_positive_ker (Q' a) hv
      exact ⟨w, fun i => hf ▸ LinearMap.mem_ker.2 (hw i), hw'⟩
    · rintro ⟨w, hw, hw'⟩
      exact exists_positive_succ hQ ha hu hw' fun i => LinearMap.mem_ker.1 (hf ▸ hw i)
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨key.1 h1, fun m hm => Nat.le_of_succ_le_succ (h2 (key.2 hm))⟩
  · rintro ⟨h1, h2⟩
    refine ⟨key.2 h1, fun m hm => ?_⟩
    cases m with
    | zero => exact Nat.zero_le _
    | succ m => exact Nat.succ_le_succ (h2 (key.1 hm))

/-- **An isotropic vector carries one square of each sign.**  If `f` maps onto the orthogonal of
an isotropic vector which pairs non-trivially, and the forms agree through the surjection `g`,
the larger form has one square more of each sign. -/
theorem hasSquares_succ_iff {Q : LinearMap.BilinForm ℤ V} {Q' : LinearMap.BilinForm ℤ U}
    (hQ : ∀ x y, Q' x y = Q' y x) {g : A →ₗ[ℤ] V} (hg : Surjective g) {f : A →ₗ[ℤ] U}
    (h : ∀ a, Q' (f a) (f a) = Q (g a) (g a)) {a u : U} (ha : Q' a a = 0) (hu : Q' a u ≠ 0)
    (hf : LinearMap.range f = LinearMap.ker (Q' a)) :
    HasSquares Q' (p + 1) (q + 1) ↔ HasSquares Q p q :=
  and_congr (isGreatest_succ_iff hQ hg h ha hu hf)
    (isGreatest_succ_iff (fun x y => by simp [hQ x y]) hg (fun b => by simp [h b])
      (a := a) (by simp [ha]) (u := u) (by simpa using hu)
      (hf.trans (Submodule.ext fun x => by simp)))

end HandleCalculus.Wall
