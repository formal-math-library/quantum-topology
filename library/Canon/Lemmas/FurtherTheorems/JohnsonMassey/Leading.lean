/-
Unitriangular representations of a free group on iterated commutators.
-/
import Canon.Lemmas.AlgebraicTopology.MasseyTransport
import Canon.Lemmas.GroupTheory.LieClassUnique
import Canon.Lemmas.Algebra.Lie.FreeGraded

/-!
# Unitriangular representations on iterated commutators

A homomorphism `θ` from a free group to unitriangular integral matrices of size `n + 1` sends the
term `k` of the lower central series to matrices that agree with the identity on the first `k`
diagonals above the main one.  On an iterated commutator with `k + 1` letters the next diagonal is
that of the iterated bracket of the same matrices `θ(x) - 1`.  So the corner entry on the last term
is a linear function of the class in the free Lie ring: the same function that reads a
noncommutative polynomial at the matrices `θ(x) - 1`.

## Main results

* `FurtherTheorems.JohnsonMassey.corner_eq_of_isLieClassEquiv`: the corner entry of an element of the
  last term.
-/

open AlgebraicTopology.Massey (level map_lowerCentralSeries_le_level)
open scoped commutatorElement

namespace FurtherTheorems.JohnsonMassey

variable {n : ℕ}

/-- The matrices of size `n + 1` all of whose entries lie on or above the `m`-th diagonal over the
main one. -/
def diagonalGE (n m : ℕ) : Submodule ℤ (Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) where
  carrier := {A | ∀ i j : Fin (n + 1), (j : ℕ) < i + m → A i j = 0}
  add_mem' hA hB i j h := by rw [Matrix.add_apply, hA i j h, hB i j h, add_zero]
  zero_mem' _ _ _ := rfl
  smul_mem' c A hA i j h := by rw [Matrix.smul_apply, hA i j h, smul_zero]

/-- The product of matrices far above the diagonal is farther above. -/
theorem mul_mem_diagonalGE {p q r : ℕ} (h : p + q = r)
    {A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ}
    (hA : A ∈ diagonalGE n p) (hB : B ∈ diagonalGE n q) : A * B ∈ diagonalGE n r := by
  intro i j hij
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun l _ => ?_
  rcases Nat.lt_or_ge l (i + p) with hl | hl
  · rw [hA i l hl, zero_mul]
  · rw [hB l j (by omega), mul_zero]

/-- Fewer diagonals vanish. -/
theorem diagonalGE_antitone {p q : ℕ} (h : p ≤ q) : diagonalGE n q ≤ diagonalGE n p :=
  fun _ hA i j hij => hA i j (by omega)

/-- Being in a level is agreeing with the identity on the first diagonals. -/
theorem sub_one_mem_diagonalGE {m : ℕ} {g : (Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)ˣ}
    (hg : g ∈ level n m) : (g : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) - 1 ∈
      diagonalGE n (m + 1) := fun i j h => by
  rw [Matrix.sub_apply, (hg i j (by omega)).1, sub_self]

variable {G X : Type*} [Group G] (b : FreeGroupBasis X G)
  (θ : G →* (Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)ˣ)

/-- The evaluation of noncommutative polynomials at the matrices `θ(x) - 1`. -/
noncomputable def evalMatrix : FreeAlgebra ℤ X →ₐ[ℤ] Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
  FreeAlgebra.lift ℤ fun x => (θ (b x) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) - 1

/-- The commutator of two invertible matrices starts with the commutator of their differences from
the identity. -/
theorem commutator_sub_one (x y : (Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)ˣ)
    {P Q : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ} (hP : (x : Matrix _ _ ℤ) - 1 = P)
    (hQ : (y : Matrix _ _ ℤ) - 1 = Q) :
    ((⁅x, y⁆ : (Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)ˣ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) -
      1 = P * Q - Q * P + (P * Q - Q * P) * ((((y * x)⁻¹ :
          (Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)ˣ) : Matrix _ _ ℤ) - 1) := by
  have hD : P * Q - Q * P = x * y - y * x := by
    rw [← hP, ← hQ]
    noncomm_ring
  have e1 : ((y : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) * x) * Units.val (y * x)⁻¹ = 1 := by
    rw [← Units.val_mul, Units.mul_inv]
  rw [mul_sub, mul_one, add_sub_cancel, hD, sub_mul, e1, commutatorElement_def, mul_inv_rev,
    Units.val_mul, Units.val_mul, Units.val_mul, Units.val_mul, mul_assoc (_ * _)]

variable {b θ}

/-- On an iterated commutator a unitriangular representation starts with the iterated bracket. -/
theorem apply_commutatorMonomial (hθ : ∀ x, θ x ∈ level n 0) (m : FreeMagma X) :
    (θ (b.commutatorMonomial m) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) - 1 ∈
        diagonalGE n m.length ∧
      evalMatrix b θ (FreeLieAlgebra.toFreeAlgebra ℤ X (FreeLieAlgebra.monomial ℤ X m)) ∈
        diagonalGE n m.length ∧
      (θ (b.commutatorMonomial m) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) - 1 -
          evalMatrix b θ (FreeLieAlgebra.toFreeAlgebra ℤ X (FreeLieAlgebra.monomial ℤ X m)) ∈
        diagonalGE n (m.length + 1) := by
  induction m with
  | ih1 x =>
    have h : evalMatrix b θ (FreeLieAlgebra.toFreeAlgebra ℤ X
        (FreeLieAlgebra.monomial ℤ X (FreeMagma.of x))) =
        (θ (b x) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) - 1 := by
      rw [FreeLieAlgebra.monomial_of, FreeLieAlgebra.toFreeAlgebra_of, evalMatrix,
        FreeAlgebra.lift_ι_apply]
    rw [h]
    refine ⟨sub_one_mem_diagonalGE (hθ _), sub_one_mem_diagonalGE (hθ _), ?_⟩
    rw [show b.commutatorMonomial (FreeMagma.of x) = b x from rfl, sub_self]
    exact Submodule.zero_mem _
  | ih2 a c ha hc =>
    have hθm : θ (b.commutatorMonomial (a * c)) =
        ⁅θ (b.commutatorMonomial a), θ (b.commutatorMonomial c)⁆ := by
      rw [show b.commutatorMonomial (a * c) =
        ⁅b.commutatorMonomial a, b.commutatorMonomial c⁆ from rfl, map_commutatorElement]
    rw [hθm, commutator_sub_one _ _ rfl rfl, FreeLieAlgebra.monomial_mul,
      FreeLieAlgebra.toFreeAlgebra_lie, map_sub, map_mul, map_mul,
      show (a * c).length = a.length + c.length from rfl]
    have hinv := sub_one_mem_diagonalGE ((level n 0).inv_mem ((level n 0).mul_mem
      (hθ (b.commutatorMonomial c)) (hθ (b.commutatorMonomial a))))
    generalize Units.val (θ (b.commutatorMonomial c) * θ (b.commutatorMonomial a))⁻¹ - 1 = E
      at hinv ⊢
    generalize ((θ (b.commutatorMonomial a) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) - 1) = P at ha ⊢
    generalize ((θ (b.commutatorMonomial c) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) - 1) = Q at hc ⊢
    generalize evalMatrix b θ (FreeLieAlgebra.toFreeAlgebra ℤ X (FreeLieAlgebra.monomial ℤ X a)) = A
      at ha ⊢
    generalize evalMatrix b θ (FreeLieAlgebra.toFreeAlgebra ℤ X (FreeLieAlgebra.monomial ℤ X c)) = C
      at hc ⊢
    obtain ⟨hP, hA, hPA⟩ := ha
    obtain ⟨hQ, hC, hQC⟩ := hc
    have hD : P * Q - Q * P ∈ diagonalGE n (a.length + c.length) :=
      Submodule.sub_mem _ (mul_mem_diagonalGE rfl hP hQ) (mul_mem_diagonalGE (by omega) hQ hP)
    have hrest := mul_mem_diagonalGE rfl hD hinv
    refine ⟨Submodule.add_mem _ hD (diagonalGE_antitone (Nat.le_succ _) hrest),
      Submodule.sub_mem _ (mul_mem_diagonalGE rfl hA hC) (mul_mem_diagonalGE (by omega) hC hA), ?_⟩
    have e : P * Q - Q * P + (P * Q - Q * P) * E - (A * C - C * A) =
        ((P - A) * Q + A * (Q - C)) - ((Q - C) * P + C * (P - A)) + (P * Q - Q * P) * E := by
      noncomm_ring
    rw [e]
    exact Submodule.add_mem _ (Submodule.sub_mem _
      (Submodule.add_mem _ (mul_mem_diagonalGE (by omega) hPA hQ)
        (mul_mem_diagonalGE (by omega) hA hQC))
      (Submodule.add_mem _ (mul_mem_diagonalGE (by omega) hQC hP)
        (mul_mem_diagonalGE (by omega) hC hPA))) hrest

/-- The corner entry is additive on matrices that agree with the identity off the corner. -/
theorem corner_mul {k : ℕ} {g h : (Matrix (Fin (k + 1 + 1)) (Fin (k + 1 + 1)) ℤ)ˣ}
    (hg : g ∈ level (k + 1) k) (hh : h ∈ level (k + 1) k) :
    Units.val (g * h) 0 (Fin.last (k + 1)) =
      Units.val g 0 (Fin.last (k + 1)) + Units.val h 0 (Fin.last (k + 1)) := by
  have h0 := mul_mem_diagonalGE rfl (sub_one_mem_diagonalGE hg) (sub_one_mem_diagonalGE hh) 0
    (Fin.last (k + 1)) (by simp only [Fin.val_last, Fin.val_zero]; omega)
  rw [sub_mul, one_mul, mul_sub, mul_one, Matrix.sub_apply, Matrix.sub_apply, Matrix.sub_apply,
    Matrix.one_apply_ne (Fin.last_pos).ne, ← Units.val_mul] at h0
  linarith

/-- **The corner entry on the last term of the lower central series.**  On the term `k` a
representation of size `k + 2` has the corner entry of the class in the free Lie ring, read at the
matrices `θ(x) - 1`. -/
theorem corner_eq_of_isLieClassEquiv {k : ℕ}
    {θ : G →* (Matrix (Fin (k + 1 + 1)) (Fin (k + 1 + 1)) ℤ)ˣ} (hθ : ∀ x, θ x ∈ level (k + 1) 0)
    {Φ : Additive (Group.lowerCentralPiece G k) ≃+ FreeLieAlgebra.gradedPart ℤ X (k + 1)}
    (hΦ : b.IsLieClassEquiv k Φ) (y : Group.lowerCentralPiece G k) {x : G}
    (hxy : QuotientGroup.mk x = (y : G ⧸ (⊤ : Subgroup G).lowerCentralSeries (k + 1))) :
    (θ x : Matrix (Fin (k + 1 + 1)) (Fin (k + 1 + 1)) ℤ) 0 (Fin.last (k + 1)) =
      evalMatrix b θ (FreeLieAlgebra.toFreeAlgebra ℤ X (Φ (Additive.ofMul y))) 0
        (Fin.last (k + 1)) := by
  have hone : ∀ g ∈ level (k + 1) (k + 1), g = 1 := fun g hg =>
    Units.ext (Matrix.ext fun p q => (hg p q (by have := q.isLt; omega)).1)
  let θ' : G ⧸ (⊤ : Subgroup G).lowerCentralSeries (k + 1) →*
      (Matrix (Fin (k + 1 + 1)) (Fin (k + 1 + 1)) ℤ)ˣ :=
    QuotientGroup.lift _ θ fun x hx => hone _ (map_lowerCentralSeries_le_level θ hθ (k + 1) x hx)
  have hlev : ∀ z ∈ Group.lowerCentralPiece G k, θ' z ∈ level (k + 1) k := by
    rintro _ ⟨w, hw, rfl⟩
    exact map_lowerCentralSeries_le_level θ hθ k w hw
  rw [show θ x = θ' y by rw [← hxy]; rfl]
  obtain ⟨z, hz⟩ := y
  change (θ' z : Matrix (Fin (k + 1 + 1)) (Fin (k + 1 + 1)) ℤ) 0 (Fin.last (k + 1)) = _
  clear hxy x
  have hP : ∀ y : G ⧸ (⊤ : Subgroup G).lowerCentralSeries (k + 1), (∃ m : FreeMagma X,
      m.length = k + 1 ∧ y = QuotientGroup.mk (b.commutatorMonomial m)) →
        y ∈ Group.lowerCentralPiece G k := by
    rintro _ ⟨m, hm, rfl⟩
    exact (Group.mk_mem_lowerCentralPiece_iff k _).2 (b.commutatorMonomial_mem k m hm)
  have hz' := b.lowerCentralPiece_le_closure k hz
  induction hz' using Subgroup.closure_induction with
  | mem y hy =>
    obtain ⟨m, hm, rfl⟩ := hy
    rw [hΦ m ⟨_, hz⟩ hm rfl]
    have h := (apply_commutatorMonomial (b := b) hθ m).2.2 0 (Fin.last (k + 1))
      (by simp only [Fin.val_last, Fin.val_zero]; omega)
    rw [Matrix.sub_apply, Matrix.sub_apply, Matrix.one_apply_ne (Fin.last_pos).ne, sub_zero,
      sub_eq_zero] at h
    exact h
  | one =>
    have h0 : Φ (Additive.ofMul ⟨1, hz⟩) = 0 := map_zero Φ
    rw [h0, ZeroMemClass.coe_zero, map_zero, map_zero, map_one, Units.val_one,
      Matrix.one_apply_ne (Fin.last_pos).ne]
    rfl
  | mul u v hu hv ihu ihv =>
    have huP := (Subgroup.closure_le _).2 hP hu
    have hvP := (Subgroup.closure_le _).2 hP hv
    have h0 : Φ (Additive.ofMul ⟨u * v, hz⟩) =
        Φ (Additive.ofMul ⟨u, huP⟩) + Φ (Additive.ofMul ⟨v, hvP⟩) :=
      map_add Φ (Additive.ofMul ⟨u, huP⟩) (Additive.ofMul ⟨v, hvP⟩)
    rw [h0, Submodule.coe_add, map_add, map_add, Matrix.add_apply, ← ihu huP, ← ihv hvP, map_mul,
      corner_mul (hlev u huP) (hlev v hvP)]
  | inv u hu ihu =>
    have huP := (Subgroup.closure_le _).2 hP hu
    have h0 : Φ (Additive.ofMul ⟨u⁻¹, hz⟩) = -Φ (Additive.ofMul ⟨u, huP⟩) :=
      map_neg Φ (Additive.ofMul ⟨u, huP⟩)
    have h1 := corner_mul (hlev u huP) (hlev u⁻¹ hz)
    rw [← map_mul, mul_inv_cancel, map_one, Units.val_one,
      Matrix.one_apply_ne (Fin.last_pos).ne] at h1
    rw [h0, NegMemClass.coe_neg, map_neg, map_neg, Matrix.neg_apply, ← ihu huP]
    linarith

end FurtherTheorems.JohnsonMassey
