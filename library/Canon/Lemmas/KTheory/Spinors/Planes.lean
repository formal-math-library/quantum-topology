/-
Spinors of a space with turned planes.
-/
import Canon.Lemmas.KTheory.Spinors.Irreducible
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Spinors of `ℝ^(2k)` plus planes

In the coordinates `(u, z)` of `ℝ^(2k) × ℂ^P` the standard spinors are those of `ℝ^(2k)` tensor
the functions on the sign vectors `Fin P → Bool`.  The diagonal matrix with entries
`exp (i ∑ ±θ j)` turns the `j`-th plane by twice `θ j` and fixes `ℝ^(2k)`.  A connected family of
unitary spinor transformations of determinant one covering such turns is equal to it.

## Main definitions and results

* `Matrix.planeEquiv`, `Matrix.planeCoordsEquiv`: the indices and the coordinates.
* `Matrix.turnPhase`, `Matrix.planeSign`: the eigenvalue and the parity of a sign vector.
* `KTheory.Spinors.exists_unitary_turns`: the form of a family of turns on any spinors.
-/

noncomputable section

open Matrix
open scoped Kronecker

namespace Matrix

variable (k : ℕ)

/-- The basis of the spinors of `ℝ^(2k)` plus `P` planes: one vector for a basis vector of the
spinors of `ℝ^(2k)` and a sign for each plane. -/
def planeEquiv : ∀ P : ℕ, Fin (2 ^ k) × (Fin P → Bool) ≃ Fin (2 ^ (k + P))
  | 0 => Equiv.prodUnique _ _
  | P + 1 =>
    ((((Equiv.refl (Fin (2 ^ k))).prodCongr (Fin.snocEquiv fun _ => Bool).symm).trans
      ((Equiv.prodAssoc (Fin (2 ^ k)) Bool (Fin P → Bool)).symm.trans
        (((Equiv.prodComm _ _).prodCongr (Equiv.refl (Fin P → Bool))).trans
          (Equiv.prodAssoc _ _ _)))).trans (Equiv.boolProdEquivSum _)).trans
      ((Equiv.sumCongr (planeEquiv P) (planeEquiv P)).trans (doublingEquiv (k + P)))

variable {k} {P : ℕ}

/-- The basis vectors with the last sign positive. -/
theorem planeEquiv_snoc_false (a : Fin (2 ^ k)) (b : Fin P → Bool) :
    planeEquiv k (P + 1) (a, Fin.snoc b false) =
      doublingEquiv (k + P) (Sum.inl (planeEquiv k P (a, b))) := by
  simp [planeEquiv, Fin.snocEquiv, Equiv.boolProdEquivSum]

/-- The basis vectors with the last sign negative. -/
theorem planeEquiv_snoc_true (a : Fin (2 ^ k)) (b : Fin P → Bool) :
    planeEquiv k (P + 1) (a, Fin.snoc b true) =
      doublingEquiv (k + P) (Sum.inr (planeEquiv k P (a, b))) := by
  simp [planeEquiv, Fin.snocEquiv, Equiv.boolProdEquivSum]

/-- The parity of a sign vector. -/
def planeSign (b : Fin P → Bool) : ℤ :=
  ∏ j, if b j then -1 else 1

/-- The eigenvalue `exp (i ∑ ±θ j)` of a sign vector. -/
def turnPhase (θ : Fin P → ℝ) (b : Fin P → Bool) : ℂ :=
  Complex.exp ((∑ j, if b j then -(θ j : ℂ) else θ j) * Complex.I)

/-- The eigenvalues of a sum of angles multiply. -/
theorem turnPhase_add (θ θ' : Fin P → ℝ) (b : Fin P → Bool) :
    turnPhase (θ + θ') b = turnPhase θ b * turnPhase θ' b := by
  rw [turnPhase, turnPhase, turnPhase, ← Complex.exp_add, ← add_mul, ← Finset.sum_add_distrib]
  congr 2
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp [neg_add_rev, add_comm]

/-- No angle gives the eigenvalue one. -/
theorem turnPhase_zero (b : Fin P → Bool) : turnPhase (0 : Fin P → ℝ) b = 1 := by
  simp [turnPhase]

/-- The eigenvalue of a longer sign vector. -/
theorem turnPhase_snoc (θ : Fin (P + 1) → ℝ) (b : Fin P → Bool) (s : Bool) :
    turnPhase θ (Fin.snoc b s) = Complex.exp ((if s then -(θ (Fin.last P) : ℂ) else θ (Fin.last P))
      * Complex.I) * turnPhase (fun j => θ j.castSucc) b := by
  rw [turnPhase, turnPhase, ← Complex.exp_add, ← add_mul, Fin.sum_univ_castSucc]
  simp [add_comm]

variable (k) in
/-- The turn by twice the angles on the spinors. -/
def turnDiag (θ : Fin P → ℝ) : Matrix (Fin (2 ^ (k + P))) (Fin (2 ^ (k + P))) ℂ :=
  diagonal fun i => turnPhase θ ((planeEquiv k P).symm i).2

/-- Turns multiply. -/
theorem turnDiag_mul (θ θ' : Fin P → ℝ) :
    turnDiag k θ * turnDiag k θ' = turnDiag k (θ + θ') := by
  simp [turnDiag, turnPhase_add]

/-- No turn is the identity. -/
theorem turnDiag_zero : turnDiag k (0 : Fin P → ℝ) = 1 := by
  simp [turnDiag, turnPhase_zero, diagonal_one]

/-- A turn in the next size. -/
theorem turnDiag_succ (θ : Fin (P + 1) → ℝ) :
    turnDiag k θ = spinorBlock
      (Complex.exp (θ (Fin.last P) * Complex.I) • turnDiag k fun j => θ j.castSucc) 0 0
      (Complex.exp (-(θ (Fin.last P) : ℂ) * Complex.I) •
        turnDiag k fun j => θ j.castSucc) := by
  rw [spinorBlock, turnDiag, turnDiag, ← diagonal_smul, ← diagonal_smul, fromBlocks_diagonal,
    submatrix_diagonal_equiv]
  congr 1
  funext i
  obtain ⟨⟨a, b⟩, rfl⟩ := (planeEquiv k (P + 1)).surjective i
  obtain ⟨⟨s, b⟩, rfl⟩ := (Fin.snocEquiv fun _ => Bool).surjective b
  rw [Equiv.symm_apply_apply, Function.comp_apply]
  rcases s with _ | _ <;>
    simp [Fin.snocEquiv, planeEquiv_snoc_false, planeEquiv_snoc_true, turnPhase_snoc]

/-- A turn has determinant one. -/
theorem det_turnDiag : ∀ {P : ℕ} (θ : Fin P → ℝ), (turnDiag k θ).det = 1
  | 0, θ => by rw [Subsingleton.elim θ 0, turnDiag_zero, det_one]
  | P + 1, θ => by
    rw [turnDiag_succ, spinorBlock, det_submatrix_equiv_self, det_fromBlocks_zero₁₂, det_smul,
      det_smul, det_turnDiag, mul_one, mul_one, ← mul_pow, ← Complex.exp_add]
    simp

/-- Turns commute with the grading. -/
theorem commute_turnDiag_spinorGrading (θ : Fin P → ℝ) :
    Commute (turnDiag k θ) (spinorGrading (k + P)) :=
  commute_diagonal _ _

variable (k) in
/-- The coordinates `(u, z)` of `ℝ^(2k)` plus `P` planes. -/
def planeCoords : ∀ P : ℕ,
    ((Fin (2 * k) → ℝ) × (Fin P → ℂ)) →ₗ[ℝ] (Fin (2 * (k + P)) → ℝ)
  | 0 => LinearMap.fst ℝ _ _
  | P + 1 =>
    { toFun := fun w => Fin.snoc (Fin.snoc (planeCoords P (w.1, fun j => w.2 j.castSucc))
        (-(w.2 (Fin.last P)).im)) (w.2 (Fin.last P)).re
      map_add' := fun v w => by
        have h := (planeCoords P).map_add (v.1, fun j => v.2 j.castSucc)
          (w.1, fun j => w.2 j.castSucc)
        rw [Prod.mk_add_mk] at h
        funext i
        refine Fin.lastCases ?_ (Fin.lastCases ?_ fun j => ?_) i
        · simp
        · simp [add_comm]
        · simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Fin.snoc_castSucc]
          exact congrFun h j
      map_smul' := fun r w => by
        have h := (planeCoords P).map_smul r (w.1, fun j => w.2 j.castSucc)
        rw [Prod.smul_mk] at h
        funext i
        refine Fin.lastCases ?_ (Fin.lastCases ?_ fun j => ?_) i
        · simp
        · simp
        · simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, Fin.snoc_castSucc,
            RingHom.id_apply]
          exact congrFun h j }

/-- Clifford multiplication in the coordinates. -/
theorem complexGamma_planeCoords_succ (u : Fin (2 * k) → ℝ) (z : Fin (P + 1) → ℂ) :
    complexGamma (k + (P + 1)) (planeCoords k (P + 1) (u, z)) =
      spinorBlock (complexGamma (k + P) (planeCoords k P (u, fun j => z j.castSucc)))
        (z (Fin.last P) • spinorGrading (k + P))
        (starRingEnd ℂ (z (Fin.last P)) • spinorGrading (k + P))
        (complexGamma (k + P) (planeCoords k P (u, fun j => z j.castSucc))) := by
  show complexGamma (k + P + 1) (Fin.snoc (Fin.snoc _ _) _ : Fin (2 * (k + P) + 1 + 1) → ℝ) = _
  rw [complexGamma_snoc]
  congr 2 <;> apply Complex.ext <;> simp

/-- The squared length in the coordinates. -/
theorem planeCoords_dotProduct : ∀ {P : ℕ} (u : Fin (2 * k) → ℝ) (z : Fin P → ℂ),
    planeCoords k P (u, z) ⬝ᵥ planeCoords k P (u, z) = u ⬝ᵥ u + ∑ j, Complex.normSq (z j)
  | 0, u, z => by simp [planeCoords]
  | P + 1, u, z => by
    have ih := planeCoords_dotProduct u fun j => z j.castSucc
    show (Fin.snoc (Fin.snoc _ _) _ : Fin (2 * (k + P) + 1 + 1) → ℝ) ⬝ᵥ _ = _
    simp only [dotProduct, Fin.sum_univ_castSucc (n := 2 * (k + P) + 1),
      Fin.sum_univ_castSucc (n := 2 * (k + P)), Fin.sum_univ_castSucc (n := P), planeCoords,
      LinearMap.coe_mk, AddHom.coe_mk, Fin.snoc_castSucc, Fin.snoc_last] at ih ⊢
    rw [ih, Complex.normSq_apply (z (Fin.last P))]
    erw [Fin.snoc_last, Fin.snoc_last]
    ring

variable (k P) in
/-- The coordinates are bijective. -/
def planeCoordsEquiv : ((Fin (2 * k) → ℝ) × (Fin P → ℂ)) ≃ₗ[ℝ] (Fin (2 * (k + P)) → ℝ) :=
  LinearEquiv.ofBijective (planeCoords k P) <| by
    have h : Function.Injective (planeCoords k P) := by
      refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
      have h0 := planeCoords_dotProduct w.1 w.2
      rw [Prod.mk.eta, hw, zero_dotProduct] at h0
      have hu : 0 ≤ w.1 ⬝ᵥ w.1 := Finset.sum_nonneg fun i _ => mul_self_nonneg _
      have hz : 0 ≤ ∑ j, Complex.normSq (w.2 j) :=
        Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _
      refine Prod.ext (dotProduct_self_eq_zero.1 (by linarith)) (funext fun j => ?_)
      have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => Complex.normSq_nonneg _).1
        (show ∑ j, Complex.normSq (w.2 j) = 0 by linarith) j (Finset.mem_univ j)
      exact Complex.normSq_eq_zero.1 this
    refine ⟨h, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).1 h⟩
    simp [Module.finrank_pi_fintype, Complex.finrank_real_complex]
    omega

/-- The value of the coordinates. -/
theorem planeCoordsEquiv_apply (w : (Fin (2 * k) → ℝ) × (Fin P → ℂ)) :
    planeCoordsEquiv k P w = planeCoords k P w :=
  rfl

/-- **A turn covers the rotation of the planes.** -/
theorem turnDiag_mul_complexGamma : ∀ {P : ℕ} (θ : Fin P → ℝ) (u : Fin (2 * k) → ℝ)
    (z : Fin P → ℂ), turnDiag k θ * complexGamma (k + P) (planeCoords k P (u, z)) =
      complexGamma (k + P) (planeCoords k P
        (u, fun j => Complex.exp (2 * θ j * Complex.I) * z j)) * turnDiag k θ
  | 0, θ, u, z => by
    rw [Subsingleton.elim θ 0, turnDiag_zero]
    simp [planeCoords]
  | P + 1, θ, u, z => by
    have ih := turnDiag_mul_complexGamma (fun j => θ j.castSucc) u fun j => z j.castSucc
    have hc := (commute_turnDiag_spinorGrading (k := k) fun j => θ j.castSucc).eq
    rw [turnDiag_succ, complexGamma_planeCoords_succ, complexGamma_planeCoords_succ,
      spinorBlock_mul, spinorBlock_mul]
    simp only [zero_mul, mul_zero, add_zero, zero_add, smul_mul_assoc, mul_smul_comm, smul_zero,
      ih, hc, smul_smul, map_mul, ← Complex.exp_conj, Complex.conj_ofReal, Complex.conj_I,
      map_ofNat]
    have h1 : Complex.exp (2 * θ (Fin.last P) * Complex.I) =
        Complex.exp (θ (Fin.last P) * Complex.I) * Complex.exp (θ (Fin.last P) * Complex.I) := by
      rw [← Complex.exp_add]
      ring_nf
    have h2 : Complex.exp (2 * θ (Fin.last P) * -Complex.I) =
        Complex.exp (-(θ (Fin.last P) : ℂ) * Complex.I) *
          Complex.exp (-(θ (Fin.last P) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]
      ring_nf
    have h3 : Complex.exp (θ (Fin.last P) * Complex.I) *
        Complex.exp (-(θ (Fin.last P) : ℂ) * Complex.I) = 1 := by
      rw [← Complex.exp_add]
      simp
    rw [h1, h2]
    congr 2
    · linear_combination -(z (Fin.last P) * Complex.exp (θ (Fin.last P) * Complex.I)) * h3
    · linear_combination -((starRingEnd ℂ) (z (Fin.last P)) *
        Complex.exp (-(θ (Fin.last P) : ℂ) * Complex.I)) * h3

/-- The vectors of `ℝ^(2k)` act on the first factor. -/
theorem complexGamma_planeCoords_zero : ∀ {P : ℕ} (u : Fin (2 * k) → ℝ),
    (complexGamma (k + P) (planeCoords k P (u, 0))).submatrix (planeEquiv k P) (planeEquiv k P) =
      complexGamma k u ⊗ₖ (1 : Matrix (Fin P → Bool) (Fin P → Bool) ℂ)
  | 0, u => by
    ext ⟨a, b⟩ ⟨a', b'⟩
    simp [planeEquiv, planeCoords, Subsingleton.elim b b']
  | P + 1, u => by
    have ih := complexGamma_planeCoords_zero (P := P) u
    ext ⟨a, b⟩ ⟨a', b'⟩
    obtain ⟨⟨s, b⟩, rfl⟩ := (Fin.snocEquiv fun _ => Bool).surjective b
    obtain ⟨⟨s', b'⟩, rfl⟩ := (Fin.snocEquiv fun _ => Bool).surjective b'
    have hi := congrFun (congrFun ih (a, b)) (a', b')
    simp only [submatrix_apply, kronecker_apply] at hi ⊢
    rw [complexGamma_planeCoords_succ]
    have hb : ((Fin.snoc b s : Fin (P + 1) → Bool) = Fin.snoc b' s') ↔ b = b' ∧ s = s' :=
      Fin.snoc_inj
    rcases s with _ | _ <;> rcases s' with _ | _ <;>
      simp [Fin.snocEquiv, planeEquiv_snoc_false, planeEquiv_snoc_true, spinorBlock, one_apply, hb,
        hi, ← Pi.zero_def]

/-- The grading is the product of the gradings of the factors. -/
theorem spinorGrading_submatrix_planeEquiv : ∀ {P : ℕ},
    (spinorGrading (k + P)).submatrix (planeEquiv k P) (planeEquiv k P) =
      spinorGrading k ⊗ₖ diagonal fun b : Fin P → Bool => (planeSign b : ℂ)
  | 0 => by
    ext ⟨a, b⟩ ⟨a', b'⟩
    simp [planeEquiv, Subsingleton.elim b b', planeSign]
  | P + 1 => by
    have ih := spinorGrading_submatrix_planeEquiv (P := P)
    ext ⟨a, b⟩ ⟨a', b'⟩
    obtain ⟨⟨s, b⟩, rfl⟩ := (Fin.snocEquiv fun _ => Bool).surjective b
    obtain ⟨⟨s', b'⟩, rfl⟩ := (Fin.snocEquiv fun _ => Bool).surjective b'
    have hi := congrFun (congrFun ih (a, b)) (a', b')
    simp only [submatrix_apply, kronecker_apply] at hi ⊢
    have hb : ((Fin.snoc b s : Fin (P + 1) → Bool) = Fin.snoc b' s') ↔ b = b' ∧ s = s' :=
      Fin.snoc_inj
    rw [show spinorGrading (k + (P + 1)) = spinorBlock (spinorGrading (k + P)) 0 0
      (-spinorGrading (k + P)) from spinorGrading_succ (k + P)]
    rcases s with _ | _ <;> rcases s' with _ | _ <;>
      simp [Fin.snocEquiv, planeEquiv_snoc_false, planeEquiv_snoc_true, spinorBlock, hi,
        diagonal_apply, hb, planeSign, Fin.prod_univ_castSucc, neg_ite]

end Matrix

namespace KTheory.Spinors

/-- **A family of turns on spinors.**  Spinors of `ℝ^(2k) × ℂ^P` with a grading and a continuous
family of transformations of determinant one over a connected space that cover the turns of the
planes by twice `θ` are, in a unitary basis, the spinors of `ℝ^(2k)` tensor the sign vectors,
turned by `exp (i ∑ ±θ j)`. -/
theorem exists_unitary_turns {k P N : ℕ} (hN : N = k + P)
    (c : ((Fin (2 * k) → ℝ) × (Fin P → ℂ)) →ₗ[ℝ] Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ)
    (hc : ∀ w, c w * c w = (w.1 ⬝ᵥ w.1 + ∑ j, Complex.normSq (w.2 j)) • 1)
    (hh : ∀ w, (c w)ᴴ = c w) {E : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ} (hE₂ : E * E = 1)
    (hE : ∀ w, E * c w = -(c w * E)) {Y : Type*} [TopologicalSpace Y] [PreconnectedSpace Y]
    {R : Y → Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ} (hR : Continuous R) {θ : Y → Fin P → ℝ}
    (hθ : Continuous θ) {y₀ : Y} (hR₀ : R y₀ = 1) (hθ₀ : θ y₀ = 0)
    (hdet : ∀ y, (R y).det = 1)
    (hrot : ∀ y u z, R y * c (u, z) =
      c (u, fun j => Complex.exp (2 * θ y j * Complex.I) * z j) * R y) :
    ∃ (U : Matrix (Fin (2 ^ N)) (Fin (2 ^ k) × (Fin P → Bool)) ℂ) (s : ℤˣ),
      Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      (∀ u, c (u, 0) * U = U * (complexGamma k u ⊗ₖ 1)) ∧
      E * U = ((s : ℤ) : ℂ) • (U * (spinorGrading k ⊗ₖ diagonal fun b => (planeSign b : ℂ))) ∧
      ∀ y, R y * U = U * diagonal fun i => turnPhase (θ y) i.2 := by
  subst hN
  set e := planeCoordsEquiv k P
  obtain ⟨U₀, hU₀, hcU₀⟩ := exists_unitary_complexGamma (c ∘ₗ e.symm.toLinearMap)
    (fun v => by
      obtain ⟨⟨u, z⟩, rfl⟩ := e.surjective v
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, hc]
      rw [planeCoordsEquiv_apply, planeCoords_dotProduct])
    fun v => hh _
  have hcU : ∀ w, c w * U₀ = U₀ * complexGamma (k + P) (planeCoords k P w) := fun w => by
    have h := hcU₀ (e w)
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply] at h
    exact h
  have hUU : U₀ᴴ * U₀ = 1 := mem_unitaryGroup_iff'.1 hU₀
  have hUU' : U₀ * U₀ᴴ = 1 := mem_unitaryGroup_iff.1 hU₀
  have hcU' : ∀ w, U₀ᴴ * c w = complexGamma (k + P) (planeCoords k P w) * U₀ᴴ := fun w => by
    rw [← mul_one (U₀ᴴ * c w), ← hUU', ← mul_assoc, mul_assoc _ _ U₀, hcU, ← mul_assoc, hUU,
      one_mul]
  -- the grading
  obtain ⟨s, hs⟩ := exists_sign_of_anticommute (E := U₀ᴴ * E * U₀)
    (fun v => by
      obtain ⟨w, rfl⟩ := e.surjective v
      rw [planeCoordsEquiv_apply, mul_assoc, ← hcU, ← mul_assoc, mul_assoc _ E, hE, mul_neg,
        neg_mul, ← mul_assoc, hcU', mul_assoc _ _ E, mul_assoc])
    (by rw [mul_assoc, ← mul_assoc U₀, ← mul_assoc U₀, hUU', one_mul, mul_assoc _ E,
      ← mul_assoc E, hE₂, one_mul, hUU])
  -- the turns
  set Q : Y → Matrix (Fin (2 ^ (k + P))) (Fin (2 ^ (k + P))) ℂ :=
    fun y => U₀ᴴ * R y * U₀ * turnDiag k (-θ y) with hQ
  have hQc : ∀ y, ∃ r : ℂ, Q y = r • 1 := fun y =>
    exists_smul_one_of_commute_complexGamma fun v => by
    obtain ⟨⟨u, z⟩, rfl⟩ := e.surjective v
    rw [planeCoordsEquiv_apply, Commute, SemiconjBy, hQ]
    simp only
    rw [mul_assoc, turnDiag_mul_complexGamma, ← mul_assoc, mul_assoc _ U₀, ← hcU, ← mul_assoc,
      mul_assoc _ (R y), hrot, ← mul_assoc, hcU']
    simp only [← mul_assoc (Complex.exp _), ← Complex.exp_add, Pi.neg_apply, Complex.ofReal_neg]
    simp only [mul_neg, neg_mul, add_neg_cancel, Complex.exp_zero, one_mul, mul_assoc]
  choose r hr using hQc
  have hr0 : ∀ y, r y = Q y ⟨0, Nat.two_pow_pos _⟩ ⟨0, Nat.two_pow_pos _⟩ := fun y => by simp [hr]
  have hrc : Continuous r := by
    rw [funext hr0]
    have hT : Continuous fun y => turnDiag k (-θ y) := by
      refine Continuous.matrix_diagonal (continuous_pi fun i => ?_)
      refine Complex.continuous_exp.comp (Continuous.mul ?_ continuous_const)
      refine continuous_finsetSum _ fun j _ => ?_
      split_ifs <;> fun_prop
    exact (((continuous_const.matrix_mul hR).matrix_mul continuous_const).matrix_mul
      hT).matrix_elem _ _
  have hrn : ∀ y, r y ^ (2 ^ (k + P)) = 1 := fun y => by
    have h := congrArg Matrix.det (hr y)
    rw [hQ, det_mul, det_mul, det_mul, hdet, det_turnDiag, mul_one, mul_one, ← det_mul, hUU,
      det_one, det_smul, det_one, mul_one, Fintype.card_fin] at h
    exact h.symm
  have hr1 : ∀ y, r y = 1 := fun y => by
    have hfin : Set.Finite {z : ℂ | z ^ (2 ^ (k + P)) = 1} := by
      refine ((Polynomial.nthRootsFinset (2 ^ (k + P)) (1 : ℂ)).finite_toSet).subset fun z hz => ?_
      exact (Polynomial.mem_nthRootsFinset (Nat.two_pow_pos _) _).2 hz
    have hp := isPreconnected_univ.constant_of_mapsTo hfin.isDiscrete hrc.continuousOn
      (fun y _ => hrn y) (Set.mem_univ y) (Set.mem_univ y₀)
    rw [hp, hr0, hQ]
    simp [hR₀, hθ₀, turnDiag_zero, hUU]
  refine ⟨U₀.submatrix id (planeEquiv k P), s, ?_, ?_, fun u => ?_, ?_, fun y => ?_⟩
  · rw [conjTranspose_submatrix, ← submatrix_mul _ _ _ _ _ Function.bijective_id, hUU,
      submatrix_one_equiv]
  · rw [conjTranspose_submatrix, submatrix_mul_equiv, hUU', submatrix_id_id]
  · rw [← complexGamma_planeCoords_zero, submatrix_mul_equiv, ← hcU,
      ← submatrix_id_id (c (u, 0)), ← submatrix_mul _ _ _ _ _ Function.bijective_id]
    rw [submatrix_id_id]
  · have h : E * U₀ = ((s : ℤ) : ℂ) • (U₀ * spinorGrading (k + P)) := by
      rw [← mul_smul_comm, ← hs, ← mul_assoc, ← mul_assoc, hUU', one_mul]
    rw [← spinorGrading_submatrix_planeEquiv, submatrix_mul_equiv, ← submatrix_id_id E,
      ← submatrix_mul _ _ _ _ _ Function.bijective_id, h, submatrix_smul]
    rfl
  · have h : R y * U₀ = U₀ * turnDiag k (θ y) := by
      have hy := hr y
      rw [hr1, one_smul] at hy
      calc R y * U₀ = U₀ * (Q y * turnDiag k (θ y)) := by
            rw [hQ]
            simp only [mul_assoc, turnDiag_mul, neg_add_cancel, turnDiag_zero, mul_one]
            rw [← mul_assoc, hUU', one_mul]
        _ = _ := by rw [hy, one_mul]
    rw [← submatrix_id_id (R y), ← submatrix_mul _ _ _ _ _ Function.bijective_id, h,
      ← submatrix_mul_equiv U₀ (turnDiag k (θ y)) id (planeEquiv k P) (planeEquiv k P)]
    congr 1
    rw [turnDiag, submatrix_diagonal_equiv]
    simp [Function.comp_def]

end KTheory.Spinors

end
