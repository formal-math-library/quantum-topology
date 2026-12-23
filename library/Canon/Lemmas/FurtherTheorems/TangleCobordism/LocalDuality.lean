import Canon.Lemmas.KhovanovRozansky.FactorCoordinates
import Canon.Lemmas.KhovanovRozansky.Potential
import Canon.Lemmas.KhovanovRozansky.Saddle
import Canon.Lemmas.FurtherTheorems.TangleCobordism.ClosureDatum

/-!
# The mirror image of a tensor factor is its dual
-/

noncomputable section

open MatrixFactorization

namespace FurtherTheorems.TangleCobordism

section mirror

open KhovanovRozansky

variable {A : Type} [CommRing A]

/-- A wide edge read backwards: the change of its two quotients, for four variables. -/
theorem exists_mixedQuotient_generic (n : ℕ) :
    ∃ c : MvPolynomial (Fin 4) ℤ,
      let x : Fin 4 → MvPolynomial (Fin 4) ℤ := MvPolynomial.X
      wideEdgeU₂ n (x 3) (x 2) (x 1) (x 0) =
          wideEdgeU₂ n (x 0) (x 1) (x 2) (x 3) + c * (x 0 + x 1 - x 2 - x 3) ∧
        wideEdgeU₁ n (x 3) (x 2) (x 1) (x 0) =
          wideEdgeU₁ n (x 0) (x 1) (x 2) (x 3) - c * (x 0 * x 1 - x 2 * x 3) ∧
        crossingQuot n (x 3) (x 2) (x 1) (x 0) = wideEdgeU₂ n (x 0) (x 1) (x 2) (x 3) -
          crossingQuot n (x 0) (x 1) (x 2) (x 3) - c * (x 3 - x 1) := by
  set x : Fin 4 → MvPolynomial (Fin 4) ℤ := MvPolynomial.X with hx
  let h : Polynomial (MvPolynomial (Fin 4) ℤ) := (Polynomial.evalSubFactor
    (powerSumPoly n (Polynomial.C Polynomial.X) Polynomial.X)
      (Polynomial.C (x 0 * x 1)) (Polynomial.C (x 2 * x 3))).val
  have hh : ∀ a, h.eval a = (Polynomial.evalSubFactor (powerSumPoly n (Polynomial.C a) Polynomial.X)
      (x 0 * x 1) (x 2 * x 3)).val := by
    intro a
    have e := map_evalSubFactor (Polynomial.evalRingHom a)
      (powerSumPoly n (Polynomial.C Polynomial.X) Polynomial.X)
      (Polynomial.C (x 0 * x 1)) (Polynomial.C (x 2 * x 3))
    rw [map_powerSumPoly_C_X] at e
    rw [show (Polynomial.evalRingHom a) Polynomial.X = a from Polynomial.eval_X,
      show ∀ b, (Polynomial.evalRingHom a) (Polynomial.C b) = b from fun b => Polynomial.eval_C,
      show ∀ b, (Polynomial.evalRingHom a) (Polynomial.C b) = b from fun b => Polynomial.eval_C]
      at e
    exact e
  have ne : ∀ a : Fin 4 → ℤ, ∀ p : MvPolynomial (Fin 4) ℤ, MvPolynomial.eval a p ≠ 0 → p ≠ 0 := by
    rintro a p h rfl
    exact h (map_zero _)
  have n₁ : x 0 * x 1 - x 2 * x 3 ≠ 0 := ne ![1, 1, 0, 0] _ (by simp [hx])
  have n₂ : x 0 + x 1 - x 2 - x 3 ≠ 0 := ne ![1, 1, 0, 0] _ (by simp [hx])
  have n₃ : x 0 - x 3 ≠ 0 := ne ![1, 1, 0, 0] _ (by simp [hx])
  have h₁ : h.eval (x 2 + x 3) = wideEdgeU₂ n (x 0) (x 1) (x 2) (x 3) := hh _
  have h₂ : h.eval (x 0 + x 1) = wideEdgeU₂ n (x 3) (x 2) (x 1) (x 0) := by
    refine mul_right_cancel₀ n₁ ?_
    have e₁ := (Polynomial.evalSubFactor (powerSumPoly n (Polynomial.C (x 0 + x 1)) Polynomial.X)
      (x 0 * x 1) (x 2 * x 3)).2
    have e₂ := wideEdgeU₂_mul n (x 3) (x 2) (x 1) (x 0)
    rw [hh, ← e₁, eval_powerSumPoly_C_X, eval_powerSumPoly_C_X]
    rw [mul_comm (x 3), mul_comm (x 1), add_comm (x 1)] at e₂
    linear_combination e₂
  obtain ⟨c, hc⟩ := Polynomial.sub_dvd_eval_sub (x 0 + x 1) (x 2 + x 3) h
  rw [h₁, h₂] at hc
  have k₁ : wideEdgeU₂ n (x 3) (x 2) (x 1) (x 0) =
      wideEdgeU₂ n (x 0) (x 1) (x 2) (x 3) + c * (x 0 + x 1 - x 2 - x 3) := by
    linear_combination hc
  have k₂ : wideEdgeU₁ n (x 3) (x 2) (x 1) (x 0) =
      wideEdgeU₁ n (x 0) (x 1) (x 2) (x 3) - c * (x 0 * x 1 - x 2 * x 3) := by
    refine mul_right_cancel₀ n₂ ?_
    have e₁ := wideEdge_potential n (x 0) (x 1) (x 2) (x 3)
    have e₂ := wideEdge_potential n (x 3) (x 2) (x 1) (x 0)
    rw [k₁] at e₂
    linear_combination -e₁ - e₂
  refine ⟨c, k₁, k₂, mul_right_cancel₀ n₃ ?_⟩
  have e₁ := crossingQuot_mul_sub n (x 0) (x 1) (x 2) (x 3)
  have e₂ := crossingQuot_mul_sub n (x 3) (x 2) (x 1) (x 0)
  rw [k₁, k₂, arcPoly_comm n (x 2)] at e₂
  linear_combination e₁ - e₂

end mirror

section mirrorA

open KhovanovRozansky LinkMarking

variable {A : Type} [CommRing A]

/-- A wide edge read backwards: the change of its two quotients. -/
theorem exists_mixedQuotient (n : ℕ) (x₁ x₂ x₃ x₄ : A) :
    ∃ c : A,
      wideEdgeU₂ n x₄ x₃ x₂ x₁ = wideEdgeU₂ n x₁ x₂ x₃ x₄ + c * (x₁ + x₂ - x₃ - x₄) ∧
        wideEdgeU₁ n x₄ x₃ x₂ x₁ = wideEdgeU₁ n x₁ x₂ x₃ x₄ - c * (x₁ * x₂ - x₃ * x₄) ∧
        crossingQuot n x₄ x₃ x₂ x₁ =
          wideEdgeU₂ n x₁ x₂ x₃ x₄ - crossingQuot n x₁ x₂ x₃ x₄ - c * (x₄ - x₂) := by
  obtain ⟨φ, h₀, h₁, h₂, h₃⟩ : ∃ φ : MvPolynomial (Fin 4) ℤ →+* A,
      φ (MvPolynomial.X 0) = x₁ ∧ φ (MvPolynomial.X 1) = x₂ ∧ φ (MvPolynomial.X 2) = x₃ ∧
        φ (MvPolynomial.X 3) = x₄ :=
    ⟨MvPolynomial.eval₂Hom (Int.castRingHom A) ![x₁, x₂, x₃, x₄], by simp, by simp, by simp,
      by simp⟩
  obtain ⟨c, k₁, k₂, k₃⟩ := exists_mixedQuotient_generic n
  refine ⟨φ c, ?_, ?_, ?_⟩
  · simpa only [map_wideEdgeU₂, map_add, map_sub, map_mul, h₀, h₁, h₂, h₃] using congrArg φ k₁
  · simpa only [map_wideEdgeU₁, map_add, map_sub, map_mul, h₀, h₁, h₂, h₃] using congrArg φ k₂
  · simpa only [map_wideEdgeU₂, map_crossingQuot, map_add, map_sub, map_mul, h₀, h₁, h₂, h₃]
      using congrArg φ k₃

/-- The matrices of the factorizations of the two resolutions of a crossing, at elements of a
ring. -/
def resolutionMatrix (n : ℕ) (b : Bool) (y : Fin 4 → A) :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) A :=
  bif b then
    Matrix.fromBlocks 0 (resolutionOneMatrices n (y 0) (y 1) (y 2) (y 3)).2
      (resolutionOneMatrices n (y 0) (y 1) (y 2) (y 3)).1 0
  else
    Matrix.fromBlocks 0 (resolutionZeroMatrices n (y 0) (y 1) (y 2) (y 3)).2
      (resolutionZeroMatrices n (y 0) (y 1) (y 2) (y 3)).1 0

/-- The matrix of `χ₀` or `χ₁`, leaving the resolution `b`, at elements of a ring. -/
def chiMatrix (n : ℕ) (b : Bool) (y : Fin 4 → A) :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) A :=
  bif b then
    Matrix.fromBlocks (chiOneMatrices n 0 (y 0) (y 1) (y 2) (y 3)).1 0 0
      (chiOneMatrices n 0 (y 0) (y 1) (y 2) (y 3)).2
  else
    Matrix.fromBlocks (chiZeroMatrices n 0 (y 0) (y 1) (y 2) (y 3)).1 0 0
      (chiZeroMatrices n 0 (y 0) (y 1) (y 2) (y 3)).2

/-- The matrix of the factorizations of a factor, told by its kind, at elements of a ring: for an
arc the last and the first of the four elements belong to its start and its end. -/
def factorMatrix (n : ℕ) : ∀ (k : Bool ⊕ (Unit ⊕ Unit)) (_ : Fin 4 → A),
    FactorGen n k → FactorGen n k → A
  | .inl _, y, h, g => if h.1 = g.1 then resolutionMatrix n g.1 y h.2 g.2 else 0
  | .inr (.inl _), y, h, g => !![0, y 0 - y 3; arcPoly n (y 0) (y 3), 0] h g
  | .inr (.inr _), _, _, _ => 0

/-- The matrix of the differential of a factor, told by its kind, at elements of a ring. -/
def edgeMatrix (n : ℕ) : ∀ (k : Bool ⊕ (Unit ⊕ Unit)) (_ : Fin 4 → A),
    FactorGen n k → FactorGen n k → A
  | .inl s, y, h, g => if g.1 = !s ∧ h.1 = s then chiMatrix n g.1 y h.2 g.2 else 0
  | .inr _, _, _, _ => 0

/-- All basis elements of one factor. -/
instance factorGenFintype (n : ℕ) : ∀ k : Bool ⊕ (Unit ⊕ Unit), Fintype (FactorGen n k)
  | .inl _ => inferInstanceAs (Fintype (Bool × (Fin 2 ⊕ Fin 2)))
  | .inr (.inl _) => inferInstanceAs (Fintype (Fin 2))
  | .inr (.inr _) => inferInstanceAs (Fintype (Fin n))

instance factorGenDecidableEq (n : ℕ) : ∀ k : Bool ⊕ (Unit ⊕ Unit), DecidableEq (FactorGen n k)
  | .inl _ => inferInstanceAs (DecidableEq (Bool × (Fin 2 ⊕ Fin 2)))
  | .inr (.inl _) => inferInstanceAs (DecidableEq (Fin 2))
  | .inr (.inr _) => inferInstanceAs (DecidableEq (Fin n))

/-- The pairing of a resolution of a crossing read backwards with the resolution itself, on their
bases. -/
def resolutionPairing (c : A) (b : Bool) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) A :=
  Matrix.fromBlocks (bif b then !![c, 1; 1, 0] else !![0, 1; 1, 0]) 0 0 !![0, 1; -1, 0]

/-- The pairing of the mirror image of a factor with the factor, on their bases. -/
def factorPairing (n : ℕ) (c : A) : ∀ k : Bool ⊕ (Unit ⊕ Unit),
    FactorGen n (mirrorKind k) → FactorGen n k → A
  | .inl s, h, g => if h.1 = g.1 then
      (if g.1 = true ∧ s = false then -1 else 1) * resolutionPairing c g.1 h.2 g.2 else 0
  | .inr (.inl _), h, g => !![0, 1; 1, 0] h g
  | .inr (.inr _), h, g =>
    if (show Fin n from h).val + (show Fin n from g).val + 1 = n then 1 else 0

theorem exists_resolutionPairing (n : ℕ) (y : Fin 4 → A) : ∃ c : A,
    (∀ b g h, ∑ k, resolutionPairing c b k h * resolutionMatrix n b (y ∘ Fin.rev) k g =
      (Sum.elim (fun _ => 1) (fun _ => -1) h : A) *
        ∑ k, resolutionPairing c b g k * resolutionMatrix n b y k h) ∧
      ∀ b g h, ∑ k, resolutionPairing c b k h * chiMatrix n (!b) (y ∘ Fin.rev) k g =
        ∑ k, resolutionPairing c (!b) g k * chiMatrix n b y k h := by
  obtain ⟨c, h₁, h₂, h₃⟩ := exists_mixedQuotient n (y 0) (y 1) (y 2) (y 3)
  have r₀ : (Fin.rev 0 : Fin 4) = 3 := rfl
  have r₁ : (Fin.rev 1 : Fin 4) = 2 := rfl
  have r₂ : (Fin.rev 2 : Fin 4) = 1 := rfl
  have r₃ : (Fin.rev 3 : Fin 4) = 0 := rfl
  refine ⟨c, ?_, ?_⟩
  · intro b g h
    have e₁ := arcPoly_comm n (y 3) (y 0)
    have e₂ := arcPoly_comm n (y 2) (y 1)
    cases b <;> rcases g with g | g <;> rcases h with h | h <;> fin_cases g <;> fin_cases h <;>
      simp [resolutionPairing, resolutionMatrix, resolutionZeroMatrices, resolutionOneMatrices,
        h₁, h₂, e₁, e₂, r₀, r₁, r₂, r₃] <;> ring
  · intro b g h
    cases b <;> rcases g with g | g <;> rcases h with h | h <;> fin_cases g <;> fin_cases h <;>
      simp [resolutionPairing, chiMatrix, chiZeroMatrices, chiOneMatrices,
        h₁, h₃, r₀, r₁, r₂, r₃] <;> ring

/-- The inverse of the pairing of a resolution. -/
def resolutionCopairing (c : A) (b : Bool) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) A :=
  Matrix.fromBlocks (bif b then !![0, 1; 1, -c] else !![0, 1; 1, 0]) 0 0 !![0, -1; 1, 0]

/-- The inverse of the pairing of the mirror image of a factor with the factor. -/
def factorCopairing (n : ℕ) (c : A) : ∀ k : Bool ⊕ (Unit ⊕ Unit),
    FactorGen n k → FactorGen n (mirrorKind k) → A
  | .inl s, h, g => if h.1 = g.1 then
      (if g.1 = true ∧ s = false then -1 else 1) * resolutionCopairing c g.1 h.2 g.2 else 0
  | .inr (.inl _), h, g => !![0, 1; 1, 0] h g
  | .inr (.inr _), h, g =>
    if (show Fin n from h).val + (show Fin n from g).val + 1 = n then 1 else 0

theorem resolutionCopairing_mul (c : A) (b : Bool) :
    resolutionCopairing c b * resolutionPairing c b = 1 := by
  cases b <;> simp [resolutionCopairing, resolutionPairing, Matrix.fromBlocks_multiply,
    ← Matrix.one_fin_two, Matrix.fromBlocks_one]

theorem resolutionPairing_mul (c : A) (b : Bool) :
    resolutionPairing c b * resolutionCopairing c b = 1 := by
  cases b <;> simp [resolutionCopairing, resolutionPairing, Matrix.fromBlocks_multiply,
    ← Matrix.one_fin_two, Matrix.fromBlocks_one]

theorem sum_prod_bool {T : Type} [Fintype T] (x : Bool) (F : Bool × T → A)
    (hF : ∀ z ≠ x, ∀ t, F (z, t) = 0) : ∑ a, F a = ∑ t, F (x, t) := by
  rw [Fintype.sum_prod_type]
  exact Finset.sum_eq_single x (fun z _ hz => Finset.sum_eq_zero fun t _ => hF z hz t)
    fun h => absurd (Finset.mem_univ x) h

/-- The parity of the pairing of the mirror image of a factor with the factor. -/
def pairingParity : Bool ⊕ (Unit ⊕ Unit) → ZMod 2
  | .inr (.inl _) => 1
  | _ => 0

theorem sum_factorPairing (n : ℕ) (c : A) : ∀ (k : Bool ⊕ (Unit ⊕ Unit)) (a b : FactorGen n k),
    ∑ h, factorCopairing n c k a h * factorPairing n c k h b = if a = b then 1 else 0
  | .inl s, a, b => by
    suffices e : ∀ a b : Bool × (Fin 2 ⊕ Fin 2), ∑ h : Bool × (Fin 2 ⊕ Fin 2),
        factorCopairing n c (.inl s) a h * factorPairing n c (.inl s) h b =
          if a = b then 1 else 0 from e a b
    rintro ⟨x, a⟩ ⟨y, b⟩
    rw [sum_prod_bool x _ fun z hz t => ?_]
    · by_cases hxy : x = y
      · subst hxy
        have e := congrFun (congrFun (resolutionCopairing_mul c x) a) b
        rw [Matrix.mul_apply, Matrix.one_apply] at e
        simp only [factorCopairing, factorPairing, if_true, Prod.mk.injEq, true_and, ← e]
        refine Finset.sum_congr rfl fun t _ => ?_
        split_ifs <;> ring
      · rw [if_neg fun h => hxy (Prod.ext_iff.1 h).1]
        exact Finset.sum_eq_zero fun t _ => by simp [factorPairing, hxy]
    · simp [factorCopairing, hz.symm]
  | .inr (.inl _), a, b => by
    suffices e : ∀ a b : Fin 2, ∑ h : Fin 2, factorCopairing n c (.inr (.inl ())) a h *
      factorPairing n c (.inr (.inl ())) h b = if a = b then 1 else 0 from e a b
    intro a b
    fin_cases a <;> fin_cases b <;> simp [factorCopairing, factorPairing]
  | .inr (.inr _), a, b => by
    change Fin n at a b
    show ∑ h : Fin n, (if a.val + h.val + 1 = n then (1 : A) else 0) *
      (if h.val + b.val + 1 = n then 1 else 0) = _
    have e : ∀ h : Fin n, a.val + h.val + 1 = n ↔ h = a.rev := fun h => by
      rw [Fin.ext_iff, Fin.val_rev]
      omega
    simp only [e, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      Fin.val_rev]
    congr 1
    rw [Fin.ext_iff]
    exact propext ⟨fun _ => by omega, fun _ => by omega⟩

theorem sum_factorCopairing (n : ℕ) (c : A) : ∀ (k : Bool ⊕ (Unit ⊕ Unit))
    (a b : FactorGen n (mirrorKind k)),
    ∑ h, factorPairing n c k a h * factorCopairing n c k h b = if a = b then 1 else 0
  | .inl s, a, b => by
    suffices e : ∀ a b : Bool × (Fin 2 ⊕ Fin 2), ∑ h : Bool × (Fin 2 ⊕ Fin 2),
        factorPairing n c (.inl s) a h * factorCopairing n c (.inl s) h b =
          if a = b then 1 else 0 from e a b
    rintro ⟨x, a⟩ ⟨y, b⟩
    rw [sum_prod_bool x _ fun z hz t => ?_]
    · by_cases hxy : x = y
      · subst hxy
        have e := congrFun (congrFun (resolutionPairing_mul c x) a) b
        rw [Matrix.mul_apply, Matrix.one_apply] at e
        simp only [factorCopairing, factorPairing, if_true, Prod.mk.injEq, true_and, ← e]
        refine Finset.sum_congr rfl fun t _ => ?_
        split_ifs <;> ring
      · rw [if_neg fun h => hxy (Prod.ext_iff.1 h).1]
        exact Finset.sum_eq_zero fun t _ => by simp [factorCopairing, hxy]
    · simp [factorPairing, hz.symm]
  | .inr (.inl _), a, b => by
    suffices e : ∀ a b : Fin 2, ∑ h : Fin 2, factorPairing n c (.inr (.inl ())) a h *
      factorCopairing n c (.inr (.inl ())) h b = if a = b then 1 else 0 from e a b
    intro a b
    fin_cases a <;> fin_cases b <;> simp [factorCopairing, factorPairing]
  | .inr (.inr _), a, b => sum_factorPairing n c (.inr (.inr ())) a b

theorem exists_factorPairing (n : ℕ) (k : Bool ⊕ (Unit ⊕ Unit)) (y : Fin 4 → A) : ∃ c : A,
    (∀ g h, ∑ a, factorPairing n c k a h * factorMatrix n (mirrorKind k) (y ∘ Fin.rev) a g =
      paritySign (genParity n k h) •
        ∑ a, factorPairing n c k g a * factorMatrix n k y a h) ∧
      ∀ g h, ∑ a, factorPairing n c k a h * edgeMatrix n (mirrorKind k) (y ∘ Fin.rev) a g =
        ((genHeight n k h).negOnePow : ℤ) •
          ∑ a, factorPairing n c k g a * edgeMatrix n k y a h := by
  obtain ⟨c, h₁, h₂⟩ := exists_resolutionPairing n y
  refine ⟨c, ?_, ?_⟩
  · rcases k with s | k | k
    · suffices e : ∀ g h : Bool × (Fin 2 ⊕ Fin 2), ∑ a : Bool × (Fin 2 ⊕ Fin 2),
          factorPairing n c (.inl s) a h * factorMatrix n (.inl (!s)) (y ∘ Fin.rev) a g =
          paritySign (Sum.elim (fun _ => 0) (fun _ => 1) h.2) • ∑ a : Bool × (Fin 2 ⊕ Fin 2),
            factorPairing n c (.inl s) g a * factorMatrix n (.inl s) y a h from e
      rintro ⟨b', g⟩ ⟨b, h⟩
      rw [sum_prod_bool b _ fun z hz t => by simp [factorPairing, hz],
        sum_prod_bool b' _ fun z hz t => by simp [factorPairing, hz.symm]]
      by_cases hb : b = b'
      · subst hb
        have e := congrArg (fun z => (if b = true ∧ s = false then (-1 : A) else 1) * z) (h₁ b g h)
        simp only [Finset.mul_sum] at e
        simp only [factorPairing, factorMatrix, if_true, Finset.smul_sum]
        refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) (e.trans
          (Finset.sum_congr rfl fun k _ => ?_))
        · ring
        · rcases h with h | h
          · simp [paritySign]
          · simp [paritySign]
            split_ifs <;> simp
      · rw [Finset.sum_eq_zero fun t _ => by simp [factorMatrix, hb],
          Finset.sum_eq_zero fun t _ => by simp [factorMatrix, Ne.symm hb], smul_zero]
    · suffices e : ∀ g h : Fin 2, ∑ a : Fin 2,
          factorPairing n c (.inr (.inl ())) a h *
            factorMatrix n (.inr (.inl ())) (y ∘ Fin.rev) a g =
          paritySign ((h : ℕ) : ZMod 2) • ∑ a : Fin 2,
            factorPairing n c (.inr (.inl ())) g a * factorMatrix n (.inr (.inl ())) y a h from e
      intro g h
      have e₁ := arcPoly_comm n (y 3) (y 0)
      have r₀ : (Fin.rev 0 : Fin 4) = 3 := rfl
      have r₃ : (Fin.rev 3 : Fin 4) = 0 := rfl
      have s₀ : paritySign 0 = 1 := rfl
      have s₁ : paritySign 1 = -1 := rfl
      fin_cases g <;> fin_cases h <;> simp [factorPairing, factorMatrix, r₀, r₃, e₁, s₀, s₁]
    · simp [factorMatrix, mirrorKind]
  · rcases k with s | k
    · suffices e : ∀ g h : Bool × (Fin 2 ⊕ Fin 2), ∑ a : Bool × (Fin 2 ⊕ Fin 2),
          factorPairing n c (.inl s) a h * edgeMatrix n (.inl (!s)) (y ∘ Fin.rev) a g =
          ((crossingHeight s h.1).negOnePow : ℤ) • ∑ a : Bool × (Fin 2 ⊕ Fin 2),
            factorPairing n c (.inl s) g a * edgeMatrix n (.inl s) y a h from e
      rintro ⟨b', g⟩ ⟨b, h⟩
      rw [sum_prod_bool b _ fun z hz t => by simp [factorPairing, hz],
        sum_prod_bool b' _ fun z hz t => by simp [factorPairing, hz.symm]]
      have e := h₂ b g h
      simp only [factorPairing, edgeMatrix, crossingHeight, if_true]
      cases s <;> cases b <;> cases b' <;> simp
      · simp at e
        linear_combination -e
      · simp at e
        linear_combination e
    · simp [edgeMatrix, mirrorKind]

end mirrorA

end FurtherTheorems.TangleCobordism
