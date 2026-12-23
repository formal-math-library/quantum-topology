/-
Homomorphisms on the ideals of diagrams by their coefficients.
-/
import Canon.Lemmas.FurtherNotions.HilbertAction.NestedTangent
import Canon.FurtherNotions.HilbertAction.KTheory

/-!
# Coefficients of homomorphisms on the ideal of a diagram

A homomorphism from the ideal of a Young diagram to the functions modulo this ideal is given by the
coefficients of the images of the monomials outside the diagram in the basis of its cells.

## Main definitions

* `Supplements.HilbertKTheory.cellCoeff μ b`: the coefficient of a cell in a function.
* `Supplements.HilbertKTheory.homCoeff μ m b`: that in the image of the monomial `m`.

## Main results

* `Supplements.HilbertKTheory.exists_hom`: homomorphisms with given coefficients.
* `Supplements.HilbertKTheory.homCoeff_add`: the relations between the coefficients.
-/

noncomputable section

namespace Supplements.HilbertKTheory

open MvPolynomial FurtherNotions.HilbertAction

/-- The monomial of a cell. -/
def cellMonomial (m : ℕ × ℕ) : MvPolynomial (Fin 2) ℂ := X 0 ^ m.2 * X 1 ^ m.1

theorem cellMonomial_add (m e : ℕ × ℕ) :
    cellMonomial (m + e) = cellMonomial m * cellMonomial e := by
  simp only [cellMonomial, Prod.fst_add, Prod.snd_add, pow_add]
  ring

variable {μ : YoungDiagram}

theorem cellMonomial_mem {m : ℕ × ℕ} : cellMonomial m ∈ fixedIdeal μ ↔ m ∉ μ := by
  rw [cellMonomial, monomial_mem_fixedIdeal, ← not_lt, ← YoungDiagram.mem_iff_lt_rowLen]

variable (μ) in
/-- The coefficient of the monomial of a cell in a function modulo the ideal of a diagram. -/
def cellCoeff (b : ℕ × ℕ) : MvPolynomial (Fin 2) ℂ ⧸ fixedIdeal μ →ₗ[ℂ] ℂ :=
  if h : b ∈ μ then boxCoeff μ (YoungDiagram.mem_iff_lt_rowLen.1 h) else 0

theorem cellCoeff_mk (b : μ.cells) (m : ℕ × ℕ) :
    cellCoeff μ b (Ideal.Quotient.mk _ (cellMonomial m)) = if m = b then 1 else 0 := by
  rw [cellCoeff, dif_pos ((YoungDiagram.mem_cells _).1 b.2)]
  show coeff (exponents _ _) (X 0 ^ m.2 * X 1 ^ m.1 : MvPolynomial (Fin 2) ℂ) = _
  rw [X_pow_mul_X_pow, coeff_monomial]
  refine if_congr ⟨fun h => ?_, fun h => by rw [h]⟩ rfl rfl
  have h0 := DFunLike.congr_fun h 0
  have h1 := DFunLike.congr_fun h 1
  simp only [exponents_zero, exponents_one] at h0 h1
  exact Prod.ext h1 h0

/-- Linear maps that agree on the monomials are equal. -/
theorem linearMap_ext {V : Type*} [AddCommGroup V] [Module ℂ V]
    {f g : MvPolynomial (Fin 2) ℂ →ₗ[ℂ] V} (h : ∀ m, f (cellMonomial m) = g (cellMonomial m)) :
    f = g := by
  refine (basisMonomials (Fin 2) ℂ).ext fun m => ?_
  have e : basisMonomials (Fin 2) ℂ m = cellMonomial (m 1, m 0) := by
    rw [coe_basisMonomials, cellMonomial, X_pow_mul_X_pow]
    refine congrArg (fun e => monomial e 1) (Finsupp.ext fun n => ?_)
    fin_cases n <;> simp
  rw [e, h]

/-- The monomials of the cells are a basis modulo the ideal. -/
theorem sum_cellCoeff (f : MvPolynomial (Fin 2) ℂ ⧸ fixedIdeal μ) :
    ∑ b : μ.cells, cellCoeff μ b f • Ideal.Quotient.mk _ (cellMonomial b) = f := by
  let L : MvPolynomial (Fin 2) ℂ ⧸ fixedIdeal μ →ₗ[ℂ] MvPolynomial (Fin 2) ℂ ⧸ fixedIdeal μ :=
    ∑ b : μ.cells, (cellCoeff μ b).smulRight (Ideal.Quotient.mk _ (cellMonomial b))
  have h : L ∘ₗ (Ideal.Quotient.mkₐ ℂ (fixedIdeal μ)).toLinearMap =
      (Ideal.Quotient.mkₐ ℂ (fixedIdeal μ)).toLinearMap := linearMap_ext fun m => by
    show L (Ideal.Quotient.mk _ (cellMonomial m)) = Ideal.Quotient.mk _ (cellMonomial m)
    simp only [L, LinearMap.sum_apply, LinearMap.smulRight_apply, cellCoeff_mk]
    by_cases hm : m ∈ μ
    · rw [Finset.sum_eq_single ⟨m, (YoungDiagram.mem_cells _).2 hm⟩]
      · simp
      · intro b _ hb
        rw [if_neg fun h => hb (Subtype.ext h.symm), zero_smul]
      · simp
    · rw [Ideal.Quotient.eq_zero_iff_mem.2 (cellMonomial_mem.2 hm)]
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [if_neg, zero_smul]
      rintro rfl
      exact hm ((YoungDiagram.mem_cells _).1 b.2)
  obtain ⟨g, rfl⟩ := Ideal.Quotient.mk_surjective f
  have := LinearMap.congr_fun h g
  simpa [L] using this

/-- A function in the ideal is a combination of the monomials outside the diagram. -/
theorem mem_span_of_mem_fixedIdeal {f : MvPolynomial (Fin 2) ℂ} (hf : f ∈ fixedIdeal μ) :
    f ∈ Submodule.span ℂ (cellMonomial '' {m | m ∉ μ}) := by
  rw [f.as_sum]
  refine sum_mem fun m hm => ?_
  have h := mem_fixedIdeal.1 hf m hm
  rw [← mul_one (coeff m f), ← smul_eq_mul, ← smul_monomial]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨(m 1, m 0), fun h1 => ?_, ?_⟩)
  · exact (YoungDiagram.mem_iff_lt_rowLen.1 h1).not_ge h
  · rw [cellMonomial, X_pow_mul_X_pow]
    refine congrArg (fun e => monomial e 1) (Finsupp.ext fun n => ?_)
    fin_cases n <;> simp

/-- Coefficients for the monomials outside the diagram that are compatible with products give a
homomorphism on the ideal. -/
theorem exists_hom (c : ℕ × ℕ → ℕ × ℕ → ℂ) (hc : ∀ m ∉ μ, ∀ e, ∀ b' ∈ μ,
      c (m + e) b' = ∑ b : μ.cells, c m b * if (b + e : ℕ × ℕ) = b' then 1 else 0) :
    ∃ φ : fixedIdeal μ →ₗ[MvPolynomial (Fin 2) ℂ] MvPolynomial (Fin 2) ℂ ⧸ fixedIdeal μ,
      ∀ m (hm : cellMonomial m ∈ fixedIdeal μ), φ ⟨cellMonomial m, hm⟩ =
        ∑ b : μ.cells, c m b • Ideal.Quotient.mk _ (cellMonomial b) := by
  let L : MvPolynomial (Fin 2) ℂ →ₗ[ℂ] MvPolynomial (Fin 2) ℂ ⧸ fixedIdeal μ :=
    (basisMonomials (Fin 2) ℂ).constr ℂ fun m =>
      ∑ b : μ.cells, c (m 1, m 0) b • Ideal.Quotient.mk _ (cellMonomial b)
  have hL : ∀ m, L (cellMonomial m) =
      ∑ b : μ.cells, c m b • Ideal.Quotient.mk _ (cellMonomial b) := fun m => by
    have h := (basisMonomials (Fin 2) ℂ).constr_basis ℂ (fun m =>
      ∑ b : μ.cells, c (m 1, m 0) b • Ideal.Quotient.mk (fixedIdeal μ) (cellMonomial b))
      (exponents m.2 m.1)
    rw [coe_basisMonomials] at h
    beta_reduce at h
    rw [← X_pow_mul_X_pow] at h
    simp only [exponents_zero, exponents_one] at h
    exact h
  have hmul : ∀ e, ∀ f ∈ fixedIdeal μ, L (cellMonomial e * f) = cellMonomial e • L f := by
    intro e f hf
    replace hf := mem_span_of_mem_fixedIdeal hf
    induction hf using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨m, hm, rfl⟩ := hf
      rw [← cellMonomial_add, add_comm, hL, hL, Finset.smul_sum]
      calc _ = ∑ b' : μ.cells, ∑ b : μ.cells, c m b • cellCoeff μ b'
            (Ideal.Quotient.mk _ (cellMonomial (b + e))) • Ideal.Quotient.mk _ (cellMonomial b') :=
          Finset.sum_congr rfl fun b' _ => by
            rw [hc m hm e b' ((YoungDiagram.mem_cells _).1 b'.2), Finset.sum_smul]
            exact Finset.sum_congr rfl fun b _ => by rw [cellCoeff_mk, mul_smul]
        _ = _ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [← Finset.smul_sum, sum_cellCoeff, cellMonomial_add, smul_comm, mul_comm]
          rfl
    | zero => simp
    | add f g _ _ hf hg => rw [mul_add, map_add, map_add, hf, hg, smul_add]
    | smul a f _ hf => rw [mul_smul_comm, map_smul, map_smul, hf, smul_comm]
  have hmul' : ∀ r, ∀ f ∈ fixedIdeal μ, L (r * f) = r • L f := fun r f hf => by
    let F : MvPolynomial (Fin 2) ℂ →ₗ[ℂ] MvPolynomial (Fin 2) ℂ ⧸ fixedIdeal μ :=
      L ∘ₗ LinearMap.mulRight ℂ f
    let G : MvPolynomial (Fin 2) ℂ →ₗ[ℂ] MvPolynomial (Fin 2) ℂ ⧸ fixedIdeal μ :=
      (LinearMap.toSpanSingleton (MvPolynomial (Fin 2) ℂ) _ (L f)).restrictScalars ℂ
    exact LinearMap.congr_fun (linearMap_ext (f := F) (g := G) fun e => hmul e f hf) r
  exact ⟨{ toFun f := L f, map_add' f g := map_add L _ _, map_smul' r f := hmul' r f f.2 },
    fun m hm => hL m⟩

/-! ### Coefficients of homomorphisms -/

theorem hom_ext_monomials {V : Type*} [AddCommGroup V] [Module (MvPolynomial (Fin 2) ℂ) V]
    {φ ψ : fixedIdeal μ →ₗ[MvPolynomial (Fin 2) ℂ] V}
    (h : ∀ m (hm : cellMonomial m ∈ fixedIdeal μ), φ ⟨_, hm⟩ = ψ ⟨_, hm⟩) : φ = ψ :=
  hom_ext_rows fun j => h (j, μ.rowLen j) (rowGenerator μ j).2

open scoped Classical in
variable (μ) in
/-- The coefficient of a homomorphism at a monomial and a cell, zero at the cells themselves. -/
def homCoeff (m b : ℕ × ℕ) :
    (fixedIdeal μ →ₗ[MvPolynomial (Fin 2) ℂ] MvPolynomial (Fin 2) ℂ ⧸ fixedIdeal μ) →ₗ[ℂ] ℂ :=
  if h : m ∈ μ then 0 else cellCoeff μ b ∘ₗ evalAt ⟨cellMonomial m, cellMonomial_mem.2 h⟩

theorem homCoeff_of_mem {m : ℕ × ℕ} (h : m ∈ μ) (b : ℕ × ℕ) : homCoeff μ m b = 0 :=
  dif_pos h

theorem homCoeff_apply {m : ℕ × ℕ} (h : cellMonomial m ∈ fixedIdeal μ) (b : ℕ × ℕ)
    (φ : fixedIdeal μ →ₗ[MvPolynomial (Fin 2) ℂ] MvPolynomial (Fin 2) ℂ ⧸ fixedIdeal μ) :
    homCoeff μ m b φ = cellCoeff μ b (φ ⟨_, h⟩) := by
  rw [homCoeff, dif_neg (cellMonomial_mem.1 h)]
  rfl

/-- A homomorphism is determined by its coefficients. -/
theorem eq_of_homCoeff
    {φ ψ : fixedIdeal μ →ₗ[MvPolynomial (Fin 2) ℂ] MvPolynomial (Fin 2) ℂ ⧸ fixedIdeal μ}
    (h : ∀ m, ∀ b : μ.cells, homCoeff μ m b φ = homCoeff μ m b ψ) : φ = ψ :=
  hom_ext_monomials fun m hm => by
    rw [← sum_cellCoeff (φ _), ← sum_cellCoeff (ψ _)]
    exact Finset.sum_congr rfl fun b _ => by rw [← homCoeff_apply hm, h, homCoeff_apply hm]

/-- The coefficients of a homomorphism at a multiple of a monomial. -/
theorem homCoeff_add {ν : YoungDiagram} (hνμ : ν ≤ μ)
    {ψ : fixedIdeal ν →ₗ[MvPolynomial (Fin 2) ℂ] MvPolynomial (Fin 2) ℂ ⧸ fixedIdeal ν}
    {φ : fixedIdeal μ →ₗ[MvPolynomial (Fin 2) ℂ] MvPolynomial (Fin 2) ℂ ⧸ fixedIdeal μ}
    (h : ∀ f : fixedIdeal μ, ψ (Submodule.inclusion (fixedIdeal_anti hνμ) f) =
      Submodule.factor (fixedIdeal_anti hνμ) (φ f))
    (m e : ℕ × ℕ) (b' : ν.cells) : homCoeff ν (m + e) b' ψ =
      ∑ b : μ.cells, ((if m = b then 1 else 0) * homCoeff ν (b + e) b' ψ +
        homCoeff μ m b φ * if (b + e : ℕ × ℕ) = b' then 1 else 0) := by
  by_cases hm : m ∈ μ
  · simp only [homCoeff_of_mem hm, LinearMap.zero_apply, zero_mul, add_zero]
    rw [Finset.sum_eq_single ⟨m, (YoungDiagram.mem_cells _).2 hm⟩]
    · simp
    · intro b _ hb
      rw [if_neg fun h => hb (Subtype.ext h.symm), zero_mul]
    · simp
  · have hm' := cellMonomial_mem.2 hm
    have hme : cellMonomial (m + e) ∈ fixedIdeal ν := by
      rw [cellMonomial_add]
      exact Ideal.mul_mem_right _ _ (fixedIdeal_anti hνμ hm')
    have e1 : ψ ⟨_, hme⟩ = ∑ b : μ.cells, homCoeff μ m b φ •
        Ideal.Quotient.mk _ (cellMonomial (b + e)) := by
      have e2 : (⟨_, hme⟩ : fixedIdeal ν) = cellMonomial e •
          Submodule.inclusion (fixedIdeal_anti hνμ) ⟨_, hm'⟩ := Subtype.ext <| by
        show cellMonomial (m + e) = cellMonomial e * cellMonomial m
        rw [cellMonomial_add, mul_comm]
      rw [e2, map_smul, h, ← sum_cellCoeff (φ _), map_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [homCoeff_apply hm', LinearMap.map_smul_of_tower, smul_comm, cellMonomial_add, mul_comm]
      rfl
    rw [homCoeff_apply hme, e1, map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [if_neg, zero_mul, zero_add, map_smul, cellCoeff_mk, smul_eq_mul]
    rintro rfl
    exact hm ((YoungDiagram.mem_cells _).1 b.2)

/-! ### Degrees -/

open Functions (degree)

theorem mk_cellMonomial_mem (J : Ideal (MvPolynomial (Fin 2) ℂ)) (b : ℕ × ℕ) :
    Ideal.Quotient.mk J (cellMonomial b) ∈ quotientPart ⊤ J (degree b) := by
  rw [degree, quotientPart_natCast]
  exact Submodule.mem_span_singleton_self _

theorem cellCoeff_eq_zero {u : ℤ × ℤ} {f : MvPolynomial (Fin 2) ℂ ⧸ fixedIdeal μ}
    (hf : f ∈ quotientPart ⊤ (fixedIdeal μ) u) {b : μ.cells} (hb : degree (b : ℕ × ℕ) ≠ u) :
    cellCoeff μ b f = 0 := by
  by_cases hu : u.1 < 0 ∨ u.2 < 0
  · rw [quotientPart_eq_bot _ _ hu, Submodule.mem_bot] at hf
    rw [hf, map_zero]
  · obtain ⟨i, j, rfl⟩ := exists_natCast hu
    rw [quotientPart_natCast, Submodule.mem_span_singleton] at hf
    obtain ⟨c, rfl⟩ := hf
    have := cellCoeff_mk b (j, i)
    rw [cellMonomial] at this
    rw [map_smul, this, if_neg, smul_zero]
    exact fun h => hb (by rw [← h, degree])

theorem homCoeff_eq_zero {v : ℤ × ℤ}
    {φ : fixedIdeal μ →ₗ[MvPolynomial (Fin 2) ℂ] MvPolynomial (Fin 2) ℂ ⧸ fixedIdeal μ}
    (hφ : φ ∈ homPart (fixedIdeal μ) (fixedIdeal μ) v) {m : ℕ × ℕ} {b : μ.cells}
    (hb : degree (b : ℕ × ℕ) ≠ degree m + v) : homCoeff μ m b φ = 0 := by
  by_cases hm : m ∈ μ
  · rw [homCoeff_of_mem hm, LinearMap.zero_apply]
  · rw [homCoeff_apply (cellMonomial_mem.2 hm)]
    exact cellCoeff_eq_zero (hφ _ _ (isWeightedHomogeneous_monomial_pow m.2 m.1)) hb

theorem mem_homPart_of_homCoeff {v : ℤ × ℤ}
    {φ : fixedIdeal μ →ₗ[MvPolynomial (Fin 2) ℂ] MvPolynomial (Fin 2) ℂ ⧸ fixedIdeal μ}
    (h : ∀ m, ∀ b : μ.cells, degree (b : ℕ × ℕ) ≠ degree m + v → homCoeff μ m b φ = 0) :
    φ ∈ homPart (fixedIdeal μ) (fixedIdeal μ) v := by
  refine mem_homPart.2 fun j => ?_
  have h0 : cellMonomial (j, μ.rowLen j) ∈ fixedIdeal μ := (rowGenerator μ j).2
  show φ ⟨_, h0⟩ ∈ quotientPart ⊤ _ (degree (j, μ.rowLen j) + v)
  rw [← sum_cellCoeff (φ _)]
  refine sum_mem fun b _ => ?_
  rw [← homCoeff_apply h0]
  by_cases hb : degree (b : ℕ × ℕ) = degree (j, μ.rowLen j) + v
  · have := mk_cellMonomial_mem (fixedIdeal μ) b
    rw [hb] at this
    exact Submodule.smul_mem _ _ this
  · rw [h _ _ hb, zero_smul]
    exact zero_mem _

end Supplements.HilbertKTheory

end
