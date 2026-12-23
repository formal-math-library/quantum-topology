/-
The characters of the tangent spaces of the Hilbert schemes of the plane at the fixed points.
-/
import Canon.Lemmas.FurtherNotions.HilbertAction.FixedIdeals
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# The degrees of the homomorphisms between the ideals of diagrams

A homomorphism from the ideal of a diagram `ν` to the quotient by the ideal of a diagram `μ` is
given by the images of the generators of the rows.  If it has one degree, they are multiples of
monomials, and the relations say that the factor is the same on neighbouring rows as long as the
monomials do not vanish.  So the dimension is the number of rows where such a chain starts, or where
it ends, and these rows belong to the boxes with a given arm and leg.

## Main results

* `FurtherNotions.HilbertAction.homDegrees`: the degrees, two for each box of `ν`.
* `FurtherNotions.HilbertAction.finrank_homPart`: the dimension of the part of a degree.
* `FurtherNotions.HilbertAction.exteriorClass_eq_prod` and `adamsClass_eq_sum`: the classes of a space
  with given degrees.
-/

noncomputable section

namespace FurtherNotions.HilbertAction

open MvPolynomial

/-- The value of linear maps at an element. -/
def evalAt {I J : Ideal (MvPolynomial (Fin 2) ℂ)} (g : I) :
    (I →ₗ[MvPolynomial (Fin 2) ℂ] MvPolynomial (Fin 2) ℂ ⧸ J) →ₗ[ℂ] MvPolynomial (Fin 2) ℂ ⧸ J where
  toFun φ := φ g
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

open Classical in
/-- The rows that start a homomorphism of degree `(a, -b)`. -/
def startRows (ν μ : YoungDiagram) (a b : ℕ) : Finset ℕ :=
  (Finset.range (b + μ.colLen 0)).filter fun j => b ≤ j ∧ ν.rowLen j + a < μ.rowLen (j - b) ∧
    (0 < j → μ.rowLen (j - b) ≤ ν.rowLen (j - 1) + a)

theorem mem_startRows {ν μ : YoungDiagram} {a b j : ℕ} : j ∈ startRows ν μ a b ↔
    b ≤ j ∧ ν.rowLen j + a < μ.rowLen (j - b) ∧
      (0 < j → μ.rowLen (j - b) ≤ ν.rowLen (j - 1) + a) := by
  rw [startRows, Finset.mem_filter, Finset.mem_range, and_iff_right_of_imp]
  rintro ⟨h1, h2, -⟩
  have : j - b < μ.colLen 0 := YoungDiagram.mem_iff_lt_colLen.1
    (YoungDiagram.mem_iff_lt_rowLen.2 (by omega))
  omega

theorem nonempty_homPart_right_down (ν μ : YoungDiagram) (a b : ℕ) :
    Nonempty (homPart (fixedIdeal ν) (fixedIdeal μ) ((a : ℤ), -(b : ℤ)) ≃ₗ[ℂ]
      (startRows ν μ a b → ℂ)) := by
  let ρ : homPart (fixedIdeal ν) (fixedIdeal μ) ((a : ℤ), -(b : ℤ)) →ₗ[ℂ]
      (startRows ν μ a b → ℂ) := LinearMap.pi fun j =>
    boxCoeff μ (mem_startRows.1 j.2).2.1 ∘ₗ evalAt (rowGenerator ν j) ∘ₗ Submodule.subtype _
  have hz : ∀ φ ∈ homPart (fixedIdeal ν) (fixedIdeal μ) ((a : ℤ), -(b : ℤ)), ∀ j < b,
      φ (rowGenerator ν j) = 0 := fun φ hφ j hj => by
    have := mem_homPart.1 hφ j
    rwa [quotientPart_eq_bot _ _ (Or.inr (by simp; omega)), Submodule.mem_bot] at this
  have hc : ∀ φ ∈ homPart (fixedIdeal ν) (fixedIdeal μ) ((a : ℤ), -(b : ℤ)), ∀ j, b ≤ j →
      ∃ c : ℂ, φ (rowGenerator ν j) =
        c • Ideal.Quotient.mk _ (X 0 ^ (ν.rowLen j + a) * X 1 ^ (j - b)) := fun φ hφ j hj => by
    have := mem_homPart.1 hφ j
    rw [show ((ν.rowLen j : ℤ), (j : ℤ)) + ((a : ℤ), -(b : ℤ)) =
      (((ν.rowLen j + a : ℕ) : ℤ), ((j - b : ℕ) : ℤ)) by ext <;> simp [Nat.cast_sub hj]; rfl,
      quotientPart_natCast, Submodule.mem_span_singleton] at this
    exact this.imp fun c h => h.symm
  have hρ : Function.Bijective ρ := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun φ hφ => Subtype.ext (hom_ext_rows fun j => ?_),
      fun g => ?_⟩
    · show φ.1 _ = 0
      induction j using Nat.strong_induction_on with
      | _ j ih =>
        by_cases hj : j < b
        · exact hz φ φ.2 _ hj
        obtain ⟨c, h⟩ := hc φ φ.2 j (by omega)
        rw [h]
        by_cases h1 : μ.rowLen (j - b) ≤ ν.rowLen j + a
        · rw [mk_monomial_eq_zero h1, smul_zero]
        suffices c = 0 by rw [this, zero_smul]
        by_cases h2 : j ∈ startRows ν μ a b
        · have h3 := congrFun hφ ⟨j, h2⟩
          have h4 : boxCoeff μ (mem_startRows.1 h2).2.1 (φ.1 (rowGenerator ν j)) = 0 := h3
          rw [h, map_smul, boxCoeff_monomial, smul_eq_mul, mul_one] at h4
          exact h4
        · obtain ⟨h0, h3⟩ : 0 < j ∧ ν.rowLen (j - 1) + a < μ.rowLen (j - b) := by
            by_contra h3
            exact h2 (mem_startRows.2 ⟨by omega, by omega, by omega⟩)
          obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero h0.ne'
          rw [Nat.add_sub_cancel] at h3
          have h4 := row_relation φ.1 j
          rw [ih j j.lt_succ_self, smul_zero, h, smul_mk_monomial] at h4
          have h5 := ν.rowLen_anti _ _ (Nat.le_add_right j 1)
          rw [← add_assoc, Nat.sub_add_cancel h5, zero_add] at h4
          have h6 := congrArg (boxCoeff μ h3) h4
          rw [map_zero, map_smul, boxCoeff_monomial, smul_eq_mul, mul_one] at h6
          exact h6.symm
    · classical
      let s : ℕ → ℂ := fun j => Nat.rec (if h : 0 ∈ startRows ν μ a b then g ⟨0, h⟩ else 0)
        (fun j c => if b ≤ j + 1 ∧ ν.rowLen j + a < μ.rowLen (j + 1 - b) then c
        else if h : j + 1 ∈ startRows ν μ a b then g ⟨j + 1, h⟩ else 0) j
      have hs : ∀ j, s (j + 1) = if b ≤ j + 1 ∧ ν.rowLen j + a < μ.rowLen (j + 1 - b) then s j
        else if h : j + 1 ∈ startRows ν μ a b then g ⟨j + 1, h⟩ else 0 := fun j => rfl
      have hs0 : ∀ j < b, s j = 0 := fun j hj => by
        have hn : j ∉ startRows ν μ a b := fun h => absurd (mem_startRows.1 h).1 (by omega)
        cases j with
        | zero => exact dif_neg hn
        | succ j => rw [hs, if_neg (by omega), dif_neg hn]
      obtain ⟨φ, hφ⟩ := exists_rowMap ν (fun j => s j •
          Ideal.Quotient.mk (fixedIdeal μ) (X 0 ^ (ν.rowLen j + a) * X 1 ^ (j - b))) fun j => by
        have h5 := ν.rowLen_anti _ _ (Nat.le_add_right j 1)
        have h6 := smul_mk_monomial (μ := μ) 0 1 (ν.rowLen j + a) (j - b) (s j)
        have h7 := smul_mk_monomial (μ := μ) (ν.rowLen j - ν.rowLen (j + 1)) 0
          (ν.rowLen (j + 1) + a) (j + 1 - b) (s (j + 1))
        rw [pow_zero, one_mul, pow_one, zero_add] at h6
        rw [pow_zero, mul_one, ← add_assoc, Nat.sub_add_cancel h5, zero_add] at h7
        rw [h6, h7, hs]
        rcases lt_trichotomy (j + 1) b with h | h | h
        · rw [hs0 j (by omega), if_neg (by omega), dif_neg fun h' => by
            have := (mem_startRows.1 h').1; omega, zero_smul, zero_smul]
        · rw [hs0 j (by omega), zero_smul]
          by_cases h8 : μ.rowLen (j + 1 - b) ≤ ν.rowLen j + a
          · rw [mk_monomial_eq_zero h8, smul_zero]
          · rw [if_pos ⟨h.ge, by omega⟩, zero_smul]
        · rw [show 1 + (j - b) = j + 1 - b by omega]
          by_cases h8 : μ.rowLen (j + 1 - b) ≤ ν.rowLen j + a
          · rw [mk_monomial_eq_zero h8, smul_zero, smul_zero]
          · rw [if_pos ⟨h.le, by omega⟩]
      refine ⟨⟨φ, mem_homPart.2 fun j => ?_⟩, funext fun j => ?_⟩
      · rw [hφ]
        by_cases hj : j < b
        · rw [hs0 j hj, zero_smul]
          exact zero_mem _
        · rw [show ((ν.rowLen j : ℤ), (j : ℤ)) + ((a : ℤ), -(b : ℤ)) =
            (((ν.rowLen j + a : ℕ) : ℤ), ((j - b : ℕ) : ℤ)) by
              ext <;> simp [Nat.cast_sub (not_lt.1 hj)]; rfl, quotientPart_natCast]
          exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
      · obtain ⟨j, hj⟩ := j
        obtain ⟨h1, h2, h3⟩ := mem_startRows.1 hj
        show boxCoeff μ h2 (φ (rowGenerator ν j)) = g ⟨j, hj⟩
        rw [hφ, map_smul, boxCoeff_monomial, smul_eq_mul, mul_one]
        cases j with
        | zero => exact dif_pos hj
        | succ j => rw [hs, if_neg fun h => by rw [Nat.add_sub_cancel] at h3; omega, dif_pos hj]
  exact ⟨LinearEquiv.ofBijective ρ hρ⟩

open Classical in
/-- The rows that end a homomorphism of degree `(-a, b)`. -/
def endRows (ν μ : YoungDiagram) (a b : ℕ) : Finset ℕ :=
  (Finset.range (ν.colLen 0 + μ.colLen 0)).filter fun j => a ≤ ν.rowLen j ∧
    ν.rowLen j < μ.rowLen (j + b) + a ∧ μ.rowLen (j + 1 + b) + a ≤ ν.rowLen j

theorem rowLen_eq_zero {ν : YoungDiagram} {j : ℕ} (h : ν.colLen 0 ≤ j) : ν.rowLen j = 0 :=
  Nat.eq_zero_of_not_pos fun h0 => h.not_gt
    (YoungDiagram.mem_iff_lt_colLen.1 (YoungDiagram.mem_iff_lt_rowLen.2 h0))

theorem mem_endRows {ν μ : YoungDiagram} {a b j : ℕ} : j ∈ endRows ν μ a b ↔
    a ≤ ν.rowLen j ∧ ν.rowLen j < μ.rowLen (j + b) + a ∧ μ.rowLen (j + 1 + b) + a ≤ ν.rowLen j := by
  rw [endRows, Finset.mem_filter, Finset.mem_range, and_iff_right_of_imp]
  rintro ⟨h1, h2, -⟩
  by_contra hj
  have h3 : ν.rowLen j = 0 := rowLen_eq_zero (by omega)
  have h4 : μ.rowLen (j + b) = 0 := rowLen_eq_zero (by omega)
  omega

theorem nonempty_homPart_left_up (ν μ : YoungDiagram) (a b : ℕ) :
    Nonempty (homPart (fixedIdeal ν) (fixedIdeal μ) (-(a : ℤ), (b : ℤ)) ≃ₗ[ℂ]
      (endRows ν μ a b → ℂ)) := by
  have hlt : ∀ j ∈ endRows ν μ a b, ν.rowLen j - a < μ.rowLen (j + b) := fun j hj => by
    have := mem_endRows.1 hj
    omega
  let ρ : homPart (fixedIdeal ν) (fixedIdeal μ) (-(a : ℤ), (b : ℤ)) →ₗ[ℂ]
      (endRows ν μ a b → ℂ) := LinearMap.pi fun j =>
    boxCoeff μ (hlt j j.2) ∘ₗ evalAt (rowGenerator ν j) ∘ₗ Submodule.subtype _
  have hz : ∀ φ ∈ homPart (fixedIdeal ν) (fixedIdeal μ) (-(a : ℤ), (b : ℤ)), ∀ j,
      ν.rowLen j < a → φ (rowGenerator ν j) = 0 := fun φ hφ j hj => by
    have := mem_homPart.1 hφ j
    rwa [quotientPart_eq_bot _ _ (Or.inl (by simp; omega)), Submodule.mem_bot] at this
  have hw : ∀ j, a ≤ ν.rowLen j → ((ν.rowLen j : ℤ), (j : ℤ)) + (-(a : ℤ), (b : ℤ)) =
      (((ν.rowLen j - a : ℕ) : ℤ), ((j + b : ℕ) : ℤ)) := fun j hj => by
    ext <;> simp [Nat.cast_sub hj]
    rfl
  have hc : ∀ φ ∈ homPart (fixedIdeal ν) (fixedIdeal μ) (-(a : ℤ), (b : ℤ)), ∀ j,
      a ≤ ν.rowLen j → ∃ c : ℂ, φ (rowGenerator ν j) =
        c • Ideal.Quotient.mk _ (X 0 ^ (ν.rowLen j - a) * X 1 ^ (j + b)) := fun φ hφ j hj => by
    have := mem_homPart.1 hφ j
    rw [hw j hj, quotientPart_natCast, Submodule.mem_span_singleton] at this
    exact this.imp fun c h => h.symm
  obtain ⟨N, h0⟩ : ∃ N, ∀ j, N ≤ j → ν.rowLen j = 0 ∧ μ.rowLen (j + b) = 0 :=
    ⟨ν.colLen 0 + μ.colLen 0, fun j hj => ⟨rowLen_eq_zero (by omega), rowLen_eq_zero (by omega)⟩⟩
  have hρ : Function.Bijective ρ := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun φ hφ => Subtype.ext (hom_ext_rows fun j => ?_),
      fun g => ?_⟩
    · show φ.1 _ = 0
      induction hn : N - j using Nat.strong_induction_on generalizing j with
      | _ n ih =>
        by_cases hj : ν.rowLen j < a
        · exact hz φ φ.2 _ hj
        obtain ⟨c, h⟩ := hc φ φ.2 j (by omega)
        rw [h]
        by_cases h1 : μ.rowLen (j + b) ≤ ν.rowLen j - a
        · rw [mk_monomial_eq_zero h1, smul_zero]
        suffices c = 0 by rw [this, zero_smul]
        by_cases h2 : j ∈ endRows ν μ a b
        · have h3 := congrFun hφ ⟨j, h2⟩
          have h4 : boxCoeff μ (hlt j h2) (φ.1 (rowGenerator ν j)) = 0 := h3
          rw [h, map_smul, boxCoeff_monomial, smul_eq_mul, mul_one] at h4
          exact h4
        · rw [mem_endRows] at h2
          have h3 : ν.rowLen j - a < μ.rowLen (1 + (j + b)) := by
            rw [show 1 + (j + b) = j + 1 + b by omega]
            by_contra h3
            exact h2 ⟨by omega, by omega, by omega⟩
          have h4 := row_relation φ.1 j
          have h5 : j < N := not_le.1 fun hj => by have := h0 j hj; omega
          rw [ih _ (by omega) (j + 1) rfl, smul_zero, h, smul_mk_monomial, zero_add] at h4
          have h6 := congrArg (boxCoeff μ h3) h4
          rw [map_zero, map_smul, boxCoeff_monomial, smul_eq_mul, mul_one] at h6
          exact h6
    · classical
      let u : ℕ → ℂ := fun n => Nat.rec 0 (fun n c =>
        if a ≤ ν.rowLen (N - (n + 1)) ∧ ν.rowLen (N - (n + 1)) <
          μ.rowLen (N - (n + 1) + 1 + b) + a then c
        else if h : N - (n + 1) ∈ endRows ν μ a b then g ⟨_, h⟩ else 0) n
      let s : ℕ → ℂ := fun j => u (N - j)
      have hs : ∀ j, s j = if a ≤ ν.rowLen j ∧ ν.rowLen j < μ.rowLen (j + 1 + b) + a then s (j + 1)
          else if h : j ∈ endRows ν μ a b then g ⟨j, h⟩ else 0 := fun j => by
        by_cases hj : N ≤ j
        · have h1 := h0 j hj
          have h2 := μ.rowLen_anti (j + b) (j + 1 + b) (by omega)
          rw [if_neg (by omega), dif_neg fun h => by have := mem_endRows.1 h; omega]
          show u (N - j) = 0
          rw [Nat.sub_eq_zero_of_le hj]
          rfl
        · obtain ⟨n, hn⟩ : ∃ n, N = n + 1 + j := ⟨N - j - 1, by omega⟩
          have e1 : N - (n + 1) = j := by omega
          have e2 : N - j = n + 1 := by omega
          have e3 : N - (j + 1) = n := by omega
          show u (N - j) = if a ≤ ν.rowLen j ∧ ν.rowLen j < μ.rowLen (j + 1 + b) + a then
            u (N - (j + 1)) else _
          rw [e2, e3]
          show (if a ≤ ν.rowLen (N - (n + 1)) ∧ ν.rowLen (N - (n + 1)) <
            μ.rowLen (N - (n + 1) + 1 + b) + a then u n
            else if h : N - (n + 1) ∈ endRows ν μ a b then g ⟨_, h⟩ else 0) = _
          simp only [e1]
      have hs0 : ∀ j, ν.rowLen j < a → s j = 0 := fun j hj => by
        rw [hs, if_neg (by omega), dif_neg fun h => by have := mem_endRows.1 h; omega]
      obtain ⟨φ, hφ⟩ := exists_rowMap ν (fun j => s j •
          Ideal.Quotient.mk (fixedIdeal μ) (X 0 ^ (ν.rowLen j - a) * X 1 ^ (j + b))) fun j => by
        have h5 := ν.rowLen_anti _ _ (Nat.le_add_right j 1)
        have h6 := smul_mk_monomial (μ := μ) 0 1 (ν.rowLen j - a) (j + b) (s j)
        have h7 := smul_mk_monomial (μ := μ) (ν.rowLen j - ν.rowLen (j + 1)) 0
          (ν.rowLen (j + 1) - a) (j + 1 + b) (s (j + 1))
        rw [pow_zero, one_mul, pow_one, zero_add, show 1 + (j + b) = j + 1 + b by omega] at h6
        rw [pow_zero, mul_one, zero_add] at h7
        rw [h6, h7, hs j]
        by_cases h : ν.rowLen j < a
        · rw [if_neg (by omega), dif_neg fun h' => by have := mem_endRows.1 h'; omega,
            hs0 (j + 1) (by omega), zero_smul, zero_smul]
        by_cases h8 : μ.rowLen (j + 1 + b) ≤ ν.rowLen j - a
        · rw [mk_monomial_eq_zero h8, smul_zero]
          by_cases h9 : ν.rowLen (j + 1) < a
          · rw [hs0 _ h9, zero_smul]
          · rw [mk_monomial_eq_zero (by omega), smul_zero]
        · rw [if_pos (by omega)]
          by_cases h9 : ν.rowLen (j + 1) < a
          · rw [hs0 _ h9, zero_smul, zero_smul]
          · rw [show ν.rowLen j - ν.rowLen (j + 1) + (ν.rowLen (j + 1) - a) = ν.rowLen j - a by
              omega]
      refine ⟨⟨φ, mem_homPart.2 fun j => ?_⟩, funext fun j => ?_⟩
      · rw [hφ]
        by_cases hj : ν.rowLen j < a
        · rw [hs0 j hj, zero_smul]
          exact zero_mem _
        · rw [hw j (by omega), quotientPart_natCast]
          exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
      · obtain ⟨j, hj⟩ := j
        have h1 := mem_endRows.1 hj
        show boxCoeff μ (hlt j hj) (φ (rowGenerator ν j)) = g ⟨j, hj⟩
        rw [hφ, map_smul, boxCoeff_monomial, smul_eq_mul, mul_one, hs, if_neg (by omega),
          dif_pos hj]
  exact ⟨LinearEquiv.ofBijective ρ hρ⟩

/-- If the target is too small, no homomorphism has a degree without a negative entry. -/
theorem homPart_eq_bot_of_le {ν μ : YoungDiagram} {a b : ℕ}
    (h : ∀ j, μ.rowLen (j + b) ≤ ν.rowLen j + a) :
    homPart (fixedIdeal ν) (fixedIdeal μ) ((a : ℤ), (b : ℤ)) = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun φ hφ => hom_ext_rows fun j => ?_
  have := mem_homPart.1 hφ j
  rwa [show ((ν.rowLen j : ℤ), (j : ℤ)) + ((a : ℤ), (b : ℤ)) =
    (((ν.rowLen j + a : ℕ) : ℤ), ((j + b : ℕ) : ℤ)) by ext <;> simp, quotientPart_natCast,
    mk_monomial_eq_zero (h j), Submodule.span_zero_singleton, Submodule.mem_bot] at this

/-- No homomorphism has a degree with two negative entries. -/
theorem homPart_eq_bot_of_neg {ν μ : YoungDiagram} (h : ν ≤ μ) {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    homPart (fixedIdeal ν) (fixedIdeal μ) (-(a : ℤ), -(b : ℤ)) = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun φ hφ => hom_ext_rows fun j => ?_
  show φ _ = 0
  induction j with
  | zero =>
    have := mem_homPart.1 hφ 0
    rwa [quotientPart_eq_bot _ _ (Or.inr (by simp; omega)), Submodule.mem_bot] at this
  | succ j ih =>
    have h1 := mem_homPart.1 hφ (j + 1)
    by_cases hj : j + 1 < b
    · rwa [quotientPart_eq_bot _ _ (Or.inr (by simp; omega)), Submodule.mem_bot] at h1
    by_cases hi : ν.rowLen (j + 1) < a
    · rwa [quotientPart_eq_bot _ _ (Or.inl (by simp; omega)), Submodule.mem_bot] at h1
    rw [show ((ν.rowLen (j + 1) : ℤ), ((j + 1 : ℕ) : ℤ)) + (-(a : ℤ), -(b : ℤ)) =
      (((ν.rowLen (j + 1) - a : ℕ) : ℤ), ((j + 1 - b : ℕ) : ℤ)) by
        ext <;> simp [Nat.cast_sub (not_lt.1 hi), Nat.cast_sub (not_lt.1 hj)] <;> rfl,
      quotientPart_natCast, Submodule.mem_span_singleton] at h1
    obtain ⟨c, h1⟩ := h1
    rw [← h1]
    suffices c = 0 by rw [this, zero_smul]
    have h2 := row_relation φ j
    rw [ih, smul_zero, ← h1, smul_mk_monomial, zero_add] at h2
    have h3 := ν.rowLen_anti _ _ (Nat.le_add_right j 1)
    have h4 : ν.rowLen (j + 1 - b) ≤ μ.rowLen (j + 1 - b) := by
      by_contra h4
      have := YoungDiagram.mem_iff_lt_rowLen.1 (h (YoungDiagram.mem_iff_lt_rowLen.2 (not_le.1 h4)))
      omega
    have h5 := ν.rowLen_anti (j + 1 - b) j (by omega)
    have h6 : ν.rowLen j - ν.rowLen (j + 1) + (ν.rowLen (j + 1) - a) < μ.rowLen (j + 1 - b) := by
      omega
    have h7 := congrArg (boxCoeff μ h6) h2
    rw [map_zero, map_smul, boxCoeff_monomial, smul_eq_mul, mul_one] at h7
    exact h7.symm

/-! ### Boxes -/

open Finset YoungDiagram

theorem card_startRows {ν μ : YoungDiagram} (h : ν ≤ μ) (a : ℕ) {b : ℕ} (hb : 0 < b) :
    (startRows ν μ a b).card = (ν.cells.filter fun c =>
      μ.rowLen c.1 - c.2 - 1 = a ∧ ν.colLen c.2 - c.1 = b).card := by
  refine card_nbij' (fun j => (j - b, μ.rowLen (j - b) - a - 1)) (fun c => c.1 + b)
    (fun j hj => mem_coe.2 (mem_filter.2 ?_)) (fun c hc => ?_) (fun j hj => ?_) fun c hc => ?_
  · obtain ⟨h1, h2, h3⟩ := mem_startRows.1 hj
    have h4 := ν.rowLen_anti (j - b) (j - 1) (by omega)
    have h5 : j - 1 < ν.colLen (μ.rowLen (j - b) - a - 1) :=
      mem_iff_lt_colLen.1 (mem_iff_lt_rowLen.2 (by omega))
    have h6 : ¬ j < ν.colLen (μ.rowLen (j - b) - a - 1) := fun h6 =>
      absurd (mem_iff_lt_rowLen.1 (mem_iff_lt_colLen.2 h6)) (by omega)
    refine ⟨(mem_cells _).2 (mem_iff_lt_rowLen.2 (by omega)), ?_, ?_⟩ <;> dsimp only <;> omega
  · obtain ⟨h0, h1, h2⟩ := mem_filter.1 hc
    rw [mem_cells] at h0
    have h3 := mem_iff_lt_rowLen.1 (h h0)
    have h4 := mem_iff_lt_rowLen.1 (mem_iff_lt_colLen.2 (show c.1 + b - 1 < ν.colLen c.2 by omega))
    have h5 : ¬ c.2 < ν.rowLen (c.1 + b) := fun h5 =>
      absurd (mem_iff_lt_colLen.1 (mem_iff_lt_rowLen.2 h5)) (by omega)
    refine mem_startRows.2 ⟨Nat.le_add_left _ _, ?_, ?_⟩ <;> dsimp only <;>
      rw [Nat.add_sub_cancel] <;> omega
  · exact Nat.sub_add_cancel (mem_startRows.1 hj).1
  · obtain ⟨h0, h1, h2⟩ := mem_filter.1 hc
    have h3 := mem_iff_lt_rowLen.1 (h ((mem_cells _).1 h0))
    refine Prod.ext (Nat.add_sub_cancel _ _) ?_
    dsimp only
    rw [Nat.add_sub_cancel]
    omega

theorem card_endRows {ν μ : YoungDiagram} (h : ν ≤ μ) {a : ℕ} (ha : 0 < a) (b : ℕ) :
    (endRows ν μ a b).card = (ν.cells.filter fun c =>
      ν.rowLen c.1 - c.2 = a ∧ μ.colLen c.2 - c.1 - 1 = b).card := by
  refine card_nbij' (fun j => (j, ν.rowLen j - a)) Prod.fst
    (fun j hj => mem_coe.2 (mem_filter.2 ?_)) (fun c hc => ?_) (fun j _ => rfl) fun c hc => ?_
  · obtain ⟨h1, h2, h3⟩ := mem_endRows.1 hj
    have h5 : j + b < μ.colLen (ν.rowLen j - a) :=
      mem_iff_lt_colLen.1 (mem_iff_lt_rowLen.2 (by omega))
    have h6 : ¬ j + 1 + b < μ.colLen (ν.rowLen j - a) := fun h6 =>
      absurd (mem_iff_lt_rowLen.1 (mem_iff_lt_colLen.2 h6)) (by omega)
    refine ⟨(mem_cells _).2 (mem_iff_lt_rowLen.2 (by omega)), ?_, ?_⟩ <;> dsimp only <;> omega
  · obtain ⟨h0, h1, h2⟩ := mem_filter.1 hc
    rw [mem_cells] at h0
    have h3 := mem_iff_lt_colLen.1 (h h0)
    have h4 := mem_iff_lt_rowLen.1 (mem_iff_lt_colLen.2 (show c.1 + b < μ.colLen c.2 by omega))
    have h5 : ¬ c.2 < μ.rowLen (c.1 + 1 + b) := fun h5 =>
      absurd (mem_iff_lt_colLen.1 (mem_iff_lt_rowLen.2 h5)) (by omega)
    have h6 := mem_iff_lt_rowLen.1 h0
    refine mem_endRows.2 ⟨?_, ?_, ?_⟩ <;> omega
  · obtain ⟨h0, h1, h2⟩ := mem_filter.1 hc
    have h6 := mem_iff_lt_rowLen.1 ((mem_cells _).1 h0)
    refine Prod.ext rfl ?_
    dsimp only
    omega

/-- The degrees with a negative entry of the homomorphisms from the ideal of `ν` to the quotient by
the ideal of a larger diagram `μ`, two for each box of `ν` (`finrank_homPart`).  They mean nothing
when `μ` does not contain `ν`: some differences of lengths are then cut off at zero. -/
def homDegrees (ν μ : YoungDiagram) : Multiset (ℤ × ℤ) :=
  ν.cells.val.map (fun c => (((μ.rowLen c.1 - c.2 - 1 : ℕ) : ℤ), -((ν.colLen c.2 - c.1 : ℕ) : ℤ))) +
    ν.cells.val.map fun c => (-((ν.rowLen c.1 - c.2 : ℕ) : ℤ), ((μ.colLen c.2 - c.1 - 1 : ℕ) : ℤ))

theorem count_homDegrees (ν μ : YoungDiagram) (w : ℤ × ℤ) : (homDegrees ν μ).count w =
    (ν.cells.filter fun c => w =
      (((μ.rowLen c.1 - c.2 - 1 : ℕ) : ℤ), -((ν.colLen c.2 - c.1 : ℕ) : ℤ))).card +
    (ν.cells.filter fun c => w =
      (-((ν.rowLen c.1 - c.2 : ℕ) : ℤ), ((μ.colLen c.2 - c.1 - 1 : ℕ) : ℤ))).card := by
  rw [homDegrees, Multiset.count_add, Multiset.count_map, Multiset.count_map]
  rfl

/-- **The dimension** of the homomorphisms of a degree is the number of times that it occurs. -/
theorem finrank_homPart {ν μ : YoungDiagram} (h : ν ≤ μ) {w : ℤ × ℤ}
    (hw : ∀ a b : ℕ, w = ((a : ℤ), (b : ℤ)) → ∀ j, μ.rowLen (j + b) ≤ ν.rowLen j + a) :
    Module.finrank ℂ (homPart (fixedIdeal ν) (fixedIdeal μ) w) = (homDegrees ν μ).count w := by
  have hrow : ∀ c ∈ ν.cells, c.2 < ν.rowLen c.1 := fun c hc =>
    mem_iff_lt_rowLen.1 ((mem_cells _).1 hc)
  have hcol : ∀ c ∈ ν.cells, c.1 < ν.colLen c.2 := fun c hc =>
    mem_iff_lt_colLen.1 ((mem_cells _).1 hc)
  obtain ⟨x, y⟩ := w
  rw [count_homDegrees]
  rcases lt_or_ge x 0 with hx | hx <;> rcases lt_or_ge y 0 with hy | hy
  · obtain ⟨a, rfl⟩ := Int.exists_eq_neg_ofNat hx.le
    obtain ⟨b, rfl⟩ := Int.exists_eq_neg_ofNat hy.le
    rw [homPart_eq_bot_of_neg h (by omega) (by omega), finrank_bot, filter_eq_empty_iff.2,
      filter_eq_empty_iff.2]
    · rfl
    all_goals
      intro c _ e
      rw [Prod.mk.injEq] at e
      omega
  · obtain ⟨a, rfl⟩ := Int.exists_eq_neg_ofNat hx.le
    obtain ⟨b, rfl⟩ := Int.eq_ofNat_of_zero_le hy
    obtain ⟨e⟩ := nonempty_homPart_left_up ν μ a b
    rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_coe,
      card_endRows h (by omega), ← zero_add (card _)]
    refine congrArg₂ (· + ·) (card_eq_zero.2 (filter_eq_empty_iff.2 fun c _ e => ?_)).symm
      (congrArg card (filter_congr fun c _ => ?_))
    · rw [Prod.mk.injEq] at e
      omega
    · rw [Prod.mk.injEq]
      omega
  · obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le hx
    obtain ⟨b, rfl⟩ := Int.exists_eq_neg_ofNat hy.le
    obtain ⟨e⟩ := nonempty_homPart_right_down ν μ a b
    rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_coe,
      card_startRows h a (by omega), ← add_zero (card _)]
    refine congrArg₂ (· + ·) (congrArg card (filter_congr fun c _ => ?_))
      (card_eq_zero.2 (filter_eq_empty_iff.2 fun c _ e => ?_)).symm
    · rw [Prod.mk.injEq]
      omega
    · rw [Prod.mk.injEq] at e
      omega
  · obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le hx
    obtain ⟨b, rfl⟩ := Int.eq_ofNat_of_zero_le hy
    rw [homPart_eq_bot_of_le (hw a b rfl), finrank_bot, filter_eq_empty_iff.2,
      filter_eq_empty_iff.2]
    · rfl
    all_goals
      intro c hc e
      have := hrow c hc
      have := hcol c hc
      rw [Prod.mk.injEq] at e
      omega

variable {K : Type*} [Field K] (q t : K)

/-- The class of a space with given degrees. -/
theorem exteriorClass_eq_prod {V : Type*} [AddCommGroup V] [Module ℂ V]
    {T : ℤ × ℤ → Submodule ℂ V} {D : Multiset (ℤ × ℤ)}
    (h : ∀ w, Module.finrank ℂ (T w) = D.count w) :
    exteriorClass q t T = (D.map fun w => 1 - q ^ w.1 * t ^ w.2).prod := by
  rw [prod_multiset_map_count, exteriorClass,
    finprod_eq_prod_of_mulSupport_subset (s := D.toFinset)]
  · exact prod_congr rfl fun w _ => by rw [h]
  · intro w hw
    rw [mem_coe, Multiset.mem_toFinset, ← Multiset.one_le_count_iff_mem, ← h]
    exact Nat.one_le_iff_ne_zero.2 fun h0 => hw (by dsimp only; rw [h0, pow_zero])

/-- The Adams operations on the class of a space with given degrees. -/
theorem adamsClass_eq_sum {V : Type*} [AddCommGroup V] [Module ℂ V]
    {T : ℤ × ℤ → Submodule ℂ V} {D : Multiset (ℤ × ℤ)}
    (h : ∀ w, Module.finrank ℂ (T w) = D.count w) (k : ℤ) :
    adamsClass q t T k = (D.map fun w => (q ^ w.1 * t ^ w.2) ^ k).sum := by
  rw [sum_multiset_map_count, adamsClass,
    finsum_eq_sum_of_support_subset (s := D.toFinset)]
  · exact sum_congr rfl fun w _ => by rw [h, nsmul_eq_mul]
  · intro w hw
    rw [mem_coe, Multiset.mem_toFinset, ← Multiset.one_le_count_iff_mem, ← h]
    exact Nat.one_le_iff_ne_zero.2 fun h0 => hw (by dsimp only; rw [h0, Nat.cast_zero, zero_mul])

end FurtherNotions.HilbertAction

end
