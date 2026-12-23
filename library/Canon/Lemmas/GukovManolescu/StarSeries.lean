/-
The series of the centre of the two-leg graph of a torus knot.
-/
import Canon.Lemmas.GukovManolescu.PlumbingSeries

/-!
# The series of the centre of a two-leg graph

On the graph of the torus knot `T(a, b)` a label has the centre value `n` and two end values
`e₁, e₂`; with the signs of the eliminations of the legs put into them, its power of `x^{1/2}` is
`-(a b n + b e₁ + a e₂)` and its exponent of `q` is that power squared over `4 a b`, up to a
constant.  So every coefficient of the series is one monomial, as in the formula of Gukov and
Manolescu for torus knots.

* `Plumbing.vertexCoeff_three`: the coefficients of a node with three edges.
* `Plumbing.exists_star_solution`: power, exponent and weight of the labels.
* `Plumbing.exists_torus_plumbingSeries`: the series of the centre.

Lemma-level file: no notion of the library is defined here.
-/

open Matrix
open scoped LaurentPolynomial

namespace Plumbing

/-- The coefficients of a vertex with three edges at odd labels. -/
theorem vertexCoeff_three {l : ℤ} (hl : Odd l) :
    vertexCoeff 3 l = if 0 < l then -(1 / 2) else 1 / 2 := by
  obtain ⟨j, rfl⟩ := hl
  have hn : ∀ Y : LaurentSeries ℚ, (-Y)⁻¹ = -Y⁻¹ := fun Y => inv_neg
  rw [vertexCoeff, show 2 - 3 = 0 from rfl, pow_zero, show 3 - 2 = 1 from rfl, pow_one,
    LaurentPolynomial.balancedExpansion, map_one, map_one, map_one, invert_T_sub_T, map_neg,
    one_div, one_div, hn, HahnSeries.coeff_neg, coeff_inv_expansionAtOrigin_T_sub_T,
    coeff_inv_expansionAtOrigin_T_sub_T]
  split_ifs <;> first | (exfalso; omega) | norm_num

variable {a b l₁ l₂ : ℕ} {k₁ : Fin (l₁ + 1) → ℤ} {k₂ : Fin (l₂ + 1) → ℤ}

/-- The tridiagonal matrix of a chain is symmetric. -/
theorem sum_mul_chainRow_sub {m : ℕ} (k : Fin (m + 1) → ℤ) (x x' : ℚ)
    (y y' : Fin (m + 1) → ℚ) :
    ∑ j, y' j * chainRow k x y j - ∑ j, y j * chainRow k x' y' j = y' 0 * x - y 0 * x' := by
  induction m generalizing x x' with
  | zero =>
    rw [Finset.sum_eq_single 0 (fun j _ hj => absurd (Fin.fin_one_eq_zero j) hj) (by simp),
      Finset.sum_eq_single 0 (fun j _ hj => absurd (Fin.fin_one_eq_zero j) hj) (by simp)]
    simp only [chainRow, Fin.castSucc_zero, Fin.cons_zero,
      show (0 : Fin (0 + 1)).succ = Fin.last (0 + 1) from rfl, Fin.snoc_last]
    ring
  | succ m ih =>
    rw [Fin.sum_univ_succ (n := m + 1), Fin.sum_univ_succ (n := m + 1)]
    simp only [chainRow_succ, chainRow_zero_succ]
    have := ih (Fin.tail k) (y 0) (y' 0) (Fin.tail y) (Fin.tail y')
    simp only [Fin.tail_def] at this
    simp only [Fin.tail_def]
    rw [show (1 : Fin (m + 1 + 1)) = Fin.succ 0 from rfl]
    linear_combination this

/-- A leg of slope `-a / α`: a vector over the free end with unit value `1` at it, a vector with
the value `α / a` at the first vertex that cancels the centre, and the sign of the elimination. -/
theorem exists_leg_vectors {a α n : ℕ} (k : Fin (n + 1) → ℤ) (hco : IsCoprime (a : ℤ) α)
    (ha : 0 < a) (hcf : chainFraction (List.ofFn k) = -((a : ℚ) / α))
    (hneg : ∀ z : Fin (n + 1) → ℚ, z ≠ 0 → ∑ j, z j * chainRow k (0 : ℚ) z j < 0)
    (hex : ∃ (x : ℚ) (y : Fin (n + 1) → ℚ), ∀ j, chainRow k x y j =
      if j = Fin.last n then 1 else 0) :
    ∃ (δ : ℤ) (h g : Fin (n + 1) → ℚ), (δ = 1 ∨ δ = -1) ∧ h 0 = (α : ℚ) / a ∧
      (∀ j, chainRow k (1 : ℚ) h j = 0) ∧ g 0 = -(δ : ℚ) / a ∧
      ∀ j, chainRow k (0 : ℚ) g j = if j = Fin.last n then 1 else 0 := by
  obtain ⟨P, R, A, hPR, hsign, hA, hcf', hrel, z, hz0, hzP, hz⟩ := exists_chain_elimination k hneg
  have hR0 : R ≠ 0 := fun h => by rw [h, mul_zero] at hsign; exact lt_irrefl _ hsign
  have hP0 : P ≠ 0 := fun h => by rw [h, zero_mul] at hsign; exact lt_irrefl _ hsign
  have hα : (α : ℚ) ≠ 0 := fun h => by
    rw [hcf', h, div_zero, neg_zero, div_eq_zero_iff] at hcf
    exact hcf.elim (Int.cast_ne_zero.2 hP0) (Int.cast_ne_zero.2 hR0)
  have hcross : P * α = -(a : ℤ) * R := by
    rw [hcf'] at hcf
    field_simp at hcf
    have h : ((P * α : ℤ) : ℚ) = ((-(a : ℤ) * R : ℤ) : ℚ) := by
      push_cast
      linarith
    exact Int.cast_injective h
  have h1 : R ∣ (α : ℤ) := hPR.symm.dvd_of_dvd_mul_left ⟨-(a : ℤ), by rw [hcross]; ring⟩
  have h2 : (α : ℤ) ∣ R := hco.symm.dvd_of_dvd_mul_left ⟨-P, by linear_combination hcross⟩
  obtain ⟨τ, hτ⟩ := associated_of_dvd_dvd h2 h1
  have hτP : P = -(τ : ℤ) * a := by
    refine mul_right_cancel₀ (b := (α : ℤ)) (by simpa using hα) ?_
    rw [hcross, ← hτ]
    ring
  have hτ2 : ((τ : ℤ) : ℚ) * (τ : ℤ) = 1 := by
    rcases Int.isUnit_iff.1 τ.isUnit with h | h <;> rw [h] <;> norm_num
  have haq : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.2 ha.ne'
  have hPq : (P : ℚ) ≠ 0 := Int.cast_ne_zero.2 hP0
  set h : Fin (n + 1) → ℚ := fun j => -(z j) / P with hh
  have hshift : ∀ (x : ℚ) (y : Fin (n + 1) → ℚ) (j : Fin (n + 1)),
      chainRow k x y j = chainRow k 0 y j + if j = 0 then x else 0 := by
    intro x y j
    cases j using Fin.cases with
    | zero => simp only [chainRow, Fin.castSucc_zero, Fin.cons_zero, if_pos]; ring
    | succ i => simp [chainRow, Fin.succ_ne_zero]
  have hlin : ∀ (c : ℚ) (x : ℚ) (y : Fin (n + 1) → ℚ) (j : Fin (n + 1)),
      chainRow k (c * x) (fun i => c * y i) j = c * chainRow k x y j := by
    intro c x y j
    have e1 : (Fin.cons (c * x) (fun i => c * y i) : Fin (n + 2) → ℚ) =
        fun i => c * (Fin.cons x y : Fin (n + 2) → ℚ) i := by
      funext i; cases i using Fin.cases <;> simp
    have e2 : (Fin.snoc (fun i => c * y i) 0 : Fin (n + 2) → ℚ) =
        fun i => c * (Fin.snoc y 0 : Fin (n + 2) → ℚ) i := by
      funext i; cases i using Fin.lastCases <;> simp
    simp only [chainRow, e1, e2]
    ring
  have hrow : ∀ j, chainRow k (1 : ℚ) h j = 0 := by
    intro j
    have h0 : chainRow k (0 : ℚ) h j = (-1 / P) * chainRow k 0 z j := by
      rw [← hlin, mul_zero]
      congr 1
      funext i
      simp only [hh]
      ring
    rw [hshift, h0]
    rcases eq_or_ne j 0 with rfl | hj
    · rw [hzP, if_pos rfl]; field_simp; ring
    · rw [hz j hj, if_neg hj]; ring
  obtain ⟨x, y, hy⟩ := hex
  set g : Fin (n + 1) → ℚ := fun i => y i - x * h i with hg
  have hgrow : ∀ j, chainRow k (0 : ℚ) g j = if j = Fin.last n then 1 else 0 := by
    intro j
    rw [← hy j, ← sub_eq_zero]
    have e1 : (Fin.cons (0 : ℚ) g : Fin (n + 2) → ℚ) =
        fun i => (Fin.cons x y : Fin (n + 2) → ℚ) i - x * (Fin.cons 1 h : Fin (n + 2) → ℚ) i := by
      funext i; cases i using Fin.cases <;> simp [hg]
    have e2 : (Fin.snoc g 0 : Fin (n + 2) → ℚ) =
        fun i => (Fin.snoc y 0 : Fin (n + 2) → ℚ) i - x * (Fin.snoc h 0 : Fin (n + 2) → ℚ) i := by
      funext i; cases i using Fin.lastCases <;> simp [hg]
    have hr := hrow j
    simp only [chainRow, e1, e2] at hr ⊢
    simp only [hg]
    linear_combination -x * hr
  refine ⟨(τ : ℤ) * A (Fin.last n), h, g, Int.isUnit_iff.1 (τ.isUnit.mul hA), ?_, hrow, ?_, hgrow⟩
  · rw [hh]
    simp only [hz0]
    rw [hτP, ← hτ]
    push_cast
    field_simp
  · have he := hrel 0 g
    simp only [hgrow, mul_ite, mul_one, mul_zero, add_zero, Finset.sum_ite_eq',
      Finset.mem_univ, if_true] at he
    rw [hτP] at he
    push_cast at he ⊢
    field_simp
    linear_combination (-((τ : ℤ) : ℚ)) * he - (a : ℚ) * g 0 * hτ2

/-- The labels of the two-leg graph of `T(a, b)`: there are signs `δ₁`, `δ₂` and a constant `C`
such that at the centre value `n` and end values `δ₁ e₁`, `δ₂ e₂` the power is
`-(a b n + b e₁ + a e₂)`, the exponent its square over `4 a b` plus `C`, and the weight
`-δ₁ δ₂ e₁ e₂ sgn n / 2`; every label with a weight is one of these. -/
theorem exists_star_solution (ha : 2 ≤ a) (hb : 2 ≤ b) (hlegs : IsTorusKnotLegs a b k₁ k₂)
    (hneg : (twoLegStar k₁ k₂).IsNegativeDefinite)
    (hdet : IsUnit (twoLegStar k₁ k₂).linkingMatrix.det) :
    ∃ (δ : ℤ) (C : ℚ) (lab : ℤ → ℤ → ℤ → Fin (1 + (l₁ + 1) + (l₂ + 1)) → ℤ), (δ = 1 ∨ δ = -1) ∧
      (∀ n e₁ e₂ : ℤ, Odd n → (e₁ = 1 ∨ e₁ = -1) → (e₂ = 1 ∨ e₂ = -1) →
        (twoLegStar k₁ k₂).IsKnotLabel
            (Fin.castAdd (l₂ + 1) (Fin.castAdd (l₁ + 1) (0 : Fin 1))) (lab n e₁ e₂) ∧
          (twoLegStar k₁ k₂).knotPower
            (Fin.castAdd (l₂ + 1) (Fin.castAdd (l₁ + 1) (0 : Fin 1))) (lab n e₁ e₂) =
              -(a * b * n + b * e₁ + a * e₂) ∧
          (twoLegStar k₁ k₂).knotExponent (lab n e₁ e₂) =
            ((a * b * n + b * e₁ + a * e₂ : ℤ) : ℚ) ^ 2 / (4 * (a * b)) + C ∧
          (twoLegStar k₁ k₂).knotWeight
            (Fin.castAdd (l₂ + 1) (Fin.castAdd (l₁ + 1) (0 : Fin 1))) (lab n e₁ e₂) =
              (δ : ℚ) * e₁ * e₂ * (if 0 < n then -(1 / 2) else 1 / 2)) ∧
      ∀ l, (twoLegStar k₁ k₂).IsKnotLabel
          (Fin.castAdd (l₂ + 1) (Fin.castAdd (l₁ + 1) (0 : Fin 1))) l →
        (twoLegStar k₁ k₂).knotWeight
          (Fin.castAdd (l₂ + 1) (Fin.castAdd (l₁ + 1) (0 : Fin 1))) l ≠ 0 →
        ∃ n e₁ e₂ : ℤ, Odd n ∧ (e₁ = 1 ∨ e₁ = -1) ∧ (e₂ = 1 ∨ e₂ = -1) ∧ lab n e₁ e₂ = l := by
  classical
  obtain ⟨-, -, α, β, hab, hc₁, hc₂⟩ := hlegs
  set base : Graph 1 := ⟨⊥, fun _ => -1⟩ with hbase
  set mid : Graph (1 + (l₁ + 1)) := base.attachChain 0 k₁ with hmid
  set o : Fin (1 + (l₁ + 1)) := Fin.castAdd (l₁ + 1) (0 : Fin 1) with ho
  set Γ : Graph (1 + (l₁ + 1) + (l₂ + 1)) := twoLegStar k₁ k₂ with hΓ
  have hΓ' : Γ = mid.attachChain o k₂ := rfl
  set v : Fin (1 + (l₁ + 1) + (l₂ + 1)) := Fin.castAdd (l₂ + 1) o with hv
  set M : Matrix (Fin (1 + (l₁ + 1) + (l₂ + 1))) (Fin (1 + (l₁ + 1) + (l₂ + 1))) ℚ :=
    Γ.linkingMatrix.map (Int.cast : ℤ → ℚ) with hM
  -- vectors with a centre value and two chains
  set vec : ℚ → (Fin (l₁ + 1) → ℚ) → (Fin (l₂ + 1) → ℚ) →
      Fin (1 + (l₁ + 1) + (l₂ + 1)) → ℚ :=
    fun c y₁ y₂ => Fin.append (Fin.append (fun _ : Fin 1 => c) y₁) y₂ with hvec
  have hmul : ∀ c y₁ y₂, M *ᵥ vec c y₁ y₂ =
      vec (-c + y₁ 0 + y₂ 0) (fun j => chainRow k₁ c y₁ j) fun j => chainRow k₂ c y₂ j := by
    intro c y₁ y₂
    funext i
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · simp only [hM, hΓ', hvec, Fin.append_left, Graph.linkingMatrix_attachChain_mulVec_castAdd]
      refine Fin.addCases (fun i => ?_) (fun j => ?_) i
      · rw [hmid, Graph.linkingMatrix_attachChain_mulVec_castAdd, Fin.fin_one_eq_zero i]
        simp [hbase, Graph.linkingMatrix, mulVec, dotProduct, ho]
      · rw [hmid, Graph.linkingMatrix_attachChain_mulVec_natAdd, if_neg (by
          rw [ho]; exact (Graph.castAdd_ne_natAdd _ _).symm)]
        simp
    · simp only [hM, hΓ', hvec, Fin.append_right, Graph.linkingMatrix_attachChain_mulVec_natAdd,
        ho, Fin.append_left]
  have hquad : ∀ z, z ≠ 0 → z ⬝ᵥ M *ᵥ z < 0 := fun z hz => by
    have h := hneg.dotProduct_mulVec_pos hz
    simp only [star_trivial, neg_mulVec, dotProduct_neg] at h
    linarith
  have hdot : ∀ c y₁ y₂ c' y₁' y₂', vec c y₁ y₂ ⬝ᵥ vec c' y₁' y₂' =
      c * c' + ∑ j, y₁ j * y₁' j + ∑ j, y₂ j * y₂' j := by
    intro c y₁ y₂ c' y₁' y₂'
    rw [dotProduct, Fin.sum_univ_add, Fin.sum_univ_add]
    simp [hvec]
  have hdet' : IsUnit M.det := by
    rw [hM]
    have h := hdet.map (Int.castRingHom ℚ)
    rwa [RingHom.map_det] at h
  have hdec : ∀ z, ∃ c y₁ y₂, z = vec c y₁ y₂ := fun z =>
    ⟨z v, fun j => z (Fin.castAdd (l₂ + 1) (Fin.natAdd 1 j)), fun j => z (Fin.natAdd _ j),
      funext fun i => by
        refine Fin.addCases (fun i => ?_) (fun j => by simp [hvec]) i
        refine Fin.addCases (fun i => ?_) (fun j => by simp [hvec]) i
        simp [hvec, hv, ho, Fin.fin_one_eq_zero i]⟩
  have hsolve : ∀ c y₁ y₂, ∃ c' y₁' y₂', M *ᵥ vec c' y₁' y₂' = vec c y₁ y₂ := fun c y₁ y₂ => by
    obtain ⟨c', y₁', y₂', h⟩ := hdec (M⁻¹ *ᵥ vec c y₁ y₂)
    exact ⟨c', y₁', y₂', by rw [← h, mulVec_mulVec, mul_nonsing_inv _ hdet', one_mulVec]⟩
  have hleg₁ : ∀ z : Fin (l₁ + 1) → ℚ, z ≠ 0 → ∑ j, z j * chainRow k₁ (0 : ℚ) z j < 0 := by
    intro z hz
    have h := hquad (vec 0 z 0) fun h => hz (funext fun j => by
      simpa [hvec] using congrFun h (Fin.castAdd (l₂ + 1) (Fin.natAdd 1 j)))
    rw [hmul, hdot] at h
    simpa using h
  have hleg₂ : ∀ z : Fin (l₂ + 1) → ℚ, z ≠ 0 → ∑ j, z j * chainRow k₂ (0 : ℚ) z j < 0 := by
    intro z hz
    have h := hquad (vec 0 0 z) fun h => hz (funext fun j => by
      simpa [hvec] using congrFun h (Fin.natAdd (1 + (l₁ + 1)) j))
    rw [hmul, hdot] at h
    simpa using h
  have hex₁ : ∃ (x : ℚ) (y : Fin (l₁ + 1) → ℚ), ∀ j, chainRow k₁ x y j =
      if j = Fin.last l₁ then 1 else 0 := by
    obtain ⟨c', y₁', y₂', h⟩ := hsolve 0 (Pi.single (Fin.last l₁) 1) 0
    rw [hmul] at h
    exact ⟨c', y₁', fun j => by
      simpa [hvec, Pi.single_apply] using congrFun h (Fin.castAdd (l₂ + 1) (Fin.natAdd 1 j))⟩
  have hex₂ : ∃ (x : ℚ) (y : Fin (l₂ + 1) → ℚ), ∀ j, chainRow k₂ x y j =
      if j = Fin.last l₂ then 1 else 0 := by
    obtain ⟨c', y₁', y₂', h⟩ := hsolve 0 0 (Pi.single (Fin.last l₂) 1)
    rw [hmul] at h
    exact ⟨c', y₂', fun j => by
      simpa [hvec, Pi.single_apply] using congrFun h (Fin.natAdd (1 + (l₁ + 1)) j)⟩
  have habZ : (α : ℤ) * b + β * a + 1 = a * b := by exact_mod_cast hab
  obtain ⟨δ₁, h₁, g₁, hδ₁, hh₁, hh₁r, hg₁, hg₁r⟩ := exists_leg_vectors k₁
    (⟨(b : ℤ) - β, -(b : ℤ), by linear_combination -habZ⟩) (by omega) hc₁ hleg₁ hex₁
  obtain ⟨δ₂, h₂, g₂, hδ₂, hh₂, hh₂r, hg₂, hg₂r⟩ := exists_leg_vectors k₂
    (⟨(a : ℤ) - α, -(a : ℤ), by linear_combination -habZ⟩) (by omega) hc₂ hleg₂ hex₂
  set H : Fin (1 + (l₁ + 1) + (l₂ + 1)) → ℚ := vec 1 h₁ h₂ with hH
  set G₁ : Fin (1 + (l₁ + 1) + (l₂ + 1)) → ℚ := vec 0 g₁ 0 with hG₁
  set G₂ : Fin (1 + (l₁ + 1) + (l₂ + 1)) → ℚ := vec 0 0 g₂ with hG₂
  set Cc : ℚ := -(g₁ (Fin.last l₁) + g₂ (Fin.last l₂)) / 4 with hCc
  set lab : ℤ → ℤ → ℤ → Fin (1 + (l₁ + 1) + (l₂ + 1)) → ℤ := fun n e₁ e₂ =>
    Fin.append (Fin.append (fun _ : Fin 1 => n) (Pi.single (Fin.last l₁) (δ₁ * e₁)))
      (Pi.single (Fin.last l₂) (δ₂ * e₂)) with hlab
  have hδ₁' : (δ₁ : ℚ) * δ₁ = 1 := by rcases hδ₁ with h | h <;> simp [h]
  have hδ₂' : (δ₂ : ℚ) * δ₂ = 1 := by rcases hδ₂ with h | h <;> simp [h]
  have haq : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hbq : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have habq : (α : ℚ) * b + β * a + 1 = a * b := by exact_mod_cast hab
  have hdeg : ∀ i, Γ.knotDegree v i = Fin.addCases (fun i => Fin.addCases (fun _ : Fin 1 => 3)
      (fun j => if j = Fin.last l₁ then 1 else 2) i)
      (fun j => if j = Fin.last l₂ then 1 else 2) i := by
    intro i
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · refine Fin.addCases (fun i => ?_) (fun j => ?_) i
      · rw [Fin.addCases_left, Fin.addCases_left, Fin.fin_one_eq_zero i, Graph.knotDegree,
          if_pos rfl, hΓ', Graph.degree_attachChain_castAdd, if_pos rfl, hmid,
          Graph.degree_attachChain_castAdd, if_pos rfl]
        simp [hbase, Graph.degree, SimpleGraph.neighborSet]
      · have hne : Fin.natAdd 1 j ≠ o := (Graph.castAdd_ne_natAdd _ _).symm
        rw [Fin.addCases_left, Fin.addCases_right, Graph.knotDegree,
          if_neg (fun h => hne (Fin.castAdd_injective _ _ h)), hΓ',
          Graph.degree_attachChain_castAdd, if_neg hne, hmid, Graph.degree_attachChain_natAdd]
        simp
    · rw [Fin.addCases_right, Graph.knotDegree,
        if_neg (Graph.castAdd_ne_natAdd o j).symm, hΓ', Graph.degree_attachChain_natAdd, add_zero]
  refine ⟨δ₁ * δ₂, Cc, lab, ?_, fun n e₁ e₂ hn he₁ he₂ => ?_, fun l hl hw => ?_⟩
  · rcases hδ₁ with h | h <;> rcases hδ₂ with h' | h' <;> rw [h, h'] <;> simp
  · -- the solution
    set z : ℚ := -((a : ℚ) * b * n + b * e₁ + a * e₂) with hz
    set c₁ : ℚ := ((δ₁ * e₁ : ℤ) : ℚ) with hc₁'
    set c₂ : ℚ := ((δ₂ * e₂ : ℤ) : ℚ) with hc₂'
    set u := vec z (fun j => z * h₁ j + c₁ * g₁ j) (fun j => z * h₂ j + c₂ * g₂ j) with hu
    have hlin : ∀ {m : ℕ} (k : Fin (m + 1) → ℤ) (c : ℚ) (h g : Fin (m + 1) → ℚ) (j : Fin (m + 1)),
        chainRow k z (fun i => z * h i + c * g i) j =
          z * chainRow k 1 h j + c * chainRow k 0 g j := by
      intro m k c h g j
      have e1 : (Fin.cons z (fun i => z * h i + c * g i) : Fin (m + 2) → ℚ) =
          fun i => z * (Fin.cons 1 h : Fin (m + 2) → ℚ) i +
            c * (Fin.cons 0 g : Fin (m + 2) → ℚ) i := by
        funext i; cases i using Fin.cases <;> simp
      have e2 : (Fin.snoc (fun i => z * h i + c * g i) 0 : Fin (m + 2) → ℚ) =
          fun i => z * (Fin.snoc h 0 : Fin (m + 2) → ℚ) i +
            c * (Fin.snoc g 0 : Fin (m + 2) → ℚ) i := by
        funext i; cases i using Fin.lastCases <;> simp
      simp only [chainRow, e1, e2]
      ring
    have hcentre : -z + (z * h₁ 0 + c₁ * g₁ 0) + (z * h₂ 0 + c₂ * g₂ 0) = n := by
      rw [hh₁, hh₂, hg₁, hg₂, hz, hc₁', hc₂']
      push_cast
      field_simp
      linear_combination (a * b * n + b * e₁ + a * e₂ : ℚ) * -habq +
        (-(e₁ : ℚ) * b) * hδ₁' + (-(e₂ : ℚ) * a) * hδ₂'
    have hMu : M *ᵥ u = fun i => (lab n e₁ e₂ i : ℚ) := by
      rw [hu, hmul, hcentre]
      simp only [hlin, hh₁r, hh₂r, hg₁r, hg₂r, mul_zero, zero_add, mul_ite, mul_one]
      funext i
      refine Fin.addCases (fun i => ?_) (fun j => ?_) i
      · refine Fin.addCases (fun i => ?_) (fun j => ?_) i
        · simp [hvec, hlab]
        · simp [hvec, hlab, Pi.single_apply, hc₁']
      · simp [hvec, hlab, Pi.single_apply, hc₂']
    have hinv : (fun i => ((Γ.linkingMatrix⁻¹ *ᵥ lab n e₁ e₂) i : ℚ)) = u := by
      have h1 := Graph.map_inv_linkingMatrix hdet
      rw [← hM] at h1
      have h2 : u = M⁻¹ *ᵥ fun i => (lab n e₁ e₂ i : ℚ) := by
        rw [← hMu, mulVec_mulVec, nonsing_inv_mul _ hdet', one_mulVec]
      rw [h2, h1]
      funext i
      simp [mulVec, dotProduct]
    have hpow : ((Γ.knotPower v (lab n e₁ e₂) : ℤ) : ℚ) = z := by
      rw [Graph.knotPower, show ((Γ.linkingMatrix⁻¹ *ᵥ lab n e₁ e₂) v : ℚ) = u v from
        congrFun hinv v]
      simp [hu, hvec, hv, ho]
    refine ⟨fun i => ?_, ?_, ?_, ?_⟩
    · rw [hdeg]
      refine Fin.addCases (fun i => ?_) (fun j => ?_) i
      · refine Fin.addCases (fun i => ?_) (fun j => ?_) i
        · simp only [hlab, Fin.addCases_left, Fin.append_left]
          obtain ⟨m, rfl⟩ := hn
          exact Int.modEq_iff_dvd.2 ⟨1 - m, by push_cast; ring⟩
        · simp only [hlab, Fin.addCases_left, Fin.addCases_right, Fin.append_left,
            Fin.append_right, Pi.single_apply]
          split_ifs
          · rcases hδ₁ with h | h <;> rcases he₁ with h' | h' <;> rw [h, h'] <;> decide
          · decide
      · simp only [hlab, Fin.addCases_right, Fin.append_right, Pi.single_apply]
        split_ifs
        · rcases hδ₂ with h | h <;> rcases he₂ with h' | h' <;> rw [h, h'] <;> decide
        · decide
    · refine Int.cast_injective (α := ℚ) ?_
      rw [hpow, hz]
      push_cast
      rfl
    · have hq : ((lab n e₁ e₂ ⬝ᵥ Γ.linkingMatrix⁻¹ *ᵥ lab n e₁ e₂ : ℤ) : ℚ) = u ⬝ᵥ M *ᵥ u := by
        rw [hMu, ← hinv]
        simp [dotProduct, mul_comm]
      have hval : u ⬝ᵥ M *ᵥ u =
          -z ^ 2 / (a * b) + c₁ ^ 2 * g₁ (Fin.last l₁) + c₂ ^ 2 * g₂ (Fin.last l₂) := by
        have horth : ∀ {m : ℕ} (k : Fin (m + 1) → ℤ) (h g : Fin (m + 1) → ℚ),
            (∀ j, chainRow k 1 h j = 0) → (∀ j, chainRow k 0 g j =
              if j = Fin.last m then 1 else 0) → h (Fin.last m) = -g 0 := by
          intro m k h g hh hg
          have := sum_mul_chainRow_sub k 0 1 g h
          simp only [hh, hg, mul_zero, mul_ite, mul_one, Finset.sum_const_zero, sub_zero,
            Finset.sum_ite_eq', Finset.mem_univ, if_true, zero_sub] at this
          exact this
        have e₁' := horth k₁ h₁ g₁ hh₁r hg₁r
        have e₂' := horth k₂ h₂ g₂ hh₂r hg₂r
        rw [hg₁] at e₁'
        rw [hg₂] at e₂'
        rw [hMu, hu, show (fun i => (lab n e₁ e₂ i : ℚ)) = vec n
            (fun j => ((Pi.single (Fin.last l₁) (δ₁ * e₁) : Fin (l₁ + 1) → ℤ) j : ℚ))
            (fun j => ((Pi.single (Fin.last l₂) (δ₂ * e₂) : Fin (l₂ + 1) → ℤ) j : ℚ)) from
          funext fun i => by
            refine Fin.addCases (fun i => ?_) (fun j => ?_) i
            · refine Fin.addCases (fun i => ?_) (fun j => ?_) i <;> simp [hvec, hlab]
            · simp [hvec, hlab],
          hdot, Finset.sum_eq_single (Fin.last l₁) (fun j _ hj => by simp [hj]) (by simp),
          Finset.sum_eq_single (Fin.last l₂) (fun j _ hj => by simp [hj]) (by simp),
          Pi.single_eq_same, Pi.single_eq_same, e₁', e₂', ← hc₁', ← hc₂', hz, hc₁', hc₂']
        push_cast
        field_simp
        linear_combination
          (-((a : ℚ) * b * n + b * e₁ + a * e₂) * b * e₁) * hδ₁' +
          (-((a : ℚ) * b * n + b * e₁ + a * e₂) * a * e₂) * hδ₂'
      have hsq₁ : c₁ ^ 2 = 1 := by
        rcases hδ₁ with h | h <;> rcases he₁ with h' | h' <;> simp [hc₁', h, h']
      have hsq₂ : c₂ ^ 2 = 1 := by
        rcases hδ₂ with h | h <;> rcases he₂ with h' | h' <;> simp [hc₂', h, h']
      rw [Graph.knotExponent, hq, hval, hsq₁, hsq₂, hCc, hz]
      push_cast
      field_simp
      ring
    · rw [Graph.knotWeight, Fin.prod_univ_add, Fin.prod_univ_add, Fin.prod_univ_one,
        Finset.prod_eq_single (Fin.last l₁), Finset.prod_eq_single (Fin.last l₂)]
      · simp only [hdeg, hlab, Fin.addCases_left, Fin.addCases_right, Fin.append_left,
          Fin.append_right, Pi.single_eq_same, if_true, vertexCoeff_three hn, vertexCoeff_one]
        rcases hδ₁ with h | h <;> rcases hδ₂ with h' | h' <;> rcases he₁ with h'' | h'' <;>
          rcases he₂ with h''' | h''' <;> rw [h, h', h'', h'''] <;> norm_num <;>
            split_ifs <;> norm_num
      all_goals first
        | (intro j _ hj; simp [hdeg, hlab, hj, vertexCoeff_two])
        | simp
  · have hne : ∀ i, vertexCoeff (Γ.knotDegree v i) (l i) ≠ 0 := fun i h =>
      hw (Finset.prod_eq_zero (Finset.mem_univ i) h)
    have hend : ∀ {δ x : ℤ}, (δ = 1 ∨ δ = -1) → vertexCoeff 1 x ≠ 0 →
        δ * x = 1 ∨ δ * x = -1 := by
      intro δ x hδ hx
      rw [vertexCoeff_one] at hx
      by_cases h1 : x = 1
      · rcases hδ with h | h <;> rw [h, h1] <;> decide
      · by_cases h2 : x = -1
        · rcases hδ with h | h <;> rw [h, h2] <;> decide
        · simp [h1, h2] at hx
    set i₁ : Fin (1 + (l₁ + 1) + (l₂ + 1)) :=
      Fin.castAdd (l₂ + 1) (Fin.natAdd 1 (Fin.last l₁)) with hi₁
    set i₂ : Fin (1 + (l₁ + 1) + (l₂ + 1)) := Fin.natAdd (1 + (l₁ + 1)) (Fin.last l₂) with hi₂
    refine ⟨l v, δ₁ * l i₁, δ₂ * l i₂, ?_, hend hδ₁ ?_, hend hδ₂ ?_, funext fun i => ?_⟩
    · have := hl v
      rw [hdeg, hv, ho, Fin.addCases_left, Fin.addCases_left] at this
      rw [Int.odd_iff]
      exact this
    · have := hne i₁
      rwa [hdeg, hi₁, Fin.addCases_left, Fin.addCases_right, if_pos rfl] at this
    · have := hne i₂
      rwa [hdeg, hi₂, Fin.addCases_right, if_pos rfl] at this
    · have hsq₁ : δ₁ * δ₁ = 1 := by rcases hδ₁ with h | h <;> rw [h] <;> decide
      have hsq₂ : δ₂ * δ₂ = 1 := by rcases hδ₂ with h | h <;> rw [h] <;> decide
      refine Fin.addCases (fun i => ?_) (fun j => ?_) i
      · refine Fin.addCases (fun i => ?_) (fun j => ?_) i
        · simp [hlab, hv, ho, Fin.fin_one_eq_zero i]
        · simp only [hlab, Fin.append_left, Fin.append_right, Pi.single_apply]
          split_ifs with hj
          · rw [hj, ← mul_assoc, hsq₁, one_mul]
          · have := hne (Fin.castAdd (l₂ + 1) (Fin.natAdd 1 j))
            rw [hdeg, Fin.addCases_left, Fin.addCases_right, if_neg hj, vertexCoeff_two] at this
            by_contra hcon
            exact this (if_neg fun h => hcon h.symm)
      · simp only [hlab, Fin.append_right, Pi.single_apply]
        split_ifs with hj
        · rw [hj, ← mul_assoc, hsq₂, one_mul]
        · have := hne (Fin.natAdd (1 + (l₁ + 1)) j)
          rw [hdeg, Fin.addCases_right, if_neg hj, vertexCoeff_two] at this
          by_contra hcon
          exact this (if_neg fun h => hcon h.symm)

/-- **The series of the centre of the graph of `T(a, b)`.**  For a sign and a shift its value at
`x^{m/2}`, `m > 0`, is `∓ ½ q^{(m² + a² b² - a² - b²) / (4 a b)}` at `m ≡ a b ± b ± a` modulo
`2 a b`, with the product of the two signs, and `0` at the other `m`. -/
theorem exists_torus_plumbingSeries (ha : 2 ≤ a) (hb : 2 ≤ b) (hab : Int.gcd (a : ℤ) (b : ℤ) = 1)
    (hlegs : IsTorusKnotLegs a b k₁ k₂) (hneg : (twoLegStar k₁ k₂).IsNegativeDefinite)
    (hdet : IsUnit (twoLegStar k₁ k₂).linkingMatrix.det) :
    ∃ (σ d₀ : ℚ) (φ : ℤ → HahnSeries ℚ ℚ), (σ = 1 ∨ σ = -1) ∧
      (∀ k e, (φ k).coeff e = σ * ∑ᶠ l ∈ {l : Fin (1 + (l₁ + 1) + (l₂ + 1)) → ℤ |
        (twoLegStar k₁ k₂).IsKnotLabel
            (Fin.castAdd (l₂ + 1) (Fin.castAdd (l₁ + 1) (0 : Fin 1))) l ∧
          (twoLegStar k₁ k₂).knotPower
            (Fin.castAdd (l₂ + 1) (Fin.castAdd (l₁ + 1) (0 : Fin 1))) l = k ∧
          (twoLegStar k₁ k₂).knotExponent l + d₀ = e},
        (twoLegStar k₁ k₂).knotWeight
          (Fin.castAdd (l₂ + 1) (Fin.castAdd (l₁ + 1) (0 : Fin 1))) l) ∧
      ∀ m : ℤ, Odd m → 0 < m →
        (∀ e₁ e₂ : ℤ, (e₁ = 1 ∨ e₁ = -1) → (e₂ = 1 ∨ e₂ = -1) →
          2 * (a : ℤ) * b ∣ m - (a * b + b * e₁ + a * e₂) →
          φ m = HahnSeries.single ((((m : ℚ) ^ 2 + (a : ℚ) ^ 2 * (b : ℚ) ^ 2 - (a : ℚ) ^ 2 -
            (b : ℚ) ^ 2)) / (4 * (a * b))) (-((e₁ : ℚ) * e₂) / 2)) ∧
        ((∀ e₁ e₂ : ℤ, (e₁ = 1 ∨ e₁ = -1) → (e₂ = 1 ∨ e₂ = -1) →
          ¬ 2 * (a : ℤ) * b ∣ m - (a * b + b * e₁ + a * e₂)) → φ m = 0) := by
  obtain ⟨δ, C, lab, hδ, hsol, hall⟩ := exists_star_solution ha hb hlegs hneg hdet
  set Γ := twoLegStar k₁ k₂
  set v : Fin (1 + (l₁ + 1) + (l₂ + 1)) :=
    Fin.castAdd (l₂ + 1) (Fin.castAdd (l₁ + 1) (0 : Fin 1))
  set d₀ : ℚ := ((a : ℚ) ^ 2 * (b : ℚ) ^ 2 - (a : ℚ) ^ 2 - (b : ℚ) ^ 2) / (4 * (a * b)) - C
    with hd₀
  obtain ⟨φ, hφ⟩ := Graph.exists_plumbingSeries Γ v hneg hdet (-(δ : ℚ)) d₀
  have hcop : Nat.Coprime a b := by simpa [Int.gcd_natCast_natCast] using hab
  have haZ : (2 : ℤ) ≤ a := by exact_mod_cast ha
  have hbZ : (2 : ℤ) ≤ b := by exact_mod_cast hb
  have hpos : (0 : ℤ) < a * b - a - b + 1 := by nlinarith
  -- one label for each power
  have huniq : ∀ n e₁ e₂ n' e₁' e₂' : ℤ, Odd n → (e₁ = 1 ∨ e₁ = -1) → (e₂ = 1 ∨ e₂ = -1) →
      Odd n' → (e₁' = 1 ∨ e₁' = -1) → (e₂' = 1 ∨ e₂' = -1) →
      (a : ℤ) * b * n + b * e₁ + a * e₂ = a * b * n' + b * e₁' + a * e₂' →
      n = n' ∧ e₁ = e₁' ∧ e₂ = e₂' := by
    intro n e₁ e₂ n' e₁' e₂' hn he₁ he₂ hn' he₁' he₂' h
    have hcopZ : IsCoprime (a : ℤ) b := by
      rw [Int.isCoprime_iff_gcd_eq_one]; exact hab
    have h1 : (a : ℤ) ∣ e₁ - e₁' := hcopZ.dvd_of_dvd_mul_left
      ⟨b * (n' - n) + (e₂' - e₂), by linear_combination h⟩
    have h2 : (b : ℤ) ∣ e₂ - e₂' := hcopZ.symm.dvd_of_dvd_mul_left
      ⟨a * (n' - n) + (e₁' - e₁), by linear_combination h⟩
    by_cases hE₁ : e₁ = e₁' <;> by_cases hE₂ : e₂ = e₂'
    · subst hE₁ hE₂
      exact ⟨mul_left_cancel₀ (a := (a : ℤ) * b) (by positivity) (by linarith), rfl, rfl⟩
    all_goals exfalso
    · subst hE₁
      have hb2 : (b : ℤ) ∣ 2 := by
        rcases he₂ with h' | h' <;> rcases he₂' with h'' | h'' <;> simp [h', h''] at hE₂ h2 <;>
          exact h2
      have hb' : (b : ℤ) = 2 := le_antisymm (Int.le_of_dvd two_pos hb2) hbZ
      obtain ⟨i, hi⟩ := hn.sub_odd hn'
      have : (2 : ℤ) * (2 * i) + (e₂ - e₂') = 0 := by
        have ha0 : (a : ℤ) ≠ 0 := by positivity
        refine mul_left_cancel₀ ha0 ?_
        rw [hb'] at h
        linear_combination h - (2 * (a : ℤ)) * hi
      rcases he₂ with h' | h' <;> rcases he₂' with h'' | h'' <;> omega
    · subst hE₂
      have ha2 : (a : ℤ) ∣ 2 := by
        rcases he₁ with h' | h' <;> rcases he₁' with h'' | h'' <;> simp [h', h''] at hE₁ h1 <;>
          exact h1
      have ha' : (a : ℤ) = 2 := le_antisymm (Int.le_of_dvd two_pos ha2) haZ
      obtain ⟨i, hi⟩ := hn.sub_odd hn'
      have : (2 : ℤ) * (2 * i) + (e₁ - e₁') = 0 := by
        have hb0 : (b : ℤ) ≠ 0 := by positivity
        refine mul_left_cancel₀ hb0 ?_
        rw [ha'] at h
        linear_combination h - (2 * (b : ℤ)) * hi
      rcases he₁ with h' | h' <;> rcases he₁' with h'' | h'' <;> omega
    · have ha2 : (a : ℤ) ∣ 2 := by
        rcases he₁ with h' | h' <;> rcases he₁' with h'' | h'' <;> simp [h', h''] at hE₁ h1 <;>
          exact h1
      have hb2 : (b : ℤ) ∣ 2 := by
        rcases he₂ with h' | h' <;> rcases he₂' with h'' | h'' <;> simp [h', h''] at hE₂ h2 <;>
          exact h2
      have ha' : a = 2 := by have := Int.le_of_dvd two_pos ha2; omega
      have hb' : b = 2 := by have := Int.le_of_dvd two_pos hb2; omega
      rw [ha', hb'] at hcop
      exact absurd hcop (by decide)
  refine ⟨-(δ : ℚ), d₀, φ, ?_, hφ, fun m hm hm0 => ⟨?_, ?_⟩⟩
  · rcases hδ with h | h <;> simp [h]
  · intro e₁ e₂ he₁ he₂ ⟨N, hN⟩
    set n : ℤ := -(2 * N + 1) with hn
    have hnodd : Odd n := ⟨-(N + 1), by rw [hn]; ring⟩
    have hn0 : ¬ 0 < n := by
      intro h
      have hb1 : -(a : ℤ) - b ≤ b * e₁ + a * e₂ := by
        rcases he₁ with h' | h' <;> rcases he₂ with h'' | h'' <;> rw [h', h''] <;> linarith
      have hb2 : b * e₁ + a * e₂ ≤ (a : ℤ) + b := by
        rcases he₁ with h' | h' <;> rcases he₂ with h'' | h'' <;> rw [h', h''] <;> linarith
      nlinarith [mul_nonneg (show (0 : ℤ) ≤ a * b by positivity) (sub_nonneg.2
        (Int.add_one_le_iff.2 h))]
    obtain ⟨hl, hμ, hQ, hW⟩ := hsol n (-e₁) (-e₂) hnodd (by omega) (by omega)
    have hμm : Γ.knotPower v (lab n (-e₁) (-e₂)) = m := by
      rw [hμ, hn]; linarith
    ext e
    rw [hφ, HahnSeries.coeff_single]
    have hexp : Γ.knotExponent (lab n (-e₁) (-e₂)) + d₀ = ((m : ℚ) ^ 2 + (a : ℚ) ^ 2 *
        (b : ℚ) ^ 2 - (a : ℚ) ^ 2 - (b : ℚ) ^ 2) / (4 * (a * b)) := by
      rw [hQ, hd₀]
      have : ((a * b * n + b * -e₁ + a * -e₂ : ℤ) : ℚ) = -(m : ℚ) := by
        rw [← Int.cast_neg, ← hμm, hμ, neg_neg]
      rw [this]
      ring
    by_cases he : e = ((m : ℚ) ^ 2 + (a : ℚ) ^ 2 * (b : ℚ) ^ 2 - (a : ℚ) ^ 2 - (b : ℚ) ^ 2) /
        (4 * (a * b))
    · rw [if_pos he, finsum_mem_inter_support_eq _ _ {lab n (-e₁) (-e₂)} ?_, finsum_mem_singleton,
        hW, if_neg hn0]
      · have h2 : (δ : ℚ) * δ = 1 := by rcases hδ with h | h <;> simp [h]
        push_cast
        linear_combination (-((e₁ : ℚ) * e₂) / 2) * h2
      · ext l
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_singleton_iff,
          Function.mem_support]
        refine ⟨fun ⟨⟨hl', hμ', _⟩, hw⟩ => ⟨?_, hw⟩,
          fun ⟨hl', hw⟩ => ⟨(by rw [hl']; exact ⟨hl, hμm, hexp.trans he.symm⟩), hw⟩⟩
        obtain ⟨n', f₁, f₂, hn', hf₁, hf₂, rfl⟩ := hall l hl' hw
        obtain ⟨-, hμ'', -, -⟩ := hsol n' f₁ f₂ hn' hf₁ hf₂
        obtain ⟨h1, h2, h3⟩ := huniq n' f₁ f₂ n (-e₁) (-e₂) hn' hf₁ hf₂ hnodd (by omega) (by omega)
          (by linarith [hμ.symm.trans hμm, hμ''.symm.trans hμ'])
        rw [h1, h2, h3]
    · rw [if_neg he, finsum_mem_eq_zero_of_forall_eq_zero, mul_zero]
      rintro l ⟨hl', hμ', he'⟩
      by_contra hw
      obtain ⟨n', f₁, f₂, hn', hf₁, hf₂, rfl⟩ := hall l hl' hw
      obtain ⟨-, hμ'', -, -⟩ := hsol n' f₁ f₂ hn' hf₁ hf₂
      obtain ⟨h1, h2, h3⟩ := huniq n' f₁ f₂ n (-e₁) (-e₂) hn' hf₁ hf₂ hnodd (by omega) (by omega)
        (by linarith [hμ.symm.trans hμm, hμ''.symm.trans hμ'])
      rw [h1, h2, h3] at he'
      exact he (he'.symm.trans hexp)
  · intro hno
    ext e
    rw [hφ, HahnSeries.coeff_zero, finsum_mem_eq_zero_of_forall_eq_zero, mul_zero]
    rintro l ⟨hl', hμ', -⟩
    by_contra hw
    obtain ⟨n', f₁, f₂, hn', hf₁, hf₂, rfl⟩ := hall l hl' hw
    obtain ⟨-, hμ'', -, -⟩ := hsol n' f₁ f₂ hn' hf₁ hf₂
    obtain ⟨i, hi⟩ := hn'
    exact hno (-f₁) (-f₂) (by omega) (by omega) ⟨-(i + 1), by
      have := hμ''.symm.trans hμ'
      rw [hi] at this
      linear_combination -this⟩

end Plumbing
