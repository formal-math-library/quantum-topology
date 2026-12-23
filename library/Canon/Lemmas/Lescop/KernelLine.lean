/-
The surgery sum of a matrix that kills the vector of ones, read on the diagonal.
-/
import Canon.Lemmas.Inertia.Gram
import Canon.Lemmas.Knot.LinkingInertia
import Canon.Lemmas.Lescop.KernelValue
import Canon.Lemmas.Lescop.LineExpansion

/-!
# The surgery sum when the vector of ones is in the kernel

Let the linking matrix of a link, with one component as `none`, kill the vector of ones.  Then it
is congruent to the block of the other components with a zero, and the potential function read on
the diagonal `t ↦ (t, …, t)` determines Lescop's sum: by `Γ` when the block is regular, and by the
coefficient two above the order of a regular block otherwise.

## Main results

* `Lescop.negInertia_consMatrix_of_mulVec_one`, `Lescop.det_ne_zero_of_card_le_rank_consMatrix`:
  the block.
* `Lescop.PotentialFamily.formulaSum_eq_gamma`: a regular block.
* `Lescop.PotentialFamily.det_eq_zero_and_formulaSum_eq`,
  `Lescop.PotentialFamily.formulaSum_eq_mul_augmentation`: a singular block.
-/

noncomputable section

namespace Lescop

open AddMonoidAlgebra Finset MvPolynomial
open scoped Matrix

/-! ### The block -/

section Block

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {e : Matrix ι ι ℤ} {v : ι → ℤ} {a : ℤ}

/-- The matrix with the vector of ones in its kernel is congruent to the block and a zero. -/
theorem negInertia_consMatrix_of_mulVec_one (he : e.IsSymm) (hrow : ∀ i, ∑ j, e i j = -v i)
    (hlast : a + ∑ i, v i = 0) :
    ((consMatrix e v a).map (Int.cast : ℤ → ℝ)).negInertia =
      (e.map (Int.cast : ℤ → ℝ)).negInertia := by
  let σ : ι ⊕ Unit ≃ Option ι := (Equiv.optionEquivSumPUnit ι).symm
  let A : Matrix ι Unit ℝ := Matrix.of fun _ _ => -1
  let P : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ := Matrix.fromBlocks 1 A 0 1
  let D : Matrix (ι ⊕ Unit) (ι ⊕ Unit) ℝ :=
    Matrix.fromBlocks (e.map (Int.cast : ℤ → ℝ)) 0 0 (Matrix.diagonal fun _ => (0 : ℝ))
  have hP : IsUnit P.det := by simp [P]
  have hD : D.IsHermitian :=
    Matrix.IsHermitian.fromBlocks he.isHermitian_map_intCast (by simp)
      (Matrix.isHermitian_diagonal _)
  have hrow' : ∀ i, ∑ j, (e i j : ℝ) = -(v i : ℝ) := fun i => by exact_mod_cast hrow i
  have hcol : ∀ i, ∑ j, (e j i : ℝ) = -(v i : ℝ) := fun i =>
    (Finset.sum_congr rfl fun j _ => by rw [he.apply i j]).trans (hrow' i)
  have hlast' : (a : ℝ) = -∑ i, (v i : ℝ) := by
    rw [eq_neg_iff_add_eq_zero]
    exact_mod_cast hlast
  have hE : ((consMatrix e v a).map (Int.cast : ℤ → ℝ)).submatrix σ σ = P.transpose * D * P := by
    rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    ext (i | _) (j | _) <;>
      simp [σ, A, consMatrix, Matrix.mul_apply, hrow', hcol, hlast']
  rw [← Matrix.negInertia_submatrix_equiv σ ((consMatrix e v a).map (Int.cast : ℤ → ℝ)), hE,
    hD.negInertia_congr P hP, Matrix.negInertia_fromBlocks_zero, Matrix.negInertia_diagonal]
  simp

/-- The block is regular when the matrix has the largest possible rank. -/
theorem det_ne_zero_of_card_le_rank_consMatrix (he : e.IsSymm) (hrow : ∀ i, ∑ j, e i j = -v i)
    (hlast : a + ∑ i, v i = 0)
    (h : Fintype.card ι ≤ ((consMatrix e v a).map (Int.cast : ℤ → ℝ)).rank) : e.det ≠ 0 := by
  intro h0
  obtain ⟨x, hx0, hx⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  set E := consMatrix e v a
  let y : Option ι → ℤ := fun o => o.elim 0 x
  have hone : E *ᵥ 1 = 0 := by
    funext o
    rcases o with _ | i
    · simpa [E, consMatrix, Matrix.mulVec, dotProduct, Fintype.sum_option] using hlast
    · simp [E, consMatrix, Matrix.mulVec, dotProduct, Fintype.sum_option, hrow i]
  have hy : E *ᵥ y = 0 := by
    funext o
    rcases o with _ | i
    · have hs : ∑ i, (e *ᵥ x) i = -∑ j, v j * x j := by
        simp only [Matrix.mulVec, dotProduct]
        rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.sum_mul, ← neg_mul, ← hrow j]
        simp only [he.apply j]
      rw [hx] at hs
      simp only [Pi.zero_apply, Finset.sum_const_zero] at hs
      simp [E, y, consMatrix, Matrix.mulVec, dotProduct, Fintype.sum_option]
      linarith
    · have := congrFun hx i
      simp only [Matrix.mulVec, dotProduct] at this
      simp [E, y, consMatrix, Matrix.mulVec, dotProduct, Fintype.sum_option, this]
  set E' := E.map (Int.cast : ℤ → ℝ)
  let Y : Option ι → ℝ := fun o => (y o : ℝ)
  have hcast : ∀ z : Option ι → ℤ, E *ᵥ z = 0 → E' *ᵥ (fun o => (z o : ℝ)) = 0 := fun z hz => by
    funext o
    have := congrArg (Int.cast : ℤ → ℝ) (congrFun hz o)
    simpa [E', Matrix.mulVec, dotProduct] using this
  have hli : LinearIndependent ℝ ![(1 : Option ι → ℝ), Y] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have hs : s = 0 := by simpa [Y, y] using congrFun hst none
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hx0
    have ht := congrFun hst (some i)
    simp [hs, Y, y] at ht
    exact ⟨hs, ht.resolve_right hi⟩
  have hker : (Submodule.span ℝ (Set.range ![(1 : Option ι → ℝ), Y])) ≤
      LinearMap.ker E'.mulVecLin := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have h1 : E' *ᵥ (1 : Option ι → ℝ) = 0 := by simpa [Pi.one_def] using hcast 1 hone
    fin_cases i
    · simpa using h1
    · simpa [Y] using hcast y hy
  have h2 := Submodule.finrank_mono hker
  rw [finrank_span_eq_card hli, Fintype.card_fin] at h2
  have hsum := LinearMap.finrank_range_add_finrank_ker E'.mulVecLin
  rw [Module.finrank_pi, Fintype.card_option] at hsum
  rw [Matrix.rank] at h
  omega

end Block

/-! ### The diagonal -/

/-- A component of a sum in one variable is its value at one times the power of the variable. -/
theorem component_eq_C_mul_X_pow (d : ℕ) (p : AddMonoidAlgebra ℤ (Fin 1 → ℚ)) :
    component d p = C (eval 1 (component d p)) * X 0 ^ d := by
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => simp [component_zero_right]
  | add p q hp hq => rw [component_add, map_add, map_add, add_mul, ← hp, ← hq]
  | single w c =>
    rw [component_single, linForm_eq_C_mul_X (j := 0) fun i hi => absurd (Subsingleton.elim i 0) hi]
    simp [mul_pow, map_mul, map_pow]
    ring

/-- Dividing by the bracket of one: the components below. -/
theorem eval_component_eq_of_bracket_mul {P : AddMonoidAlgebra ℤ (Fin 1 → ℚ)} {d : ℕ}
    (h : ∀ j ≤ d, eval 1 (component j (bracket (fun _ => 1) * P)) = 0) :
    eval 1 (component d P) = eval 1 (component (d + 1) (bracket (fun _ => 1) * P)) ∧
      ∀ j < d, eval 1 (component j P) = 0 := by
  induction d with
  | zero =>
    refine ⟨?_, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
    rw [component_succ_bracket_mul _ _ fun j hj => absurd hj (Nat.not_lt_zero j)]
    simp [linForm]
  | succ d ih =>
    obtain ⟨h1, h2⟩ := ih fun j hj => h j (hj.trans (Nat.le_succ d))
    have hd : eval 1 (component d P) = 0 := h1.trans (h (d + 1) le_rfl)
    have hlow : ∀ j < d + 1, eval 1 (component j P) = 0 := fun j hj =>
      (Nat.lt_succ_iff_lt_or_eq.1 hj).elim (h2 j) fun e => e ▸ hd
    refine ⟨?_, hlow⟩
    rw [component_succ_bracket_mul _ _ fun j hj => by
      rw [component_eq_C_mul_X_pow, hlow j hj]; simp]
    simp [linForm]

namespace PotentialFamily

variable {k : ℕ} {e : Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ} {v : Fin (k + 1) → ℤ} {a : ℤ}
  (F : PotentialFamily (consMatrix e v a)) (he : e.IsSymm) (hrow : ∀ i, ∑ j, e i j = -v i)
  (hlast : a + ∑ i, v i = 0)

include he hrow hlast in
/-- The two components that matter at the vector of ones. -/
theorem eval_components_one :
    eval (fun _ => 1) (component k (F.poly univ)) = (-1) ^ (k + 1) * (e.det : ℚ) ∧
      eval (fun _ => 1) (component (k + 1) (F.poly univ)) = 0 ∧
      eval (fun _ => 1) (component (k + 2) (F.poly univ)) = (-1) ^ (k + 1) *
        (formulaSum (consMatrix e v a) F.zeta + (e.det : ℚ) * ((k : ℚ) + 2) / 24) := by
  have hu : (fun o : Option (Fin (k + 1)) => o.elim (1 : ℚ) fun _ => 1) = fun _ => 1 := by
    funext o
    cases o <;> rfl
  have hα : ∀ i, ∑ j, (e i j : ℚ) * (fun _ : Fin (k + 1) => (1 : ℚ)) j = -(v i : ℚ) := fun i => by
    simp only [mul_one]
    exact_mod_cast hrow i
  have hr : (0 : ℚ) = a + ∑ i, (v i : ℚ) * (fun _ : Fin (k + 1) => (1 : ℚ)) i := by
    simp only [mul_one]
    exact_mod_cast hlast.symm
  have hcard : (univ : Finset (Option (Fin (k + 1)))).card = k + 2 := by simp
  have hlow := F.eval_component_consMatrix he _ hα
  have htop := F.eval_qPoly_consMatrix he _ hα hr
  have hmid := F.component_card_sub_one_eq_zero (J := univ) (by omega)
  rw [hcard, show k + 2 - 1 = k + 1 from rfl] at hmid
  rw [Fintype.card_fin, hu, show k + 1 - 1 = k from rfl] at hlow
  rw [qPoly, hcard, if_neg (by omega), Fintype.card_fin, hu] at htop
  refine ⟨by rw [hlow, Finset.prod_const_one, mul_one], by rw [hmid, map_zero], ?_⟩
  rw [htop]
  simp only [Finset.prod_const_one, one_pow, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  push_cast
  ring

include he hrow hlast in
/-- **A regular block.**  When the potential function on the diagonal is `c exp (s) Δ` times the
brackets of all components but two, the sum is `det e (Γ(Δ) / 2 - 1 / 12)`. -/
theorem formulaSum_eq_gamma (hD : e.det ≠ 0) {S : Fin 1 → ℚ} {c : ℤ}
    {Δ : AddMonoidAlgebra ℤ ℤ}
    (h : mapDomain (lineExponent fun _ => (1 : ℚ)) (F.poly univ) * bracket (fun _ => 1) =
      single S c * mapDomain (fun t : ℤ => (t : ℚ) • fun _ => (1 : ℚ)) Δ *
        bracket (fun _ => 1) ^ (k + 1)) :
    formulaSum (consMatrix e v a) F.zeta =
        (e.det : ℚ) * (Casson.IsWalkerInvariant.gamma Δ / 2 - 1 / 12) ∧
      (-1) ^ (k + 1) * (e.det : ℚ) = c * Δ.coeff.sum fun _ x => (x : ℚ) := by
  obtain ⟨h0, h1, h2⟩ := F.eval_components_one he hrow hlast
  have hprod : ∏ _j : Fin (k + 1), bracket (fun _ : Fin 1 => (1 : ℚ)) =
      bracket (fun _ => 1) ^ (k + 1) := by simp
  rw [← hprod] at h
  have hD' : (e.det : ℚ) ≠ 0 := Int.cast_ne_zero.2 hD
  constructor
  · have hg := gamma_eq_of_line (m := k) (fun _ => (1 : ℚ)) one_ne_zero
      (a := fun _ => (1 : ℚ)) (by rwa [one_smul]) (by rw [h0]; simp [hD']) h1
    rw [h0, h2] at hg
    rw [hg]
    simp
    field_simp
    ring
  · have hlow : ∀ j < k, component j (mapDomain (lineExponent fun _ => (1 : ℚ)) (F.poly univ)) =
        0 := fun j hj => by
      rw [component_eq_C_mul_X_pow, eval_component_lineExponent,
        F.component_poly_eq_zero (J := univ) (by simp; omega)]
      simp
    have h3 := congrArg (fun p => eval 1 (component (k + 1) p)) h
    simp only at h3
    rw [mul_comm, component_succ_bracket_mul _ _ hlow, map_mul, eval_component_lineExponent,
      h0, mul_comm (single S c * _), (component_prod_bracket_mul _ _).2.1, map_mul, map_prod,
      eval_component_single_mul_mapDomain 1 (by simp) S c Δ 0] at h3
    simpa [linForm, Finsupp.mul_sum] using h3

include he hrow hlast in
/-- **A singular block.**  When the product of the potential function on the diagonal and the
bracket of one vanishes below the degree of all components and one, the block is singular and the
sum is, up to the sign `(-1)^(k+1)`, the next coefficient. -/
theorem det_eq_zero_and_formulaSum_eq
    (h : ∀ j < k + 3, eval 1 (component j
      (mapDomain (lineExponent fun _ => (1 : ℚ)) (F.poly univ) * bracket (fun _ => 1))) = 0) :
    e.det = 0 ∧ formulaSum (consMatrix e v a) F.zeta = (-1) ^ (k + 1) * eval 1 (component (k + 3)
      (mapDomain (lineExponent fun _ => (1 : ℚ)) (F.poly univ) * bracket (fun _ => 1))) := by
  obtain ⟨h0, -, h2⟩ := F.eval_components_one he hrow hlast
  simp only [mul_comm (mapDomain (lineExponent fun _ => (1 : ℚ)) (F.poly univ))] at h ⊢
  obtain ⟨ha, hb⟩ := eval_component_eq_of_bracket_mul (d := k + 2)
    fun j hj => h j (Nat.lt_succ_of_le hj)
  have hk := hb k (by omega)
  rw [eval_component_lineExponent] at hk ha
  rw [h0] at hk
  have hdet : (e.det : ℚ) = 0 := (mul_eq_zero.1 hk).resolve_left (by simp)
  refine ⟨Int.cast_eq_zero.1 hdet, ?_⟩
  rw [h2, hdet] at ha
  rw [← ha, ← mul_assoc, ← mul_pow]
  simp

include he hrow hlast in
/-- **The sum as a value of `Δ`.**  When the potential function on the diagonal is `c exp (s) Δ`
times the brackets of all components, the sum is `± c Δ(1)`. -/
theorem formulaSum_eq_mul_augmentation {S : Fin 1 → ℚ} {c : ℤ} {Δ : AddMonoidAlgebra ℤ ℤ}
    (h : mapDomain (lineExponent fun _ => (1 : ℚ)) (F.poly univ) * bracket (fun _ => 1) =
      single S c * mapDomain (fun t : ℤ => (t : ℚ) • fun _ => (1 : ℚ)) Δ *
        bracket (fun _ => 1) ^ (k + 3)) :
    formulaSum (consMatrix e v a) F.zeta =
      (-1) ^ (k + 1) * (c * Δ.coeff.sum fun _ x => (x : ℚ)) := by
  set q := single S c * mapDomain (fun t : ℤ => (t : ℚ) • fun _ : Fin 1 => (1 : ℚ)) Δ
  obtain ⟨hz, hn, -⟩ := component_prod_bracket_mul (fun (_ : Fin (k + 3)) (_ : Fin 1) => (1 : ℚ)) q
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hz hn
  rw [mul_comm q] at h
  rw [(F.det_eq_zero_and_formulaSum_eq he hrow hlast fun j hj => by
    rw [h, hz j hj, map_zero]).2, h, hn, map_mul,
    eval_component_single_mul_mapDomain 1 (by simp) S c Δ 0]
  simp [linForm, Finsupp.mul_sum]

end PotentialFamily

end Lescop

end
