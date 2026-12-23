import Canon.Lemmas.KTheory.IdemOperations

/-!
# The graded trace of a matrix representation on the Grothendieck group

Let `ρ : A → Mat_κ(K)` be a ring homomorphism from a graded ring to the matrices over a
commutative ring, and let `w : κ → ℤ` be weights such that the entry `ρ(a) r s` vanishes for
every `a` of degree `m ≠ w r - w s`: a graded representation on `K^κ`, the basis vector `r`
having degree `w r`. The graded trace `KTheory.GradedK0.repTrace` sends the class of the module
cut out by a homogeneous idempotent matrix `p` with shifts `d` to the Laurent polynomial
`∑ᵢ ∑ᵣ ρ(p i i) r r T ^ (d i - w r)`. It turns the shift by `a` into multiplication by `T ^ a`,
and shows that classes over a noncommutative graded ring, such as a nilHecke ring, do not
vanish. For `κ` a point it is `KTheory.GradedK0.gradedTrace`.
-/

universe u w

namespace Matrix

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {K : Type*} [CommRing K] {α : Type*}

/-- A product of matrices `f g` whose entries `f g r s` vanish unless `deg g = w r - w s` has
the same property for the sum of the degrees. -/
theorem list_prod_apply_eq_zero (f : α → Matrix κ κ K) (deg : α → ℤ) (w : κ → ℤ)
    (hf : ∀ g r s, deg g ≠ w r - w s → f g r s = 0) (l : List α) (r s : κ)
    (h : (l.map deg).sum ≠ w r - w s) : (l.map f).prod r s = 0 := by
  induction l generalizing r with
  | nil =>
    rw [List.map_nil, List.prod_nil, Matrix.one_apply, if_neg]
    rintro rfl
    exact h (by simp)
  | cons g l ih =>
    rw [List.map_cons, List.prod_cons, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun t _ => ?_
    by_cases hg : deg g = w r - w t
    · rw [ih t (fun h' => h (by rw [List.map_cons, List.sum_cons, hg, h']; ring)), mul_zero]
    · rw [hf g r t hg, zero_mul]

end Matrix

namespace KTheory

namespace GradedK0

open IdemModule

variable {A : Type u} [Ring A] {σ : Type w} [SetLike σ A] [AddSubgroupClass σ A]
  {𝒜 : ℤ → σ} [GradedRing 𝒜] {ι : Type} [Fintype ι]
variable {K : Type*} [CommRing K] {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The graded trace on the Grothendieck group of a graded ring `A`, for a ring homomorphism
`ρ : A → Mat_κ(K)` and weights `w` such that `ρ(a) r s = 0` for `a` of degree `m ≠ w r - w s`:
the class of the module cut out by a homogeneous idempotent matrix `p` with shifts `d` goes to
the Laurent polynomial `∑ᵢ ∑ᵣ ρ(p i i) r r T ^ (d i - w r)`. -/
noncomputable def repTrace (ρ : A →+* Matrix κ κ K) (w : κ → ℤ)
    (hρ : ∀ (m : ℤ) (a : A), a ∈ 𝒜 m → ∀ r s, m ≠ w r - w s → ρ a r s = 0) :
    GradedK0 𝒜 →+ LaurentPolynomial K :=
  liftIdem
    (fun ι _ P => ∑ i, ∑ r, LaurentPolynomial.C (ρ (P.matrix i i) r r) *
      LaurentPolynomial.T (P.shift i - w r))
    (by
      rintro ι ι' _ _ P P' ⟨u, v, hu, hv, huv, hvu⟩
      have h1 : ∀ i r, ρ (P.matrix i i) r r = ∑ j, ∑ s, ρ (u i j) r s * ρ (v j i) s r := by
        intro i r
        rw [← huv, Matrix.mul_apply, map_sum, Matrix.sum_apply]
        exact Finset.sum_congr rfl fun j _ => by rw [map_mul, Matrix.mul_apply]
      have h2 : ∀ j s, ρ (P'.matrix j j) s s = ∑ i, ∑ r, ρ (v j i) s r * ρ (u i j) r s := by
        intro j s
        rw [← hvu, Matrix.mul_apply, map_sum, Matrix.sum_apply]
        exact Finset.sum_congr rfl fun i _ => by rw [map_mul, Matrix.mul_apply]
      simp only [h1, h2, map_sum, Finset.sum_mul]
      rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm,
        Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm,
        Finset.sum_congr rfl fun j _ => Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun s _ =>
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun r _ => ?_
      by_cases h : P.shift i - P'.shift j = w r - w s
      · rw [show P.shift i - w r = P'.shift j - w s by linarith, mul_comm (ρ (u i j) r s)]
      · rw [hρ _ _ (hu i j) r s h, zero_mul, mul_zero, map_zero, zero_mul, zero_mul])
    (by
      intro ι ι' _ _ P P'
      rw [Fintype.sum_sum_type]
      rfl)

/-- The graded trace of the class of the module cut out by a homogeneous idempotent matrix. -/
theorem repTrace_ofMatrix (ρ : A →+* Matrix κ κ K) (w : κ → ℤ)
    (hρ : ∀ (m : ℤ) (a : A), a ∈ 𝒜 m → ∀ r s, m ≠ w r - w s → ρ a r s = 0) (d : ι → ℤ)
    (p : Matrix ι ι A) (hp : p * p = p) (hd : IsHomog 𝒜 d d p) :
    repTrace ρ w hρ (ofMatrix d p hp hd) =
      ∑ i, ∑ r, LaurentPolynomial.C (ρ (p i i) r r) * LaurentPolynomial.T (d i - w r) :=
  liftIdem_ofIdem _ _ _ ⟨d, p, hp, hd⟩

/-- The graded trace turns the shift of the grading by `a` into multiplication by `T ^ a`. -/
theorem repTrace_T_smul (ρ : A →+* Matrix κ κ K) (w : κ → ℤ)
    (hρ : ∀ (m : ℤ) (a : A), a ∈ 𝒜 m → ∀ r s, m ≠ w r - w s → ρ a r s = 0) (a : ℤ)
    (x : GradedK0 𝒜) :
    repTrace ρ w hρ ((LaurentPolynomial.T a : LaurentPolynomial ℤ) • x) =
      LaurentPolynomial.T a * repTrace ρ w hρ x := by
  have key : (repTrace ρ w hρ).comp
      (DistribSMul.toAddMonoidHom (GradedK0 𝒜) (LaurentPolynomial.T a : LaurentPolynomial ℤ)) =
      (AddMonoidHom.mulLeft (LaurentPolynomial.T a : LaurentPolynomial K)).comp
        (repTrace ρ w hρ) := by
    refine hom_ext_ofIdem fun n P => ?_
    rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, DistribSMul.toAddMonoidHom_apply,
      T_smul_ofIdem, ofIdem_eq_ofMatrix, ofIdem_eq_ofMatrix, repTrace_ofMatrix,
      repTrace_ofMatrix, AddMonoidHom.coe_mulLeft, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    change LaurentPolynomial.C (ρ (P.matrix i i) r r) *
      LaurentPolynomial.T (P.shift i + a - w r) = _
    rw [show P.shift i + a - w r = a + (P.shift i - w r) by ring, LaurentPolynomial.T_add]
    ring
  exact DFunLike.congr_fun key x

end GradedK0

end KTheory
