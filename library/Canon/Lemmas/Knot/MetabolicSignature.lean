/-
The signature of a metabolic form over Laurent polynomials.
-/
import Canon.Knot.CassonGordonTau
import Canon.Lemmas.Knot.AveragedSignature
import Canon.Lemmas.Knot.IntersectionMatrixBasis

/-!
# The signature of a metabolic form

A hermitian matrix over `ℂ[t, t⁻¹]` with nonzero determinant and an isotropic family of half the
rank has signature zero at all but finitely many unit complex numbers.  So, when some multiple
of the difference of a twisted intersection form and the ordinary one is metabolic, the twisted
signature is the ordinary one near every unit complex number, and the Casson–Gordon signature
invariants vanish.

## Main results

* `Knot.HasZeroCassonGordonTau.eventually_roots_balanced`: metabolic forms have generic
  signature zero.
* `Knot.HasZeroCassonGordonTau.isCassonGordonSignature_zero`: if `τ(K, χ) = 0` then every
  `σ_ζ(K, χ)` is zero.
-/

open scoped Manifold ContDiff LaurentPolynomial Topology ComplexConjugate Matrix
open Filter Metric CategoryTheory AlgebraicTopology

noncomputable section

/-- A nonsingular hermitian matrix with an isotropic subspace of half the dimension has as many
positive as negative eigenvalues. -/
theorem Matrix.IsHermitian.card_roots_pos_eq_neg_of_isotropic {n : Type*} [Fintype n]
    [DecidableEq n] {B : Matrix n n ℂ} (hB : B.IsHermitian) (hdet : B.det ≠ 0) {d : ℕ}
    (hd : 2 * d = Fintype.card n) (T : (Fin d → ℂ) →ₗ[ℂ] n → ℂ) (hT : Function.Injective T)
    (hiso : ∀ u, star (T u) ⬝ᵥ B *ᵥ T u = 0) :
    (B.charpoly.roots.filter fun x : ℂ => 0 < x.re).card =
      (B.charpoly.roots.filter fun x : ℂ => x.re < 0).card := by
  classical
  have hne : ∀ i, hB.eigenvalues i ≠ 0 := fun i hi => hdet (by
    rw [hB.det_eq_prod_eigenvalues, Finset.prod_eq_zero (Finset.mem_univ i)]
    simp [hi])
  have hle : ∀ ε : ℝ, ε * ε = 1 → d + Fintype.card {i // 0 < ε * hB.eigenvalues i} ≤
      Fintype.card n := fun ε hε => by
    obtain ⟨L, hL, hpos⟩ := hB.exists_finrank_eq_card_pos ε
    have hdisj : Disjoint (LinearMap.range T) (LinearMap.range L) := by
      rw [Submodule.disjoint_def]
      rintro x ⟨u, rfl⟩ ⟨w, hw⟩
      by_contra h
      have h0 : w ≠ 0 := fun e => h (by rw [← hw, e, map_zero])
      have := hpos w h0
      rw [hw, hiso u, Complex.zero_re, mul_zero] at this
      exact lt_irrefl _ this
    have h := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range T) (LinearMap.range L)
    rw [hdisj.eq_bot, finrank_bot, add_zero, LinearMap.finrank_range_of_inj hT,
      LinearMap.finrank_range_of_inj hL, Module.finrank_fin_fun,
      Module.finrank_fintype_fun_eq_card] at h
    rw [← h, ← Module.finrank_fintype_fun_eq_card ℂ (η := n)]
    exact Submodule.finrank_le _
  have hsum : Fintype.card {i // 0 < 1 * hB.eigenvalues i} +
      Fintype.card {i // 0 < (-1) * hB.eigenvalues i} = Fintype.card n := by
    rw [← Fintype.card_sum]
    refine Fintype.card_congr ?_
    refine Equiv.trans (Equiv.sumCongr (Equiv.refl _) (Equiv.subtypeEquivRight fun i => ?_))
      (Equiv.sumCompl fun i => 0 < 1 * hB.eigenvalues i)
    simp [(hne i).le_iff_lt, not_lt]
  have h1 := hle 1 (one_mul 1)
  have h2 := hle (-1) (by norm_num)
  have e : Fintype.card {i // 0 < 1 * hB.eigenvalues i} =
      Fintype.card {i // 0 < (-1) * hB.eigenvalues i} := by omega
  simp only [hB.roots_charpoly_eq_eigenvalues, Multiset.filter_map, Multiset.card_map,
    Function.comp_def, Fintype.card_subtype, one_mul, neg_one_mul, neg_pos] at e ⊢
  exact e

namespace Knot.HasZeroCassonGordonTau

open IsTwistedIntersectionMatrix (conjugate eval_conjugate isHermitian_map_eval)
open IsCassonGordonSignature (hermitianSignature eventually_eval_exp_ne_zero IsAveragedSignature)

/-- A vector over `ℂ[t, t⁻¹]` whose square norm is zero is zero. -/
theorem eq_zero_of_sum_mul_conjugate {ι : Type*} [Fintype ι] {v : ι → ℂ[T;T⁻¹]}
    (h : ∑ i, v i * conjugate (v i) = 0) : v = 0 := by
  funext i
  by_contra hi
  obtain ⟨x, hx⟩ := (eventually_eval_exp_ne_zero hi 0).exists
  have h' := congrArg (LaurentPolynomial.eval₂ (RingHom.id ℂ)
    (Circle.toUnits (Circle.exp x))) h
  simp only [map_sum, map_mul, eval_conjugate, map_zero, Complex.mul_conj,
    ← Complex.ofReal_sum, Complex.ofReal_eq_zero] at h'
  exact hx (Complex.normSq_eq_zero.1
    ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => Complex.normSq_nonneg _).1 h' i
      (Finset.mem_univ _)))

/-- The Gram determinant of an independent family over `ℂ[t, t⁻¹]` is not zero. -/
theorem det_gram_ne_zero {ι : Type*} [Fintype ι] {d : ℕ} {v : Fin d → ι → ℂ[T;T⁻¹]}
    (hv : LinearIndependent ℂ[T;T⁻¹] v) :
    (Matrix.of fun i j => ∑ x, v i x * conjugate (v j x)).det ≠ 0 := by
  intro h
  obtain ⟨c, hc, hc0⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h
  have hsq : ∑ x, (∑ i, c i * v i x) * conjugate (∑ i, c i * v i x) = 0 := by
    calc ∑ x, (∑ i, c i * v i x) * conjugate (∑ i, c i * v i x)
        = ∑ j, (c ᵥ* Matrix.of fun i j => ∑ x, v i x * conjugate (v j x)) j * conjugate (c j) := by
          simp only [← IsTwistedIntersectionMatrix.conjugateHom_apply, map_sum, map_mul,
            Matrix.vecMul, dotProduct, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => by ring
      _ = 0 := by simp [hc0]
  refine hc (funext fun i => Fintype.linearIndependent_iff.1 hv c ?_ i)
  funext x
  simpa [Finset.sum_apply] using congrFun (eq_zero_of_sum_mul_conjugate hsq) x

/-- A metabolic hermitian form has signature zero at all unit complex numbers near a given one,
itself apart. -/
theorem eventually_roots_balanced {ι : Type} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℂ[T;T⁻¹]} (hh : ∀ i j, conjugate (B j i) = B i j) (hB : IsMetabolicForm B)
    (θ : ℝ) : ∀ᶠ x in 𝓝[≠] θ,
      ((B.map (LaurentPolynomial.eval₂ (RingHom.id ℂ) (Circle.toUnits (Circle.exp x)))).charpoly
          |>.roots.filter fun y : ℂ => 0 < y.re).card =
      ((B.map (LaurentPolynomial.eval₂ (RingHom.id ℂ) (Circle.toUnits (Circle.exp x)))).charpoly
          |>.roots.filter fun y : ℂ => y.re < 0).card := by
  obtain ⟨hdet, d, v, hd, hv, hiso⟩ := hB
  filter_upwards [eventually_eval_exp_ne_zero hdet θ,
    eventually_eval_exp_ne_zero (det_gram_ne_zero hv) θ] with x hx hG
  set f : ℂ[T;T⁻¹] →+* ℂ :=
    LaurentPolynomial.eval₂ (RingHom.id ℂ) (Circle.toUnits (Circle.exp x)) with hf
  have hconj : ∀ q, f (conjugate q) = conj (f q) := fun q => eval_conjugate _ q
  rw [RingHom.map_det, RingHom.mapMatrix_apply] at hx hG
  refine Matrix.IsHermitian.card_roots_pos_eq_neg_of_isotropic
    (Matrix.IsHermitian.ext fun i j => ?_) hx hd
    (Matrix.mulVecLin (Matrix.of fun i k => conj (f (v k i)))) ?_ fun u => ?_
  · rw [Matrix.map_apply, Matrix.map_apply, Complex.star_def, ← hconj, hh]
  · refine (injective_iff_map_eq_zero _).2 fun u hu => ?_
    refine Matrix.eq_zero_of_mulVec_eq_zero hG (funext fun i => ?_)
    calc (((Matrix.of fun i j => ∑ x, v i x * conjugate (v j x)).map f) *ᵥ u) i
        = ∑ y, f (v i y) * ∑ k, conj (f (v k y)) * u k := by
          simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply, map_sum,
            map_mul, hconj, Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun k _ => by ring
      _ = 0 := Finset.sum_eq_zero fun y _ => by
          rw [show ∑ k, conj (f (v k y)) * u k = 0 from congrFun hu y, mul_zero]
  · calc star (Matrix.mulVecLin (Matrix.of fun i k => conj (f (v k i))) u) ⬝ᵥ
          B.map f *ᵥ Matrix.mulVecLin (Matrix.of fun i k => conj (f (v k i))) u
        = ∑ k, ∑ l, conj (u k) * u l * f (hermitianValue B (v k) (v l)) := by
          simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.star_apply, star_sum,
            star_mul', Matrix.of_apply, Matrix.map_apply, Complex.star_def, Complex.conj_conj,
            hermitianValue, map_sum, map_mul, hconj, Finset.mul_sum, Finset.sum_mul]
          refine Eq.trans (Finset.sum_congr rfl fun i _ =>
            (Finset.sum_congr rfl fun j _ => Finset.sum_comm).trans Finset.sum_comm) ?_
          refine Eq.trans Finset.sum_comm (Finset.sum_congr rfl fun k _ => ?_)
          refine Eq.trans (Finset.sum_congr rfl fun i _ => Finset.sum_comm) ?_
          refine Eq.trans Finset.sum_comm (Finset.sum_congr rfl fun l _ => ?_)
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      _ = 0 := by simp [hiso]

/-- Multiples of the difference form have as characteristic polynomial the corresponding power
of that of the form times that of the constant form. -/
theorem charpoly_map_differenceMatrix {k : ℕ} (A : Matrix (Fin k) (Fin k) ℂ[T;T⁻¹]) (s : ℤ)
    (N : ℕ) (f : ℂ[T;T⁻¹] →+* ℂ) :
    ((differenceMatrix A s N).map f).charpoly =
      ((A.map f).charpoly * (Polynomial.X + Polynomial.C ((s.sign : ℂ))) ^ s.natAbs) ^ N := by
  have e : (differenceMatrix A s N).map f = Matrix.reindex (Equiv.prodComm _ _) (Equiv.prodComm _ _)
      (Matrix.blockDiagonal fun _ : Fin N =>
        Matrix.fromBlocks (A.map f) 0 0 (Matrix.diagonal fun _ => -(s.sign : ℂ))) := by
    ext ⟨a, b⟩ ⟨c, e⟩
    simp only [differenceMatrix, Matrix.map_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.swap_prod_mk, Matrix.blockDiagonal_apply']
    split_ifs with h
    · rcases b with b | b <;> rcases e with e | e <;>
        simp [Matrix.fromBlocks, Matrix.diagonal_apply, apply_ite f]
    · exact map_zero f
  rw [e, Matrix.charpoly_reindex, Matrix.charpoly, Matrix.charmatrix,
    show (Matrix.scalar _ (Polynomial.X : Polynomial ℂ)) -
      (Polynomial.C.mapMatrix) (Matrix.blockDiagonal fun _ : Fin N =>
        Matrix.fromBlocks (A.map f) 0 0 (Matrix.diagonal fun _ => -(s.sign : ℂ))) =
      Matrix.blockDiagonal fun _ : Fin N => Matrix.charmatrix
        (Matrix.fromBlocks (A.map f) 0 0 (Matrix.diagonal fun _ => -(s.sign : ℂ))) from ?_,
    Matrix.det_blockDiagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · congr 1
    change Matrix.charpoly _ = _
    rw [Matrix.charpoly_fromBlocks_zero₁₂]
    simp [Matrix.charpoly_diagonal]
  · ext ⟨a, b⟩ ⟨c, d⟩
    simp only [Matrix.blockDiagonal_apply', Matrix.sub_apply, Matrix.charmatrix,
      RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
      Prod.mk.injEq]
    split_ifs <;> simp_all

/-- **`τ = 0` makes the signature invariants vanish.**  If the invariant `τ(K, χ)` is zero then
`σ_ζ(K, χ) = 0` for every unit complex number `ζ`. -/
theorem isCassonGordonSignature_zero {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {o : Manifold.Orientation (𝓡 3) M} {p : M → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} {m : ℕ}
    {χ : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
      (TopCat.of M) →+ ZMod m} (h : HasZeroCassonGordonTau K o p χ) (ζ₀ : Circle) :
    IsCassonGordonSignature K o p χ ζ₀ 0 := by
  obtain ⟨-, -, W, _, _, _, oW, r, z, a, k, A, s, N, hW, hA, hs, hN, hmet⟩ := h
  refine ⟨W, inferInstance, inferInstance, inferInstance, oW, r, z, a, k, A, s, hW, hA, hs,
    (s : ℚ), ?_, by simp⟩
  obtain ⟨θ, hθ⟩ : ∃ θ, Circle.exp θ = ζ₀ := ⟨_, Circle.exp_arg ζ₀⟩
  have hAh := fun i j => IsTwistedIntersectionMatrix.isHermitian hA.2.2.1.2.1 hA.2.2.2 i j
  have hh : ∀ x y, conjugate (differenceMatrix A s N y x) = differenceMatrix A s N x y := by
    rintro ⟨a, b⟩ ⟨c, e⟩
    by_cases hac : a = c
    · subst hac
      rcases b with b | b <;> rcases e with e | e
      · simpa [differenceMatrix] using hAh b e
      · simp [differenceMatrix, ← IsTwistedIntersectionMatrix.conjugateHom_apply]
      · simp [differenceMatrix, ← IsTwistedIntersectionMatrix.conjugateHom_apply]
      · rcases eq_or_ne b e with rfl | hbe
        · simp [differenceMatrix, ← IsTwistedIntersectionMatrix.conjugateHom_apply]
        · simp [differenceMatrix, hbe, hbe.symm,
            ← IsTwistedIntersectionMatrix.conjugateHom_apply]
    · simp [differenceMatrix, hac, Ne.symm hac, ← IsTwistedIntersectionMatrix.conjugateHom_apply]
  have hev : ∀ᶠ x in 𝓝[≠] θ, hermitianSignature
      (A.map (LaurentPolynomial.eval₂ (RingHom.id ℂ) (Circle.toUnits (Circle.exp x)))) = s := by
    filter_upwards [eventually_roots_balanced hh hmet θ] with x hx
    rw [charpoly_map_differenceMatrix] at hx
    have hne : ((A.map (LaurentPolynomial.eval₂ (RingHom.id ℂ)
        (Circle.toUnits (Circle.exp x)))).charpoly *
        (Polynomial.X + Polynomial.C ((s.sign : ℂ))) ^ s.natAbs) ≠ 0 :=
      mul_ne_zero (Matrix.charpoly_monic _).ne_zero
        (pow_ne_zero _ (Polynomial.monic_X_add_C _).ne_zero)
    rw [Polynomial.roots_pow, Polynomial.roots_mul hne, Polynomial.roots_pow,
      Polynomial.roots_X_add_C, Multiset.nsmul_singleton, Multiset.filter_nsmul,
      Multiset.filter_nsmul, Multiset.card_nsmul, Multiset.card_nsmul] at hx
    have hx' := Nat.eq_of_mul_eq_mul_left hN hx
    simp only [Multiset.filter_add, Multiset.card_add] at hx'
    simp only [hermitianSignature]
    have key : ∀ (c : ℂ) (P : ℂ → Prop) [DecidablePred P],
        ((Multiset.replicate s.natAbs c).filter P).card = if P c then s.natAbs else 0 := by
      intro c P _
      split_ifs with hc
      · rw [Multiset.filter_eq_self.2 fun y hy => Multiset.eq_of_mem_replicate hy ▸ hc,
          Multiset.card_replicate]
      · rw [Multiset.filter_eq_nil.2 fun y hy => Multiset.eq_of_mem_replicate hy ▸ hc,
          Multiset.card_zero]
    rw [key, key] at hx'
    generalize (A.map (LaurentPolynomial.eval₂ (RingHom.id ℂ)
      (Circle.toUnits (Circle.exp x)))).charpoly.roots = R at hx' ⊢
    rcases lt_trichotomy s 0 with h0 | rfl | h0
    · norm_num [Int.sign_eq_neg_one_of_neg h0] at hx'
      omega
    · simp at hx'
      omega
    · norm_num [Int.sign_eq_one_of_pos h0] at hx'
      omega
  exact ⟨θ, s, s, hθ, hev.filter_mono (nhdsWithin_mono _ fun x (hx : θ < x) => hx.ne'),
    hev.filter_mono (nhdsWithin_mono _ fun x (hx : x < θ) => hx.ne), by ring⟩

end Knot.HasZeroCassonGordonTau
