import Canon.Lemmas.LawrenceKrammer.Irreducible
import Canon.Lemmas.LawrenceKrammer.KrammerVector
import Canon.Lemmas.LawrenceKrammer.Parameters
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# A basis with the Lawrence–Krammer matrices from one vector

Let `V` be a vector space over a field `F` and `S 0, S 1, …` automorphisms of `V` with a non-zero
Krammer vector `y` on `n` strands (`LawrenceKrammer.KrammerVector`): the `S i` satisfy the braid
relations and act on `y` as the generators of the braid group act on the first basis vector of
the Lawrence–Krammer module. The vectors `w_{j,k} = S_{j-1} ⋯ S_0 S_{k-1} ⋯ S_1 y` then span a
quotient of the Lawrence–Krammer module. When the latter is irreducible, here when `F` carries a
valuation for which `q` is a unit and `t ≠ 0` has positive valuation, the `w_{j,k}` are linearly
independent (`KrammerVector.krammerMap_injective`); if moreover the dimension of `V` is the
number `n (n - 1) / 2` of the pairs `(j, k)`, `j < k < n`, they are a basis of `V` in which every
`S i` has the matrix `genMatrix q t n i` of Bigelow's Theorem 4.1
(`KrammerVector.exists_basis_toMatrix_eq`).

The hypothesis on the field holds for the field of fractions of the ring of Laurent polynomials
`ℤ[q^{±1}, t^{±1}]`, the group ring of `ℤ × ℤ`, with its two variables
(`exists_valuationSubring_laurent`, `KrammerVector.exists_basis_toMatrix_eq_of_isFractionRing`).
Hence the form in which the result applies to a module `H` over the ring of Laurent polynomials
that is free of rank `n (n - 1) / 2`: a non-zero Krammer vector of `F ⊗ H` for the extensions of
scalars of a family of endomorphisms of `H` gives a basis of `F ⊗ H` in which these extensions
have the Lawrence–Krammer matrices (`KrammerVector.exists_basis_baseChange_toMatrix_eq`).
-/

namespace LawrenceKrammer

open scoped Matrix

/-- The two group elements `q`, `t` of the ring of Laurent polynomials `ℤ[q^{±1}, t^{±1}]`, taken
as the group ring of the multiplicative group `ℤ × ℤ`, satisfy no polynomial relation with
integer coefficients. -/
theorem eval₂Hom_of_injective :
    Function.Injective (MvPolynomial.eval₂Hom
      (Int.castRingHom (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))))
      ![MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (1, 0)),
        MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (0, 1))]) := by
  have h : MvPolynomial.eval₂Hom (Int.castRingHom (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))))
      ![MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (1, 0)),
        MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (0, 1))] =
      (AddMonoidAlgebra.toMultiplicative ℤ (ℤ × ℤ)).toRingHom.comp
        (AddMonoidAlgebra.mapDomainRingHom ℤ expHom) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      rw [MvPolynomial.eval₂Hom_C]
      simp [MvPolynomial.C, MvPolynomial.monomial]
    · intro i
      rw [MvPolynomial.eval₂Hom_X']
      fin_cases i
      · simp [MvPolynomial.X, MvPolynomial.monomial, expHom]
      · simp [MvPolynomial.X, MvPolynomial.monomial, expHom]
  rw [h]
  exact (AddMonoidAlgebra.toMultiplicative ℤ (ℤ × ℤ)).injective.comp
    (AddMonoidAlgebra.mapDomain_injective expHom_injective)

/-- In a field of fractions `F` of the ring of Laurent polynomials `ℤ[q^{±1}, t^{±1}]`, the
group ring of `ℤ × ℤ`, the images of `q` and `t` satisfy no polynomial relation with integer
coefficients. -/
theorem eval₂Hom_algebraMap_of_injective {F : Type*} [Field F]
    [Algebra (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) F]
    [IsFractionRing (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) F] :
    Function.Injective (MvPolynomial.eval₂Hom (Int.castRingHom F)
      ![algebraMap (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) F
          (MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (1, 0))),
        algebraMap (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) F
          (MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (0, 1)))]) := by
  have h : MvPolynomial.eval₂Hom (Int.castRingHom F)
      ![algebraMap (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) F
          (MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (1, 0))),
        algebraMap (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) F
          (MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (0, 1)))] =
      (algebraMap (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) F).comp
        (MvPolynomial.eval₂Hom (Int.castRingHom (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))))
          ![MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (1, 0)),
            MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (0, 1))]) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp
    · intro i
      fin_cases i <;> simp
  rw [h]
  exact (IsFractionRing.injective (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) F).comp
    eval₂Hom_of_injective

/-- The field of fractions of the ring of Laurent polynomials `ℤ[q^{±1}, t^{±1}]`, taken as the
group ring of `ℤ × ℤ` over `ℤ`, has a valuation for which `q` has valuation one and `t` has
valuation less than one: a valuation ring that dominates the local ring of `ℤ[q, t]` at the
prime ideal of the polynomials that vanish at `q = 1`, `t = 0`. -/
theorem exists_valuationSubring_laurent {F : Type*} [Field F]
    [Algebra (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) F]
    [IsFractionRing (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) F] :
    ∃ A : ValuationSubring F,
      A.valuation (algebraMap (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) F
        (MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (1, 0)))) = 1 ∧
      A.valuation (algebraMap (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) F
        (MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (0, 1)))) < 1 := by
  let _ : Algebra (MvPolynomial (Fin 2) ℤ) F :=
    (MvPolynomial.eval₂Hom (Int.castRingHom F)
      ![algebraMap (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) F
          (MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (1, 0))),
        algebraMap (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) F
          (MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (0, 1)))]).toAlgebra
  have hinj : Function.Injective (algebraMap (MvPolynomial (Fin 2) ℤ) F) :=
    eval₂Hom_algebraMap_of_injective
  have : (RingHom.ker (MvPolynomial.eval (![1, 0] : Fin 2 → ℤ))).IsPrime := RingHom.ker_isPrime _
  obtain ⟨A, hlt, heq⟩ := exists_valuationSubring_of_isPrime hinj
    (RingHom.ker (MvPolynomial.eval (![1, 0] : Fin 2 → ℤ)))
  have h0 := heq (MvPolynomial.X 0) (by simp [RingHom.mem_ker])
  have h1 := hlt (MvPolynomial.X 1) (by simp [RingHom.mem_ker])
  rw [RingHom.algebraMap_toAlgebra, MvPolynomial.eval₂Hom_X'] at h0 h1
  exact ⟨A, h0, h1⟩

variable {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V] {q t : F}
  {S : ℕ → (Module.End F V)ˣ} {y : V} {n : ℕ}

namespace KrammerVector

/-- If the Lawrence–Krammer matrices over a field are irreducible, here when the field carries a
valuation for which `q` is a unit and `t ≠ 0` has positive valuation, then the map
`v_{j,k} ↦ w_{j,k}` attached to a non-zero Krammer vector of a vector space is injective: the
vectors `w_{j,k}`, `j < k < n`, are linearly independent. -/
theorem krammerMap_injective (h : KrammerVector q t S y n) (A : ValuationSubring F)
    (hq : A.valuation q = 1) (ht : A.valuation t < 1) (ht0 : t ≠ 0) (hy : y ≠ 0) :
    Function.Injective (krammerMap F S y n) := by
  rw [← LinearMap.ker_eq_bot]
  rcases eq_bot_or_eq_top_of_mulVec_mem A hq ht ht0 (LinearMap.ker (krammerMap F S y n))
    (fun i x hx => by
      rw [LinearMap.mem_ker] at hx ⊢
      rw [h.krammerMap_mulVec, hx, smul_zero]) with h0 | h1
  · exact h0
  · by_cases hn : 2 ≤ n
    · exfalso
      have hmem : Pi.single (⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp [Fin.lt_def]⟩ : Pair n)
          (1 : F) ∈ LinearMap.ker (krammerMap F S y n) := by
        rw [h1]
        trivial
      rw [LinearMap.mem_ker, krammerMap_single] at hmem
      exact hy (by simpa [vec_zero_one] using hmem)
    · have : IsEmpty (Pair n) := ⟨fun β => by
        have h1 := β.2
        have h2 := β.1.2.isLt
        rw [Fin.lt_def] at h1
        omega⟩
      exact Subsingleton.elim _ _

/-- **A basis with the Lawrence–Krammer matrices.** Let `V` be a vector space of dimension
`n (n - 1) / 2`, the number of the pairs `(j, k)` with `j < k < n`, over a field with a valuation
for which `q` is a unit and `t ≠ 0` has positive valuation. A non-zero Krammer vector `y` of `V`
for a family `S` of automorphisms gives the basis `w_{j,k} = S_{j-1} ⋯ S_0 S_{k-1} ⋯ S_1 y` of
`V`, in which the matrix of every `S i` is the Lawrence–Krammer matrix `genMatrix q t n i`. -/
theorem exists_basis_toMatrix_eq [Module.Finite F V] (h : KrammerVector q t S y n)
    (A : ValuationSubring F) (hq : A.valuation q = 1) (ht : A.valuation t < 1) (ht0 : t ≠ 0)
    (hy : y ≠ 0) (hV : Module.finrank F V = Fintype.card (Pair n)) :
    ∃ b : Module.Basis (Pair n) F V, (∀ β : Pair n, b β = vec S y β.1.1 β.1.2) ∧
      ∀ i : Fin (n - 1), LinearMap.toMatrix b b (S i : Module.End F V) = genMatrix q t n i := by
  have hinj := h.krammerMap_injective A hq ht ht0 hy
  have hsurj : Function.Surjective (krammerMap F S y n) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [Module.finrank_fintype_fun_eq_card, hV])).1 hinj
  obtain ⟨e, he⟩ : ∃ e : (Pair n → F) ≃ₗ[F] V, ∀ x, e x = krammerMap F S y n x :=
    ⟨LinearEquiv.ofBijective _ ⟨hinj, hsurj⟩, fun _ => rfl⟩
  have hb : ∀ β : Pair n, (Pi.basisFun F (Pair n)).map e β = vec S y β.1.1 β.1.2 := fun β => by
    rw [Module.Basis.map_apply, Pi.basisFun_apply, he, krammerMap_single]
  refine ⟨(Pi.basisFun F (Pair n)).map e, hb, fun i => ?_⟩
  rw [← LinearMap.toMatrix_toLin ((Pi.basisFun F (Pair n)).map e)
    ((Pi.basisFun F (Pair n)).map e) (genMatrix q t n i)]
  congr 1
  refine ((Pi.basisFun F (Pair n)).map e).ext fun β => ?_
  have e1 : (S i : Module.End F V) ((Pi.basisFun F (Pair n)).map e β) =
      e (genMatrix q t n i *ᵥ Pi.single β 1) := by
    rw [he, h.krammerMap_mulVec, Module.Basis.map_apply, Pi.basisFun_apply, he]
    rfl
  have e2 := ((Pi.basisFun F (Pair n)).map e).sum_repr (e (genMatrix q t n i *ᵥ Pi.single β 1))
  rw [Matrix.toLin_self, e1, ← e2]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Module.Basis.map_repr, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
    Pi.basisFun_repr, Matrix.mulVec_single_one, Matrix.col_apply]

/-- The basis with the Lawrence–Krammer matrices, over the field of fractions `F` of the ring of
Laurent polynomials `ℤ[q^{±1}, t^{±1}]`, the group ring of `ℤ × ℤ` over `ℤ`, with `q` and `t`
the group elements `(1, 0)` and `(0, 1)`: a non-zero Krammer vector of a vector space over `F`
of dimension `n (n - 1) / 2` gives a basis in which every `S i` has the matrix
`genMatrix q t n i`. -/
theorem exists_basis_toMatrix_eq_of_isFractionRing
    [Algebra (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) F]
    [IsFractionRing (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) F] [Module.Finite F V]
    (h : KrammerVector
      (algebraMap (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) F
        (MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (1, 0))))
      (algebraMap (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) F
        (MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (0, 1)))) S y n)
    (hy : y ≠ 0) (hV : Module.finrank F V = Fintype.card (Pair n)) :
    ∃ b : Module.Basis (Pair n) F V, (∀ β : Pair n, b β = vec S y β.1.1 β.1.2) ∧
      ∀ i : Fin (n - 1), LinearMap.toMatrix b b (S i : Module.End F V) =
        genMatrix
          (algebraMap (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) F
            (MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (1, 0))))
          (algebraMap (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) F
            (MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (0, 1)))) n i := by
  obtain ⟨A, hq, ht⟩ := exists_valuationSubring_laurent (F := F)
  refine h.exists_basis_toMatrix_eq A hq ht (fun h0 => ?_) hy hV
  have hu : IsUnit (algebraMap (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) F
      (MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (0, 1)))) :=
    ((Group.isUnit _).map _).map _
  exact hu.ne_zero h0

open TensorProduct in
/-- **The matrices of a module with a Krammer vector.** Let `H` be a free module of rank
`n (n - 1) / 2` over the ring `Λ` of Laurent polynomials `ℤ[q^{±1}, t^{±1}]`, the group ring of
`ℤ × ℤ` over `ℤ`, let `g i`, `i < n - 1`, be endomorphisms of `H`, and let `F` be the field of
fractions of `Λ`. If the vector space `F ⊗ H` has a non-zero Krammer vector for a family of
automorphisms whose member of index `i < n - 1` is the extension of scalars of `g i`, then
`F ⊗ H` has a basis, indexed by the pairs `(j, k)` with `j < k < n`, in which the extension of
scalars of every `g i` has the matrix `genMatrix q t n i`. -/
theorem exists_basis_baseChange_toMatrix_eq
    [Algebra (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) F]
    [IsFractionRing (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) F] {H : Type*} [AddCommGroup H]
    [Module (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) H]
    [Module.Free (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) H]
    (hrank : Module.rank (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) H = (n.choose 2 : Cardinal))
    (g : Fin (n - 1) → Module.End (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) H)
    {S : ℕ → (Module.End F (F ⊗[MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))] H))ˣ}
    (hS : ∀ i : Fin (n - 1), (S i).val = (g i).baseChange F)
    {y : F ⊗[MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))] H} (hy : y ≠ 0)
    (h : KrammerVector (A := Module.End F (F ⊗[MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))] H))
      (algebraMap (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) F
        (MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (1, 0))))
      (algebraMap (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) F
        (MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (0, 1)))) S y n) :
    ∃ v : Module.Basis (Pair n) F (F ⊗[MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))] H),
      ∀ i : Fin (n - 1), LinearMap.toMatrix v v ((g i).baseChange F) =
        genMatrix
          (algebraMap (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) F
            (MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (1, 0))))
          (algebraMap (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) F
            (MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (0, 1)))) n i := by
  have hfin : Module.Finite (MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))) H := by
    rw [← Module.rank_lt_aleph0_iff, hrank]
    exact Cardinal.natCast_lt_aleph0
  have hV : Module.finrank F (F ⊗[MonoidAlgebra ℤ (Multiplicative (ℤ × ℤ))] H) =
      Fintype.card (Pair n) := by
    rw [Module.finrank_baseChange, Module.finrank_eq_of_rank_eq hrank, card_pair,
      Nat.choose_two_right]
  obtain ⟨b, -, hb⟩ := h.exists_basis_toMatrix_eq_of_isFractionRing hy hV
  exact ⟨b, fun i => by rw [← hb i, hS i]⟩

end KrammerVector

end LawrenceKrammer
