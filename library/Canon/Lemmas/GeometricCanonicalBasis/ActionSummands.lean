import Canon.Lemmas.GeometricCanonicalBasis.CanonicalProjectives
import Canon.Lemmas.GeometricCanonicalBasis.CellCount
import Canon.Lemmas.GeometricCanonicalBasis.PolynomialAction

/-!
# The canonical basis and objects with an action of the algebra of a quiver

Let polynomials give morphisms from an object `E` to objects `L i`, for the sequences `i` of weight
`ν`, and let the dots and crossings of the algebra `R(ν)` of a quiver act on them by morphisms
between these objects. If there are not more such morphisms than elements of `R(ν)`, the objects
`L i` decompose like the modules `R(ν) 1_i`: their summands are given by Lusztig's canonical basis.

## Main results

* `exists_iso_of_isQuiverAction`: the summands of the objects `L i`.
-/

universe u v w u' v'

open CategoryTheory CategoryTheory.Limits KLRAlgebra QuantumGroup

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {I : Type u} [DecidableEq I] {C : CartanDatum I} [hd : Fact (∀ i, C.pairing i i = 2)]
  {K : Type v} [Field K]

/-- **The canonical basis decomposes the objects with an action of the algebra of a quiver** without
oriented cycles: there are objects `M b`, for the members `b` of the canonical basis of weight `ν`,
such that `L i` is a direct sum of shifts of the `M b` in the same way as the monomial of `i` is a
sum of multiples of the `b`. The polynomials have to act faithfully up to a certain degree, and the
dimensions of the spaces of morphisms between the objects `L i` must not be greater than the numbers
of cells of pairs of flags. -/
theorem exists_iso_of_isQuiverAction [CharZero K] {O : Type*} [LinearOrder O] (Γ : Quiver.{w} I)
    (r : I → O) (hr : ∀ i j, i ≠ j → Nat.card (Γ.Hom i j) ≠ 0 → r i < r j)
    (hΓ : ∀ i j, i ≠ j →
      C.pairing i j = -((Nat.card (Γ.Hom i j) + Nat.card (Γ.Hom j i) : ℕ) : ℤ)) (ν : Multiset I) :
    ∃ D : ℕ, ∀ {𝒟 : Type u'} [Category.{v'} 𝒟] [Preadditive 𝒟] [Linear K 𝒟] [HasShift 𝒟 ℤ]
      [∀ n : ℤ, (shiftFunctor 𝒟 n).Additive] [∀ n : ℤ, (shiftFunctor 𝒟 n).Linear K]
      [IsIdempotentComplete 𝒟] [HasFiniteBiproducts 𝒟] {E : 𝒟} {L : Seq ν → 𝒟}
      (φ : ∀ i, MvPolynomial (Fin (Multiset.card ν)) K →ₗ[K] ∀ n : ℤ, ShiftedHom E (L i) n)
      (N : I → ℕ), IsQuiverAction φ Γ C.pairing →
      (∀ i f, f.totalDegree ≤ D → φ i f = 0 → f = 0) →
      (∀ (i j : Seq ν) (t : ℤ), Module.Finite K (ShiftedHom (L i) (L j) t) ∧
        Module.finrank K (ShiftedHom (L i) (L j) t) ≤ Nat.card (flagCells C.pairing N i j t)) →
      ∃ M : MultisetMember C ν → 𝒟, ∀ i : Seq ν,
        ∃ (n : ℕ) (b : Fin n → MultisetMember C ν) (s : Fin n → ℤ),
          Nonempty (L i ≅ ⨁ fun j => (M (b j))⟦s j⟧) ∧
          LusztigAlgebraB.mk C (LusztigFree.word (List.ofFn i.1)) =
            ∑ j, (RatFunc.X : RatFunc ℚ) ^ s j • ((b j).1 : LusztigAlgebraB C) := by
  classical
  have : Fact (IsHomogeneous C.pairing (orientedDatum (k := K) Γ)) :=
    ⟨isHomogeneous_orientedDatum Γ _ hd.out hΓ⟩
  obtain ⟨γ, h1, h2, hγc⟩ :=
    FurtherTheorems.CanonicalBasis.exists_ringEquiv_of_quiver C (k := K) Γ r hr hΓ
  obtain ⟨ε, a, hε, hdec⟩ := IsRealisation.exists_isGradedDecomposition ⟨h1, h2⟩ hγc
    (hasPositiveFrame_orientedDatum Γ r hr C.pairing hd.out hΓ K) ν
  choose n b s hs hw using hdec
  -- the degrees in which morphisms have to be determined by their action
  let T : Finset ℤ := insert 0 (Finset.univ.biUnion fun i : Seq ν => Finset.univ.image
    fun x : Fin (n i) × Fin (n i) => a (b i x.2) + s i x.2 - (a (b i x.1) + s i x.1))
  choose D hD using exists_degree_bound (ν := ν) K Γ hd.out
  refine ⟨T.sup D, fun {𝒟} _ _ _ _ _ _ _ _ {E L} φ N hφ hinj hfin => ?_⟩
  have hle (i j : Seq ν) (t : ℤ) := (hfin i j t).2.trans
    ((natCard_flagCells_le hd.out N i j t).trans_eq
      (finrank_idemGraded_quiver (k := K) Γ C.pairing j i t).symm)
  obtain ⟨M, hM⟩ := exists_iso_of_isGradedDecomposition (ρ := quiverRep Γ) (φ := sumAction φ)
    (ε := ε) a (fun N r hr => exists_actsAs hd.out hφ hr) (T := T)
    (fun t ht g hg => eq_zero_of_actsAs hd.out hφ
      (fun r hr hF => hD t r hr fun F i hi => hF F i (hi.trans (Finset.le_sup ht)))
      hinj (fun i j => (hfin i j t).1) (fun i j => hle i j t) hg)
    (Finset.mem_insert_self _ _) hε
  exact ⟨M, fun i => ⟨n i, b i, s i, hM (biproduct.ι L i) (biproduct.π L i) _ _ _
    (biproduct.ι_π_self _ _) (actsAs_idem i) (hs i) fun j k =>
      Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _,
        Finset.mem_image.2 ⟨(j, k), Finset.mem_univ _, rfl⟩⟩), hw i⟩⟩

end ComparisonTheorems.GeometricCanonicalBasis
