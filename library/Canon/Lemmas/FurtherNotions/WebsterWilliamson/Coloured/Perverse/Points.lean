import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.ComplementDimension
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.Codimension
import Canon.Lemmas.Topology.KrullDimensionCover
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.RingTheory.AlgebraicIndependent.RankAndCardinality

/-!
# The dimension of a closed substack and its points

The values of the functions at a point outside an open subspace of an affine space generate a field.
Its transcendence degree is at most the dimension of the complement, and the dimension is the
largest of these numbers.

## Main results

* `FurtherNotions.WebsterWilliamson.trdeg_adjoin_range_le`: the transcendence degree of a field with
  finitely many generators.
* `FurtherNotions.WebsterWilliamson.trdeg_add_natCard_le`: independent elements over a larger field.
* `FurtherNotions.WebsterWilliamson.trdeg_range_le`,
  `FurtherNotions.WebsterWilliamson.exists_le_trdeg_range`: the dimension of a closed substack.
-/

open Cardinal IntermediateField PrimeSpectrum WebsterWilliamson QuotientStack

namespace FurtherNotions.WebsterWilliamson

section

variable {k L : Type} [Field k] [Field L] [Algebra k L]

open scoped IntermediateField.algebraAdjoinAdjoin in
/-- A field has the transcendence degree of the algebra of its generators. -/
theorem trdeg_adjoin (s : Set L) :
    Algebra.trdeg k (adjoin k s) = Algebra.trdeg k (Algebra.adjoin k s) := by
  rw [← trdeg_add_eq k (Algebra.adjoin k s) (A := adjoin k s),
    trdeg_eq_zero (R := Algebra.adjoin k s), add_zero]

/-- The transcendence degree of a field with finitely many generators is at most their number. -/
theorem trdeg_adjoin_range_le {σ : Type} [Finite σ] (v : σ → L) :
    Algebra.trdeg k (adjoin k (Set.range v)) ≤ Nat.card σ := by
  rw [trdeg_adjoin, Algebra.adjoin_range_eq_range_aeval]
  refine (trdeg_le_of_surjective _ (MvPolynomial.aeval v).rangeRestrict_surjective).trans ?_
  rw [MvPolynomial.trdeg_of_isDomain, lift_id]
  exact (Nat.cast_card).ge

/-- Finitely many elements enlarge the transcendence degree by at most their number. -/
theorem trdeg_restrictScalars_le (K : IntermediateField k L) {σ : Type} [Finite σ] (v : σ → L) :
    Algebra.trdeg k ((adjoin K (Set.range v)).restrictScalars k) ≤
      Algebra.trdeg k K + Nat.card σ :=
  (trdeg_add_eq k K (A := adjoin K (Set.range v))).symm.trans_le
    (add_le_add_right (trdeg_adjoin_range_le v) _)

/-- Elements that are independent over a field `L` enlarge the transcendence degree of subalgebras
of `L` by their number. -/
theorem trdeg_add_natCard_le {L' : Type} [Field L'] [Algebra k L'] [Algebra L L']
    [IsScalarTower k L L'] {A : Subalgebra k L} {K : IntermediateField k L'}
    (hA : ∀ a ∈ A, algebraMap L L' a ∈ K) {σ : Type} [Finite σ] {v : σ → L'}
    (hv : AlgebraicIndependent L v) (hK : ∀ i, v i ∈ K) :
    Algebra.trdeg k A + Nat.card σ ≤ Algebra.trdeg k K := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis k A
  have h₁ : AlgebraicIndependent k (fun x : s ↦ (x.1 : L)) :=
    hs.1.map' (f := A.val) Subtype.val_injective
  have h₂ := AlgebraicIndependent.sumElim_comp h₁ hv
  let w : σ ⊕ s → K := Sum.elim (fun i ↦ ⟨v i, hK i⟩) fun x ↦ ⟨_, hA _ x.1.2⟩
  have h₃ : AlgebraicIndependent k w := by
    refine AlgebraicIndependent.of_comp K.val ?_
    convert h₂ using 1
    ext (i | i) <;> rfl
  have h₄ := h₃.cardinalMk_le_trdeg
  rw [mk_sum, lift_id, lift_id, add_comm, hs.cardinalMk_eq_trdeg] at h₄
  exact (congrArg _ Nat.cast_card).trans_le h₄

end

/-- A point with values in a field is in an open substack, if it is over a larger field. -/
theorem mem_of_mapPoint_mem {k : Type} [CommRing k] {S : QuotientStack k} {U : OpenPart S}
    {L L' : Type} [Field L] [Field L'] [Algebra k L] [Algebra k L'] (f : L →ₐ[k] L')
    {x : S.Points L} (hx : mapPoint f x ∈ U.1 L') : x ∈ U.1 L := by
  obtain ⟨I, hI⟩ := U.2 L x
  rw [← mapPoint_id (A := L) x, hI]
  refine (Ideal.eq_bot_or_top _).resolve_left fun h ↦ bot_ne_top (α := Ideal L') ?_
  rw [← (hI L' f).1 hx, ← Ideal.map_id I]
  exact ((congrArg (Ideal.map f) h).trans Ideal.map_bot).symm

variable {k : Type} [Field k] {S : QuotientStack k} {A : Type} [CommRing A] [Algebra k A]
  [Algebra.FiniteType k A] {x : S.Points A} (hx : ∀ (B : Type) [CommRing B] [Algebra k B]
    (y : S.Points B), ∃! f : A →ₐ[k] B, mapPoint f x = y) {U : OpenPart S} {d : ℕ}
    (hd : Adic.IsComplementDim U d)

include hx hd

/-- The values of the functions at a point outside `U` have a transcendence degree of at most the
dimension of the complement. -/
theorem trdeg_range_le {L : Type} [Field L] [Algebra k L] {f : A →ₐ[k] L}
    (hf : mapPoint f x ∉ U.1 L) : Algebra.trdeg k f.range ≤ d := by
  obtain ⟨I, hI⟩ := U.2 A x
  have h₀ : I ≤ RingHom.ker f.toRingHom := by
    by_contra h
    exact hf ((hI L f).2 ((map_eq_top_iff_not_le_ker f.toRingHom I).2 h))
  have : Algebra.FiniteType k f.range := .of_surjective _ f.rangeRestrict_surjective
  obtain ⟨n, h, h'⟩ := Algebra.FiniteType.exists_natCast_eq_trdeg_and_ringKrullDim k (A := f.range)
  have h₁ := ringKrullDim_le_of_surjective (Ideal.Quotient.lift I f.rangeRestrict.toRingHom
    fun a ha ↦ Subtype.ext (h₀ ha)) (Ideal.Quotient.lift_surjective_of_surjective _ _
      f.rangeRestrict_surjective)
  rw [← topologicalKrullDim_zeroLocus, (isComplementDim_iff hx hI).1 hd, h'] at h₁
  rw [h]
  exact_mod_cast h₁

/-- At some point outside `U`, the values of the functions have a transcendence degree of at least
the dimension of the complement. -/
theorem exists_le_trdeg_range : ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (f : A →ₐ[k] L),
    mapPoint f x ∉ U.1 L ∧ d ≤ Algebra.trdeg k f.range := by
  obtain ⟨I, hI⟩ := U.2 A x
  have hd' := (isComplementDim_iff hx hI).1 hd
  rw [topologicalKrullDim_zeroLocus, ringKrullDim_quotient] at hd'
  obtain ⟨p, hp⟩ := Order.le_krullDim_iff.1 hd'.ge
  obtain ⟨P, hP⟩ : ∃ P, p.head = P := ⟨_, rfl⟩
  have h₁ : (d : WithBot ℕ∞) ≤ Order.krullDim (Set.Ici P) := by
    rw [← Order.coheight_eq_krullDim_Ici, ← hp, ← hP]
    exact_mod_cast Order.length_le_coheight_head
  have := P.1.2
  obtain ⟨L, _, _, f, hf⟩ := exists_ker_eq k P.1.asIdeal
  have : Algebra.FiniteType k f.range := .of_surjective _ f.rangeRestrict_surjective
  obtain ⟨m, h₂, h₃⟩ := Algebra.FiniteType.exists_natCast_eq_trdeg_and_ringKrullDim k
    (A := f.range)
  refine ⟨L, _, _, f, fun hf' ↦ (map_eq_top_iff_not_le_ker f.toRingHom I).1 ((hI L f).1 hf')
    (hf ▸ P.2), ?_⟩
  have h₄ : Order.krullDim (Set.Ici P) ≤ Order.krullDim (zeroLocus (P.1.asIdeal : Set A)) :=
    Order.krullDim_le_of_strictMono (fun Q ↦ ⟨Q.1.1, Q.2⟩) fun _ _ h ↦ h
  have h₅ : ringKrullDim (A ⧸ P.1.asIdeal) = ringKrullDim f.range := by
    rw [← hf]
    exact ringKrullDim_eq_of_ringEquiv (Ideal.quotientKerEquivRange f).toRingEquiv
  rw [← ringKrullDim_quotient, h₅, h₃] at h₄
  rw [h₂]
  exact_mod_cast h₁.trans h₄

end FurtherNotions.WebsterWilliamson
