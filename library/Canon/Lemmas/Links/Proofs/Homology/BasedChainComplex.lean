import Canon.Algebra.Homology.BasedChainComplex
import Canon.Other.Proofs.Manifold.Torsion.ChainComplex
import Canon.RingTheory.KTheory.K1

/-!
# Based chain complexes of right modules and families of matrices

A based chain complex `BasedChainComplex R` is a bounded complex of right `R`-modules, graded by
the integers, with an ordered basis of each module. A `Canon.BasedChainComplex R`, for a
commutative ring `R`, is the family of the matrices of its differentials in the degrees
`0, 1, 2, …`, together with an upper bound of the degrees in which there are basis vectors.

Both describe the same objects: a family of matrices with the bound `m` is a based complex without
basis vectors outside the degrees `0, …, m`, up to the isomorphisms of complexes that carry the
basis vectors to the basis vectors in their order.

## Main definitions

* `matrices`: the family of matrices of a based complex without basis vectors outside the degrees
  `0, …, m`.
* `ofMatrices`: the based complex of free right modules with a given family of matrices.
* `IsBasedIso`: there is an isomorphism of complexes that carries bases to bases.
* `basedChainComplexEquiv`: the families of matrices are the classes of based complexes under
  `IsBasedIso`.

## Main results

* `matrices_ofMatrices`, `isBasedIso_ofMatrices_matrices`: the two passages are inverse.
* `isBasedIso_iff_matrices_eq`: two based complexes are isomorphic with their bases exactly when
  they have the same matrices.
-/

open CategoryTheory Matrix BasedModule

noncomputable section

universe u

namespace Published.Links.BasedChainComplex

variable {R : Type u}

section Ring

variable [Ring R]

/-- Two based chain complexes are isomorphic with their bases when they have the same ranks and an
isomorphism of complexes carries the `i`-th basis vector of each degree to the `i`-th one. -/
def IsBasedIso (C D : BasedChainComplex R) : Prop :=
  ∃ (h : ∀ n, C.rank n = D.rank n) (e : C.complex ≅ D.complex),
    ∀ n i, (e.hom.f n).hom (C.basis n i) = D.basis n (Fin.cast (h n) i)

/-- The matrix of the differential from degree `n + 1` to degree `n` in the given bases: column `j`
holds the coordinates of the boundary of the `j`-th basis vector. -/
def differentialMatrix (D : BasedChainComplex R) (n : ℤ) :
    Matrix (Fin (D.rank n)) (Fin (D.rank (n + 1))) R :=
  toMatrix (D.basis (n + 1)) (D.basis n) (D.complex.d (n + 1) n).hom

/-- The matrices of linear maps of right modules multiply as the maps compose. -/
theorem toMatrix_mul {ι κ μ X Y Z : Type*} [Fintype κ] [AddCommGroup X] [Module Rᵐᵒᵖ X]
    [AddCommGroup Y] [Module Rᵐᵒᵖ Y] [AddCommGroup Z] [Module Rᵐᵒᵖ Z]
    (b : Module.Basis ι Rᵐᵒᵖ X) (b' : Module.Basis κ Rᵐᵒᵖ Y) (b'' : Module.Basis μ Rᵐᵒᵖ Z)
    (g : Y →ₗ[Rᵐᵒᵖ] Z) (f : X →ₗ[Rᵐᵒᵖ] Y) :
    toMatrix b' b'' g * toMatrix b b' f = toMatrix b b'' (g ∘ₗ f) := by
  ext i j
  have h : b''.repr (g (f (b j))) i =
      ∑ l, b'.repr (f (b j)) l * b''.repr (g (b' l)) i := by
    conv_lhs => rw [← b'.sum_repr (f (b j))]
    simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
      smul_eq_mul]
  simp only [toMatrix, Matrix.mul_apply, Matrix.of_apply, LinearMap.comp_apply, h,
    Finset.unop_sum, MulOpposite.unop_mul]

/-- Two successive matrices of differentials have product zero. -/
theorem differentialMatrix_mul (D : BasedChainComplex R) (n : ℤ) :
    differentialMatrix D n * differentialMatrix D (n + 1) = 0 := by
  rw [differentialMatrix, differentialMatrix, toMatrix_mul, ← ModuleCat.hom_comp,
    D.complex.d_comp_d]
  ext i j
  simp [toMatrix]

/-- Two based chain complexes are isomorphic with their bases exactly when they have the same ranks
and the same matrices of differentials. -/
theorem isBasedIso_iff {C D : BasedChainComplex R} :
    IsBasedIso C D ↔ ∃ h : ∀ n, C.rank n = D.rank n, ∀ n k j, differentialMatrix C n k j =
      differentialMatrix D n (Fin.cast (h n) k) (Fin.cast (h (n + 1)) j) := by
  constructor
  · rintro ⟨h, e, he⟩
    refine ⟨h, fun n k j => ?_⟩
    have hrepr (x : C.complex.X n) : (C.basis n).repr x k =
        (D.basis n).repr ((e.hom.f n).hom x) (Fin.cast (h n) k) := by
      conv_rhs => rw [← (C.basis n).sum_repr x]
      simp only [map_sum, map_smul, he, Module.Basis.repr_self, Finsupp.coe_finsetSum,
        Finset.sum_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply, Fin.cast_inj]
      simp
    have hcomm : (e.hom.f n).hom ((C.complex.d (n + 1) n).hom (C.basis (n + 1) j)) =
        (D.complex.d (n + 1) n).hom (D.basis (n + 1) (Fin.cast (h (n + 1)) j)) := by
      rw [← he, ← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← LinearMap.comp_apply,
        ← ModuleCat.hom_comp, e.hom.comm]
    change MulOpposite.unop ((C.basis n).repr _ k) = MulOpposite.unop ((D.basis n).repr _ _)
    rw [hrepr, hcomm]
  · rintro ⟨h, hd⟩
    refine ⟨h, HomologicalComplex.Hom.isoOfComponents (fun n =>
      ((C.basis n).equiv (D.basis n) (finCongr (h n))).toModuleIso) ?_, fun n i => ?_⟩
    · rintro _ n rfl
      refine ModuleCat.hom_ext ((C.basis (n + 1)).ext fun j => ?_)
      have hk (k) : (C.basis n).repr ((C.complex.d (n + 1) n).hom (C.basis (n + 1) j)) k =
          (D.basis n).repr ((D.complex.d (n + 1) n).hom (D.basis (n + 1) (Fin.cast (h (n + 1)) j)))
            (Fin.cast (h n) k) := MulOpposite.unop_injective (hd n k j)
      change (D.complex.d (n + 1) n).hom ((C.basis (n + 1)).equiv (D.basis (n + 1))
          (finCongr (h (n + 1))) (C.basis (n + 1) j)) =
        (C.basis n).equiv (D.basis n) (finCongr (h n))
          ((C.complex.d (n + 1) n).hom (C.basis (n + 1) j))
      rw [Module.Basis.equiv_apply, ← (C.basis n).sum_repr ((C.complex.d (n + 1) n).hom _),
        ← (D.basis n).sum_repr ((D.complex.d (n + 1) n).hom _), map_sum]
      refine ((finCongr (h n)).sum_comp _).symm.trans (Finset.sum_congr rfl fun k _ => ?_)
      rw [map_smul, Module.Basis.equiv_apply, hk]
      rfl
    · exact (C.basis n).equiv_apply ..

/-- Being isomorphic with the bases is an equivalence relation. -/
theorem isBasedIso_equivalence : Equivalence (IsBasedIso (R := R)) where
  refl C := ⟨fun _ => rfl, Iso.refl _, fun _ _ => rfl⟩
  symm := fun {C D} ⟨h, e, he⟩ => ⟨fun n => (h n).symm, e.symm, fun n i => by
    have hi := he n (Fin.cast (h n).symm i)
    rw [Fin.cast_cast, Fin.cast_eq_self] at hi
    rw [← hi, ← LinearMap.comp_apply, ← ModuleCat.hom_comp]
    change ((e.hom ≫ e.inv).f n).hom _ = _
    rw [e.hom_inv_id]
    rfl⟩
  trans := fun ⟨h, e, he⟩ ⟨h', e', he'⟩ => ⟨fun n => (h n).trans (h' n), e.trans e', fun n i => by
    change (e'.hom.f n).hom ((e.hom.f n).hom _) = _
    rw [he, he']
    rfl⟩

/-- The based chain complexes whose basis vectors have degrees between `0` and `m`. -/
abbrev BoundedBy (R : Type u) [Ring R] (m : ℕ) : Type (u + 1) :=
  {D : BasedChainComplex R // ∀ n : ℤ, n < 0 ∨ m < n → D.rank n = 0}

/-- Based chain complexes with basis vectors in the degrees between `0` and `m`, up to isomorphisms
that carry bases to bases. -/
def basedIsoSetoid (R : Type u) [Ring R] (m : ℕ) : Setoid (BoundedBy R m) where
  r C D := IsBasedIso C.1 D.1
  iseqv := isBasedIso_equivalence.comap Subtype.val

end Ring

section CommRing

variable [CommRing R]

/-- The matrices of the differentials of a based chain complex whose basis vectors have degrees
between `0` and `m`. -/
def matrices {m : ℕ} (D : BoundedBy R m) : Canon.BasedChainComplex R where
  length := m
  rank i := D.1.rank i
  rank_eq_zero i hi := D.2 i (Or.inr (by exact_mod_cast hi))
  differential i := differentialMatrix D.1 i
  differential_mul i := differentialMatrix_mul D.1 i

/-- The ranks of a family of matrices, extended by zero to the negative degrees. -/
def extendedRank (B : Canon.BasedChainComplex R) : ℤ → ℕ
  | (i : ℕ) => B.rank i
  | Int.negSucc _ => 0

/-- The maps of right modules given by a family of matrices, extended by zero to the negative
degrees. -/
def extendedDifferential (B : Canon.BasedChainComplex R) : ∀ n : ℤ,
    (Fin (extendedRank B (n + 1)) → Rᵐᵒᵖ) →ₗ[Rᵐᵒᵖ] (Fin (extendedRank B n) → Rᵐᵒᵖ)
  | (i : ℕ) => ((B.differential i).map (RingEquiv.toOpposite R)).mulVecLin
  | Int.negSucc _ => 0

/-- The based complex of free right modules whose differentials have the given matrices. -/
def ofMatrices (B : Canon.BasedChainComplex R) : BoundedBy R B.length where
  val :=
    { complex := ChainComplex.of (fun n => ModuleCat.of Rᵐᵒᵖ (Fin (extendedRank B n) → Rᵐᵒᵖ))
        (fun n => ModuleCat.ofHom (extendedDifferential B n)) fun n => by
          refine ModuleCat.hom_ext ?_
          rcases n with i | i
          · change ((B.differential i).map (RingEquiv.toOpposite R)).mulVecLin ∘ₗ
              ((B.differential (i + 1)).map (RingEquiv.toOpposite R)).mulVecLin = 0
            rw [← Matrix.mulVecLin_mul, ← Matrix.map_mul, B.differential_mul,
              Matrix.map_zero _ (map_zero _), Matrix.mulVecLin_zero]
          · exact LinearMap.zero_comp _
      rank := extendedRank B
      finite_support := ((Set.finite_Iic B.length).image Nat.cast).subset fun n hn => by
        rcases n with i | i
        · exact ⟨i, le_of_not_gt fun h => hn (B.rank_eq_zero i h), rfl⟩
        · exact absurd rfl hn
      basis n := Pi.basisFun Rᵐᵒᵖ (Fin (extendedRank B n)) }
  property n hn := by
    rcases n with i | i
    · exact B.rank_eq_zero i (by simpa [not_lt.2 (Int.natCast_nonneg i)] using hn)
    · rfl

/-- The matrices of the differentials of the complex with given matrices. -/
theorem differentialMatrix_ofMatrices (B : Canon.BasedChainComplex R) (i : ℕ) :
    differentialMatrix (ofMatrices B).1 i = B.differential i := by
  have hd : (ofMatrices B).1.complex.d ((i : ℤ) + 1) i =
      ModuleCat.ofHom (extendedDifferential B i) :=
    ChainComplex.of_d (fun n => ModuleCat.of Rᵐᵒᵖ (Fin (extendedRank B n) → Rᵐᵒᵖ))
      (fun n => ModuleCat.ofHom (extendedDifferential B n)) i
  refine Matrix.ext fun (k : Fin (B.rank i)) (j : Fin (B.rank (i + 1))) => ?_
  change MulOpposite.unop ((((ofMatrices B).1.complex.d ((i : ℤ) + 1) i).hom
    (Pi.basisFun Rᵐᵒᵖ (Fin (B.rank (i + 1))) j) : Fin (B.rank i) → Rᵐᵒᵖ) k) = _
  rw [hd]
  change MulOpposite.unop (((B.differential i).map (RingEquiv.toOpposite R)).mulVec
    (Pi.basisFun Rᵐᵒᵖ (Fin (B.rank (i + 1))) j) k) = B.differential i k j
  simp

/-- Two families of matrices with the same bound, the same ranks and the same entries are equal. -/
theorem ext_matrices {B B' : Canon.BasedChainComplex R} (hl : B.length = B'.length)
    (hr : ∀ i, B.rank i = B'.rank i) (hd : ∀ i k j, B.differential i k j =
      B'.differential i (Fin.cast (hr i) k) (Fin.cast (hr (i + 1)) j)) : B = B' := by
  obtain ⟨l, r, h, d, hh⟩ := B
  obtain ⟨l', r', h', d', hh'⟩ := B'
  obtain rfl : l = l' := hl
  obtain rfl : r = r' := funext hr
  obtain rfl : d = d' := funext fun i => Matrix.ext fun k j => hd i k j
  rfl

/-- The complex with given matrices has these matrices. -/
theorem matrices_ofMatrices (B : Canon.BasedChainComplex R) : matrices (ofMatrices B) = B :=
  ext_matrices rfl (fun _ => rfl) fun i k j =>
    congrFun (congrFun (differentialMatrix_ofMatrices B i) k) j

/-- Two families of matrices that are equal have the same entries. -/
theorem differential_congr {B B' : Canon.BasedChainComplex R} (h : B = B') (i : ℕ)
    (hi : B.rank i = B'.rank i) (hi' : B.rank (i + 1) = B'.rank (i + 1)) (k j) :
    B.differential i k j = B'.differential i (Fin.cast hi k) (Fin.cast hi' j) := by
  subst h
  rfl

/-- Two based complexes without basis vectors outside the degrees `0, …, m` are isomorphic with
their bases exactly when they have the same matrices. -/
theorem isBasedIso_iff_matrices_eq {m : ℕ} {C D : BoundedBy R m} :
    IsBasedIso C.1 D.1 ↔ matrices C = matrices D := by
  refine isBasedIso_iff.trans ⟨fun ⟨h, hd⟩ => ext_matrices rfl (fun i => h i) fun i => hd i,
    fun h => ?_⟩
  have hr (n) : C.1.rank n = D.1.rank n := by
    rcases n with i | i
    · exact congrArg (fun B => B.rank i) h
    · rw [C.2 _ (Or.inl (Int.negSucc_lt_zero i)), D.2 _ (Or.inl (Int.negSucc_lt_zero i))]
  refine ⟨hr, fun n k => ?_⟩
  rcases n with i | i
  · exact differential_congr h i _ _ k
  · exact (Fin.cast (C.2 _ (Or.inl (Int.negSucc_lt_zero i))) k).elim0

/-- A based complex whose basis vectors have degrees between `0` and `m` is isomorphic, with its
bases, to the complex of free modules with the same matrices. -/
theorem isBasedIso_ofMatrices_matrices {m : ℕ} (D : BoundedBy R m) :
    IsBasedIso (ofMatrices (matrices D)).1 D.1 :=
  (isBasedIso_iff_matrices_eq (C := ofMatrices (matrices D)) (D := D)).2 (matrices_ofMatrices _)

/-- **The two notions of a based chain complex agree.** For a commutative ring `R`, a
`Canon.BasedChainComplex R` is a bound `m` together with a `BasedChainComplex R` whose basis vectors
have degrees between `0` and `m`, the latter up to isomorphisms that carry bases to bases. -/
def basedChainComplexEquiv :
    Canon.BasedChainComplex R ≃ Σ m : ℕ, Quotient (basedIsoSetoid R m) where
  toFun B := ⟨B.length, Quotient.mk _ (ofMatrices B)⟩
  invFun D := Quotient.lift matrices (fun _ _ => isBasedIso_iff_matrices_eq.1) D.2
  left_inv := matrices_ofMatrices
  right_inv := fun ⟨_, D⟩ => Quotient.inductionOn D fun D =>
    Sigma.ext rfl (heq_of_eq (Quotient.sound (isBasedIso_ofMatrices_matrices D)))

/-- Under `basedChainComplexEquiv` the ranks of a based complex and the matrices of its
differentials are the ranks and the matrices of the family. -/
theorem basedChainComplexEquiv_symm_mk {m : ℕ} (D : BoundedBy R m) :
    basedChainComplexEquiv.symm ⟨m, Quotient.mk _ D⟩ = matrices D :=
  rfl

end CommRing

end Published.Links.BasedChainComplex
