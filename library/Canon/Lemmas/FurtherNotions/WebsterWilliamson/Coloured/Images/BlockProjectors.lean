import Canon.StatementNotions.WebsterWilliamson.BraidStack
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Idempotents
import Mathlib.RingTheory.Smooth.Basic

/-!
# Block diagonal projectors

A block diagonal matrix that is its own square is a projector. Its ranks in the blocks are
determined by characteristic polynomials. Locally, projectors with the same ranks are conjugate
under the invertible block diagonal matrices.

## Main definitions

* `WebsterWilliamson.BlockProjector b D A`: the projectors with the same ranks as the projector to
  the span of the vectors of the standard basis with indices in `D`.

## Main results

* `WebsterWilliamson.BlockProjector.exists_smul_eq`: the conjugation.
* `WebsterWilliamson.BlockProjector.exists_map_eq`: projectors lift along ideals with square zero.
-/

open Matrix Polynomial

noncomputable section

namespace WebsterWilliamson

variable {N : ℕ}

/-- The projector to the span of some vectors of the standard basis. -/
def coordinateProjector (D : Set (Fin N)) (A : Type*) [CommRing A] : Matrix (Fin N) (Fin N) A :=
  diagonal (D.indicator 1)

section Coordinate

variable (D D' : Set (Fin N)) {A B : Type*} [CommRing A] [CommRing B]

theorem coordinateProjector_mul :
    coordinateProjector D A * coordinateProjector D' A = coordinateProjector (D ∩ D') A := by
  rw [coordinateProjector, coordinateProjector, diagonal_mul_diagonal, coordinateProjector]
  exact congrArg diagonal (Set.inter_indicator_one (M₀ := A)).symm

theorem map_coordinateProjector (f : A →+* B) :
    (coordinateProjector D A).map f = coordinateProjector D B := by
  classical
  rw [coordinateProjector, diagonal_map (map_zero f)]
  congr 1
  ext i
  by_cases h : i ∈ D <;> simp [h]

variable {D D'}

/-- The characteristic polynomial of a coordinate projector determines its rank. -/
theorem ncard_eq_of_charpoly_eq [Nontrivial A]
    (h : (coordinateProjector D A).charpoly = (coordinateProjector D' A).charpoly) :
    D.ncard = D'.ncard := by
  classical
  obtain ⟨P, hP⟩ := Ideal.exists_maximal A
  let : Field (A ⧸ P) := Ideal.Quotient.field P
  have hc (D : Set (Fin N)) : ((coordinateProjector D A).charpoly.map
      (Ideal.Quotient.mk P)).roots.count 1 = D.ncard := by
    have h₁ : (coordinateProjector D A).charpoly.map (Ideal.Quotient.mk P) =
        ((Finset.univ.val.map (D.indicator (1 : Fin N → A ⧸ P))).map fun a ↦ X - C a).prod := by
      rw [← charpoly_map, map_coordinateProjector, coordinateProjector, charpoly_diagonal,
        Multiset.map_map]
      rfl
    rw [h₁, roots_multiset_prod_X_sub_C, Multiset.count_map, Set.ncard_eq_toFinset_card',
      ← Set.filter_mem_univ_eq_toFinset]
    exact congrArg Multiset.card (Multiset.filter_congr fun i _ ↦ by
      by_cases hi : i ∈ D <;> simp [hi])
  rw [← hc, ← hc, h]

/-- Sets of indices with the same numbers of elements in each block differ by a permutation that
preserves the blocks. -/
theorem exists_perm {b : Fin N → Fin N}
    (h : ∀ c, (D ∩ b ⁻¹' {c}).ncard = (D' ∩ b ⁻¹' {c}).ncard) :
    ∃ σ : Equiv.Perm (Fin N), ∀ i, b (σ i) = b i ∧ (σ i ∈ D' ↔ i ∈ D) := by
  have e (c : Fin N × Prop) : Nonempty ({i // (b i, i ∈ D) = c} ≃ {i // (b i, i ∈ D') = c}) := by
    obtain ⟨c, p⟩ := c
    have h₁ (D : Set (Fin N)) : {i | (b i, i ∈ D) = (c, True)} = D ∩ b ⁻¹' {c} := by
      ext i
      simp [and_comm]
    have h₂ (D : Set (Fin N)) : {i | (b i, i ∈ D) = (c, False)} = b ⁻¹' {c} \ (D ∩ b ⁻¹' {c}) := by
      ext i
      simp
    refine Finite.card_eq.1 (?_ : Nat.card ↥{i | (b i, i ∈ D) = (c, p)} =
      Nat.card ↥{i | (b i, i ∈ D') = (c, p)})
    rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
    by_cases hp : p
    · rw [eq_true hp, h₁, h₁, h]
    · rw [eq_false hp, h₂, h₂, Set.ncard_sdiff Set.inter_subset_right,
        Set.ncard_sdiff Set.inter_subset_right, h]
  let e (c) := (e c).some
  refine ⟨.ofFiberEquiv e, fun i ↦ ?_⟩
  have h := Equiv.ofFiberEquiv_map e i
  exact ⟨congr(($h).1), (congr(($h).2) : (_ ∈ D') = (i ∈ D)).to_iff⟩

theorem charpoly_eq_of_ncard_eq (h : D.ncard = D'.ncard) :
    (coordinateProjector D A).charpoly = (coordinateProjector D' A).charpoly := by
  classical
  have hc (D : Set (Fin N)) : (coordinateProjector D A).charpoly =
      (X - 1) ^ D.ncard * X ^ (N - D.ncard) := by
    have h₁ : (Finset.univ.filter (· ∉ D)).card = N - D.ncard := by
      rw [← Finset.compl_filter, Finset.card_compl, Fintype.card_fin, Set.ncard_eq_toFinset_card',
        ← Set.filter_mem_univ_eq_toFinset]
    rw [coordinateProjector, charpoly_diagonal, ← h₁, Set.ncard_eq_toFinset_card',
      ← Set.filter_mem_univ_eq_toFinset, ← Finset.prod_const, ← Finset.prod_const,
      ← Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ D)]
    congr 1 <;> refine Finset.prod_congr rfl fun i hi ↦ ?_ <;> simp_all
  rw [hc, hc, h]

variable {b : Fin N → Fin N}

theorem commute_coordinateProjector {M : Matrix (Fin N) (Fin N) A}
    (hM : ∀ i j, b i ≠ b j → M i j = 0) (c : Fin N) :
    M * coordinateProjector (b ⁻¹' {c}) A = coordinateProjector (b ⁻¹' {c}) A * M := by
  classical
  ext i j
  rw [coordinateProjector, mul_diagonal, diagonal_mul]
  by_cases h : b i = b j
  · simp [Set.indicator_apply, h]
  · rw [hM i j h, mul_zero, zero_mul]

theorem mul_apply_eq_zero {M M' : Matrix (Fin N) (Fin N) A} (hM : ∀ i j, b i ≠ b j → M i j = 0)
    (hM' : ∀ i j, b i ≠ b j → M' i j = 0) (i j : Fin N) (h : b i ≠ b j) : (M * M') i j = 0 :=
  (mul_apply ..).trans <| Finset.sum_eq_zero fun l _ ↦ by
    by_cases hl : b i = b l
    · rw [hM' l j (hl ▸ h), mul_zero]
    · rw [hM i l hl, zero_mul]

end Coordinate

section Rows

variable {A : Type*} [CommRing A] (e : Matrix (Fin N) (Fin N) A) (s : Finset (Fin N))

/-- The matrix with some rows of a matrix `e`, and the other rows of `1 - e`. -/
def mixedRows : Matrix (Fin N) (Fin N) A := .of fun i ↦ if i ∈ s then e i else (1 - e) i

theorem sum_det_mixedRows : ∑ s, (mixedRows e s).det = 1 := by
  let e' : Matrix (Fin N) (Fin N) A := 1 - e
  exact (detRowAlternating.toMultilinearMap.map_add_univ e e').symm.trans
    ((congrArg det (add_sub_cancel e 1)).trans det_one)

variable {s} in
theorem mixedRows_of_mem {i : Fin N} (hi : i ∈ s) : mixedRows e s i = e i := if_pos hi

variable {s} in
theorem mixedRows_of_notMem {i : Fin N} (hi : i ∉ s) : mixedRows e s i = (1 - e) i := if_neg hi

variable {e}

theorem mixedRows_mul (he : e * e = e) :
    mixedRows e s * e = coordinateProjector (s : Set (Fin N)) A * mixedRows e s := by
  ext i j
  rw [coordinateProjector, diagonal_mul, mul_apply]
  by_cases hi : i ∈ s
  · rw [mixedRows_of_mem e hi, Set.indicator_of_mem (Finset.mem_coe.2 hi), Pi.one_apply, one_mul,
      ← mul_apply, he]
  · rw [mixedRows_of_notMem e hi, Set.indicator_of_notMem (Finset.mem_coe.not.2 hi), zero_mul,
      ← mul_apply, sub_mul, one_mul, he, sub_self, Matrix.zero_apply]

theorem mixedRows_apply_eq_zero {b : Fin N → Fin N} (he : ∀ i j, b i ≠ b j → e i j = 0)
    (i j : Fin N) (h : b i ≠ b j) : mixedRows e s i j = 0 := by
  by_cases hi : i ∈ s
  · rw [mixedRows_of_mem e hi, he i j h]
  · rw [mixedRows_of_notMem e hi, Matrix.sub_apply, he i j h,
      one_apply_ne fun h' ↦ h (congrArg b h'), sub_zero]

/-- If some rows of a projector, together with the other rows of the complementary projector, are a
basis, then their number in each block is the rank of the projector. -/
theorem charpoly_eq_of_isUnit_det {b : Fin N → Fin N} (he : e * e = e)
    (he' : ∀ i j, b i ≠ b j → e i j = 0) (h : IsUnit (mixedRows e s).det) (c : Fin N) :
    (e * coordinateProjector (b ⁻¹' {c}) A).charpoly =
      (coordinateProjector (s ∩ b ⁻¹' {c}) A).charpoly := by
  obtain ⟨g, hg⟩ := (isUnit_iff_isUnit_det _).2 h
  have h₁ : g⁻¹.1 * g.1 = 1 := g.inv_mul
  have h₂ : g.1 * g⁻¹.1 = 1 := g.mul_inv
  calc
    _ = (g⁻¹.1 * (g.1 * e * coordinateProjector (b ⁻¹' {c}) A)).charpoly := by
      rw [← mul_assoc, ← mul_assoc, h₁, one_mul]
    _ = _ := by
      rw [charpoly_mul_comm, hg, mixedRows_mul s he, mul_assoc (coordinateProjector _ _),
        commute_coordinateProjector (mixedRows_apply_eq_zero s he'), ← hg, mul_assoc, mul_assoc, h₂,
        mul_one, coordinateProjector_mul]

theorem map_mixedRows {B : Type*} [CommRing B] (f : A →+* B) :
    (mixedRows e s).map f = mixedRows (e.map f) s := by
  ext i j
  rw [map_apply]
  by_cases hi : i ∈ s
  · rw [mixedRows_of_mem _ hi, mixedRows_of_mem _ hi, map_apply]
  · rw [mixedRows_of_notMem _ hi, mixedRows_of_notMem _ hi, Matrix.sub_apply, map_sub,
      Matrix.sub_apply, map_apply, one_apply, one_apply]
    split_ifs <;> simp

/-- The ranks of a projector can be read off at the closed points. -/
theorem charpoly_eq_of_forall_isMaximal {b : Fin N → Fin N} (he : e * e = e)
    (he' : ∀ i j, b i ≠ b j → e i j = 0) {D : Set (Fin N)}
    (h : ∀ (P : Ideal A) [P.IsMaximal] (c : Fin N),
      (e * coordinateProjector (b ⁻¹' {c}) A).charpoly.map (Ideal.Quotient.mk P) =
        (coordinateProjector (D ∩ b ⁻¹' {c}) (A ⧸ P)).charpoly) (c : Fin N) :
    (e * coordinateProjector (b ⁻¹' {c}) A).charpoly =
      (coordinateProjector (D ∩ b ⁻¹' {c}) A).charpoly := by
  refine Polynomial.ext fun n ↦ sub_eq_zero.1 (eq_zero_of_localization _ fun P hP ↦ ?_)
  obtain ⟨s, hs⟩ : ∃ s, (mixedRows e s).det ∉ P := by
    by_contra! h
    exact hP.ne_top ((Ideal.eq_top_iff_one P).2 (sum_det_mixedRows e ▸ P.sum_mem fun s _ ↦ h s))
  have key {B : Type _} [CommRing B] (f : A →+* B) (hf : IsUnit (f (mixedRows e s).det)) :
      (e * coordinateProjector (b ⁻¹' {c}) A).charpoly.map f =
        (coordinateProjector (s ∩ b ⁻¹' {c}) B).charpoly := by
    rw [← charpoly_map, Matrix.map_mul, map_coordinateProjector]
    refine charpoly_eq_of_isUnit_det s ?_ (fun i j hij ↦ ?_) ?_ c
    · rw [← Matrix.map_mul, he]
    · rw [map_apply, he' i j hij, map_zero]
    · rwa [← map_mixedRows, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  let : Field (A ⧸ P) := Ideal.Quotient.field P
  have h₁ : ((s : Set (Fin N)) ∩ b ⁻¹' {c}).ncard = (D ∩ b ⁻¹' {c}).ncard :=
    ncard_eq_of_charpoly_eq (A := A ⧸ P) (by
      rw [← key _ (isUnit_iff_ne_zero.2 fun h ↦ hs (Ideal.Quotient.eq_zero_iff_mem.1 h)), h])
  have h₂ := key (algebraMap A (Localization.AtPrime P))
    (IsLocalization.map_units (M := P.primeCompl) _ ⟨_, hs⟩)
  rw [map_sub, ← coeff_map, ← coeff_map, h₂, charpoly_eq_of_ncard_eq h₁, ← charpoly_map,
    map_coordinateProjector, sub_self]

end Rows

/-- The block diagonal projectors with the same rank in each block as the projector to the span of
the vectors of the standard basis with indices in `D`. -/
@[ext]
structure BlockProjector (b : Fin N → Fin N) (D : Set (Fin N)) (A : Type*) [CommRing A] where
  /-- The matrix. -/
  matrix : Matrix (Fin N) (Fin N) A
  mul_self : matrix * matrix = matrix
  apply_eq_zero (i j : Fin N) : b i ≠ b j → matrix i j = 0
  charpoly_eq (c : Fin N) : (matrix * coordinateProjector (b ⁻¹' {c}) A).charpoly =
    (coordinateProjector (D ∩ b ⁻¹' {c}) A).charpoly

namespace BlockProjector

variable {b : Fin N → Fin N} {D : Set (Fin N)} {A B : Type*} [CommRing A] [CommRing B]

variable (b D A) in
/-- The projector to the span of the vectors of the standard basis with indices in `D`. -/
@[simps]
def coordinate : BlockProjector b D A where
  matrix := coordinateProjector D A
  mul_self := by rw [coordinateProjector_mul, Set.inter_self]
  apply_eq_zero i j h := diagonal_apply_ne _ fun h' ↦ h (congrArg b h')
  charpoly_eq c := by rw [coordinateProjector_mul]

/-- The image under a homomorphism of rings. -/
@[simps]
def map (f : A →+* B) (p : BlockProjector b D A) : BlockProjector b D B where
  matrix := p.matrix.map f
  mul_self := by rw [← Matrix.map_mul, p.mul_self]
  apply_eq_zero i j h := (congrArg f (p.apply_eq_zero i j h)).trans (map_zero f)
  charpoly_eq c := by
    rw [← map_coordinateProjector _ f, ← Matrix.map_mul, charpoly_map, p.charpoly_eq,
      ← charpoly_map, map_coordinateProjector]

/-- Invertible block diagonal matrices act by conjugation. -/
instance : MulAction (blockSubgroup b A) (BlockProjector b D A) where
  smul g p :=
    { matrix := g.1.1 * p.matrix * g⁻¹.1.1
      mul_self := by
        have : g⁻¹.1.1 * g.1.1 = 1 := g.1.inv_mul
        rw [mul_assoc, mul_assoc, ← mul_assoc g⁻¹.1.1, ← mul_assoc g⁻¹.1.1, this, one_mul,
          ← mul_assoc p.matrix, p.mul_self, mul_assoc]
      apply_eq_zero := mul_apply_eq_zero (mul_apply_eq_zero g.2 p.apply_eq_zero) g⁻¹.2
      charpoly_eq c := by
        have : g⁻¹.1.1 * g.1.1 = 1 := g.1.inv_mul
        rw [mul_assoc, commute_coordinateProjector g⁻¹.2, mul_assoc, charpoly_mul_comm, ← mul_assoc,
          mul_assoc, this, mul_one, p.charpoly_eq] }
  one_smul p := BlockProjector.ext (by
    change (1 : Matrix (Fin N) (Fin N) A) * p.matrix * (1 : blockSubgroup b A)⁻¹.1.1 = _
    rw [inv_one, one_mul]
    exact mul_one p.matrix)
  mul_smul g h p := BlockProjector.ext (by
    change (g * h).1.1 * p.matrix * (g * h)⁻¹.1.1 =
      g.1.1 * (h.1.1 * p.matrix * h⁻¹.1.1) * g⁻¹.1.1
    rw [_root_.mul_inv_rev]
    change g.1.1 * h.1.1 * p.matrix * (h⁻¹.1.1 * g⁻¹.1.1) = _
    simp only [mul_assoc])

theorem matrix_smul (g : blockSubgroup b A) (p : BlockProjector b D A) :
    (g • p).matrix = g.1.1 * p.matrix * g⁻¹.1.1 := rfl

theorem smul_eq_iff {g : blockSubgroup b A} {p q : BlockProjector b D A} :
    g • p = q ↔ g.1.1 * p.matrix = q.matrix * g.1.1 := by
  have h₁ : g⁻¹.1.1 * g.1.1 = 1 := g.1.inv_mul
  have h₂ : g.1.1 * g⁻¹.1.1 = 1 := g.1.mul_inv
  constructor
  · rintro rfl
    rw [matrix_smul, mul_assoc, h₁, mul_one]
  · intro h
    refine BlockProjector.ext ?_
    rw [matrix_smul, h, mul_assoc, h₂, mul_one]

theorem map_smul (f : A →+* B) (g : blockSubgroup b A) (p : BlockProjector b D A) :
    (g • p).map f = blockSubgroup.map b f g • p.map f := by
  refine BlockProjector.ext ?_
  rw [matrix_smul, map_matrix, matrix_smul, Matrix.map_mul, Matrix.map_mul, ← map_inv]
  rfl

/-- Locally, projectors with the same ranks are conjugate. -/
theorem exists_smul_eq {p : BlockProjector b D A} {s : Finset (Fin N)}
    (hs : IsUnit (mixedRows p.matrix s).det) :
    ∃ g : blockSubgroup b A, g • p = coordinate b D A := by
  obtain hA | hA := subsingleton_or_nontrivial A
  · exact ⟨1, BlockProjector.ext (Subsingleton.elim _ _)⟩
  have hc (c : Fin N) : ((s : Set (Fin N)) ∩ b ⁻¹' {c}).ncard = (D ∩ b ⁻¹' {c}).ncard :=
    ncard_eq_of_charpoly_eq (A := A) (by
      rw [← charpoly_eq_of_isUnit_det s p.mul_self p.apply_eq_zero hs, p.charpoly_eq])
  obtain ⟨σ, hσ⟩ := exists_perm hc
  let h := (mixedRows p.matrix s).submatrix σ.symm id
  have hh : IsUnit h.det := by
    rw [det_permute]
    exact ((Equiv.Perm.sign σ.symm).isUnit.map (Int.castRingHom A)).mul hs
  have hb (i j : Fin N) (hij : b i ≠ b j) : h i j = 0 :=
    mixedRows_apply_eq_zero s p.apply_eq_zero _ _ (by rwa [← (hσ _).1, σ.apply_symm_apply])
  let g : blockSubgroup b A := ⟨.mk'' h hh, hb⟩
  have hg : h * p.matrix = coordinateProjector D A * h := by
    ext i j
    have h₁ := congr($(mixedRows_mul s p.mul_self) (σ.symm i) j)
    rw [mul_apply, coordinateProjector, diagonal_mul] at h₁
    rw [mul_apply, coordinateProjector, diagonal_mul]
    refine h₁.trans (congrArg (· * _) ?_)
    have h₂ := (hσ (σ.symm i)).2
    rw [σ.apply_symm_apply] at h₂
    by_cases hi : i ∈ D
    · rw [Set.indicator_of_mem hi, Set.indicator_of_mem (h₂.1 hi)]
      rfl
    · rw [Set.indicator_of_notMem hi, Set.indicator_of_notMem (h₂.not.1 hi)]
  exact ⟨g, smul_eq_iff.2 hg⟩

/-- A projector that is a coordinate projector modulo an ideal with square zero is conjugate to
it. -/
theorem exists_smul_eq_of_map_eq {I : Ideal A} (hI : I ^ 2 = ⊥) {p : BlockProjector b D A}
    (hp : p.map (Ideal.Quotient.mk I) = coordinate b D (A ⧸ I)) :
    ∃ g : blockSubgroup b A, g • p = coordinate b D A := by
  classical
  have hp' : p.matrix.map (Ideal.Quotient.mk I) = coordinateProjector D (A ⧸ I) :=
    congr(($hp).matrix)
  have h : mixedRows (coordinateProjector D (A ⧸ I)) D.toFinset = 1 := by
    ext i j
    by_cases hi : i ∈ D
    · rw [mixedRows_of_mem _ (Set.mem_toFinset.2 hi), coordinateProjector, diagonal_apply,
        Set.indicator_of_mem hi, one_apply, Pi.one_apply]
    · rw [mixedRows_of_notMem _ (Set.mem_toFinset.not.2 hi), Matrix.sub_apply, coordinateProjector,
        diagonal_apply, Set.indicator_of_notMem hi, ite_self, sub_zero]
  refine exists_smul_eq (s := D.toFinset) ?_
  rw [← IsNilpotent.isUnit_quotient_mk_iff (I := I) ⟨2, hI⟩, RingHom.map_det,
    RingHom.mapMatrix_apply, map_mixedRows, hp', h, det_one]
  exact isUnit_one

/-- Projectors lift along ideals with square zero. -/
theorem exists_map_eq {I : Ideal A} (hI : I ^ 2 = ⊥) (p : BlockProjector b D (A ⧸ I)) :
    ∃ q : BlockProjector b D A, q.map (Ideal.Quotient.mk I) = p := by
  classical
  let π := Ideal.Quotient.mk I
  let R : Subring (Matrix (Fin N) (Fin N) A) :=
    { carrier := {M | ∀ i j, b i ≠ b j → M i j = 0}
      mul_mem' := mul_apply_eq_zero
      one_mem' i j h := one_apply_ne fun h' ↦ h (congrArg b h')
      add_mem' hM hM' i j h := by rw [Matrix.add_apply, hM i j h, hM' i j h, add_zero]
      zero_mem' _ _ _ := rfl
      neg_mem' hM i j h := by rw [Matrix.neg_apply, hM i j h, neg_zero] }
  choose M hM using fun i j ↦ Ideal.Quotient.mk_surjective (p.matrix i j)
  let f : R →+* Matrix (Fin N) (Fin N) (A ⧸ I) := π.mapMatrix.comp R.subtype
  have hf (M : R) (hM : M ∈ RingHom.ker f) : M ^ 2 = 0 := by
    have hM (i j : Fin N) : M.1 i j ∈ I :=
      Ideal.Quotient.eq_zero_iff_mem.1 congr(($hM : Matrix _ _ _) i j)
    refine Subtype.ext (Matrix.ext fun i j ↦ ?_)
    have h (l : Fin N) : M.1 i l * M.1 l j = 0 := by
      have := Ideal.mul_mem_mul (hM i l) (hM l j)
      rwa [← pow_two, hI, Ideal.mem_bot] at this
    rw [pow_two]
    exact (mul_apply ..).trans (Finset.sum_eq_zero fun l _ ↦ h l)
  obtain ⟨⟨e, hb⟩, he, he'⟩ := exists_isIdempotentElem_eq_of_ker_isNilpotent f
    (fun M hM ↦ ⟨2, hf M hM⟩) p.matrix
    ⟨⟨.of fun i j ↦ if b i = b j then M i j else 0, fun i j h ↦ if_neg h⟩, by
      ext i j
      by_cases h : b i = b j
      · exact (congrArg π (if_pos h)).trans (hM i j)
      · exact (congrArg π (if_neg h)).trans ((map_zero π).trans (p.apply_eq_zero i j h).symm)⟩
    p.mul_self
  replace he : e * e = e := congrArg Subtype.val he
  replace he' : e.map π = p.matrix := he'
  refine ⟨⟨e, he, hb, charpoly_eq_of_forall_isMaximal he hb fun P _ c ↦ ?_⟩, BlockProjector.ext he'⟩
  have hP : I ≤ P := fun a ha ↦ (inferInstance : P.IsPrime).mem_of_pow_mem 2 <| by
    have := Ideal.pow_mem_pow ha 2
    rw [hI, Ideal.mem_bot] at this
    exact this ▸ P.zero_mem
  have h₁ := congrArg (Polynomial.map (Ideal.Quotient.factor hP)) (p.charpoly_eq c)
  rw [← he', ← map_coordinateProjector _ π, ← Matrix.map_mul, charpoly_map, Polynomial.map_map,
    ← charpoly_map _ (Ideal.Quotient.factor hP), map_coordinateProjector] at h₁
  exact h₁

section Universal

variable {E : Type} (b : E → Fin N → Fin N) (D : E → Set (Fin N)) (A : Type) [CommRing A]

/-- The polynomials in the entries of a family of matrices that vanish for all projectors. -/
def vanishingIdeal : Ideal (MvPolynomial (E × Fin N × Fin N) A) :=
  ⨅ (B : Type) (_ : CommRing B) (_ : Algebra A B) (p : ∀ x, BlockProjector (b x) (D x) B),
    RingHom.ker (MvPolynomial.aeval (R := A) fun i : E × Fin N × Fin N ↦
      (p i.1).matrix i.2.1 i.2.2)

/-- The functions on the variety of the families of projectors. -/
abbrev UniversalRing : Type := MvPolynomial (E × Fin N × Fin N) A ⧸ vanishingIdeal b D A

variable {b D A} {B : Type} [CommRing B] [Algebra A B] (p : ∀ x, BlockProjector (b x) (D x) B)

variable (A) in
/-- The homomorphism that a family of projectors gives. -/
def lift : UniversalRing b D A →ₐ[A] B :=
  Ideal.Quotient.liftₐ _ (MvPolynomial.aeval fun i : E × Fin N × Fin N ↦
    (p i.1).matrix i.2.1 i.2.2) fun a ha ↦ by
      simp only [vanishingIdeal, Ideal.mem_iInf] at ha
      exact ha B _ _ p

theorem eq_of_lift {a a' : UniversalRing b D A} (h : ∀ (B : Type) [CommRing B] [Algebra A B]
    (p : ∀ x, BlockProjector (b x) (D x) B), lift A p a = lift A p a') : a = a' := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨a', rfl⟩ := Ideal.Quotient.mk_surjective a'
  refine Ideal.Quotient.eq.2 ?_
  simp only [vanishingIdeal, Ideal.mem_iInf]
  intro B _ _ p
  rw [RingHom.mem_ker, map_sub, sub_eq_zero]
  exact h B p

variable (b D A) in
/-- The matrices of the universal projectors. -/
def universalMatrix (x : E) : Matrix (Fin N) (Fin N) (UniversalRing b D A) :=
  .of fun i j ↦ Ideal.Quotient.mk _ (MvPolynomial.X (x, i, j))

theorem map_universalMatrix (x : E) : (universalMatrix b D A x).map (lift A p) = (p x).matrix :=
  Matrix.ext fun i j ↦ MvPolynomial.aeval_X (R := A) (fun i : E × Fin N × Fin N ↦
    (p i.1).matrix i.2.1 i.2.2) (x, i, j)

variable (b D A) in
/-- The universal projectors. -/
def universal (x : E) : BlockProjector (b x) (D x) (UniversalRing b D A) where
  matrix := universalMatrix b D A x
  mul_self := Matrix.ext fun i j ↦ eq_of_lift fun B _ _ p ↦ by
    let f := (lift A p).toRingHom
    have h : (universalMatrix b D A x * universalMatrix b D A x).map f =
        (universalMatrix b D A x).map f := by
      rw [Matrix.map_mul]
      exact congr($(map_universalMatrix p x) * $(map_universalMatrix p x)).trans
        ((p x).mul_self.trans (map_universalMatrix p x).symm)
    exact congr($h i j)
  apply_eq_zero i j h := eq_of_lift fun B _ _ p ↦ congr($(map_universalMatrix p x) i j).trans
    (((p x).apply_eq_zero i j h).trans (map_zero _).symm)
  charpoly_eq c := Polynomial.ext fun n ↦ eq_of_lift fun B _ _ p ↦ by
    let f := (lift A p).toRingHom
    have h : (universalMatrix b D A x * coordinateProjector (b x ⁻¹' {c}) _).charpoly.map f =
        (coordinateProjector (D x ∩ b x ⁻¹' {c}) _).charpoly.map f := by
      rw [← charpoly_map, Matrix.map_mul, map_coordinateProjector, ← charpoly_map,
        map_coordinateProjector, ← (p x).charpoly_eq, ← map_universalMatrix (A := A)]
      rfl
    exact (coeff_map f n).symm.trans (congr(($h).coeff n).trans (coeff_map f n))

theorem map_lift_universal (x : E) : (universal b D A x).map (lift A p).toRingHom = p x :=
  BlockProjector.ext (map_universalMatrix p x)

theorem hom_ext {f g : UniversalRing b D A →ₐ[A] B} (h : ∀ x, (universal b D A x).map f.toRingHom =
    (universal b D A x).map g.toRingHom) : f = g :=
  Ideal.Quotient.algHom_ext _ (MvPolynomial.algHom_ext fun q ↦ congr(($(h q.1)).matrix q.2.1 q.2.2))

variable (b D A) in
/-- The variety of the families of projectors is smooth. -/
theorem formallySmooth_universalRing : Algebra.FormallySmooth A (UniversalRing b D A) := by
  refine .of_comp_surjective fun B _ _ I hI f ↦ ?_
  choose p hp using fun x ↦ exists_map_eq hI ((universal b D A x).map f.toRingHom)
  refine ⟨lift A p, hom_ext fun x ↦ .trans ?_ (hp x)⟩
  exact congrArg (map (Ideal.Quotient.mk I)) (map_lift_universal p x)

end Universal

end BlockProjector


end WebsterWilliamson
