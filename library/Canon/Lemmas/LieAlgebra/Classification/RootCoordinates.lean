/-
The roots of a root system in coordinates with respect to a base, from a finite certificate on the
Cartan matrix.
-/
import Mathlib.LinearAlgebra.RootSystem.CartanMatrix
import Mathlib.LinearAlgebra.Matrix.Cartan

/-!
# Roots in simple root coordinates

Let `b` be a base of a reduced crystallographic root system, numbered by `e : b.support ≃ Fin n`,
with Cartan matrix `A`.  A list `R` of vectors in `Fin n → ℤ` with nonnegative entries that
contains the unit vectors, is closed up to sign under the simple reflections
`c ↦ c - (∑ k, c k * A k j) • e_j`, and in which every element other than a unit vector is lowered
by a simple reflection to an element of the list, is the list of the coordinates of the positive
roots: the roots are exactly the combinations `± ∑ j, c j • α_j` with `c` in `R`.  All conditions
on `R` are decidable, so for a given Cartan matrix the list can be checked by computation.

## Main results

* `CartanMatrix.IsPositiveRootList`: the certificate.
* `RootPairing.Base.rootCombination`: the combination of the simple roots with given integer
  coefficients.
* `RootPairing.Base.exists_root_eq_rootCombination`, `RootPairing.Base.exists_root_eq_of_mem`: the
  roots are the combinations given by the list, up to sign.
* `RootPairing.Base.sum_root_eq_sum_map`: a sum over the roots as a sum over the list.
-/

open Function

namespace CartanMatrix

variable {n : ℕ}

/-- The pairing with the `j`-th simple coroot of the combination of the simple roots with
coefficients `c`, in a root system with Cartan matrix `A`. -/
def corootPairing (A : Matrix (Fin n) (Fin n) ℤ) (j : Fin n) (c : Fin n → ℤ) : ℤ :=
  ∑ k, c k * A k j

/-- The `j`-th simple reflection of a root system with Cartan matrix `A`, on the coefficients of
a combination of the simple roots. -/
def simpleReflection (A : Matrix (Fin n) (Fin n) ℤ) (j : Fin n) (c : Fin n → ℤ) : Fin n → ℤ :=
  fun i => if i = j then c i - corootPairing A j c else c i

/-- A simple reflection subtracts a multiple of a unit vector. -/
theorem simpleReflection_eq (A : Matrix (Fin n) (Fin n) ℤ) (j : Fin n) (c : Fin n → ℤ) :
    simpleReflection A j c = c - corootPairing A j c • Pi.single j 1 := by
  funext i
  by_cases h : i = j
  · subst h
    simp [simpleReflection]
  · simp [simpleReflection, h]

/-- The pairing with a simple coroot is odd. -/
theorem corootPairing_neg (A : Matrix (Fin n) (Fin n) ℤ) (j : Fin n) (c : Fin n → ℤ) :
    corootPairing A j (-c) = -corootPairing A j c := by
  simp [corootPairing, Finset.sum_neg_distrib]

/-- A simple reflection is odd. -/
theorem simpleReflection_neg (A : Matrix (Fin n) (Fin n) ℤ) (j : Fin n) (c : Fin n → ℤ) :
    simpleReflection A j (-c) = -simpleReflection A j c := by
  rw [simpleReflection_eq, simpleReflection_eq, corootPairing_neg]
  simp [sub_eq_add_neg, add_comm]

/-- A simple reflection lowers the sum of the coefficients by the pairing. -/
theorem sum_simpleReflection (A : Matrix (Fin n) (Fin n) ℤ) (j : Fin n) (c : Fin n → ℤ) :
    ∑ i, simpleReflection A j c i = ∑ i, c i - corootPairing A j c := by
  rw [simpleReflection_eq]
  simp [Finset.sum_sub_distrib, Pi.single_apply]

/-- A certificate that the list `R` consists of the positive roots, in coordinates with respect
to the simple roots, of the root system with Cartan matrix `A`: the entries are nonnegative,
the list contains the simple roots, it is closed under the simple reflections up to sign, and
every element other than a simple root is lowered by a simple reflection to an element of the
list. -/
structure IsPositiveRootList (A : Matrix (Fin n) (Fin n) ℤ) (R : List (Fin n → ℤ)) : Prop where
  nodup : R.Nodup
  nonneg : ∀ c ∈ R, ∀ i, 0 ≤ c i
  single_mem : ∀ j, Pi.single j 1 ∈ R
  closed : ∀ c ∈ R, ∀ j,
    corootPairing A j c = 0 ∨ simpleReflection A j c ∈ R ∨ -simpleReflection A j c ∈ R
  lower : ∀ c ∈ R,
    (∃ j, c = Pi.single j 1) ∨ ∃ j, 0 < corootPairing A j c ∧ simpleReflection A j c ∈ R

/-- The list of positive roots and its negative are preserved by the simple reflections. -/
theorem IsPositiveRootList.simpleReflection_mem {A : Matrix (Fin n) (Fin n) ℤ}
    {R : List (Fin n → ℤ)} (hR : IsPositiveRootList A R) {c : Fin n → ℤ} (hc : c ∈ R ∨ -c ∈ R)
    (j : Fin n) : simpleReflection A j c ∈ R ∨ -simpleReflection A j c ∈ R := by
  rcases hc with hc | hc
  · rcases hR.closed c hc j with h | h | h
    · left
      rw [simpleReflection_eq, h, zero_smul, sub_zero]
      exact hc
    · exact Or.inl h
    · exact Or.inr h
  · rcases hR.closed (-c) hc j with h | h | h
    · right
      rw [← simpleReflection_neg, simpleReflection_eq, h, zero_smul, sub_zero]
      exact hc
    · right
      rwa [← simpleReflection_neg]
    · left
      rwa [simpleReflection_neg, neg_neg] at h

end CartanMatrix

namespace RootPairing.Base

open CartanMatrix

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] {P : RootPairing ι R M N} (b : P.Base) {n : ℕ} (e : b.support ≃ Fin n)

/-- The combination of the simple roots of a base, numbered by `e`, with integer coefficients. -/
def rootCombination (c : Fin n → ℤ) : M :=
  ∑ j, c j • P.root (e.symm j)

/-- The combination of the simple roots is odd in the coefficients. -/
theorem rootCombination_neg (c : Fin n → ℤ) :
    b.rootCombination e (-c) = -b.rootCombination e c := by
  simp [rootCombination, Finset.sum_neg_distrib]

/-- The combination of the simple roots is additive in the coefficients. -/
theorem rootCombination_sub (c d : Fin n → ℤ) :
    b.rootCombination e (c - d) = b.rootCombination e c - b.rootCombination e d := by
  simp [rootCombination, sub_smul, Finset.sum_sub_distrib]

/-- The combination with coefficients a multiple of a unit vector. -/
theorem rootCombination_smul_single (z : ℤ) (j : Fin n) :
    b.rootCombination e (z • Pi.single j 1) = z • P.root (e.symm j) := by
  classical
  rw [rootCombination, Finset.sum_eq_single j]
  · simp
  · intro k _ hk
    simp [hk]
  · simp

/-- The combination with coefficients a unit vector is a simple root. -/
theorem rootCombination_single (j : Fin n) :
    b.rootCombination e (Pi.single j 1) = P.root (e.symm j) := by
  simpa using b.rootCombination_smul_single e 1 j

variable [P.IsCrystallographic]

/-- The pairing of a combination of the simple roots with a simple coroot. -/
theorem coroot'_rootCombination {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : b.cartanMatrix.reindex e e = A) (j : Fin n) (c : Fin n → ℤ) :
    P.coroot' (e.symm j) (b.rootCombination e c) = (corootPairing A j c : R) := by
  subst hA
  simp only [rootCombination, map_sum, map_zsmul, corootPairing, Matrix.reindex_apply,
    Matrix.submatrix_apply, Int.cast_sum, Int.cast_mul, cartanMatrix, cartanMatrixIn_def]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [zsmul_eq_mul]
  congr 1
  rw [← eq_intCast (algebraMap ℤ R), P.algebraMap_pairingIn]
  rfl

/-- A simple reflection of a combination of the simple roots, in coordinates. -/
theorem reflection_rootCombination {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : b.cartanMatrix.reindex e e = A) (j : Fin n) (c : Fin n → ℤ) :
    P.reflection (e.symm j) (b.rootCombination e c) =
      b.rootCombination e (simpleReflection A j c) := by
  rw [P.reflection_apply, b.coroot'_rootCombination e hA, simpleReflection_eq,
    rootCombination_sub, rootCombination_smul_single, Int.cast_smul_eq_zsmul]

variable [CharZero R]

omit [P.IsCrystallographic] in
/-- The coefficients of a combination of the simple roots are determined by it. -/
theorem rootCombination_injective : Injective (b.rootCombination e) := by
  intro c d h
  have hli : LinearIndependent R fun j : Fin n => P.root (e.symm j : ι) :=
    b.linearIndepOn_root.linearIndependent.comp e.symm e.symm.injective
  have h' : ∑ j, ((c j : R) - (d j : R)) • P.root (e.symm j : ι) = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, Int.cast_smul_eq_zsmul]
    exact sub_eq_zero.mpr h
  funext j
  have := Fintype.linearIndependent_iff.mp hli _ h' j
  exact_mod_cast sub_eq_zero.mp this

variable [Finite ι] [IsDomain R] [P.IsReduced]

/-- Every root is, up to sign, a combination of the simple roots with coefficients in a list of
positive roots for the Cartan matrix. -/
theorem exists_root_eq_rootCombination {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : b.cartanMatrix.reindex e e = A) {Rl : List (Fin n → ℤ)}
    (hR : IsPositiveRootList A Rl) (i : ι) :
    ∃ c, (c ∈ Rl ∨ -c ∈ Rl) ∧ P.root i = b.rootCombination e c := by
  refine b.induction_reflect i (p := fun i => ∃ c, (c ∈ Rl ∨ -c ∈ Rl) ∧
    P.root i = b.rootCombination e c) ?_ ?_ ?_
  · rintro i ⟨c, hc, hi⟩
    refine ⟨-c, ?_, ?_⟩
    · rw [neg_neg]
      exact hc.symm
    · rw [root_reflectionPerm, reflection_apply_self, hi, rootCombination_neg]
  · intro i hi
    refine ⟨Pi.single (e ⟨i, hi⟩) 1, Or.inl (hR.single_mem _), ?_⟩
    rw [rootCombination_single, Equiv.symm_apply_apply]
  · rintro i j ⟨c, hc, hi⟩ hj
    refine ⟨simpleReflection A (e ⟨j, hj⟩) c, hR.simpleReflection_mem hc _, ?_⟩
    rw [root_reflectionPerm, hi, ← b.reflection_rootCombination e hA, Equiv.symm_apply_apply]

omit [CharZero R] [Finite ι] [IsDomain R] [P.IsReduced] in
/-- Every element of a list of positive roots for the Cartan matrix gives a root. -/
theorem exists_root_eq_of_mem {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : b.cartanMatrix.reindex e e = A) {Rl : List (Fin n → ℤ)}
    (hR : IsPositiveRootList A Rl) {c : Fin n → ℤ} (hc : c ∈ Rl) :
    ∃ i, P.root i = b.rootCombination e c := by
  generalize hN : (∑ j, c j).toNat = N
  induction N using Nat.strong_induction_on generalizing c with
  | _ N IH =>
  rcases hR.lower c hc with ⟨j, rfl⟩ | ⟨j, hpos, hmem⟩
  · exact ⟨e.symm j, (b.rootCombination_single e j).symm⟩
  · have hlt : (∑ i, simpleReflection A j c i).toNat < N := by
      have h0 : 0 ≤ ∑ i, simpleReflection A j c i :=
        Finset.sum_nonneg fun i _ => hR.nonneg _ hmem i
      rw [sum_simpleReflection] at h0 ⊢
      omega
    obtain ⟨i, hi⟩ := IH _ hlt hmem rfl
    refine ⟨P.reflectionPerm (e.symm j) i, ?_⟩
    rw [root_reflectionPerm, hi, ← b.reflection_rootCombination e hA, reflection_same]

/-- A sum over the roots is a sum over a list of positive roots for the Cartan matrix, each
taken with both signs. -/
theorem sum_root_eq_sum_map [Fintype ι] {A : Matrix (Fin n) (Fin n) ℤ}
    (hA : b.cartanMatrix.reindex e e = A) {Rl : List (Fin n → ℤ)}
    (hR : IsPositiveRootList A Rl) {X : Type*} [AddCommMonoid X] (g : M → X) :
    ∑ i, g (P.root i) =
      (Rl.map fun c => g (b.rootCombination e c) + g (-b.rootCombination e c)).sum := by
  classical
  have himage : Finset.univ.image P.root = Rl.toFinset.image (b.rootCombination e) ∪
      Rl.toFinset.image (fun c => -b.rootCombination e c) := by
    ext m
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_union, List.mem_toFinset]
    constructor
    · rintro ⟨i, rfl⟩
      obtain ⟨c, hc | hc, hi⟩ := b.exists_root_eq_rootCombination e hA hR i
      · exact Or.inl ⟨c, hc, hi.symm⟩
      · exact Or.inr ⟨-c, hc, by rw [hi, rootCombination_neg, neg_neg]⟩
    · rintro (⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩)
      · obtain ⟨i, hi⟩ := b.exists_root_eq_of_mem e hA hR hc
        exact ⟨i, hi⟩
      · obtain ⟨i, hi⟩ := b.exists_root_eq_of_mem e hA hR hc
        exact ⟨P.reflectionPerm i i, by rw [root_reflectionPerm, reflection_apply_self, hi]⟩
  have hdisj : Disjoint (Rl.toFinset.image (b.rootCombination e))
      (Rl.toFinset.image (fun c => -b.rootCombination e c)) := by
    rw [Finset.disjoint_left]
    intro m hm hm'
    simp only [Finset.mem_image, List.mem_toFinset] at hm hm'
    obtain ⟨c, hc, rfl⟩ := hm
    obtain ⟨d, hd, hcd⟩ := hm'
    rw [← rootCombination_neg] at hcd
    have hc0 : c = 0 := by
      have := b.rootCombination_injective e hcd
      funext i
      have h1 := hR.nonneg c hc i
      have h2 := hR.nonneg d hd i
      have h3 : -d i = c i := congrFun this i
      simp only [Pi.zero_apply]
      omega
    obtain ⟨i, hi⟩ := b.exists_root_eq_of_mem e hA hR hc
    refine P.ne_zero i ?_
    rw [hi, hc0]
    simp [rootCombination]
  rw [← Finset.sum_image (f := g) (s := Finset.univ) (g := P.root)
    (fun i _ j _ h => P.root.injective h), himage, Finset.sum_union hdisj,
    Finset.sum_image fun c _ d _ h => b.rootCombination_injective e h,
    Finset.sum_image fun c _ d _ h => b.rootCombination_injective e (neg_injective h),
    ← Finset.sum_add_distrib, List.sum_toFinset _ hR.nodup]

end RootPairing.Base
