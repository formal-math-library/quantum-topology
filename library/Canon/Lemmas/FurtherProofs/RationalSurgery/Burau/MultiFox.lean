/-
The free differentials of the Artin automorphism of a braid word, in several variables.
-/
import Canon.Lemmas.Braid.WordPower
import Canon.Lemmas.FurtherProofs.RationalSurgery.Alexander.FoxCrowell
import Canon.Lemmas.FurtherProofs.RationalSurgery.Alexander.MultiFoxCrowell
import Canon.Lemmas.FurtherProofs.RationalSurgery.Braid.ArtinReverse
import Canon.Lemmas.RingTheory.AdjugateOrder

/-!
# The free differentials of the Artin automorphism of a braid word

Let `χ` be a homomorphism from the free group on `x_0, …, x_{n-1}` to a commutative group `A`.
The free differential read in `ℤ[A]` obeys a chain rule: for an endomorphism `θ` of the free
group, the differential of `θ u` with respect to `χ` is the differential of `u` with respect to
`χ ∘ θ` times the matrix of the differentials of the `θ x_k` (`Alexander.multiRow_map`).

For a braid word `w`, acting on the free group by its Artin automorphism, `Burau.foxMatrix w χ`
is the matrix of the differentials of the images of the generators: a coloured Burau matrix, the
generator `x_k` carrying the colour `χ x_k`.  It is multiplicative in `w` with the colours
carried along the word (`Burau.foxMatrix_append`), the matrix of a letter is a two-by-two block, and
the matrix of the Artin relators `x_k⁻¹ * w(x_k)` is `1 - foxMatrix w χ` up to units on the rows
(`Burau.multiMatrix_artinRelator`).  When `χ` kills the relators, `1 - foxMatrix w χ` is killed
from the right by the vector of the `χ x_k - 1` and from the left by the differential of
`x_0 ⋯ x_{n-1}`, whose entries are units.  Hence, for a group presented by the Artin relators of
`w` and a homomorphism `ψ` onto `A`, every principal cofactor of `1 - foxMatrix w χ` is
`χ x_q - 1` times an order of the Alexander module of `ψ`, up to a unit
(`Burau.associated_adjugate_one_sub_foxMatrix`).
-/

namespace FurtherProofs.RationalSurgery.Alexander

open _root_.AddMonoidAlgebra

variable {α : Type*} [DecidableEq α] {A : Type*} [AddCommGroup A]

section CrossedHom

variable {V : Type*} [AddCommGroup V] [_root_.Module (AddMonoidAlgebra ℤ A) V]
  (χ : FreeGroup α →* Multiplicative A) (f : FreeGroup α → V)
  (hf : ∀ u v, f (u * v) = f u + (single (χ u).toAdd (1 : ℤ) : AddMonoidAlgebra ℤ A) • f v)

include hf in
omit [DecidableEq α] in
/-- A crossed homomorphism vanishes at the identity. -/
theorem multiCrossedHom_one : f 1 = 0 := by
  have h := hf 1 1
  rw [mul_one, map_one, toAdd_one, ← one_def, one_smul] at h
  exact (add_eq_left.1 h.symm)

include hf in
omit [DecidableEq α] in
/-- A crossed homomorphism on an inverse: `f (u⁻¹) = -(χ u⁻¹ • f u)`. -/
theorem multiCrossedHom_inv (u : FreeGroup α) :
    f u⁻¹ = -((single (χ u⁻¹).toAdd (1 : ℤ) : AddMonoidAlgebra ℤ A) • f u) := by
  have h := hf u⁻¹ u
  rw [inv_mul_cancel, multiCrossedHom_one χ f hf] at h
  exact eq_neg_of_add_eq_zero_left h.symm

include hf in
/-- A crossed homomorphism on a free group is determined by its values on the generators,
through the free differential: `f w = ∑_j (d w)_j • f x_j`. -/
theorem multiCrossedHom_eq_sum_multiRow [Fintype α] (w : FreeGroup α) :
    f w = ∑ j, multiRow χ w j • f (FreeGroup.of j) := by
  induction w using FreeGroup.induction_on with
  | C1 => rw [multiCrossedHom_one χ f hf, multiRow_one]; simp
  | of a =>
    rw [multiRow_of, Finset.sum_eq_single a]
    · rw [Pi.single_eq_same, one_smul]
    · intro b _ hb
      rw [Pi.single_eq_of_ne hb, zero_smul]
    · intro ha
      exact absurd (Finset.mem_univ a) ha
  | inv_of a ih =>
    rw [multiCrossedHom_inv χ f hf, multiRow_inv, ih, Finset.smul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, neg_smul, mul_smul]
  | mul x y ihx ihy =>
    rw [hf, multiRow_mul, ihx, ihy, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, mul_smul]

end CrossedHom

variable [Fintype α] {ι : Type*}

/-- **The chain rule.**  For an endomorphism `θ` of the free group, the free differential of
`θ u` with respect to `χ` is the free differential of `u` with respect to `χ ∘ θ` times the
matrix of the free differentials of the images `θ x_k` of the generators. -/
theorem multiRow_map (χ : FreeGroup α →* Multiplicative A) (θ : FreeGroup α →* FreeGroup α)
    (u : FreeGroup α) :
    multiRow χ (θ u) =
      Matrix.vecMul (multiRow (χ.comp θ) u) (multiMatrix (fun k => θ (FreeGroup.of k)) χ) := by
  have h := multiCrossedHom_eq_sum_multiRow (χ.comp θ) (fun w => multiRow χ (θ w))
    (fun u v => by rw [map_mul, multiRow_mul]; rfl) u
  rw [h]
  funext j
  rw [Finset.sum_apply]
  rfl

/-- The chain rule for matrices: the matrix of the free differentials of the `θ (r i)` is the
matrix of the `r i` with respect to `χ ∘ θ` times the matrix of the `θ x_k`. -/
theorem multiMatrix_map (χ : FreeGroup α →* Multiplicative A) (θ : FreeGroup α →* FreeGroup α)
    (r : ι → FreeGroup α) :
    multiMatrix (fun i => θ (r i)) χ =
      multiMatrix r (χ.comp θ) * multiMatrix (fun k => θ (FreeGroup.of k)) χ := by
  refine Matrix.ext fun i j => ?_
  change multiRow χ (θ (r i)) j = _
  rw [multiRow_map χ θ]
  rfl

omit [Fintype α] in
/-- The matrix of the free differentials of the generators is the identity matrix. -/
theorem multiMatrix_of (χ : FreeGroup α →* Multiplicative A) :
    multiMatrix (FreeGroup.of : α → FreeGroup α) χ = 1 := by
  refine Matrix.ext fun k l => ?_
  change multiRow χ (FreeGroup.of k) l = _
  rw [multiRow_of, Matrix.one_apply, Pi.single_apply]
  simp only [eq_comm]

end FurtherProofs.RationalSurgery.Alexander

namespace FurtherProofs.RationalSurgery.Braid

open _root_.Braid

variable {n : ℕ}

/-- The Artin automorphism of a letter fixes the product of all generators. -/
theorem artinLetterEquiv_initialProd (a : Fin (n - 1) × Bool) :
    artinLetterEquiv a (initialProd n n) = initialProd n n := by
  obtain ⟨i, b⟩ := a
  have h : artinLetterEquiv (i, false) (initialProd n n) = initialProd n n := by
    rw [artinLetterEquiv_false]
    refine artinInvHom_initialProd rfl (Or.inr ?_)
    have := i.isLt
    change (i : ℕ) + 2 ≤ n
    omega
  cases b
  · exact h
  · apply (artinLetterEquiv (i, false)).injective
    rw [h]
    exact MulEquiv.symm_apply_apply (FreeGroup.artinEquiv _ _ _) (initialProd n n)

/-- The Artin automorphism of a braid word fixes the product of all generators. -/
theorem artinWordEquiv_initialProd (w : List (Fin (n - 1) × Bool)) :
    artinWordEquiv w (initialProd n n) = initialProd n n := by
  induction w with
  | nil => rfl
  | cons a w ih => rw [artinWordEquiv_cons, artinLetterEquiv_initialProd, ih]

end FurtherProofs.RationalSurgery.Braid

namespace FurtherProofs.RationalSurgery.Burau

open _root_.AddMonoidAlgebra _root_.Alexander FurtherProofs.RationalSurgery.Alexander

variable {n : ℕ} {A : Type*} [AddCommGroup A]

/-- A basis element of the group ring, with the coefficient one, is a unit. -/
theorem isUnit_single_one (a : A) : IsUnit (single a (1 : ℤ) : AddMonoidAlgebra ℤ A) :=
  IsUnit.of_mul_eq_one (single (-a) (1 : ℤ)) (by
    rw [single_mul_single, add_neg_cancel, mul_one, one_def])

/-- The free differential of the product of the first `j` generators: its entries at the
positions below `j` are units and the others vanish. -/
theorem multiRow_initialProd (χ : FreeGroup (Fin n) →* Multiplicative A) (j : ℕ) (k : Fin n) :
    ((k : ℕ) < j → IsUnit (multiRow χ (Braid.initialProd n j) k)) ∧
      (j ≤ (k : ℕ) → multiRow χ (Braid.initialProd n j) k = 0) := by
  induction j with
  | zero =>
    refine ⟨fun h => absurd h (Nat.not_lt_zero _), fun _ => ?_⟩
    rw [Braid.initialProd_zero, multiRow_one]
    rfl
  | succ j ih =>
    by_cases hjn : j < n
    · rw [Braid.initialProd_succ_of_lt hjn, multiRow_mul, multiRow_of, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, Pi.single_apply]
      refine ⟨fun h => ?_, fun h => ?_⟩
      · by_cases hk : (k : ℕ) < j
        · rw [if_neg (fun e => by rw [e] at hk; exact lt_irrefl _ hk), mul_zero, add_zero]
          exact ih.1 hk
        · have hkj : k = ⟨j, hjn⟩ := Fin.ext (show (k : ℕ) = j by omega)
          rw [if_pos hkj, mul_one, ih.2 (by omega), zero_add]
          exact isUnit_single_one _
      · have hkj : k ≠ ⟨j, hjn⟩ := fun e => by
          rw [e] at h
          exact absurd h (Nat.not_succ_le_self j)
        rw [if_neg hkj, mul_zero, add_zero]
        exact ih.2 (by omega)
    · rw [Braid.initialProd_succ_of_le (by omega)]
      exact ⟨fun _ => ih.1 (by omega), fun h => ih.2 (by omega)⟩

/-- The matrix of the free differentials, read in `ℤ[A]` along `χ`, of the images of the
generators `x_k` under the Artin automorphism of the braid word `w`: a Burau matrix of `w` in
which the generator `x_k` carries the colour `χ x_k`. -/
noncomputable def foxMatrix (w : List (Fin (n - 1) × Bool))
    (χ : FreeGroup (Fin n) →* Multiplicative A) : Matrix (Fin n) (Fin n) (AddMonoidAlgebra ℤ A) :=
  multiMatrix (fun k => Braid.artinWordEquiv w (FreeGroup.of k)) χ

/-- The matrix of the empty word is the identity. -/
theorem foxMatrix_nil (χ : FreeGroup (Fin n) →* Multiplicative A) :
    foxMatrix ([] : List (Fin (n - 1) × Bool)) χ = 1 :=
  multiMatrix_of χ

/-- The matrix of a concatenation: the matrix of the first word, with the colours carried
through the second word, times the matrix of the second word. -/
theorem foxMatrix_append (u v : List (Fin (n - 1) × Bool))
    (χ : FreeGroup (Fin n) →* Multiplicative A) :
    foxMatrix (u ++ v) χ =
      foxMatrix u (χ.comp (Braid.artinWordEquiv v).toMonoidHom) * foxMatrix v χ := by
  have h := multiMatrix_map χ (Braid.artinWordEquiv v).toMonoidHom
    (fun k => Braid.artinWordEquiv u (FreeGroup.of k))
  refine Eq.trans ?_ h
  unfold foxMatrix
  congr 1
  funext k
  exact Braid.artinWordEquiv_append u v (FreeGroup.of k)

/-- The matrix of a word with a first letter. -/
theorem foxMatrix_cons (a : Fin (n - 1) × Bool) (w : List (Fin (n - 1) × Bool))
    (χ : FreeGroup (Fin n) →* Multiplicative A) :
    foxMatrix (a :: w) χ =
      foxMatrix [a] (χ.comp (Braid.artinWordEquiv w).toMonoidHom) * foxMatrix w χ :=
  foxMatrix_append [a] w χ

/-- The chain rule for the Artin automorphism of a braid word. -/
theorem multiRow_artinWordEquiv (w : List (Fin (n - 1) × Bool))
    (χ : FreeGroup (Fin n) →* Multiplicative A) (u : FreeGroup (Fin n)) :
    multiRow χ (Braid.artinWordEquiv w u) =
      Matrix.vecMul (multiRow (χ.comp (Braid.artinWordEquiv w).toMonoidHom) u) (foxMatrix w χ) :=
  multiRow_map χ (Braid.artinWordEquiv w).toMonoidHom u

/-- The matrix of a word sends the vector of the `χ x_k - 1` to the vector of the
`χ (w x_k) - 1`. -/
theorem foxMatrix_mulVec_augVec (w : List (Fin (n - 1) × Bool))
    (χ : FreeGroup (Fin n) →* Multiplicative A) :
    (foxMatrix w χ).mulVec (augVec χ) = augVec (χ.comp (Braid.artinWordEquiv w).toMonoidHom) := by
  funext k
  change multiRow χ (Braid.artinWordEquiv w (FreeGroup.of k)) ⬝ᵥ augVec χ = _
  rw [multiRow_dotProduct_augVec]
  rfl

/-- The matrix of the free differentials of the Artin relators `x_k⁻¹ * w(x_k)`: the matrix
`1 - foxMatrix w χ` with its `k`-th row multiplied by the unit `-(χ x_k)⁻¹`. -/
theorem multiMatrix_artinRelator (w : List (Fin (n - 1) × Bool))
    (χ : FreeGroup (Fin n) →* Multiplicative A) :
    multiMatrix (Braid.artinRelator w) χ =
      Matrix.diagonal (fun k : Fin n => -single (-(χ (FreeGroup.of k)).toAdd) (1 : ℤ)) *
        (1 - foxMatrix w χ) := by
  refine Matrix.ext fun k l => ?_
  rw [Matrix.diagonal_mul, Matrix.sub_apply]
  change multiRow χ ((FreeGroup.of k)⁻¹ * Braid.artinWordEquiv w (FreeGroup.of k)) l =
    -single (-(χ (FreeGroup.of k)).toAdd) (1 : ℤ) * ((1 : Matrix (Fin n) (Fin n) _) k l -
      multiRow χ (Braid.artinWordEquiv w (FreeGroup.of k)) l)
  rw [multiRow_mul, multiRow_inv, multiRow_of, map_inv, toAdd_inv, Matrix.one_apply,
    Pi.add_apply, Pi.neg_apply, Pi.smul_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul,
    smul_eq_mul]
  simp only [eq_comm]
  ring

/-- If `χ` is trivial on the Artin relators of `w`, the Artin automorphism of `w` does not
change `χ`. -/
theorem comp_artinWordEquiv_eq_self (w : List (Fin (n - 1) × Bool))
    (χ : FreeGroup (Fin n) →* Multiplicative A) (hχ : ∀ k, χ (Braid.artinRelator w k) = 1) :
    χ.comp (Braid.artinWordEquiv w).toMonoidHom = χ := by
  refine FreeGroup.ext_hom _ _ fun k => ?_
  have h := hχ k
  rw [Braid.artinRelator, map_mul, map_inv, inv_mul_eq_one] at h
  exact h.symm

/-- If `χ` is trivial on the Artin relators of `w`, the matrix `1 - foxMatrix w χ` kills the
vector of the `χ x_k - 1`. -/
theorem one_sub_foxMatrix_mulVec_augVec (w : List (Fin (n - 1) × Bool))
    (χ : FreeGroup (Fin n) →* Multiplicative A) (hχ : ∀ k, χ (Braid.artinRelator w k) = 1) :
    (1 - foxMatrix w χ).mulVec (augVec χ) = 0 := by
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, foxMatrix_mulVec_augVec,
    comp_artinWordEquiv_eq_self w χ hχ, sub_self]

/-- If `χ` is trivial on the Artin relators of `w`, the matrix `1 - foxMatrix w χ` is killed
from the left by the free differential of the product of all the generators. -/
theorem multiRow_initialProd_vecMul_one_sub_foxMatrix (w : List (Fin (n - 1) × Bool))
    (χ : FreeGroup (Fin n) →* Multiplicative A) (hχ : ∀ k, χ (Braid.artinRelator w k) = 1) :
    Matrix.vecMul (multiRow χ (Braid.initialProd n n)) (1 - foxMatrix w χ) = 0 := by
  have h := multiRow_artinWordEquiv w χ (Braid.initialProd n n)
  rw [Braid.artinWordEquiv_initialProd, comp_artinWordEquiv_eq_self w χ hχ] at h
  rw [Matrix.vecMul_sub, Matrix.vecMul_one, ← h, sub_self]

/-- The rows of the matrix of the Artin relators and the rows of `1 - foxMatrix w χ` span the
same submodule. -/
theorem span_range_multiMatrix_artinRelator (w : List (Fin (n - 1) × Bool))
    (χ : FreeGroup (Fin n) →* Multiplicative A) :
    Submodule.span (AddMonoidAlgebra ℤ A) (Set.range (multiMatrix (Braid.artinRelator w) χ)) =
      Submodule.span (AddMonoidAlgebra ℤ A) (Set.range (1 - foxMatrix w χ)) := by
  have hrow : ∀ k : Fin n, multiMatrix (Braid.artinRelator w) χ k =
      (-single (-(χ (FreeGroup.of k)).toAdd) (1 : ℤ) : AddMonoidAlgebra ℤ A) •
        (1 - foxMatrix w χ) k := by
    intro k
    rw [multiMatrix_artinRelator]
    funext l
    rw [Matrix.diagonal_mul, Pi.smul_apply, smul_eq_mul]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    rw [SetLike.mem_coe, hrow k]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    have h : (1 - foxMatrix w χ) k =
        (-single (χ (FreeGroup.of k)).toAdd (1 : ℤ) : AddMonoidAlgebra ℤ A) •
          multiMatrix (Braid.artinRelator w) χ k := by
      rw [hrow k, smul_smul, neg_mul_neg, single_mul_single, add_neg_cancel, mul_one, ← one_def,
        one_smul]
    exact Set.mem_of_eq_of_mem h
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩))

/-- **The principal cofactors of the coloured Burau matrix of a closed braid.**  Let a group `G`
be presented by the generators `x_0, …, x_{n-1}` and the Artin relators `x_k⁻¹ * w(x_k)` of a
braid word `w`, and let `ψ` be a homomorphism of `G` onto a commutative group `A` whose group
ring `ℤ[A]` is a Noetherian domain with greatest common divisors.  If `ψ x_q - 1` and
`ψ x_{j₁} - 1` are relatively prime, then the principal cofactor at `q` of `1 - foxMatrix w χ`,
for `χ` the composite of `ψ` with the presentation, is `ψ x_q - 1` times an order of the
Alexander module of `(G, ψ)`, up to a unit. -/
theorem associated_adjugate_one_sub_foxMatrix [IsDomain (AddMonoidAlgebra ℤ A)]
    [IsGCDMonoid (AddMonoidAlgebra ℤ A)] [IsNoetherianRing (AddMonoidAlgebra ℤ A)]
    {G : Type*} [Group G] (w : List (Fin (n - 1) × Bool))
    (E : PresentedGroup (Set.range (Braid.artinRelator w)) ≃* G)
    (ψ : G →* Multiplicative A) (hψ : Function.Surjective ψ) {Δ : AddMonoidAlgebra ℤ A}
    (hΔ : Module.IsOrderB (AddMonoidAlgebra ℤ A) (MultiModule ψ hψ) Δ) (q j₁ : Fin n)
    (hrel : IsRelPrime
      (single (ψ (E (PresentedGroup.of q))).toAdd (1 : ℤ) - 1 : AddMonoidAlgebra ℤ A)
      (single (ψ (E (PresentedGroup.of j₁))).toAdd (1 : ℤ) - 1)) :
    Associated
      ((1 - foxMatrix w (ψ.comp (E.toMonoidHom.comp
        (PresentedGroup.mk (Set.range (Braid.artinRelator w)))))).adjugate q q)
      ((single (ψ (E (PresentedGroup.of q))).toAdd (1 : ℤ) - 1) * Δ) := by
  set π : FreeGroup (Fin n) →* G :=
    E.toMonoidHom.comp (PresentedGroup.mk (Set.range (Braid.artinRelator w))) with hπdef
  have hπ : Function.Surjective π :=
    surjective_comp_presentedGroup_mk (Set.range (Braid.artinRelator w)) E
  have hker : π.ker = Subgroup.normalClosure (Set.range (Braid.artinRelator w)) :=
    ker_comp_presentedGroup_mk (Set.range (Braid.artinRelator w)) E
  have hχ : ∀ k, (ψ.comp π) (Braid.artinRelator w k) = 1 :=
    comp_relator_eq_one (Braid.artinRelator w) π ψ hker
  obtain ⟨hd, hd'⟩ := (isOrder_multiModule_iff_of_isRelPrime (Braid.artinRelator w) π ψ hπ hker
    hψ (FreeGroup.of q) (FreeGroup.of j₁) hrel Δ).1 hΔ
  have hE : (multiMatrix (Braid.artinRelator w) (ψ.comp π)).elementaryIdeal 1 =
      (1 - foxMatrix w (ψ.comp π)).elementaryIdeal 1 :=
    Matrix.elementaryIdeal_eq_of_linearEquiv _ _
      (Submodule.quotEquivOfEq _ _ (span_range_multiMatrix_artinRelator w (ψ.comp π))) 1
  rw [hE] at hd hd'
  obtain _ | m := n
  · exact q.elim0
  · refine Matrix.associated_adjugate_of_isRelPrime (1 - foxMatrix w (ψ.comp π))
      (multiRow (ψ.comp π) (Braid.initialProd (m + 1) (m + 1))) (augVec (ψ.comp π))
      (multiRow_initialProd_vecMul_one_sub_foxMatrix w (ψ.comp π) hχ)
      (one_sub_foxMatrix_mulVec_augVec w (ψ.comp π) hχ) q j₁
      ((multiRow_initialProd (ψ.comp π) (m + 1) q).1 q.isLt) hrel hd hd'

end FurtherProofs.RationalSurgery.Burau
