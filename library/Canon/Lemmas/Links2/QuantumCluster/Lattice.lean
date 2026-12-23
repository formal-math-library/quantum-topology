import Canon.Cluster.FeedTransformation
import Canon.Published2.QuantumCluster.Lattice

/-!
# The monomial part of a mutation and the forms of a feed

The monomial part of a mutation is an involution for a fixed exchange matrix, and it carries the
form of the mutated feed to that of the feed.  The same holds for the symplectic double.
-/

open Cluster

namespace Published2.QuantumCluster

variable {I : Type*} [DecidableEq I]

/-- A homomorphism takes the mutation of a basis to that of its image. -/
theorem map_mutatedBasis {Λ Λ' F : Type*} [AddCommGroup Λ] [AddCommGroup Λ'] [FunLike F Λ Λ']
    [AddMonoidHomClass F Λ Λ'] (φ : F) (ε : Matrix I I ℤ) (k : I) (e : I → Λ) (i : I) :
    φ (mutatedBasis ε k e i) = mutatedBasis ε k (fun i => φ (e i)) i := by
  unfold mutatedBasis
  split_ifs
  · rw [map_neg]
  · rw [map_add, map_zsmul]

/-- For one exchange matrix the mutation of a basis is an involution. -/
theorem mutatedBasis_mutatedBasis {Λ : Type*} [AddCommGroup Λ] (ε : Matrix I I ℤ) (k : I)
    (e : I → Λ) : mutatedBasis ε k (mutatedBasis ε k e) = e := by
  funext i
  by_cases h : i = k <;> simp [mutatedBasis, h]

variable [Fintype I]

section CommRing

variable {R : Type*} [CommRing R]

/-- The image of a basis vector under the monomial part of a mutation. -/
theorem monomialMap_single (ε : Matrix I I ℤ) (k i : I) :
    monomialMap R ε k (Pi.single i 1) = mutatedBasis ε k (fun i => Pi.single i 1) i := by
  rw [monomialMap, Fintype.linearCombination_apply_single, one_smul]

/-- For one exchange matrix the monomial part of a mutation is an involution. -/
theorem monomialMap_involutive (ε : Matrix I I ℤ) (k : I) :
    Function.Involutive (monomialMap R ε k) :=
  LinearMap.congr_fun (f := monomialMap R ε k ∘ₗ monomialMap R ε k) (g := .id) <|
    LinearMap.pi_ext' fun i => LinearMap.ext_ring <| by
      simp only [LinearMap.comp_apply, LinearMap.coe_single, LinearMap.id_apply,
        monomialMap_single, map_mutatedBasis]
      exact congrFun (mutatedBasis_mutatedBasis ε k _) i

/-- The monomial part of a mutation for the symplectic double of a feed is an involution, for one
exchange matrix. -/
theorem doubleMonomialMap_involutive (f : RationalFeed I) (k : I) :
    Function.Involutive (doubleMonomialMap R f.ε k) := by
  have hk : f.ε k k = 0 := by
    have h : (f.ε k k : ℚ) / f.d k = 0 := self_eq_neg.1 (f.skew k k)
    exact_mod_cast (div_eq_zero_iff.1 h).resolve_right (f.d_pos k).ne'
  set τ : (I → R) →ₗ[R] (I → R) := Fintype.linearCombination R fun i =>
    if i = k then -Pi.single k 1 + ∑ j, max (-f.ε k j) 0 • Pi.single j 1 else Pi.single i 1 with hτ
  have h1 : ∀ i, i ≠ k → τ (Pi.single i 1) = Pi.single i 1 := fun i hi => by
    rw [hτ, Fintype.linearCombination_apply_single, one_smul, if_neg hi]
  have h2 : τ (Pi.single k 1) = -Pi.single k 1 + ∑ j, max (-f.ε k j) 0 • Pi.single j 1 := by
    rw [hτ, Fintype.linearCombination_apply_single, one_smul, if_pos rfl]
  have h : Function.Involutive τ := LinearMap.congr_fun (f := τ ∘ₗ τ) (g := .id) <|
    LinearMap.pi_ext' fun i => LinearMap.ext_ring <| by
      simp only [LinearMap.comp_apply, LinearMap.coe_single, LinearMap.id_apply]
      by_cases hi : i = k
      · rw [hi, h2, map_add, map_neg, h2, map_sum]
        have h3 : ∀ j, τ (max (-f.ε k j) 0 • Pi.single j 1) = max (-f.ε k j) 0 • Pi.single j 1 :=
          fun j => by
            by_cases hj : j = k
            · simp [hj, hk]
            · rw [map_zsmul, h1 j hj]
        simp only [h3]
        abel
      · rw [h1 i hi, h1 i hi]
  exact fun x => Prod.ext (monomialMap_involutive f.ε k x.1) (h x.2)

end CommRing

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The form of a feed in coordinates: `∑ u i v j ε i j / d j`. -/
theorem latticeForm_apply (f : RationalFeed I) (u v : I → R) :
    latticeForm R f u v = ∑ i, ∑ j, u i * algebraMap ℚ R (f.ε i j / f.d j) * v j := by
  rw [latticeForm, Matrix.toBilin'_apply]
  rfl

/-- The form of the symplectic double in coordinates. -/
theorem doubleForm_apply (f : RationalFeed I) (x y : (I → R) × (I → R)) :
    doubleForm R f x y = latticeForm R f x.1 y.1 +
      ∑ i, algebraMap ℚ R (f.d i)⁻¹ * (x.1 i * y.2 i - x.2 i * y.1 i) := by
  simp only [doubleForm, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.BilinForm.comp_apply,
    LinearMap.fst_apply, LinearMap.snd_apply, Matrix.toBilin'_apply', Matrix.mulVec_diagonal,
    add_sub_assoc, dotProduct, ← Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The form of the symplectic double has no radical. -/
theorem ker_doubleForm (f : RationalFeed I) : LinearMap.ker (doubleForm R f) = ⊥ := by
  have hu : ∀ i, IsUnit (algebraMap ℚ R (f.d i)⁻¹) := fun i =>
    (IsUnit.mk0 _ (inv_ne_zero (f.d_pos i).ne')).map _
  refine (Submodule.eq_bot_iff _).2 fun x hx => ?_
  have h1 : x.1 = 0 := funext fun i => by
    have h := DFunLike.congr_fun (LinearMap.mem_ker.1 hx) (0, Pi.single i 1)
    rw [doubleForm_apply] at h
    simpa [Pi.single_apply, (hu i).mul_right_eq_zero] using h
  refine Prod.ext h1 (funext fun i => ?_)
  have h := DFunLike.congr_fun (LinearMap.mem_ker.1 hx) (Pi.single i 1, 0)
  rw [doubleForm_apply, h1] at h
  simpa [Pi.single_apply, (hu i).mul_right_eq_zero] using h

/-- The form of a feed at two basis vectors. -/
theorem latticeForm_single (f : RationalFeed I) (i j : I) :
    latticeForm R f (Pi.single i 1) (Pi.single j 1) = algebraMap ℚ R (f.ε i j / f.d j) :=
  Matrix.toBilin'_single _ i j

omit [DecidableEq I] [Fintype I] in
/-- The form of the mutated feed at two basis vectors, computed in the lattice of the feed. -/
theorem mutation_entry [Finite I] (f : RationalFeed I) {k i j : I} (hi : i ≠ k) (hj : j ≠ k) :
    ((RationalFeed.ClusterTransformation.mutation f k).ε i j : ℚ) / f.d j = f.ε i j / f.d j +
      (max (f.ε i k) 0 : ℤ) * (f.ε k j / f.d j) + (max (f.ε j k) 0 : ℤ) * (f.ε i k / f.d k) := by
  have hm : ∀ a : ℤ, ((max a 0 : ℤ) : ℚ) = (|(a : ℚ)| + a) / 2 := fun a => by
    rw [eq_div_iff two_ne_zero]
    exact_mod_cast (by grind : max a 0 * 2 = |a| + a)
  have h1 := f.skew j k
  have h2 := RationalFeed.ClusterTransformation.d_mul_abs_ε f j k
  have hj0 := (f.d_pos j).ne'
  have hk0 := (f.d_pos k).ne'
  simp only [RationalFeed.ClusterTransformation.mutation,
    RationalFeed.ClusterTransformation.mutationMatrix, Matrix.of_apply, hi, hj, or_self, if_false]
  rw [Int.cast_add, Int.cast_div (RationalFeed.ClusterTransformation.two_dvd_abs_mul_add _ _)
    (by norm_num)]
  push_cast [hm]
  field_simp at h1 h2 ⊢
  linear_combination -(f.ε i k : ℚ) * (h1 + h2)

/-- The monomial part of a mutation carries the form of the mutated feed to that of the feed. -/
theorem latticeForm_monomialMap (f : RationalFeed I) (k : I) (u v : I → R) :
    latticeForm R f (monomialMap R f.ε k u) (monomialMap R f.ε k v) =
      latticeForm R (RationalFeed.ClusterTransformation.mutation f k) u v := by
  have h : (latticeForm R f).comp (monomialMap R f.ε k) (monomialMap R f.ε k) =
      latticeForm R (RationalFeed.ClusterTransformation.mutation f k) := by
    refine LinearMap.BilinForm.ext_basis (Pi.basisFun R I) fun i j => ?_
    rw [LinearMap.BilinForm.comp_apply, Pi.basisFun_apply, Pi.basisFun_apply, monomialMap_single,
      monomialMap_single, latticeForm_single]
    change _ = algebraMap ℚ R
      ((RationalFeed.ClusterTransformation.mutation f k).ε i j / f.d j)
    have hk : (f.ε k k : ℚ) / f.d k = 0 := self_eq_neg.1 (f.skew k k)
    have hc : ∀ i j, i = k ∨ j = k →
        ((RationalFeed.ClusterTransformation.mutation f k).ε i j : ℚ) = -f.ε i j := fun i j h => by
      simp [RationalFeed.ClusterTransformation.mutation,
        RationalFeed.ClusterTransformation.mutationMatrix, h]
    by_cases hi : i = k <;> by_cases hj : j = k <;>
      simp only [mutatedBasis, hi, hj, if_true, if_false, map_neg, map_add, map_zsmul,
        LinearMap.neg_apply, LinearMap.add_apply, LinearMap.smul_apply, latticeForm_single, hk] <;>
      simp only [zsmul_eq_mul, ← map_intCast (algebraMap ℚ R), ← map_mul, ← map_neg, ← map_add] <;>
      refine congrArg _ ?_
    · rw [hc k k (Or.inl rfl), neg_div, hk, neg_neg, neg_zero]
    · rw [hc k j (Or.inl rfl), neg_zero, mul_zero, add_zero, neg_div]
    · rw [hc i k (Or.inr rfl), mul_zero, add_zero, neg_div]
    · rw [mutation_entry f hi hj, mul_zero, add_zero]
  exact DFunLike.congr_fun (DFunLike.congr_fun h u) v

/-- The monomial part of a mutation carries the radical of the form of the mutated feed onto the
radical of the form of the feed. -/
theorem map_monomialMap_radical (f : RationalFeed I) (k : I) :
    (LinearMap.ker (latticeForm R (RationalFeed.ClusterTransformation.mutation f k))).map
      (LinearEquiv.ofInvolutive _ (monomialMap_involutive (R := R) f.ε k) : (I → R) →ₗ[R] (I → R)) =
        LinearMap.ker (latticeForm R f) := by
  ext w
  constructor
  · rintro ⟨v, hv, rfl⟩
    refine LinearMap.ext fun u => ?_
    have h := latticeForm_monomialMap (R := R) f k v (monomialMap R f.ε k u)
    rw [monomialMap_involutive f.ε k u, LinearMap.mem_ker.1 hv] at h
    exact h
  · refine fun hw => ⟨monomialMap R f.ε k w, LinearMap.ext fun u => ?_,
      monomialMap_involutive f.ε k w⟩
    rw [← latticeForm_monomialMap, monomialMap_involutive f.ε k w, LinearMap.mem_ker.1 hw]
    rfl

/-- The monomial part of a mutation takes the quasidual basis to the quasidual basis. -/
theorem pairing_mutation (f : RationalFeed I) (k : I) (u b : I → R) :
    let P : LinearMap.BilinForm R (I → R) :=
      Matrix.toBilin' (Matrix.diagonal fun i => algebraMap ℚ R (f.d i)⁻¹)
    P (doubleMonomialMap R f.ε k (u, b)).1 (doubleMonomialMap R f.ε k (u, b)).2 = P u b := by
  intro P
  have hP : ∀ i j, P (Pi.single i 1) (Pi.single j 1) = algebraMap ℚ R (if i = j then (f.d i)⁻¹ else 0) :=
    fun i j => by
      rw [Matrix.toBilin'_single, Matrix.diagonal_apply]
      split_ifs <;> simp
  let τ : (I → R) →ₗ[R] (I → R) := Fintype.linearCombination R fun i =>
    if i = k then -Pi.single k 1 + ∑ j, max (-f.ε k j) 0 • Pi.single j 1 else Pi.single i 1
  have h : P.comp (monomialMap R f.ε k) τ = P := by
    refine LinearMap.BilinForm.ext_basis (Pi.basisFun R I) fun i j => ?_
    rw [LinearMap.BilinForm.comp_apply, Pi.basisFun_apply, Pi.basisFun_apply, monomialMap_single,
      hP, Fintype.linearCombination_apply_single, one_smul]
    have hk : f.ε k k = 0 := by
      have h : (f.ε k k : ℚ) / f.d k = 0 := self_eq_neg.1 (f.skew k k)
      exact_mod_cast (div_eq_zero_iff.1 h).resolve_right (f.d_pos k).ne'
    by_cases hi : i = k <;> by_cases hj : j = k <;>
      simp only [mutatedBasis, hi, hj, if_true, if_false, map_neg, map_add, map_zsmul, map_sum,
        LinearMap.neg_apply, LinearMap.add_apply, LinearMap.smul_apply, hP] <;>
      simp only [zsmul_eq_mul, ← map_intCast (algebraMap ℚ R), ← map_mul, ← map_neg, ← map_add, ← map_sum] <;>
      refine congrArg _ ?_
    · simp [hk]
    · simp [Ne.symm hj]
    · have h0 : (f.ε i k : ℚ) * (f.d k)⁻¹ = -f.ε k i * (f.d i)⁻¹ := by
        rw [neg_mul, ← div_eq_mul_inv, ← div_eq_mul_inv, f.skew i k]
      have h1 : max (f.ε i k : ℚ) 0 * (f.d k)⁻¹ = max (-f.ε k i : ℚ) 0 * (f.d i)⁻¹ := by
        rw [max_mul_of_nonneg _ _ (inv_pos.2 (f.d_pos k)).le, h0,
          max_mul_of_nonneg _ _ (inv_pos.2 (f.d_pos i)).le, zero_mul, zero_mul]
      simp [hk, mul_add, Finset.sum_add_distrib, h1]
    · simp [Ne.symm hj]
  exact DFunLike.congr_fun (DFunLike.congr_fun h u) b

/-- The monomial part of a mutation carries the form of the symplectic double of the mutated feed to
that of the feed. -/
theorem doubleForm_doubleMonomialMap (f : RationalFeed I) (k : I) (x y : (I → R) × (I → R)) :
    doubleForm R f (doubleMonomialMap R f.ε k x) (doubleMonomialMap R f.ε k y) =
      doubleForm R (RationalFeed.ClusterTransformation.mutation f k) x y := by
  have hs : ∀ u v : I → R, Matrix.toBilin' (Matrix.diagonal fun i => algebraMap ℚ R (f.d i)⁻¹) u v =
      Matrix.toBilin' (Matrix.diagonal fun i => algebraMap ℚ R (f.d i)⁻¹) v u := fun u v => by
    simp only [Matrix.toBilin'_apply', Matrix.mulVec_diagonal, dotProduct]
    exact Finset.sum_congr rfl fun i _ => by ring
  exact congrArg₂ (· - ·) (congrArg₂ (· + ·) (latticeForm_monomialMap f k x.1 y.1)
    (pairing_mutation f k x.1 y.2)) (((hs _ _).trans (pairing_mutation f k y.1 x.2)).trans (hs _ _))

end Published2.QuantumCluster
