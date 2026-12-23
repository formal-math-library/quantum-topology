/-
The dimension of the centres of a finite conformal net.
-/
import Canon.Lemmas.ConformalNet.Decomposition
import Canon.Lemmas.FieldTheoryResults.ConformalNets.TensorFinite
import Canon.Lemmas.FieldTheoryResults.ConformalNets.TensorIndex
import Mathlib.Algebra.Algebra.Subalgebra.Pi

/-!
# The centres of a finite net

The centre of the algebras of a finite conformal net has a finite dimension, which counts the
nonzero irreducible summands. It is multiplicative under tensor products.

## Main definitions

* `FurtherNotions.ConformalNets.centreRank`: the dimension of the centre.

## Main results

* `FurtherNotions.ConformalNets.centreRank_of_isDirectSum`: it is additive under direct sums.
* `FurtherNotions.ConformalNets.centreRank_tensorProduct`: it is multiplicative under tensor products.
-/

open ConformalNet VonNeumannAlgebra FieldTheoryResults.ConformalNets

noncomputable section

namespace FurtherNotions.ConformalNets

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

variable {A B T : Net}

/-- The dimension of the centre of the algebra of a net on an interval. -/
def centreRank (A : Net) : ℕ := Module.finrank ℂ (Subalgebra.center ℂ (A.alg upperHalf).Elements)

/-- Isomorphic algebras have centres of one dimension. -/
theorem finrank_center_congr {R S : Type*} [Ring R] [Ring S] [Algebra ℂ R] [Algebra ℂ S]
    (e : R ≃ₐ[ℂ] S) : Module.finrank ℂ (Subalgebra.center ℂ R) =
      Module.finrank ℂ (Subalgebra.center ℂ S) := by
  have h : (Subalgebra.center ℂ R).map (e : R →ₐ[ℂ] S) = Subalgebra.center ℂ S := by
    ext y
    simp only [Subalgebra.mem_map, Subalgebra.mem_center_iff]
    constructor
    · rintro ⟨x, hx, rfl⟩ z
      obtain ⟨w, rfl⟩ := e.surjective z
      simpa using congrArg e (hx w)
    · intro hy
      refine ⟨e.symm y, fun z => e.injective ?_, by simp⟩
      simpa using hy (e z)
  rw [← h]
  exact ((e.subalgebraMap (Subalgebra.center ℂ R)).toLinearEquiv).finrank_eq

/-- The centre of a factor consists of the scalars. -/
theorem center_eq_bot (hA : A.IsIrreducible) (I : Interval) :
    Subalgebra.center ℂ (A.alg I).Elements = ⊥ := by
  refine le_antisymm (fun z hz => ?_) bot_le
  rw [Subalgebra.mem_center_iff] at hz
  obtain ⟨k, hk⟩ := (hA I).inter_commutant.subset ⟨z.2, mem_commutant_iff.2 fun g hg =>
    congrArg Subtype.val (hz ⟨g, hg⟩)⟩
  exact ⟨k, Subtype.ext hk⟩

/-- The centre of a nonzero factor is a line. -/
theorem centreRank_eq_one (hA : A.IsIrreducible) [Nontrivial (A.alg upperHalf).Elements] :
    centreRank A = 1 := by
  rw [centreRank, center_eq_bot hA]
  exact Subalgebra.finrank_bot

/-- The centre of a zero algebra is zero. -/
theorem centreRank_eq_zero [Subsingleton (A.alg upperHalf).Elements] : centreRank A = 0 :=
  Module.finrank_zero_of_subsingleton

/-- The centre of a finite direct sum of irreducible nets. -/
theorem centreRank_of_isDirectSum {n : ℕ} {B : Fin n → Net} (h : A.IsDirectSum B)
    (hB : ∀ i, (B i).IsIrreducible) : centreRank A = ∑ i, centreRank (B i) := by
  obtain ⟨π, -, hb⟩ := h
  let e : (A.alg upperHalf).Elements ≃ₐ[ℂ] ∀ i, ((B i).alg upperHalf).Elements :=
    AlgEquiv.ofBijective (AlgHom.pi fun i => (π i upperHalf).toAlgHom) (hb upperHalf)
  let f : Subalgebra.center ℂ (∀ i, ((B i).alg upperHalf).Elements) ≃ₗ[ℂ]
      ∀ i, Subalgebra.center ℂ ((B i).alg upperHalf).Elements :=
    { toFun := fun x i => ⟨x.1 i, (Subalgebra.center_pi.le x.2) i trivial⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun y => ⟨fun i => y i, Subalgebra.center_pi.ge fun i _ => (y i).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have : ∀ i, Module.Finite ℂ (Subalgebra.center ℂ ((B i).alg upperHalf).Elements) := fun i => by
    rw [center_eq_bot (hB i)]
    infer_instance
  rw [centreRank, finrank_center_congr e, f.finrank_eq, Module.finrank_pi_fintype]
  rfl

/-- A von Neumann algebra is nonzero when its space is. -/
theorem nontrivial_elements_iff {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (M : VonNeumannAlgebra H) : Nontrivial M.toStarSubalgebra ↔ Nontrivial H := by
  refine ⟨fun h => ?_, fun h => ⟨1, 0, fun h' => one_ne_zero (congrArg Subtype.val h')⟩⟩
  by_contra hH
  rw [not_nontrivial_iff_subsingleton] at hH
  exact zero_ne_one (α := M.toStarSubalgebra) (Subtype.ext (Subsingleton.elim _ _))

/-- The algebra of a tensor product is nonzero exactly when those of both factors are. -/
theorem nontrivial_tensorProduct_iff (τ : Net.TensorProduct A B T) (I : Interval) :
    Nontrivial (T.alg I).Elements ↔
      Nontrivial (A.alg I).Elements ∧ Nontrivial (B.alg I).Elements := by
  rw [(Equiv.ofBijective _ (τ.bijective I)).nontrivial_congr]
  refine ⟨fun _ => ⟨
      (leftFactorHom (A.alg I).alg (B.alg I).alg).toStarAlgHom.toRingHom.domain_nontrivial,
      (rightFactorHom (A.alg I).alg (B.alg I).alg).toStarAlgHom.toRingHom.domain_nontrivial⟩,
    fun h => ?_⟩
  have := (nontrivial_elements_iff (A.alg I).alg).1 h.1
  have := (nontrivial_elements_iff (B.alg I).alg).1 h.2
  exact (nontrivial_elements_iff _).2 nontrivial_hilbertTensor

/-- **Centres of finite nets multiply**: their dimensions do under tensor products. -/
theorem centreRank_tensorProduct (τ : Net.TensorProduct A B T) (hA : A.IsConformal)
    (hA' : A.IsFinite) (hB : B.IsConformal) (hB' : B.IsFinite) :
    centreRank T = centreRank A * centreRank B := by
  obtain ⟨m, P, hPi, hP, hP₁⟩ := hA'.exists_centralFamily
  obtain ⟨n, Q, hQi, hQ, hQ₁⟩ := hB'.exists_centralFamily
  choose U hU hUc using fun k : Fin m × Fin n => exists_tensorProduct_isConformal
    ((P k.1).isConformal_summand hA) ((Q k.2).isConformal_summand hB)
  have hk : ∀ k : Fin m × Fin n,
      centreRank (U k) = centreRank (P k.1).summand * centreRank (Q k.2).summand := fun k => by
    have hi := isIrreducible_of_tensorProduct (hU k).some (hPi k.1).2 (hQi k.2).2
    have hn := nontrivial_tensorProduct_iff (hU k).some upperHalf
    rcases subsingleton_or_nontrivial ((P k.1).summand.alg upperHalf).Elements with h | h
    · have : Subsingleton ((U k).alg upperHalf).Elements := not_nontrivial_iff_subsingleton.1
        fun h' => not_nontrivial_iff_subsingleton.2 h (hn.1 h').1
      rw [centreRank_eq_zero, centreRank_eq_zero (A := (P k.1).summand), zero_mul]
    rcases subsingleton_or_nontrivial ((Q k.2).summand.alg upperHalf).Elements with h' | h'
    · have : Subsingleton ((U k).alg upperHalf).Elements := not_nontrivial_iff_subsingleton.1
        fun h => not_nontrivial_iff_subsingleton.2 h' (hn.1 h).2
      rw [centreRank_eq_zero, centreRank_eq_zero (A := (Q k.2).summand), mul_zero]
    have := hn.2 ⟨h, h'⟩
    rw [centreRank_eq_one hi, centreRank_eq_one (hPi k.1).2, centreRank_eq_one (hQi k.2).2]
  rw [centreRank_of_isDirectSum (isDirectSum_of_tensorProduct τ P Q hP hP₁ hQ hQ₁ U
      fun k => (hU k).some) fun l => isIrreducible_of_tensorProduct (hU _).some (hPi _).2 (hQi _).2,
    centreRank_of_isDirectSum (Net.isDirectSum_summand P hP hP₁) fun i => (hPi i).2,
    centreRank_of_isDirectSum (Net.isDirectSum_summand Q hQ hQ₁) fun j => (hQi j).2,
    finProdFinEquiv.symm.sum_comp fun k => centreRank (U k), Fintype.sum_prod_type,
    Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hk (i, j)

/-- A finite net with zero centres has zero algebras. -/
theorem subsingleton_of_centreRank_eq_zero (hA : A.IsFinite) (h : centreRank A = 0)
    (J : Interval) : Subsingleton (A.alg J).Elements := by
  obtain ⟨n, B, hB, hAB⟩ := hA
  rw [centreRank_of_isDirectSum hAB fun i => (hB i).2.1, Finset.sum_eq_zero_iff] at h
  have h₀ : ∀ i, Subsingleton ((B i).alg upperHalf).Elements := fun i => by
    by_contra hn
    rw [not_subsingleton_iff_nontrivial] at hn
    exact one_ne_zero ((centreRank_eq_one (hB i).2.1).symm.trans (h i (Finset.mem_univ i)))
  obtain ⟨π, -, hb⟩ := hAB
  have := (hb upperHalf).1.subsingleton
  exact (A.map_injective (Interval.affine J upperHalf)).subsingleton

end FurtherNotions.ConformalNets
