/-
The rank two complexes of a diagram for two sign assignments.
-/
import Canon.Khovanov.RankTwoComplex
import Canon.Lemmas.Khovanov.RankTwoSigns

/-!
# The rank two complex does not depend on the sign assignment

Two sign assignments differ by signs at the vertices of the cube, and multiplying each generator
by the sign of its vertex is an isomorphism of the complexes, which keeps the degree.

## Main results

* `KhovanovB.RankTwo.nonempty_rankTwoComplexIso_of_signs`: the complexes of modules.
* `KhovanovB.RankTwo.nonempty_rankTwoGradedComplexIso_of_signs`: the complexes of graded modules.
-/

universe u w

open CategoryTheory

namespace KhovanovB

namespace RankTwo

open Diagram

variable {R : Type u} [CommRing R] {D : PD} {σ σ' : D.State → D.Crossing → ℤ}

/-- The matrices of the cube of a diagram for two sign assignments are conjugate by signs of the
enhanced states. -/
theorem exists_rankTwoIncidence_conjugation (h t : R) (hσ : IsSignAssignment D σ)
    (hσ' : IsSignAssignment D σ') :
    ∃ η : EnhancedState D → ℤ, (∀ x, η x * η x = 1) ∧ ∀ x y,
      rankTwoIncidence h t D σ hσ x y * (η y : R) = (η x : R) * rankTwoIncidence h t D σ' hσ' x y :=
  exists_sign_conjugation EnhancedState.state (rankTwoEdgeCoeff h t D)
    (fun c x y hne => by
      by_contra hno
      exact hne (if_neg fun hh => hno ⟨hh.1, hh.2.1⟩))
    σ σ' (sign_mul_self_of_isSignAssignment hσ) (sign_mul_self_of_isSignAssignment hσ')
    hσ.2 hσ'.2

/-- Multiplying twice by a sign changes nothing. -/
theorem intCast_mul_intCast_mul {e : ℤ} (he : e * e = 1) (a : R) : (e : R) * ((e : R) * a) = a := by
  rw [← mul_assoc, ← Int.cast_mul, he, Int.cast_one, one_mul]

/-- Multiplying a function on some of the generators by signs. -/
def signTwist (η : EnhancedState D → ℤ) (hη : ∀ x, η x * η x = 1)
    (P : EnhancedState D → Prop) :
    ({x : EnhancedState D // P x} → R) ≃ₗ[R] ({x : EnhancedState D // P x} → R) where
  toFun f x := (η x.1 : R) * f x
  invFun f x := (η x.1 : R) * f x
  map_add' _ _ := funext fun _ => mul_add _ _ _
  map_smul' _ _ := funext fun _ => mul_left_comm _ _ _
  left_inv f := funext fun x => intCast_mul_intCast_mul (hη x.1) (f x)
  right_inv f := funext fun x => intCast_mul_intCast_mul (hη x.1) (f x)

/-- The twist by conjugating signs commutes with the matrices of the cube. -/
theorem vecMul_signTwist {h t : R} {hσ : IsSignAssignment D σ} {hσ' : IsSignAssignment D σ'}
    {η : EnhancedState D → ℤ} {hη : ∀ x, η x * η x = 1}
    (hη' : ∀ x y,
      rankTwoIncidence h t D σ hσ x y * (η y : R) = (η x : R) * rankTwoIncidence h t D σ' hσ' x y)
    (P Q : EnhancedState D → Prop) [DecidablePred P] (f : {x : EnhancedState D // P x} → R) :
    Matrix.vecMul (signTwist η hη P f) (Matrix.of
        fun (x : {x // P x}) (y : {y // Q y}) => rankTwoIncidence h t D σ' hσ' x.1 y.1) =
      signTwist η hη Q (Matrix.vecMul f (Matrix.of
        fun (x : {x // P x}) (y : {y // Q y}) => rankTwoIncidence h t D σ hσ x.1 y.1)) := by
  funext y
  show ∑ x, (η x.1 : R) * f x * rankTwoIncidence h t D σ' hσ' x.1 y.1 =
    (η y.1 : R) * ∑ x, f x * rankTwoIncidence h t D σ hσ x.1 y.1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [mul_left_comm (η y.1 : R), mul_comm (η y.1 : R), hη', mul_left_comm, mul_assoc]

/-- **The rank two complex does not depend on the sign assignment.** -/
theorem nonempty_rankTwoComplexIso_of_signs (h t : R) (o : D.Orientation)
    (hσ : IsSignAssignment D σ) (hσ' : IsSignAssignment D σ') :
    Nonempty (rankTwoComplex h t D o σ hσ ≅ rankTwoComplex h t D o σ' hσ') := by
  obtain ⟨η, hη, hη'⟩ := exists_rankTwoIncidence_conjugation h t hσ hσ'
  refine ⟨HomologicalComplex.Hom.isoOfComponents (fun i => (signTwist η hη
    fun x => x.height = i + (Finset.univ.filter fun c : Fin D.numCrossings =>
      D.sign o c = -1).card).toModuleIso) ?_⟩
  rintro i j rfl
  simp only [rankTwoComplex, CochainComplex.of_d]
  exact ModuleCat.hom_ext (LinearMap.ext fun f => vecMul_signTwist (hη := hη) hη' _ _ f)

variable {h t : R} {τ : Type w} [SetLike τ R] [AddSubgroupClass τ R] (𝒜 : ℤ → τ) [GradedRing 𝒜]

/-- **The graded rank two complex does not depend on the sign assignment.** -/
theorem nonempty_rankTwoGradedComplexIso_of_signs (hh : h ∈ 𝒜 2) (ht : t ∈ 𝒜 4)
    (o : D.Orientation) (hσ : IsSignAssignment D σ) (hσ' : IsSignAssignment D σ') :
    Nonempty (rankTwoGradedComplex h t 𝒜 hh ht D o σ hσ ≅
      rankTwoGradedComplex h t 𝒜 hh ht D o σ' hσ') := by
  obtain ⟨η, hη, hη'⟩ := exists_rankTwoIncidence_conjugation h t hσ hσ'
  refine ⟨HomologicalComplex.Hom.isoOfComponents (fun i => GradedModuleCatB.isoOfLinearEquiv
    (M := (rankTwoGradedComplex h t 𝒜 hh ht D o σ hσ).X i)
    (N := (rankTwoGradedComplex h t 𝒜 hh ht D o σ' hσ').X i) (signTwist η hη _)
    fun n f => ⟨fun hf x => ?_, fun hf x => ?_⟩) ?_⟩
  · simpa using! SetLike.mul_mem_graded (SetLike.intCast_mem_graded 𝒜 (η x.1)) (hf x)
  · have h1 := SetLike.mul_mem_graded (SetLike.intCast_mem_graded 𝒜 (η x.1)) (hf x)
    rw [zero_add] at h1
    exact intCast_mul_intCast_mul (hη x.1) (f x) ▸ h1
  rintro i j rfl
  simp only [rankTwoGradedComplex, CochainComplex.of_d]
  exact GradedModuleCatB.hom_ext_apply fun f => vecMul_signTwist (hη := hη) hη' _ _ f

end RankTwo

end KhovanovB
