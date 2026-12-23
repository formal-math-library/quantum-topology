/-
The topological field theory with given projectors.
-/
import Canon.Lemmas.FurtherTheory.UnitalCohFT.HomogeneityWeights

/-!
# The theory of degree zero with given projectors

A basis `P_i` of vectors orthogonal for a pairing `η` are the projectors of one Frobenius algebra
with that pairing.  Its theory of degree zero has the classes `∑_i η(P_i, P_i)^(1-g) v₁ⁱ ⋯ v_nⁱ`.

## Main definitions

* `FurtherNotions.GiventalAction.projectorTheory`: this theory.

## Main results

* `FurtherNotions.GiventalAction.projectorTheory_mul`: its projectors.
-/

open Finset ModuliIntersectionData StableMappingClass StableMappingClass.Moduli
open StableMappingClass.Recon

noncomputable section

namespace FurtherNotions.GiventalAction

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {η : LinearMap.BilinForm ℂ V} {r m : ℕ}
  (P : Module.Basis (Fin r) ℂ V) (hη : η.Nondegenerate) (hP : ∀ i j, i ≠ j → η (P i) (P j) = 0)

include hP

/-- The pairing with a vector of an orthogonal basis. -/
theorem apply_of_orthogonal (i : Fin r) (u : V) : η (P i) u = η (P i) (P i) * P.coord i u := by
  conv_lhs => rw [← P.sum_repr u, map_sum]
  rw [Finset.sum_eq_single i, map_smul, smul_eq_mul, mul_comm]
  · rfl
  · intro j _ hj
    rw [map_smul, hP i j hj.symm, smul_zero]
  · simp

include hη

/-- The vectors of an orthogonal basis have length different from zero. -/
theorem apply_self_ne_zero (i : Fin r) : η (P i) (P i) ≠ 0 := fun h =>
  P.ne_zero i (hη.1 _ fun u => by rw [apply_of_orthogonal P hP, h, zero_mul])

/-- The inverse bivector in the coordinates of an orthogonal basis. -/
theorem sum_coord_mul_coord [FiniteDimensional ℂ V] (b : Module.Basis (Fin m) ℂ V) (i j : Fin r) :
    ∑ k, P.coord i (b k) * P.coord j (η.dualBasis hη b k) =
      if i = j then (η (P i) (P i))⁻¹ else 0 := by
  have e (k : Fin m) : P.coord i (b k) =
      (η (P i) (P i))⁻¹ * (η.dualBasis hη b).repr (P i) k := by
    rw [LinearMap.BilinForm.dualBasis_repr_apply, apply_of_orthogonal P hP i (b k),
      inv_mul_cancel_left₀ (apply_self_ne_zero P hη hP i)]
  have h := congrArg (P.coord j) ((η.dualBasis hη b).sum_repr (P i))
  rw [map_sum, P.coord_apply j (P i), P.repr_self, Finsupp.single_apply] at h
  simp only [e, mul_assoc, ← Finset.mul_sum, ← smul_eq_mul ((η.dualBasis hη b).repr _ _),
    ← map_smul, h, mul_ite, mul_one, mul_zero]

omit hη hP

/-- The numbers `∑_i η(P_i, P_i)^(1-g) v₁ⁱ ⋯ v_nⁱ` of a surface of genus `g`. -/
def surfaceValue (η : LinearMap.BilinForm ℂ V) (P : Module.Basis (Fin r) ℂ V) (g n : ℕ) :
    MultilinearMap ℂ (fun _ : Fin n => V) ℂ :=
  ∑ i, η (P i) (P i) ^ (1 - (g : ℤ)) •
    (MultilinearMap.mkPiAlgebra ℂ (Fin n) ℂ).compLinearMap fun _ => P.coord i

/-- The formula for these numbers. -/
theorem surfaceValue_apply (g n : ℕ) (v : Fin n → V) :
    surfaceValue η P g n v = ∑ i, η (P i) (P i) ^ (1 - (g : ℤ)) * ∏ j, P.coord i (v j) := by
  simp [surfaceValue]

include hη hP

/-- Cutting a surface into two. -/
theorem sum_surfaceValue_mul [FiniteDimensional ℂ V] (b : Module.Basis (Fin m) ℂ V)
    (g₁ g₂ : ℕ) {n₁ n₂ : ℕ} (v : Fin (n₁ + n₂) → V) :
    ∑ k, surfaceValue η P g₁ (n₁ + 1) (Fin.snoc (fun a => v (Fin.castAdd n₂ a)) (b k)) *
        surfaceValue η P g₂ (n₂ + 1) (Fin.snoc (fun a => v (Fin.natAdd n₁ a))
          (η.dualBasis hη b k)) =
      surfaceValue η P (g₁ + g₂) (n₁ + n₂) v := by
  simp only [surfaceValue_apply, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
    Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm, Finset.sum_eq_single i]
  · have h := sum_coord_mul_coord P hη hP b i i
    have hi := apply_self_ne_zero P hη hP i
    rw [if_pos rfl] at h
    have e : η (P i) (P i) ^ (1 - ((g₁ + g₂ : ℕ) : ℤ)) = η (P i) (P i) ^ (1 - (g₁ : ℤ)) *
        η (P i) (P i) ^ (1 - (g₂ : ℤ)) * (η (P i) (P i))⁻¹ := by
      rw [← zpow_neg_one, ← zpow_add₀ hi, ← zpow_add₀ hi]
      congr 1
      push_cast
      ring
    rw [e, ← h, Fin.prod_univ_add, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  · intro j _ hj
    have h := sum_coord_mul_coord P hη hP b i j
    rw [if_neg hj.symm] at h
    rw [← mul_zero (η (P i) (P i) ^ (1 - (g₁ : ℤ)) * (∏ a, P.coord i (v (Fin.castAdd n₂ a))) *
      (η (P j) (P j) ^ (1 - (g₂ : ℤ)) * ∏ a, P.coord j (v (Fin.natAdd n₁ a)))), ← h,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  · simp

/-- Cutting a surface along a curve that does not separate it. -/
theorem sum_surfaceValue [FiniteDimensional ℂ V] (b : Module.Basis (Fin m) ℂ V) (g : ℕ) {n : ℕ}
    (v : Fin n → V) :
    ∑ k, surfaceValue η P g (n + 2) (Fin.snoc (Fin.snoc v (b k) : Fin (n + 1) → V)
      (η.dualBasis hη b k)) = surfaceValue η P (g + 1) n v := by
  simp only [surfaceValue_apply, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := sum_coord_mul_coord P hη hP b i i
  have hi := apply_self_ne_zero P hη hP i
  rw [if_pos rfl] at h
  have e : η (P i) (P i) ^ (1 - ((g + 1 : ℕ) : ℤ)) =
      η (P i) (P i) ^ (1 - (g : ℤ)) * (η (P i) (P i))⁻¹ := by
    rw [← zpow_neg_one, ← zpow_add₀ hi]
    congr 1
    push_cast
    ring
  rw [e, ← h, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by ring

omit hη hP in
/-- **The theory of degree zero** with the orthogonal projectors `P_i` and the pairing `η`. -/
def projectorTheory [FiniteDimensional ℂ V] {M : ModuliIntersectionData.{1}}
    (hM : M.IsDeligneMumford) (hs : η.IsSymm) (hη : η.Nondegenerate)
    (P : Module.Basis (Fin r) ℂ V) (hP : ∀ i j, i ≠ j → η (P i) (P j) = 0) : UnitalCohFT M V where
  isDeligneMumford := hM
  pairing := η
  pairing_isSymm := hs
  pairing_nondegenerate := hη
  unit := ∑ i, P i
  omega g n := if 2 < 2 * g + n then
    (LinearMap.toSpanSingleton ℂ (ComplexCohomology (M.space g n)) 1).compMultilinearMap
      (surfaceValue η P g n) else 0
  omega_relabel {g n} h σ v := by
    have e : surfaceValue η P g n (v ∘ σ) = surfaceValue η P g n v := by
      rw [surfaceValue_apply, surfaceValue_apply]
      exact Finset.sum_congr rfl fun i _ => congrArg _ (Equiv.prod_comp σ fun j => P.coord i (v j))
    simp [h, e]
  omega_glueSep {g n g₁ n₁ g₂ n₂} h h' h₁ h₂ {m} b v := by
    subst h h'
    simp only [show 2 < 2 * (g₁ + g₂) + (n₁ + n₂) by omega, h₁, h₂, if_true,
      LinearMap.compMultilinearMap_apply, LinearMap.toSpanSingleton_apply, map_sum, map_smul,
      map_one, smul_mul_smul_comm, mul_one, Fin.cast_eq_self, ← sum_surfaceValue_mul P hη hP b]
  omega_glueNonsep {g g' n} h h₁ {m} b v := by
    subst h
    simp [show 2 < 2 * (g' + 1) + n by omega, h₁, ← sum_surfaceValue P hη hP b]
  omega_forget {g n} h v := by
    have e : surfaceValue η P g (n + 1) (Fin.snoc v (∑ i, P i)) = surfaceValue η P g n v := by
      simp [surfaceValue_apply, Fin.prod_univ_castSucc, Finsupp.single_apply]
    simp [h, show 2 < 2 * g + (n + 1) by omega, e]
  omega_three u w := by
    have e : surfaceValue η P 0 3 ![u, w, ∑ i, P i] = η u w := by
      rw [surfaceValue_apply, ← P.sum_repr u, map_sum, LinearMap.sum_apply, P.sum_repr]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, LinearMap.smul_apply, apply_of_orthogonal P hP i w]
      simp [Fin.prod_univ_three, mul_left_comm]
    simp [e]
  omega_unstable h := if_neg (by omega)

omit hη hP in
/-- **The projectors** of this theory. -/
theorem projectorTheory_mul {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    {η : LinearMap.BilinForm ℂ V} {M : ModuliIntersectionData.{1}} (hM : M.IsDeligneMumford)
    (hs : η.IsSymm) (hη : η.Nondegenerate) (P : Module.Basis (Fin r) ℂ V)
    (hP : ∀ i j, i ≠ j → η (P i) (P j) = 0) (i j : Fin r) :
    (projectorTheory hM hs hη P hP).mul (P i) (P j) = if i = j then P i else 0 := by
  have := (intersectionFacts_of_isDeligneMumford hM).pathConnectedSpace_zero_three.nonempty
  refine (η.toDual hη).injective (LinearMap.ext fun x => ?_)
  refine FurtherTheory.CohFT.smul_one_injective (X := M.space 0 3) ?_
  refine (FurtherTheory.CohFT.omega_three_eq hM (projectorTheory hM hs hη P hP)
    (P i) (P j) x).symm.trans ?_
  have e : surfaceValue η P 0 3 ![P i, P j, x] = η (if i = j then P i else 0) x := by
    rw [surfaceValue_apply, Finset.sum_eq_single i]
    · split_ifs with h
      · simp [h, Fin.prod_univ_three, apply_of_orthogonal P hP _ x]
      · simp [Fin.prod_univ_three, Ne.symm h]
    · intro k _ hk
      simp [Fin.prod_univ_three, Finsupp.single_apply, hk.symm]
    · simp
  simp [projectorTheory, e, LinearMap.BilinForm.toDual_def]

end FurtherNotions.GiventalAction
