import Canon.AlgebraicTopology.SingularHomology.Excision
import Canon.Lemmas.Links3.AlgebraicTopology.ConstantCoefficients
import Canon.Lemmas.SingularHomology.SphereHomology
import Canon.Models.PuncturedEuclideanTools

/-!
# The map from the homology of a sphere to its local homology

The map `j : H_n(S^n; ℤ) → H_n(S^n, S^n ∖ z; ℤ)` of the local degree has integral coefficients. The
official map `H_n(B; E) → H_n(B, A; E)` of the long exact sequence of a pair has coefficients in a
sheaf `E` of vector spaces over a field `K`. For every field `K` and the constant sheaf `E = K` the
official map of the pair `(S^n, S^n ∖ z)` is the base change of `j` to `K`.
-/

noncomputable section

open CategoryTheory AlgebraicTopology TensorProduct

namespace Published3.Links

open ConstantCoefficients

/-- The `n`-sphere as an object of `TopCat`. -/
abbrev standardSphere (n : ℕ) : TopCat.{0} :=
  TopCat.of (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)

/-- The homology of the sphere `S^(m+1)` in degree `m` is free. -/
theorem free_singularHomology_sphere (m : ℕ) :
    Module.Free ℤ ((TopCat.singularHomology ℤ m).obj (standardSphere (m + 1))) := by
  by_cases hm : m = 0
  · subst hm
    obtain ⟨e⟩ := nonempty_singularHomology_zero_sphere_linearEquiv (ModuleCat.of ℤ ℤ)
      (Nat.succ_ne_zero 0)
    exact Module.Free.of_equiv e.symm
  · have : Subsingleton ((TopCat.singularHomology ℤ m).obj (standardSphere (m + 1))) :=
      subsingleton_singularHomology_sphere (M := ModuleCat.of ℤ ℤ) hm (Nat.succ_ne_self m).symm
    exact Module.Free.of_subsingleton ℤ _

/-- The relative homology of the sphere `S^(m+1)` modulo the complement of a point vanishes in
degree `m`. -/
theorem subsingleton_singularHomology_sphere_compl (m : ℕ) (z : standardSphere (m + 1)) :
    Subsingleton
      ((TopPair.ofSubset ({z}ᶜ : Set (standardSphere (m + 1)))).singularHomology ℤ m) := by
  let A : Set (standardSphere (m + 1)) := {z}ᶜ
  have : ContractibleSpace A := Metric.contractibleSpace_sphere_compl_singleton z
  have : PathConnectedSpace (standardSphere (m + 1)) := EuclideanSpace.pathConnectedSpace_sphere m
  have h0 : Function.Bijective (MayerVietorisExact.toSpace ℤ 0 A).hom :=
    (ConcreteCategory.isIso_iff_bijective (MayerVietorisExact.toSpace ℤ 0 A)).1
      (isIso_singularHomologyFunctor_zero_map _ _)
  cases m with
  | zero => exact PuncturedEuclidean.subsingleton_rel_zero ℤ A h0.2
  | succ k =>
    have hX : Subsingleton ((TopCat.singularHomology ℤ (k + 1)).obj (standardSphere (k + 1 + 1))) :=
      subsingleton_singularHomology_sphere (M := ModuleCat.of ℤ ℤ) (Nat.succ_ne_zero k)
        (Nat.succ_ne_self (k + 1)).symm
    have hA : Function.Injective (MayerVietorisExact.toSpace ℤ k A).hom := by
      cases k with
      | zero => exact h0.1
      | succ k =>
        have := PuncturedEuclidean.subsingleton_of_contractible ℤ (X := A) (Nat.succ_ne_zero k)
        exact Function.injective_of_subsingleton _
    refine subsingleton_of_forall_eq 0 fun c => ?_
    have h1 : (TopPair.singularHomologyδ ℤ (PuncturedEuclidean.pair A) k).hom c = 0 :=
      hA ((((PuncturedEuclidean.pair_exact_δ ℤ (PuncturedEuclidean.pair A) k) _).2 ⟨c, rfl⟩).trans
        (map_zero _).symm)
    obtain ⟨x, rfl⟩ := ((PuncturedEuclidean.pair_exact_rel ℤ (PuncturedEuclidean.pair A) k) c).1 h1
    exact (congrArg _ (@Subsingleton.elim _ hX x 0)).trans (map_zero _)

variable (K : Type) [Field K] {n : ℕ}

/-- The isomorphism `K ⊗ H_n(S^n; ℤ) ≅ H_n(S^n; K)`, with the constant sheaf `K` on the right: the
change of coefficients `ConstantCoefficients.absoluteMap`, extended linearly. -/
def sphereHomologyEquiv (n : ℕ) :
    K ⊗[ℤ] (TopCat.singularHomology ℤ n).obj (standardSphere n) ≃ₗ[K]
      ((constant K (standardSphere n)).subsetChainComplex (𝟙 _) Set.univ).homology n :=
  (isBaseChange_absoluteMap K (standardSphere n) n fun m hm => by
    subst hm
    exact free_singularHomology_sphere m).equiv

/-- The isomorphism `K ⊗ H_n(S^n, S^n ∖ z; ℤ) ≅ H_n(S^n, S^n ∖ z; K)`, with the constant sheaf `K`
on the right: the change of coefficients `ConstantCoefficients.relativeMap`, extended linearly. -/
def sphereLocalHomologyEquiv (z : standardSphere n) :
    K ⊗[ℤ] (TopCat.LocalDegreeData.spherePair z).singularHomology ℤ n ≃ₗ[K]
      (constant K (standardSphere n)).relHomology (𝟙 _) Set.univ {z}ᶜ (Set.subset_univ _) n :=
  (isBaseChange_relativeMap K ({z}ᶜ : Set (standardSphere n)) n fun m hm => by
    subst hm
    have := subsingleton_singularHomology_sphere_compl m z
    exact Module.Free.of_subsingleton ℤ _).equiv

/-- **The map from the homology of a sphere to its local homology.** For every field `K` the
official map `H_n(S^n; K) → H_n(S^n, S^n ∖ z; K)` with constant coefficients is the base change to
`K` of the integral map `j : H_n(S^n; ℤ) → H_n(S^n, S^n ∖ z; ℤ)` of the local degree, read through
the changes of coefficients. -/
theorem toRel_agreement (z : standardSphere n)
    (x : K ⊗[ℤ] (TopCat.singularHomology ℤ n).obj (standardSphere n)) :
    ((constant K (standardSphere n)).relHomologyπ (𝟙 _) (Set.subset_univ {z}ᶜ) n).hom
        (sphereHomologyEquiv K n x) =
      sphereLocalHomologyEquiv K z ((TopCat.LocalDegreeData.toRel z).hom.baseChange K x) := by
  induction x with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul c a =>
    rw [LinearMap.baseChange_tmul, sphereHomologyEquiv, sphereLocalHomologyEquiv,
      IsBaseChange.equiv_tmul, IsBaseChange.equiv_tmul, map_smul]
    exact congrArg (c • ·) (relHomologyπ_absoluteMap K ({z}ᶜ : Set (standardSphere n)) n a)

end Published3.Links
