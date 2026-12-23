import Canon.Lemmas.GeometricCanonicalBasis.Recollement.EtaleSections
import Canon.Lemmas.StatementNotions.EtaleCohomology.LineInvariance

/-!
# Closed covers

Let an affine scheme be the union of two closed subschemes. If the first one and its intersection
with the second have the same cohomology of roots of unity, so have the whole scheme and the
second one.

## Main results

* `isTorsionEquiv_of_surjective`: closed subschemes of strictly local schemes.
* `isTorsionEquiv_of_mul_eq_zero`: closed covers.
-/

universe u v

open CategoryTheory MonoidalCategory TensorProduct ComparisonTheorems.GeometricCanonicalBasis
open Algebra.TensorProduct (includeLeft includeRight)

namespace StatementNotions.EtaleCohomology

open FunctorComplex

/-- Isomorphisms are equivalences. -/
theorem FunctorComplex.isEquivAt_of_isIso {C : Type*} [Category* C] {G : FunctorComplex.{v} C}
    {E E' : C} (f : E ⟶ E') [IsIso f] (n : ℤ) : G.IsEquivAt n f := fun x y hx hy ↦
  ⟨G.map _ (inv f) y, 0, by rw [d_map, ← hy, ← map_comp, IsIso.hom_inv_id, map_id],
    by rw [← map_comp, IsIso.inv_hom_id, map_id, map_zero, sub_zero]⟩

/-- The quotient of a local algebra is not trivial if the ideal has no units. -/
theorem nontrivial_tensorProduct_of_surjective {R A C : Type u} [CommRing R] [CommRing A]
    [CommRing C] [Algebra R A] [Algebra R C] [IsLocalRing C]
    (hA : Function.Surjective (algebraMap R A))
    (h : ∀ a : R, algebraMap R A a = 0 → ¬ IsUnit (algebraMap R C a)) : Nontrivial (C ⊗[R] A) := by
  let φ : A →ₐ[R] IsLocalRing.ResidueField C := AlgHom.liftOfSurjective (Algebra.ofId R A) hA
    (Algebra.ofId R _) fun a ha ↦ by
      change algebraMap R (IsLocalRing.ResidueField C) a = 0
      rw [IsScalarTower.algebraMap_apply R C, IsLocalRing.ResidueField.algebraMap_eq,
        IsLocalRing.residue_eq_zero_iff]
      exact h a ha
  exact (Algebra.TensorProduct.lift (IsScalarTower.toAlgHom R C (IsLocalRing.ResidueField C)) φ
    fun _ _ ↦ .all _ _).toRingHom.domain_nontrivial

namespace UnitsResolution

variable {k : Type u} [Field k] [IsAlgClosed k] (J : UnitsResolution.{u, v} k) {N : ℕ}
  (hN : (N : k) ≠ 0)

include hN

/-- A nonempty closed subscheme of a strictly local scheme has the same cohomology. -/
theorem isTorsionEquiv_of_surjective {C T : Type u} [CommRing C] [CommRing T] [Algebra k C]
    [Algebra k T] [IsLocalRing C] [HasEtaleSections C] [Nontrivial T] (f : C →ₐ[k] T)
    (hf : Function.Surjective f) : J.IsTorsionEquiv N f := by
  have : IsLocalRing T := .of_surjective' f.toRingHom hf
  have : HasEtaleSections T := hasEtaleSections_of_surjective T (f := f.toRingHom) hf
  refine (J.isTorsionEquiv_ofId_of_isLocalRing hN C).of_comp_right ?_
  rw [show f.comp (Algebra.ofId k C) = Algebra.ofId k T from Subsingleton.elim _ _]
  exact J.isTorsionEquiv_ofId_of_isLocalRing hN T

/-- **Closed covers**: let `A` and `B` be quotients of `R` such that the product of their ideals is
zero. If `B` and `B ⊗ A` have the same cohomology, so have `R` and `A`. -/
theorem isTorsionEquiv_of_mul_eq_zero {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
    [Algebra k R] [Algebra k A] [Algebra k B] [Algebra R A] [Algebra R B] [IsScalarTower k R A]
    [IsScalarTower k R B] (hA : Function.Surjective (algebraMap R A))
    (hB : Function.Surjective (algebraMap R B))
    (h : ∀ a b : R, algebraMap R A a = 0 → algebraMap R B b = 0 → a * b = 0)
    (hBA : J.IsTorsionEquiv N (includeLeft : B →ₐ[k] B ⊗[R] A)) :
    J.IsTorsionEquiv N (IsScalarTower.toAlgHom k R A) := by
  let G := (J.torsionComplex N).restrictScalars R
  have hG (n : ℤ) : IsFlasque (G.X n) := (J.isFlasque_torsionComplex N n).restrictScalars R
  let G₁ := G.cone (toTensorRight (.of R A))
  have hG₁ (n : ℤ) : IsFlasque (G₁.X n) := isFlasque_cone hG _ n
  -- strictly local quotients
  have hC (C : Type u) [CommRing C] [Algebra R C] [IsLocalRing C] [HasEtaleSections C]
      (_ : Nontrivial (C ⊗[R] A)) (n : ℤ) : G₁.IsExactAt n (.of R C) := by
    let := ((algebraMap R C).comp (algebraMap k R)).toAlgebra
    have : IsScalarTower k R C := .of_algebraMap_eq' rfl
    have h₁ : J.IsTorsionEquiv N (includeLeft : C →ₐ[k] C ⊗[R] A) :=
      J.isTorsionEquiv_of_surjective hN _ (Algebra.TensorProduct.includeLeft_surjective k C hA)
    exact (isExactAt_cone_iff _).2 ((isEquivAt_restrictScalars_iff (k := k)
      (includeLeft : C →ₐ[R] C ⊗[R] A)).2 (FlasqueComplex.isTorsionEquiv_iff.1 h₁ n))
  have key (n : ℤ) : (G₁.cone (toTensorRight (.of R B))).IsExactAt n (.of R R) := by
    refine isExactAt_of_isStrictLocalization (isFlasque_cone hG₁ _) (n₀ := -4) ?_ ?_
    · intro n hn E x
      exact Prod.ext (Prod.ext (FlasqueComplex.torsionComplex_eq_zero (by omega) _ _)
        (FlasqueComplex.torsionComplex_eq_zero (by omega) _ _))
          (Prod.ext (FlasqueComplex.torsionComplex_eq_zero (by omega) _ _)
            (FlasqueComplex.torsionComplex_eq_zero (by omega) _ _))
    · rintro E C _ _ i i' t _ _ _ _ hC' m hm hCm j -
      obtain rfl : i = i' := Algebra.algebra_ext _ _
        (@IsScalarTower.algebraMap_apply R R E _ _ _ _ i' i t)
      have := hC'.isLocalRing
      have := hC'.hasEtaleSections
      refine (isExactAt_cone_iff _).2 ?_
      change G₁.IsEquivAt j (CommAlgCat.ofHom (includeLeft : C →ₐ[R] C ⊗[R] B))
      by_cases hCA : ∀ a : R, algebraMap R A a = 0 → ¬ IsUnit (algebraMap R C a)
      · refine (hC C (nontrivial_tensorProduct_of_surjective hA hCA) _).isEquivAt ?_ _
        obtain hCB | hCB := subsingleton_or_nontrivial (C ⊗[R] B)
        · exact fun x _ ↦ ⟨0, (map_zero _).trans ((hG₁ _).eq_zero_of_subsingleton _ x).symm⟩
        · have hs := Algebra.TensorProduct.includeLeft_surjective R C hB
          have : IsLocalRing (C ⊗[R] B) := .of_surjective'
            (includeLeft : C →ₐ[R] C ⊗[R] B).toRingHom hs
          have : HasEtaleSections (C ⊗[R] B) := hasEtaleSections_of_surjective _
            (f := (includeLeft : C →ₐ[R] C ⊗[R] B).toRingHom) hs
          have := IsLocalHom.of_surjective (includeLeft : C →ₐ[R] C ⊗[R] B).toRingHom hs
          refine hC (C ⊗[R] B)
            (nontrivial_tensorProduct_of_surjective hA fun a ha h ↦ hCA a ha ?_) _
          exact (isUnit_map_iff (includeLeft : C →ₐ[R] C ⊗[R] B).toRingHom _).1 h
      · push Not at hCA
        obtain ⟨a, ha, h'⟩ := hCA
        let φ : B →ₐ[R] C := AlgHom.liftOfSurjective (Algebra.ofId R B) hB (Algebra.ofId R C)
          fun b hb ↦ h'.mul_right_eq_zero.1 <| by
            change algebraMap R C a * algebraMap R C b = 0
            rw [← map_mul, h a b ha hb, map_zero]
        let ψ : C ⊗[R] B →ₐ[R] C := Algebra.TensorProduct.lift (.id R C) φ fun _ _ ↦ .all _ _
        have : IsIso (CommAlgCat.ofHom (includeLeft : C →ₐ[R] C ⊗[R] B)) :=
          (CommAlgCat.isoMk (AlgEquiv.ofBijective (includeLeft : C →ₐ[R] C ⊗[R] B)
            ⟨fun x y hxy ↦ by simpa [ψ] using congr_arg ψ hxy,
              Algebra.TensorProduct.includeLeft_surjective R C hB⟩)).isIso_hom
        exact isEquivAt_of_isIso _ _
  have hR (n : ℤ) : G₁.IsExactAt n (.of R R) := by
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have h₁ : G₁.IsExactAt (n + 1) (.of R B) := (isExactAt_cone_iff _).2
      ((isEquivAt_restrictScalars_iff (k := k) (includeLeft : B →ₐ[R] B ⊗[R] A)).2
        (FlasqueComplex.isTorsionEquiv_iff.1 hBA _))
    exact ((isExactAt_cone_iff _).1 (key n)).isExactAt (h₁.of_iso (λ_ _).symm)
  have h₁ : J.IsTorsionEquiv N (includeLeft : R →ₐ[k] R ⊗[R] A) :=
    FlasqueComplex.isTorsionEquiv_iff.2 fun n ↦ (isEquivAt_restrictScalars_iff (k := k)
      (includeLeft : R →ₐ[R] R ⊗[R] A)).1 ((isExactAt_cone_iff _).1 (hR n))
  convert (FlasqueComplex.isTorsionEquiv_algEquiv
    ((Algebra.TensorProduct.lid R A).restrictScalars k)).comp h₁
  exact AlgHom.ext fun r ↦ by simp [Algebra.algebraMap_eq_smul_one]

end UnitsResolution

end StatementNotions.EtaleCohomology
