import Canon.KLR.GrothendieckRing
import Canon.Lemmas.KTheory.GradedK0
import Canon.Lemmas.KTheory.IdemOperations

/-!
# The map of Grothendieck groups induced by restriction, from decompositions

The map `K₀(R(ν' + ν'')) → K₀(R(ν')) ⊗ K₀(R(ν''))` induced by restriction exists as soon as the
restriction of every finitely generated graded projective module decomposes into outer tensor
products of finitely generated graded projective modules, and the sum of the classes of the
factors does not depend on the decomposition.

## Main results

* `KLRAlgebra.K0.exists_isRestriction_of`: the map induced by restriction, from the existence
  of decompositions, the independence of the sum of classes, and the decompositions of products
  and shifts.
-/

universe u v

open scoped TensorProduct DirectSum LaurentPolynomial

open CategoryTheory GradedModuleCatB KTheory LaurentPolynomial

namespace KLRAlgebra

namespace K0

variable {I : Type u} {k : Type v} [Field k] (c : I → I → ℤ)
  (Q : I → I → MvPolynomial (Fin 2) k) [Fact (IsHomogeneous c Q)]

/-- The map `K₀(R(ν' + ν'')) → K₀(R(ν')) ⊗ K₀(R(ν''))` induced by restriction exists when
every finitely generated graded projective module has a restriction decomposition by finitely
generated graded projective modules, the sum `∑ₐ [M a] ⊗ [N a]` is the same for any two
decompositions of isomorphic modules, and decompositions can be added and shifted. -/
theorem exists_isRestriction_of (ν' ν'' : Multiset I)
    (hex : ∀ X : GradedModuleCatB (grading c Q (ν' + ν'')),
      isFGProjective (grading c Q (ν' + ν'')) X →
      ∃ (n : ℕ) (M : Fin n → GradedModuleCatB (grading c Q ν'))
        (N : Fin n → GradedModuleCatB (grading c Q ν'')),
        (∀ a, isFGProjective (grading c Q ν') (M a)) ∧
        (∀ a, isFGProjective (grading c Q ν'') (N a)) ∧ IsRestrictionDecomposition c Q X M N)
    (hwd : ∀ X Y : GradedModuleCatB (grading c Q (ν' + ν'')), Nonempty (X ≅ Y) →
      ∀ (n : ℕ) (M : Fin n → GradedModuleCatB (grading c Q ν'))
        (N : Fin n → GradedModuleCatB (grading c Q ν''))
        (hM : ∀ a, isFGProjective (grading c Q ν') (M a))
        (hN : ∀ a, isFGProjective (grading c Q ν'') (N a))
        (n' : ℕ) (M' : Fin n' → GradedModuleCatB (grading c Q ν'))
        (N' : Fin n' → GradedModuleCatB (grading c Q ν''))
        (hM' : ∀ a, isFGProjective (grading c Q ν') (M' a))
        (hN' : ∀ a, isFGProjective (grading c Q ν'') (N' a)),
        IsRestrictionDecomposition c Q X M N → IsRestrictionDecomposition c Q Y M' N' →
        ∑ a, (GradedK0.of (M a) (hM a) : K₀ c Q ν') ⊗ₜ[ℤ[T;T⁻¹]]
            (GradedK0.of (N a) (hN a) : K₀ c Q ν'') =
          ∑ a, (GradedK0.of (M' a) (hM' a) : K₀ c Q ν') ⊗ₜ[ℤ[T;T⁻¹]]
            (GradedK0.of (N' a) (hN' a) : K₀ c Q ν''))
    (hprod : ∀ (X Y : GradedModuleCatB (grading c Q (ν' + ν''))) (n : ℕ)
      (M : Fin n → GradedModuleCatB (grading c Q ν'))
      (N : Fin n → GradedModuleCatB (grading c Q ν'')) (n' : ℕ)
      (M' : Fin n' → GradedModuleCatB (grading c Q ν'))
      (N' : Fin n' → GradedModuleCatB (grading c Q ν'')),
      IsRestrictionDecomposition c Q X M N → IsRestrictionDecomposition c Q Y M' N' →
      IsRestrictionDecomposition c Q (X.prod Y) (Fin.append M M') (Fin.append N N'))
    (hshift : ∀ (X : GradedModuleCatB (grading c Q (ν' + ν''))) (a : ℤ) (n : ℕ)
      (M : Fin n → GradedModuleCatB (grading c Q ν'))
      (N : Fin n → GradedModuleCatB (grading c Q ν'')),
      IsRestrictionDecomposition c Q X M N →
      IsRestrictionDecomposition c Q (X.shift a) (fun i => (M i).shift a) N) :
    ∃ res : K₀ c Q (ν' + ν'') →ₗ[ℤ[T;T⁻¹]] K₀ c Q ν' ⊗[ℤ[T;T⁻¹]] K₀ c Q ν'',
      IsRestriction c Q ν' ν'' res := by
  classical
  choose n M N hM hN hdec using
    fun X : (isFGProjective (grading c Q (ν' + ν''))).FullSubcategory => hex X.obj X.property
  let d : (isFGProjective (grading c Q (ν' + ν''))).FullSubcategory →
      K₀ c Q ν' ⊗[ℤ[T;T⁻¹]] K₀ c Q ν'' := fun X =>
    ∑ a, (GradedK0.of (M X a) (hM X a) : K₀ c Q ν') ⊗ₜ[ℤ[T;T⁻¹]]
      (GradedK0.of (N X a) (hN X a) : K₀ c Q ν'')
  have hiso : ∀ P P' : (isFGProjective (grading c Q (ν' + ν''))).FullSubcategory,
      Nonempty (P.obj ≅ P'.obj) → d P = d P' := fun P P' e =>
    hwd _ _ e _ _ _ (hM P) (hN P) _ _ _ (hM P') (hN P') (hdec P) (hdec P')
  have hprod' : ∀ P P' : (isFGProjective (grading c Q (ν' + ν''))).FullSubcategory,
      d (fgProd P P') = d P + d P' := fun P P' => by
    have hMa : ∀ a, isFGProjective (grading c Q ν') (Fin.append (M P) (M P') a) := fun a => by
      refine Fin.addCases (fun i => ?_) (fun i => ?_) a
      · rw [Fin.append_left]
        exact hM P i
      · rw [Fin.append_right]
        exact hM P' i
    have hNa : ∀ a, isFGProjective (grading c Q ν'') (Fin.append (N P) (N P') a) := fun a => by
      refine Fin.addCases (fun i => ?_) (fun i => ?_) a
      · rw [Fin.append_left]
        exact hN P i
      · rw [Fin.append_right]
        exact hN P' i
    have h := hwd _ _ ⟨Iso.refl (fgProd P P').obj⟩ _ _ _ (hM (fgProd P P')) (hN (fgProd P P'))
      _ _ _ hMa hNa (hdec (fgProd P P')) (hprod _ _ _ _ _ _ _ _ (hdec P) (hdec P'))
    refine h.trans ?_
    rw [Fin.sum_univ_add]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_)
      (Finset.sum_congr rfl fun i _ => ?_)
    · congr 1
      · exact GradedK0.of_eq_of_iso (eqToIso (Fin.append_left _ _ i)) _ _
      · exact GradedK0.of_eq_of_iso (eqToIso (Fin.append_left _ _ i)) _ _
    · congr 1
      · exact GradedK0.of_eq_of_iso (eqToIso (Fin.append_right _ _ i)) _ _
      · exact GradedK0.of_eq_of_iso (eqToIso (Fin.append_right _ _ i)) _ _
  let r₀ : K₀ c Q (ν' + ν'') →+ K₀ c Q ν' ⊗[ℤ[T;T⁻¹]] K₀ c Q ν'' :=
    GradedK0.lift d hiso hprod'
  have hr₀ : ∀ (X : GradedModuleCatB (grading c Q (ν' + ν'')))
      (hX : isFGProjective (grading c Q (ν' + ν'')) X) (m : ℕ)
      (M' : Fin m → GradedModuleCatB (grading c Q ν'))
      (N' : Fin m → GradedModuleCatB (grading c Q ν''))
      (hM' : ∀ a, isFGProjective (grading c Q ν') (M' a))
      (hN' : ∀ a, isFGProjective (grading c Q ν'') (N' a)),
      IsRestrictionDecomposition c Q X M' N' →
      r₀ (GradedK0.of X hX) =
        ∑ a, (GradedK0.of (M' a) (hM' a) : K₀ c Q ν') ⊗ₜ[ℤ[T;T⁻¹]]
          (GradedK0.of (N' a) (hN' a) : K₀ c Q ν'') := fun X hX m M' N' hM' hN' h =>
    (GradedK0.lift_of d hiso hprod' ⟨X, hX⟩).trans
      (hwd _ _ ⟨Iso.refl X⟩ _ _ _ (hM ⟨X, hX⟩) (hN ⟨X, hX⟩) _ _ _ hM' hN' (hdec ⟨X, hX⟩) h)
  have hT : ∀ (a : ℤ) (x : K₀ c Q (ν' + ν'')),
      r₀ ((T a : ℤ[T;T⁻¹]) • x) = (T a : ℤ[T;T⁻¹]) • r₀ x := fun a x => by
    have h : r₀.comp (DistribSMul.toAddMonoidHom (K₀ c Q (ν' + ν'')) (T a : ℤ[T;T⁻¹])) =
        (DistribSMul.toAddMonoidHom (K₀ c Q ν' ⊗[ℤ[T;T⁻¹]] K₀ c Q ν'')
          (T a : ℤ[T;T⁻¹])).comp r₀ := GradedK0.hom_ext fun P => by
      change r₀ ((T a : ℤ[T;T⁻¹]) • GradedK0.of P.obj P.property) =
        (T a : ℤ[T;T⁻¹]) • r₀ (GradedK0.of P.obj P.property)
      rw [GradedK0.T_smul_of_eq,
        hr₀ (P.obj.shift a) P.property _ (fun i => (M P i).shift a) (N P) (fun i => hM P i)
          (hN P) (hshift _ a _ _ _ (hdec P)),
        hr₀ P.obj P.property _ _ _ (hM P) (hN P) (hdec P), Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [TensorProduct.smul_tmul', GradedK0.T_smul_of_eq]
    exact DFunLike.congr_fun h x
  refine ⟨{ r₀ with
    map_smul' := fun r x => by
      change r₀ (r • x) = r • r₀ x
      induction r using LaurentPolynomial.induction_on' with
      | add p q hp hq => rw [add_smul, map_add, hp, hq, add_smul]
      | C_mul_T m a =>
        rw [mul_smul, GradedK0.C_smul, map_zsmul, hT, mul_smul,
          ← Int.cast_smul_eq_zsmul ℤ[T;T⁻¹] a]
        congr 1 }, hex, fun X hX m M' N' hM' hN' h => hr₀ X hX m M' N' hM' hN' h⟩

end K0

end KLRAlgebra
