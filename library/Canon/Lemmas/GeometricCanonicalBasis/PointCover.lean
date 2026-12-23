import Canon.Lemmas.ClassicalLanglands.CurveField.Descent.Extension
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.AlgebraicGeometry.Sites.Proetale
import Mathlib.CategoryTheory.Sites.LocalSite
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Coverings of a geometric point

The residue fields of a scheme that is weakly étale over an algebraically closed field `k` are `k`.
So every covering sieve of the final object of the pro-étale site of `k` contains the identity.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry TensorProduct

namespace ComparisonTheorems.GeometricCanonicalBasis

/-- If the diagonal of an extension of an algebraically closed field is flat, then the extension is
trivial. -/
theorem algebraMap_surjective_of_flat_lmul (k K : Type*) [Field k] [IsAlgClosed k] [Field K]
    [Algebra k K] (h : (Algebra.TensorProduct.lmul' k (S := K)).Flat) :
    Function.Surjective (algebraMap k K) := by
  have := CurveField.Descent.isDomain_tensorProduct k K K
  let := (Algebra.TensorProduct.lmul' k (S := K)).toAlgebra
  have : Module.Flat (K ⊗[k] K) K := h
  have h₁ (x : K) : x ⊗ₜ[k] (1 : K) = 1 ⊗ₜ x := by
    by_contra h₂
    have := Module.Flat.isSMulRegular_of_isRegular (M := K) (.of_ne_zero (sub_ne_zero.2 h₂))
    exact one_ne_zero (this (a₁ := 1) (a₂ := 0)
      (by simp [Algebra.smul_def, RingHom.algebraMap_toAlgebra]))
  refine (Module.FaithfullyFlat.lTensor_surjective_iff_surjective k K
    (Algebra.linearMap k K)).1 fun x ↦ ?_
  induction x using TensorProduct.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | add x y hx hy => exact ⟨_, (map_add _ _ _).trans (congrArg₂ _ hx.choose_spec hy.choose_spec)⟩
  | tmul x y => exact ⟨(x * y) ⊗ₜ 1, by simpa using congrArg (x ⊗ₜ[k] (1 : K) * ·) (h₁ y)⟩

variable {k : Type u} [Field k] [IsAlgClosed k]

set_option backward.isDefEq.respectTransparency.types false in
/-- The residue fields of a scheme that is weakly étale over an algebraically closed field are
trivial extensions of that field. -/
theorem isIso_fromSpecResidueField_comp {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [WeaklyEtale f]
    (x : X) : IsIso (X.fromSpecResidueField x ≫ f) := by
  have h : Flat (pullback.diagonal (X.fromSpecResidueField x ≫ f)) :=
    MorphismProperty.comp_mem (.diagonal @Flat) _ _
      (inferInstanceAs (Flat (pullback.diagonal _))) (inferInstanceAs (Flat (pullback.diagonal f)))
  generalize X.fromSpecResidueField x ≫ f = g at h
  obtain ⟨φ, rfl⟩ := Spec.map_surjective g
  algebraize [φ.hom]
  rw [show φ = CommRingCat.ofHom (algebraMap k (X.residueField x)) from rfl, diagonal_SpecMap,
    MorphismProperty.cancel_right_of_respectsIso (P := @Flat), Flat.SpecMap_iff] at h
  have := algebraMap_surjective_of_flat_lmul k (X.residueField x) h
  have : IsIso φ := (ConcreteCategory.isIso_iff_bijective φ).2 ⟨φ.hom.injective, this⟩
  infer_instance

/-- Every point of a scheme that is weakly étale over an algebraically closed field is rational. -/
theorem exists_section_of_weaklyEtale {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [WeaklyEtale f]
    (x : X) : ∃ s : Spec (.of k) ⟶ X, s ≫ f = 𝟙 _ ∧ ∀ t, s t = x := by
  have := isIso_fromSpecResidueField_comp f x
  exact ⟨inv (X.fromSpecResidueField x ≫ f) ≫ X.fromSpecResidueField x, by simp, by simp⟩

set_option backward.isDefEq.respectTransparency false in
/-- Every covering sieve of an algebraically closed field for the pro-étale topology contains the
identity. -/
theorem eq_top_of_mem_topology {U : (Spec (.of k)).ProEt} (hU : IsTerminal U) {S : Sieve U}
    (hS : S ∈ Scheme.ProEt.topology _ U) : S = ⊤ := by
  have : (Scheme.ProEt.precoverage (Spec (.of k))).IsStableUnderComposition := by
    unfold Scheme.ProEt.precoverage
    infer_instance
  have : (Scheme.ProEt.precoverage (Spec (.of k))).IsStableUnderBaseChange := by
    unfold Scheme.ProEt.precoverage
    infer_instance
  have : (Scheme.ProEt.precoverage (Spec (.of k))).HasIsos := by
    unfold Scheme.ProEt.precoverage
    infer_instance
  obtain ⟨R, hR, hRS⟩ := Precoverage.mem_toGrothendieck_iff_of_isStableUnderComposition.1 hS
  obtain ⟨ι, V, g, rfl⟩ := R.exists_eq_ofArrows
  unfold Scheme.ProEt.precoverage at hR
  rw [Precoverage.mem_comap_iff, Presieve.map_ofArrows] at hR
  obtain ⟨i, x, -⟩ := ((Scheme.ofArrows_mem_precoverage_iff _).1
    (Scheme.propQCPrecoverage_le_precoverage _ hR)).1
      ((hU.from (.mk (𝟙 _))).left (default : Spec (.of k)))
  obtain ⟨s, hs, -⟩ := exists_section_of_weaklyEtale (V i).hom x
  refine Sieve.id_mem_iff_eq_top.1 ?_
  have := S.downward_closed (hRS _ _ ⟨i⟩) (MorphismProperty.Over.homMk (U.hom ≫ s) (by simp [hs]))
  rwa [hU.hom_ext (_ ≫ g i) (𝟙 U)] at this

/-- The pro-étale site of an algebraically closed field is local. -/
instance : (Scheme.ProEt.topology (Spec (.of k))).IsLocalSite where
  eq_top_of_mem _ := eq_top_of_mem_topology terminalIsTerminal

end ComparisonTheorems.GeometricCanonicalBasis
