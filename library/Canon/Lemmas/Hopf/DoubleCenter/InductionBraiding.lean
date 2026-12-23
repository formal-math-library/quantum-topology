/-
The braiding of the modules over the monad of induction to a quasitriangular Hopf algebra.
-/
import Canon.Lemmas.Hopf.DoubleCenter.InductionMonad

/-!
# The braided category of modules over `X ↦ B ⊗_A X`

For a morphism `φ : A → B` of bialgebras into a finite-dimensional quasitriangular Hopf algebra
`(B, R)`, the braiding of representations of `B` is a braiding of the modules over the induction
monad, given by `(s ⊗ r) R_{M,N}` for the induced family `R_{M,N}`, and the comparison functor is
braided with identity coherence maps.

## Main results

* `Hopf.FDRep.inducedRMatrix_action`: `(s ⊗ r) R_{M,N}` is the braiding of representations.
* `Hopf.FDRep.algebraBraided`: the braided category of modules.
* `Hopf.FDRep.exists_comparison_braided`: the comparison functor is braided.
-/

universe u v

open TensorProduct

namespace Hopf.FDRep

open CategoryTheory MonoidalCategory

variable {k : Type u} {A : Type v} {B : Type u} [Field k] [Ring A] [Bialgebra k A] [Ring B]
  [HopfAlgebra k B] [FiniteDimensional k B] {φ : A →ₐc[k] B} {R : B ⊗[k] B}

/-- The induced family followed by two actions is the braiding of the representations of `B`. -/
theorem inducedRMatrix_action (hR : IsUniversalRMatrix k R) (M N : (inductionMonad φ).Algebra) :
    (inducedRMatrix φ hR M.A N.A ≫ (N.a ⊗ₘ M.a)).1 =
      braidMap R (algebraRho M) (algebraRho N) := by
  refine TensorProduct.ext' fun m n => ?_
  refine (LinearMap.congr_fun
    (braidMap_natural R (isRepHom_action M) (isRepHom_action N)).symm
    (inducedMk (φ : A →ₐ[k] B) M.A 1 m ⊗ₜ[k] inducedMk (φ : A →ₐ[k] B) N.A 1 n)).trans ?_
  refine congrArg (braidMap R (algebraRho M) (algebraRho N)) ?_
  exact congrArg₂ (· ⊗ₜ[k] ·) (LinearMap.congr_fun (congrArg Subtype.val M.unit) m)
    (LinearMap.congr_fun (congrArg Subtype.val N.unit) n)

/-- The braiding of two modules, as an isomorphism of the underlying representations. -/
noncomputable def algebraBraidingIso (hR : IsUniversalRMatrix k R)
    (M N : (inductionMonad φ).Algebra) : M.A ⊗ N.A ≅ N.A ⊗ M.A :=
  isoOfLinearEquiv (braidingEquiv hR ((algebraToRep φ).obj M) ((algebraToRep φ).obj N)) fun a => by
    change _ ∘ₗ tensorRep M.A.ρ N.A.ρ a = tensorRep N.A.ρ M.A.ρ a ∘ₗ _
    rw [← algebraRho_comp M, ← algebraRho_comp N, tensorRep_comp, tensorRep_comp]
    exact isRepHom_braidMap hR _ _ ((φ : A →ₐ[k] B) a)

variable [(inductionMonad φ).IsBimonad]

attribute [local instance] Monad.Algebra.monoidalCategory

/-- The braiding of two modules over the induction monad. -/
noncomputable def algebraBraiding (hR : IsUniversalRMatrix k R)
    (M N : (inductionMonad φ).Algebra) : M ⊗ N ≅ N ⊗ M :=
  Monad.Algebra.isoMk (algebraBraidingIso hR M N)
    (algebra_hom_of_isRepHom _ (by
      change IsRepHom (algebraRho (Monad.Algebra.monoidalCategory.tensorObj M N))
        (algebraRho (Monad.Algebra.monoidalCategory.tensorObj N M)) _
      rw [algebraRho_tensor, algebraRho_tensor]
      exact isRepHom_braidMap hR _ _))

/-- The braiding of the modules over the induction monad of a quasitriangular Hopf algebra. -/
@[instance_reducible]
noncomputable def algebraBraided (hR : IsUniversalRMatrix k R) :
    BraidedCategory (inductionMonad φ).Algebra where
  braiding := algebraBraiding hR
  braiding_naturality_right M {N N'} f := by
    refine Monad.Algebra.Hom.ext (hom_ext ?_)
    exact braidMap_natural R (IsRepHom.id (algebraRho M)) ((algebraToRep φ).map f).2
  braiding_naturality_left {M M'} f N := by
    refine Monad.Algebra.Hom.ext (hom_ext ?_)
    exact braidMap_natural R ((algebraToRep φ).map f).2 (IsRepHom.id (algebraRho N))
  hexagon_forward M N P := by
    refine Monad.Algebra.Hom.ext (hom_ext ?_)
    change ((TensorProduct.assoc k N.A.V P.A.V M.A.V).toLinearMap ∘ₗ
        braidMap R (algebraRho M) (algebraRho (Monad.Algebra.monoidalCategory.tensorObj N P))) ∘ₗ
          (TensorProduct.assoc k M.A.V N.A.V P.A.V).toLinearMap =
      ((braidMap R (algebraRho M) (algebraRho P)).lTensor N.A.V ∘ₗ
        (TensorProduct.assoc k N.A.V M.A.V P.A.V).toLinearMap) ∘ₗ
          (braidMap R (algebraRho M) (algebraRho N)).rTensor P.A.V
    rw [algebraRho_tensor, braidMap_tensorRep_right hR (algebraRho M) (algebraRho N) (algebraRho P)]
    refine LinearMap.ext fun x => ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
      LinearEquiv.symm_apply_apply]
  hexagon_reverse M N P := by
    refine Monad.Algebra.Hom.ext (hom_ext ?_)
    change ((TensorProduct.assoc k P.A.V M.A.V N.A.V).symm.toLinearMap ∘ₗ
        braidMap R (algebraRho (Monad.Algebra.monoidalCategory.tensorObj M N)) (algebraRho P)) ∘ₗ
          (TensorProduct.assoc k M.A.V N.A.V P.A.V).symm.toLinearMap =
      ((braidMap R (algebraRho M) (algebraRho P)).rTensor N.A.V ∘ₗ
        (TensorProduct.assoc k M.A.V P.A.V N.A.V).symm.toLinearMap) ∘ₗ
          (braidMap R (algebraRho N) (algebraRho P)).lTensor M.A.V
    rw [algebraRho_tensor, braidMap_tensorRep_left hR (algebraRho M) (algebraRho N) (algebraRho P)]
    refine LinearMap.ext fun x => ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply,
      LinearEquiv.symm_apply_apply]

/-- The braiding of modules is `(s ⊗ r) R_{M,N}`. -/
theorem algebraBraided_braiding (hR : IsUniversalRMatrix k R)
    (M N : (inductionMonad φ).Algebra) :
    ((algebraBraided hR).braiding M N).hom.f = inducedRMatrix φ hR M.A N.A ≫ (N.a ⊗ₘ M.a) :=
  hom_ext (inducedRMatrix_action hR M N).symm

variable (φ) in
/-- The comparison functor, with values in the modules over `FDRep.inductionMonad φ`. -/
noncomputable abbrev comparisonFunctor : FDRep k B ⥤ (inductionMonad φ).Algebra :=
  Monad.comparison (induceAdjunction (φ : A →ₐ[k] B))

/-- The unit coherence isomorphism of the comparison functor. -/
noncomputable def comparisonεIso :
    𝟙_ (inductionMonad φ).Algebra ≅
      (comparisonFunctor φ).obj (𝟙_ (FDRep k B)) :=
  Monad.Algebra.isoMk (restrictεIso φ) (algebra_hom_of_isRepHom _ (by
    change IsRepHom (algebraRho ((Monad.Algebra.monoidalCategory
        (T := (inductionMonad φ))).tensorUnit)) (trivialRep k B) _
    rw [algebraRho_trivial]
    exact IsRepHom.id _))

/-- The tensor coherence isomorphism of the comparison functor. -/
noncomputable def comparisonμIso (M N : FDRep k B) :
    (comparisonFunctor φ).obj M ⊗
        (comparisonFunctor φ).obj N ≅
      (comparisonFunctor φ).obj (M ⊗ N) :=
  Monad.Algebra.isoMk (restrictμIso φ M N) (algebra_hom_of_isRepHom _ (by
    change IsRepHom (algebraRho (Monad.Algebra.monoidalCategory.tensorObj _ _))
      (tensorRep M.ρ N.ρ) _
    rw [algebraRho_tensor]
    exact IsRepHom.id _))

/-- The comparison functor is braided, with identity coherence maps. -/
theorem exists_comparison_braided (hR : IsUniversalRMatrix k R) :
    letI := braidedCategory hR
    letI := algebraBraided (φ := φ) hR
    ∃ _ : (comparisonFunctor φ).Braided,
      underlyingMap (Functor.LaxMonoidal.ε (comparisonFunctor φ)).f = LinearMap.id ∧
        ∀ U V, underlyingMap (Functor.LaxMonoidal.μ (comparisonFunctor φ) U V).f =
          LinearMap.id := by
  let := braidedCategory hR
  let := algebraBraided (φ := φ) hR
  let K := comparisonFunctor φ
  let core : K.CoreMonoidal :=
    { εIso := comparisonεIso
      μIso := comparisonμIso
      μIso_hom_natural_left := fun _ _ =>
        Monad.Algebra.Hom.ext (hom_ext (TensorProduct.ext rfl))
      μIso_hom_natural_right := fun _ _ =>
        Monad.Algebra.Hom.ext (hom_ext (TensorProduct.ext rfl))
      associativity := fun _ _ _ =>
        Monad.Algebra.Hom.ext (hom_ext (TensorProduct.ext_threefold fun _ _ _ => rfl))
      left_unitality := fun _ =>
        Monad.Algebra.Hom.ext (hom_ext (TensorProduct.ext' fun _ _ => rfl))
      right_unitality := fun _ =>
        Monad.Algebra.Hom.ext (hom_ext (TensorProduct.ext' fun _ _ => rfl)) }
  exact ⟨{ toMonoidal := core.toMonoidal
           braided := fun M N => Monad.Algebra.Hom.ext (hom_ext (TensorProduct.ext rfl)) },
    rfl, fun U V => rfl⟩

end Hopf.FDRep
