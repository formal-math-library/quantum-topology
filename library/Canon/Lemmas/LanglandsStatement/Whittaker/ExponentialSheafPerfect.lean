import Canon.Lemmas.ClassicalLanglands.Exponential.Pullback
import Canon.Lemmas.LanglandsStatement.Whittaker.CompactFree
import Canon.Lemmas.LanglandsStatement.Whittaker.StructureSheafPerfect
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor

/-!
# The exponential of a polynomial function is a compact D-module

The pullback of the exponential module along a polynomial function `c` on affine space is the line
with connection `d + dc`. It is the structure sheaf seen through the automorphism
`∂_i ↦ ∂_i + ∂_i c` of the Weyl algebra, which fixes the free module. So it lies in every
triangulated class containing the free module, and is compact.

## Main results

* `AffineDModule.nonempty_exponentialPullback_iso`: the pullback is the twisted structure sheaf.
* `AffineDModule.exponentialPullback_mem`: perfectness.
* `AffineDModule.factorsFiniteSums_exponentialPullback`: compactness.
-/

noncomputable section

open CategoryTheory CategoryTheory.Triangulated.CompactThick DerivedCategory

universe w u

namespace AffineDModule

open MvPolynomial (pderiv)

section CommRing

variable {k : Type u} [CommRing k] {σ : Type}

/-- The endomorphism `X_i ↦ X_i`, `∂_i ↦ ∂_i + ∂_i c` of the Weyl algebra. -/
def exponentialTwist (c : MvPolynomial σ k) : WeylAlgebra k σ →ₐ[k] WeylAlgebra k σ :=
  WeylAlgebra.lift WeylAlgebra.X (fun i ↦ WeylAlgebra.D i + WeylAlgebra.ofPolynomial (pderiv i c))
    WeylAlgebra.X_mul_comm
    (fun i j ↦ by
      simp only [add_mul, mul_add, WeylAlgebra.D_mul_ofPolynomial, ← map_mul,
        WeylAlgebra.D_mul_comm i j, pderiv_comm i j c, mul_comm (pderiv i c)]
      abel)
    (fun i j h ↦ by
      rw [add_mul, mul_add, WeylAlgebra.D_mul_X_of_ne h, ← WeylAlgebra.ofPolynomial_X, ← map_mul,
        ← map_mul, mul_comm])
    (fun i ↦ by
      rw [add_mul, mul_add, WeylAlgebra.D_mul_X_self_eq, ← WeylAlgebra.ofPolynomial_X, ← map_mul,
        ← map_mul, mul_comm]
      abel)

@[simp] theorem exponentialTwist_X (c : MvPolynomial σ k) (i : σ) :
    exponentialTwist c (WeylAlgebra.X i) = WeylAlgebra.X i := by
  simp [exponentialTwist, WeylAlgebra.lift, WeylAlgebra.X]

@[simp] theorem exponentialTwist_D (c : MvPolynomial σ k) (i : σ) :
    exponentialTwist c (WeylAlgebra.D i) =
      WeylAlgebra.D i + WeylAlgebra.ofPolynomial (pderiv i c) := by
  simp [exponentialTwist, WeylAlgebra.lift, WeylAlgebra.D]

/-- The twist fixes the functions. -/
@[simp] theorem exponentialTwist_ofPolynomial (c p : MvPolynomial σ k) :
    exponentialTwist c (WeylAlgebra.ofPolynomial p) = WeylAlgebra.ofPolynomial p :=
  AlgHom.congr_fun (MvPolynomial.algHom_ext
    (f := (exponentialTwist c).comp WeylAlgebra.ofPolynomial) (g := WeylAlgebra.ofPolynomial)
    fun i ↦ by simp) p

theorem exponentialTwist_comp_neg (c : MvPolynomial σ k) :
    (exponentialTwist c).comp (exponentialTwist (-c)) = AlgHom.id k (WeylAlgebra k σ) := by
  refine RingQuot.ringQuot_ext' _ _ _ (FreeAlgebra.hom_ext (funext fun a ↦ ?_))
  rcases a with i | i
  · show exponentialTwist c (exponentialTwist (-c) (WeylAlgebra.X i)) = WeylAlgebra.X i
    simp
  · show exponentialTwist c (exponentialTwist (-c) (WeylAlgebra.D i)) = WeylAlgebra.D i
    simp

/-- The twist as an automorphism, with inverse the twist by `-c`. -/
def exponentialTwistEquiv (c : MvPolynomial σ k) : WeylAlgebra k σ ≃ₐ[k] WeylAlgebra k σ :=
  AlgEquiv.ofAlgHom (exponentialTwist c) (exponentialTwist (-c)) (exponentialTwist_comp_neg c)
    (by simpa using exponentialTwist_comp_neg (-c))

/-- Restriction of modules along the twist. -/
abbrev twistModules (c : MvPolynomial σ k) :
    ModuleCat.{u} (WeylAlgebra k σ) ⥤ ModuleCat.{u} (WeylAlgebra k σ) :=
  ModuleCat.restrictScalars (exponentialTwistEquiv c).toRingEquiv.toRingHom

/-- The pullback of the exponential module along a function is the twisted structure sheaf. -/
theorem nonempty_exponentialPullback_iso (F : Fin 1 → MvPolynomial σ k) :
    Nonempty (pullback F (exponential k) ≅ (twistModules (F 0)).obj (structureSheaf k σ)) := by
  let g := AddEquiv.ofBijective _ (ExponentialPullback.bijective_generate (k := k) F)
  let f : pullback F (exponential k) →+ (twistModules (F 0)).obj (structureSheaf k σ) :=
    AddMonoidHom.mk' (fun x ↦ functionSection (g.symm x))
      fun x y ↦ congrArg functionSection (map_add g.symm x y)
  have hf : ∀ p, f (ExponentialPullback.generate F p) = functionSection p :=
    fun p ↦ congrArg functionSection (g.symm_apply_apply p)
  let e : pullback F (exponential k) ≃ₗ[WeylAlgebra k σ]
      (twistModules (F 0)).obj (structureSheaf k σ) :=
    { toFun := f
      map_add' := map_add f
      map_smul' := fun a x ↦
        by
        refine ExponentialPullback.map_smul_of_generators f (fun p m ↦ ?_) (fun i m ↦ ?_) a x
        · obtain ⟨q, rfl⟩ := g.surjective m
          show f (WeylAlgebra.ofPolynomial p • ExponentialPullback.generate F q) =
            exponentialTwist (F 0) (WeylAlgebra.ofPolynomial p) •
              (show structureSheaf k σ from f (ExponentialPullback.generate F q))
          rw [ExponentialPullback.ofPolynomial_smul_generate, hf, hf, exponentialTwist_ofPolynomial]
          exact (Connection.ofPolynomial_smul_section
            (N := ModuleCat.of (MvPolynomial σ k) (MvPolynomial σ k)) _ p q).symm
        · obtain ⟨q, rfl⟩ := g.surjective m
          show f ((WeylAlgebra.D i : WeylAlgebra k σ) • ExponentialPullback.generate F q) =
            exponentialTwist (F 0) (WeylAlgebra.D i) •
              (show structureSheaf k σ from f (ExponentialPullback.generate F q))
          rw [ExponentialPullback.D_smul_generate, hf, hf, exponentialTwist_D, add_smul,
            D_smul_functionSection]
          exact congrArg (functionSection (pderiv i q) + ·) (Connection.ofPolynomial_smul_section
            (N := ModuleCat.of (MvPolynomial σ k) (MvPolynomial σ k)) _ (pderiv i (F 0)) q).symm
      invFun := fun y ↦ g (show MvPolynomial σ k from y)
      left_inv := fun x ↦ g.apply_symm_apply x
      right_inv := fun y ↦ hf _ }
  exact ⟨e.toModuleIso⟩

/-- The twist fixes the free module of rank one. -/
theorem nonempty_twist_free_iso (c : MvPolynomial σ k) :
    Nonempty (ModuleCat.of (WeylAlgebra k σ) (WeylAlgebra k σ) ≅
      (twistModules c).obj (ModuleCat.of (WeylAlgebra k σ) (WeylAlgebra k σ))) :=
  let e : (ModuleCat.of (WeylAlgebra k σ) (WeylAlgebra k σ) : ModuleCat.{u} _) ≃ₗ[WeylAlgebra k σ]
      (twistModules c).obj (ModuleCat.of (WeylAlgebra k σ) (WeylAlgebra k σ)) :=
    { (exponentialTwistEquiv c).toRingEquiv.toAddEquiv with
      map_smul' := fun a w ↦ map_mul (exponentialTwistEquiv c) a w }
  ⟨e.toModuleIso⟩

end CommRing

variable {k : Type u} [Field k] {n : ℕ} (F : Fin 1 → MvPolynomial (Fin n) k)

/-- The exponential of a polynomial function lies in every triangulated class of the derived
category of modules over the Weyl algebra that contains the free module: it is perfect. -/
theorem exponentialPullback_mem [HasDerivedCategory.{w} (ModuleCat.{u} (WeylAlgebra k (Fin n)))]
    (P : ObjectProperty (DerivedCategory (ModuleCat.{u} (WeylAlgebra k (Fin n)))))
    [P.IsTriangulated] [P.IsClosedUnderIsomorphisms]
    (hP : P ((DerivedCategory.singleFunctor _ 0).obj
      (ModuleCat.of (WeylAlgebra k (Fin n)) (WeylAlgebra k (Fin n))))) :
    P ((DerivedCategory.singleFunctor _ 0).obj (pullback F (exponential k))) := by
  let G := twistModules (F 0)
  obtain ⟨i⟩ := nonempty_exponentialPullback_iso F
  obtain ⟨j⟩ := nonempty_twist_free_iso (F 0)
  refine P.prop_of_iso ((G.mapDerivedCategorySingleFunctor 0).app _ ≪≫
    (DerivedCategory.singleFunctor _ 0).mapIso i.symm) ?_
  exact structureSheaf_mem (P.inverseImage G.mapDerivedCategory)
    (P.prop_of_iso ((DerivedCategory.singleFunctor _ 0).mapIso j ≪≫
      ((G.mapDerivedCategorySingleFunctor 0).app _).symm) hP)

/-- Every map in the derived category from the exponential of a polynomial function to a coproduct
factors through finitely many summands. -/
theorem factorsFiniteSums_exponentialPullback
    [HasDerivedCategory.{u} (ModuleCat.{u} (WeylAlgebra k (Fin n)))] :
    factorsFiniteSums.{u} (DerivedCategory (ModuleCat.{u} (WeylAlgebra k (Fin n))))
      ((DerivedCategory.singleFunctor _ 0).obj (pullback F (exponential k))) :=
  exponentialPullback_mem F _ factorsFiniteSums_free

end AffineDModule

end
