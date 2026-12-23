import Canon.KTheory.GradedK0
import Canon.Lemmas.GradedModule.Shift
import Canon.Lemmas.KTheory.Shift

/-!
# Basic properties of the Grothendieck group of a graded ring

Lemmas on `KTheory.GradedK0`: invariance of classes under isomorphism, additivity on
products, the action of the Laurent polynomials by grading shifts, and the universal
property. The class of an object `P` of the category of finitely generated graded projective
modules is `KTheory.SplitK0.of P`; for a graded module `M` with a proof `hM` that it is
finitely generated projective it is `KTheory.GradedK0.of M hM`.
-/

universe u w

open CategoryTheory CategoryTheory.Limits GradedModuleCatB

namespace KTheory

namespace GradedK0

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

variable {A : Type u} [Ring A] {σ : Type w} [SetLike σ A] [AddSubgroupClass σ A]
  {𝒜 : ℤ → σ} [GradedRing 𝒜]

/-- Finitely generated graded projective modules that are isomorphic as graded modules have
the same class. -/
theorem of_iso {P Q : (isFGProjective 𝒜).FullSubcategory} (e : P.obj ≅ Q.obj) :
    (SplitK0.of P : GradedK0 𝒜) = SplitK0.of Q :=
  SplitK0.of_iso ((isFGProjective 𝒜).isoMk e)

/-- The class of a product of finitely generated graded projective modules is the sum of the
classes. -/
theorem of_prod (P Q : (isFGProjective 𝒜).FullSubcategory) :
    (SplitK0.of (fgProd P Q) : GradedK0 𝒜) = SplitK0.of P + SplitK0.of Q :=
  SplitK0.of_eq_add_of_isBilimit _ (fgProdBiconeIsBilimit P Q)

/-- A module that is isomorphic, as a graded module, to the product of two others has the sum
of their classes as its class. -/
theorem of_eq_add {P Q R : (isFGProjective 𝒜).FullSubcategory}
    (e : P.obj ≅ Q.obj.prod R.obj) :
    (SplitK0.of P : GradedK0 𝒜) = SplitK0.of Q + SplitK0.of R :=
  (of_iso (Q := fgProd Q R) e).trans (of_prod Q R)

/-- The class of a module whose underlying module is trivial is zero. -/
theorem of_eq_zero (P : (isFGProjective 𝒜).FullSubcategory) [Subsingleton P.obj] :
    (SplitK0.of P : GradedK0 𝒜) = 0 := by
  refine SplitK0.of_isZero ?_
  refine ⟨fun Q => ⟨⟨⟨0⟩, fun f => ?_⟩⟩, fun Q => ⟨⟨⟨0⟩, fun f => ?_⟩⟩⟩
  · refine ObjectProperty.hom_ext _ (hom_ext_apply fun x => ?_)
    rw [Subsingleton.elim x 0]
    simp
  · exact ObjectProperty.hom_ext _ (hom_ext_apply fun x => Subsingleton.elim _ _)

/-- The monomial `T ^ a` sends the class of `P` to the class of `P` with the grading shifted
up by `a`. -/
theorem T_smul_of (a : ℤ) (P : (isFGProjective 𝒜).FullSubcategory) :
    (LaurentPolynomial.T a : LaurentPolynomial ℤ) • (SplitK0.of P : GradedK0 𝒜) =
      SplitK0.of (fgShift a P) :=
  (SplitK0.T_smul_of a P).trans (SplitK0.of_iso ((isFGProjective 𝒜).isoMk
    (((isFGProjective 𝒜).ι.commShiftIso a).app P)))

/-- The universal property of `GradedK0 𝒜`: a function on finitely generated graded
projective modules with values in an abelian group that is invariant under isomorphism and
additive on products gives a homomorphism on `GradedK0 𝒜`. -/
noncomputable def lift {G : Type*} [AddCommGroup G]
    (d : (isFGProjective 𝒜).FullSubcategory → G)
    (hiso : ∀ P Q : (isFGProjective 𝒜).FullSubcategory, Nonempty (P.obj ≅ Q.obj) → d P = d Q)
    (hprod : ∀ P Q : (isFGProjective 𝒜).FullSubcategory, d (fgProd P Q) = d P + d Q) :
    GradedK0 𝒜 →+ G :=
  SplitK0.lift d (by
    rintro P Q R ⟨e⟩
    rw [← hprod Q R]
    exact hiso _ _ ⟨(isFGProjective 𝒜).ι.mapIso
      (e ≪≫ (biprod.uniqueUpToIso Q R (fgProdBiconeIsBilimit Q R)).symm)⟩)

/-- The homomorphism given by the universal property takes the prescribed values on
classes. -/
@[simp]
theorem lift_of {G : Type*} [AddCommGroup G] (d : (isFGProjective 𝒜).FullSubcategory → G)
    (hiso : ∀ P Q : (isFGProjective 𝒜).FullSubcategory, Nonempty (P.obj ≅ Q.obj) → d P = d Q)
    (hprod : ∀ P Q : (isFGProjective 𝒜).FullSubcategory, d (fgProd P Q) = d P + d Q)
    (P : (isFGProjective 𝒜).FullSubcategory) : lift d hiso hprod (SplitK0.of P) = d P :=
  SplitK0.lift_of _ _ P

/-- Two homomorphisms on `GradedK0 𝒜` that agree on the classes of modules are equal. -/
theorem hom_ext {G : Type*} [AddCommGroup G] {f g : GradedK0 𝒜 →+ G}
    (h : ∀ P : (isFGProjective 𝒜).FullSubcategory, f (SplitK0.of P) = g (SplitK0.of P)) :
    f = g :=
  SplitK0.hom_ext h

section Unbundled

variable {M N : GradedModuleCatB 𝒜}

/-- Isomorphic graded modules have the same class. -/
theorem of_eq_of_iso (e : M ≅ N) (hM : isFGProjective 𝒜 M) (hN : isFGProjective 𝒜 N) :
    of M hM = of N hN :=
  of_iso (P := ⟨M, hM⟩) (Q := ⟨N, hN⟩) e

/-- The class of a product of graded modules is the sum of the classes. -/
theorem of_prod_eq (hM : isFGProjective 𝒜 M) (hN : isFGProjective 𝒜 N) :
    of (M.prod N) (isFGProjective_prod hM hN) = of M hM + of N hN :=
  of_prod ⟨M, hM⟩ ⟨N, hN⟩

/-- The monomial `T ^ a` sends the class of `M` to the class of `M` with the grading shifted up
by `a`. -/
theorem T_smul_of_eq (a : ℤ) (hM : isFGProjective 𝒜 M) :
    (LaurentPolynomial.T a : LaurentPolynomial ℤ) • of M hM = of (M.shift a) hM :=
  T_smul_of a ⟨M, hM⟩

end Unbundled

end GradedK0

end KTheory
