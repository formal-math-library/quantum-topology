import Canon.Lemmas.GeometricCanonicalBasis.AbelianCohomology
import Canon.Lemmas.GeometricCanonicalBasis.AdicFiniteness.Modules
import Canon.Lemmas.GeometricCanonicalBasis.Comparison.SheafExact
import Canon.Lemmas.GeometricCanonicalBasis.SingleTriangle

/-!
# The cohomology of a lattice and of its reduction

The multiplication with the uniformizer on a lattice in a sheaf of `ℚ̄_ℓ`-modules is injective, and
the reduction of the lattice is its cokernel. So there is a long exact sequence between their
cohomology groups.

## Main definitions

* `sheafCohomology`: the cohomology groups of an abelian sheaf.
* `AdicLattice.abelianSheaf`, `AdicLattice.mulUniformizer`: a lattice as an abelian sheaf and the
  multiplication with the uniformizer.

## Main results

* `exists_exact_sheafCohomology`: the long exact sequence of a short exact sequence of sheaves.
* `AdicLattice.IsReduction.exists_exact`: the long exact sequence of the reduction of a lattice.
-/

universe w u

open CategoryTheory Opposite AlgebraicGeometry Pretriangulated

noncomputable section

namespace ComparisonTheorems.GeometricCanonicalBasis

section

open DerivedCategory

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]

attribute [local instance] commShiftRightDerivedFunctorPlus in
/-- The long exact sequence of a right derived functor with values in presheaves of groups. -/
theorem exists_exact_of_eq_rightDerived {J : Type*} [Category* J]
    [HasDerivedCategory (J ⥤ AddCommGrpCat.{w})] [EnoughInjectives C]
    {F : C ⥤ J ⥤ AddCommGrpCat.{w}} [F.Additive] {H : ℤ → C ⥤ J ⥤ AddCommGrpCat.{w}}
    (hH : H = fun n ↦
      Plus.singleFunctor C 0 ⋙ F.rightDerivedFunctorPlus ⋙ Plus.homologyFunctor _ n)
    {A B E : C} {f : A ⟶ B} {g : B ⟶ E} {w : f ≫ g = 0} (hS : (ShortComplex.mk f g w).ShortExact)
    {n m : ℤ} (h : n + 1 = m) :
    ∃ δ : (H n).obj E ⟶ (H m).obj A, ∀ U,
      Function.Exact (((H n).map f).app U) (((H n).map g).app U) ∧
      Function.Exact (((H n).map g).app U) (δ.app U) ∧
      Function.Exact (δ.app U) (((H m).map f).app U) := by
  subst hH
  obtain ⟨δ, hδ⟩ := exists_distTriang_singleFunctor hS
  have hT := F.rightDerivedFunctorPlus.map_distinguished _ hδ
  let K := Plus.homologyFunctor (J ⥤ AddCommGrpCat.{w}) 0
  have key {S : ShortComplex (J ⥤ AddCommGrpCat.{w})} (hS : S.Exact) (U : J) :
      Function.Exact (S.f.app U) (S.g.app U) :=
    (ShortComplex.ab_exact_iff_function_exact _).1 (hS.map ((evaluation _ _).obj U))
  exact ⟨_, fun U ↦ ⟨key (K.homologySequence_exact₂ _ hT n) U,
    key (K.homologySequence_exact₃ _ hT n m h) U, key (K.homologySequence_exact₁ _ hT n m h) U⟩⟩

end

attribute [local instance] HasDerivedCategory.standard

variable (X : Scheme.{u}) (n : ℤ)

/-- The cohomology groups `H^n(U, F)` of an abelian sheaf `F`. -/
def sheafCohomology : Sheaf (Scheme.ProEt.topology X) AddCommGrpCat.{u + 1} ⥤
    X.ProEtᵒᵖ ⥤ AddCommGrpCat.{u + 1} :=
  DerivedCategory.Plus.singleFunctor _ 0 ⋙ abelianCohomology X n

variable {X n}

/-- The long exact cohomology sequence of a short exact sequence of abelian sheaves. -/
theorem exists_exact_sheafCohomology
    {S : ShortComplex (Sheaf (Scheme.ProEt.topology X) AddCommGrpCat.{u + 1})} (hS : S.ShortExact)
    {m : ℤ} (h : n + 1 = m) :
    ∃ δ : (sheafCohomology X n).obj S.X₃ ⟶ (sheafCohomology X m).obj S.X₁, ∀ U,
      Function.Exact (((sheafCohomology X n).map S.f).app U)
        (((sheafCohomology X n).map S.g).app U) ∧
      Function.Exact (((sheafCohomology X n).map S.g).app U) (δ.app U) ∧
      Function.Exact (δ.app U) (((sheafCohomology X m).map S.f).app U) :=
  exists_exact_of_eq_rightDerived (H := sheafCohomology X) rfl (f := S.f) (g := S.g) (w := S.zero)
    hS h

variable {ℓ : ℕ} [Fact ℓ.Prime] {O : Subring (PadicAlgCl ℓ)} {ϖ : O} {L : AdicSheaf ℓ X}

namespace AdicLattice

/-- A lattice as an abelian sheaf. -/
def abelianSheaf (L₀ : AdicLattice O (ϖ : PadicAlgCl ℓ) L) :
    Sheaf (Scheme.ProEt.topology X) AddCommGrpCat.{u + 1} :=
  (SheafOfModules.toSheaf _).obj L₀.sheaf

/-- The multiplication with the uniformizer. -/
def mulUniformizer (L₀ : AdicLattice O (ϖ : PadicAlgCl ℓ) L) : L₀.abelianSheaf ⟶ L₀.abelianSheaf :=
  (SheafOfModules.toSheaf _).map ((constantCenter X ϖ).app L₀.sheaf)

variable {L₀ : AdicLattice O (ϖ : PadicAlgCl ℓ) L}

variable (hϖ : ϖ ≠ 0) {G : Sheaf (Scheme.ProEt.topology X) AddCommGrpCat.{u + 1}}
  {π : ∀ U : X.ProEt, L₀.obj U →+ G.obj.obj (op U)} (hπ : L₀.IsReduction π)

namespace IsReduction

/-- The reduction of a lattice as a morphism of abelian sheaves. -/
def hom : L₀.abelianSheaf ⟶ G where
  hom :=
    { app U := AddCommGrpCat.ofHom (π U.unop)
      naturality U V f := by
        ext s
        exact hπ.naturality f.unop s }

/-- The sequence of a lattice and its reduction. -/
def shortComplex : ShortComplex (Sheaf (Scheme.ProEt.topology X) AddCommGrpCat.{u + 1}) :=
  .mk L₀.mulUniformizer hπ.hom (by
    refine Sheaf.hom_ext (NatTrans.ext (funext fun U ↦ ?_))
    ext s
    exact (hπ.eq_zero_iff _).2 ⟨s.1, s.2, rfl⟩)

include hϖ in
/-- The multiplication with the uniformizer is injective, with the reduction as cokernel. -/
theorem shortExact_shortComplex : hπ.shortComplex.ShortExact where
  exact := exact_of_forall_imageSieve_mem fun U y hy ↦ by
    obtain ⟨t, ht, h⟩ := (hπ.eq_zero_iff y).1 hy
    refine (Scheme.ProEt.topology X).superset_covering (fun V i _ ↦ ?_)
      ((Scheme.ProEt.topology X).top_mem U)
    exact ⟨(⟨L.val.map i.op t, L₀.map_mem i ht⟩ : L₀.obj V), Subtype.ext
      ((PresheafOfModules.naturality_apply (scalarEnd ℓ ϖ L).val i.op t).trans
        (congrArg (L.val.map i.op) h.symm))⟩
  mono_f := Sheaf.mono_of_injective _ fun U ↦ by
    refine (injective_iff_map_eq_zero (L₀.mulUniformizer.hom.app U).hom).2 fun s hs ↦ ?_
    have h1 : (scalarEnd ℓ (ϖ : PadicAlgCl ℓ) L).val.app U s.1 = 0 := congrArg Subtype.val hs
    have h2 := scalarEnd_mul ℓ (ϖ : PadicAlgCl ℓ)⁻¹ ϖ L
    rw [inv_mul_cancel₀ (by simpa using hϖ), scalarEnd_one] at h2
    exact Subtype.ext ((congrArg (fun f : L ⟶ L ↦ f.val.app U s.1) h2).trans
      ((congrArg ((scalarEnd ℓ (ϖ : PadicAlgCl ℓ)⁻¹ L).val.app U) h1).trans (map_zero _)))
  epi_g := (Sheaf.isLocallySurjective_iff_epi' _ _).1 ⟨fun {U} g ↦ by
    obtain ⟨S, hS, h⟩ := hπ.exists_eq g
    exact (Scheme.ProEt.topology X).superset_covering (fun V i hi ↦ h i hi) hS⟩

include hϖ hπ in
/-- The long exact sequence between the cohomology of a lattice and of its reduction. -/
theorem exists_exact {n m : ℤ} (h : n + 1 = m) :
    ∃ (ι : (sheafCohomology X n).obj L₀.abelianSheaf ⟶ (sheafCohomology X n).obj G)
      (δ : (sheafCohomology X n).obj G ⟶ (sheafCohomology X m).obj L₀.abelianSheaf), ∀ U,
      Function.Exact (((sheafCohomology X n).map L₀.mulUniformizer).app U) (ι.app U) ∧
      Function.Exact (ι.app U) (δ.app U) ∧
      Function.Exact (δ.app U) (((sheafCohomology X m).map L₀.mulUniformizer).app U) :=
  ⟨_, exists_exact_sheafCohomology (hπ.shortExact_shortComplex hϖ) h⟩

end IsReduction

end AdicLattice

end ComparisonTheorems.GeometricCanonicalBasis
