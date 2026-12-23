import Canon.Lemmas.GeometricCanonicalBasis.PointSections
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.Homology.DerivedCategory.Plus
import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
import Mathlib.Algebra.Homology.ShortComplex.Ab

/-!
# Extensions of the sheaf of rings by itself

Let `R` be a sheaf of rings on a site with a final object. If the sheaf of modules `R` has no
non-zero maps to its shift in the derived category, then sections of a sheaf of modules that are
global up to sections of `R` differ from global sections by sections of `R`.
-/

universe u

open CategoryTheory Limits Opposite DerivedCategory Pretriangulated

namespace ComparisonTheorems.GeometricCanonicalBasis

/-- If all maps from `P` to the shift of the first term of a short exact sequence vanish, then the
maps from `P` to its last term lift to the middle term. -/
theorem exists_comp_eq_of_shortExact {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A]
    {S : ShortComplex A} (hS : S.ShortExact) {P : A} (h : ∀ φ : (Plus.singleFunctor A 0).obj P ⟶
      ((Plus.singleFunctor A 0).obj S.X₁)⟦(1 : ℤ)⟧, φ = 0) (f : P ⟶ S.X₃) :
    ∃ g, g ≫ S.g = f := by
  let X := (Plus.singleFunctor A 0).obj P
  let Y := (Plus.singleFunctor A 0).obj S.X₁
  let e : Plus.ι.obj (Y⟦(1 : ℤ)⟧) ≅ (Plus.ι.obj Y)⟦(1 : ℤ)⟧ := (Plus.ι.commShiftIso (1 : ℤ)).app Y
  let δ : Plus.ι.obj X ⟶ (Plus.ι.obj Y)⟦(1 : ℤ)⟧ := (singleFunctor A 0).map f ≫ hS.singleδ
  have h₀ : δ = 0 := by
    obtain ⟨φ, hφ⟩ := Plus.ι.map_surjective (δ ≫ e.inv)
    rwa [h φ, Functor.map_zero, Eq.comm, Iso.comp_inv_eq, zero_comp] at hφ
  obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₃ _ hS.singleTriangle_distinguished _ h₀
  obtain ⟨g, rfl⟩ := (singleFunctor A 0).map_surjective g
  exact ⟨g, (singleFunctor A 0).map_injective (((singleFunctor A 0).map_comp _ _).trans hg.symm)⟩

variable {C : Type (u + 1)} [Category.{u} C] {J : GrothendieckTopology C}
  {R : Sheaf J RingCat.{u + 1}} [HasSheafify J AddCommGrpCat.{u + 1}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{u + 1}]

/-- The map of a morphism of sheaves of modules on sections. -/
abbrev mapSections {N M : SheafOfModules.{u + 1} R} (η : N ⟶ M) (U : C) :
    N.val.presheaf.obj (op U) →+ M.val.presheaf.obj (op U) :=
  (η.val.app (op U)).hom.toAddMonoidHom

/-- A section that vanishes in the cokernel of a monomorphism comes from its source. -/
theorem mem_range_mapSections {N M : SheafOfModules.{u + 1} R} (η : N ⟶ M) [Mono η] {U : C}
    {x : M.val.presheaf.obj (op U)} (hx : mapSections (cokernel.π η) U x = 0) :
    x ∈ (mapSections η U).range := by
  let S := ShortComplex.mk η (cokernel.π η) (cokernel.condition η)
  have hS : S.Exact := S.exact_of_g_is_cokernel (cokernelIsCokernel η)
  have := hS.map_of_mono_of_preservesKernel (SheafOfModules.toSheaf R ⋙ sheafToPresheaf _ _ ⋙
    (evaluation _ _).obj (op U)) inferInstance inferInstance
  exact (ShortComplex.ab_exact_iff _).1 this x hx

variable [HasDerivedCategory (SheafOfModules.{u + 1} R)]

/-- If the sheaf of rings has no non-zero maps to its shift, then a section `x` over a covering `U`
whose inverse images differ by sections of the sheaf of rings is the sum of a global section and a
section of the sheaf of rings. -/
theorem exists_sub_mem_range {T U : C} (hT : IsTerminal T) (p : U ⟶ T)
    (hU : Sieve.generate (Presieve.singleton p) ∈ J T)
    (h : ∀ φ : (Plus.singleFunctor _ 0).obj (SheafOfModules.unit R) ⟶
      ((Plus.singleFunctor _ 0).obj (SheafOfModules.unit R))⟦(1 : ℤ)⟧, φ = 0)
    {M : SheafOfModules.{u + 1} R} (η : SheafOfModules.unit R ⟶ M) [Mono η]
    (x : M.val.presheaf.obj (op U)) (hx : ∀ ⦃W : C⦄ (a b : W ⟶ U),
      M.val.presheaf.map a.op x - M.val.presheaf.map b.op x ∈ (mapSections η W).range) :
    ∃ j, x - M.val.presheaf.map p.op j ∈ (mapSections η U).range := by
  let Q := cokernel η
  let π : M ⟶ Q := cokernel.π η
  have hη (V : C) (c) : mapSections π V (mapSections η V c) = 0 :=
    congrArg (fun f : SheafOfModules.unit R ⟶ Q ↦ mapSections f V c) (cokernel.condition η)
  have hπ {V W : C} (a : W ⟶ V) (y) :
      mapSections π W (M.val.presheaf.map a.op y) = Q.val.presheaf.map a.op (mapSections π V y) :=
    PresheafOfModules.naturality_apply π.val a.op y
  have hQ := ((isSheaf_iff_isSheaf_of_type _ _).1 ((Presheaf.isSheaf_iff_isSheaf_forget _
    Q.val.presheaf (forget Ab)).1 Q.isSheaf)).isSheafFor _ hU
  rw [Presieve.isSheafFor_singleton] at hQ
  obtain ⟨q, hq, -⟩ := hQ (mapSections π U x) fun {W} a b _ ↦ by
    obtain ⟨c, hc⟩ := hx a b
    have := hη W c
    rw [hc, map_sub, sub_eq_zero, hπ, hπ] at this
    exact this
  let S := ShortComplex.mk η π (cokernel.condition η)
  have hS : S.ShortExact := { exact := S.exact_of_g_is_cokernel (cokernelIsCokernel η) }
  obtain ⟨g, hg⟩ := exists_comp_eq_of_shortExact hS h ((unitHomEquivTerminal hT Q).symm q)
  let j : M.val.presheaf.obj (op T) := unitHomEquivTerminal hT M g
  have hj : mapSections π T j = q :=
    (congrArg (unitHomEquivTerminal hT Q) hg).trans ((unitHomEquivTerminal hT Q).apply_symm_apply q)
  refine ⟨j, mem_range_mapSections η (((mapSections π U).map_sub _ _).trans
    (sub_eq_zero.2 (hq.symm.trans ?_)))⟩
  exact ((hπ p j).trans (congrArg (Q.val.presheaf.map p.op) hj)).symm

end ComparisonTheorems.GeometricCanonicalBasis
