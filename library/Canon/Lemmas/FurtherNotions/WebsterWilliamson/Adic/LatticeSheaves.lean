import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.ClosedConstants
import Canon.StatementNotions.WebsterWilliamson.StrataSystem
import Mathlib.RingTheory.Flat.Basic

/-!
# Constant sheaves with finite free stalks

Let `N` be a finite free module over the ring of integers of an `ℓ`-adic field, with an automorphism
`A`. The constant `ℓ`-adic sheaf with stalk `N` on a closed substack, where the geometric Frobenius
automorphism is `A`, is constructible.

## Main definitions and result

* `FurtherNotions.WebsterWilliamson.latticeSheaf F ℓ A Z`,
  `FurtherNotions.WebsterWilliamson.latticeSystem F A Z`: the constant sheaf.
* `FurtherNotions.WebsterWilliamson.constructibleComplex_lattice`: this sheaf is constructible.
-/

open CategoryTheory DerivedCategory Limits Opposite TensorProduct WebsterWilliamson
  WebsterWilliamson.QuotientStack StatementNotions.WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

section

variable {ℓ : ℕ} {R : Type} [CommRing R]

/-- The powers of `ℓ` kill the members of a system of quotients by them. -/
theorem pow_smul_eq_zero {M : ℕᵒᵖ ⥤ ModuleCat.{0} R} (hM : ∀ {m n : ℕ} (h : m ≤ n),
    Function.Surjective (M.map (homOfLE h).op) ∧
      ∀ x, M.map (homOfLE h).op x = 0 ↔ ∃ y, (ℓ : R) ^ m • y = x)
    (m : ℕ) (x : M.obj (op m)) : (ℓ : R) ^ m • x = 0 :=
  congr($(M.map_id (op m)) ((ℓ : R) ^ m • x)).symm.trans (((hM le_rfl).2 _).2 ⟨x, rfl⟩)

variable (N : ModuleCat.{0} R)

/-- The quotients of a module by the powers of `ℓ`. -/
theorem surjective_adicSystem {m n : ℕ} (h : m ≤ n) :
    Function.Surjective (((Weil.adicSystem ℓ).obj N).map (homOfLE h).op) ∧
      ∀ x, ((Weil.adicSystem ℓ).obj N).map (homOfLE h).op x = 0 ↔ ∃ y, (ℓ : R) ^ m • y = x := by
  obtain ⟨h₁, h₂⟩ := surjective_quotients (R := R) ℓ h
  let i : (adicQuotients ℓ R).obj (op n) →ₗ[R] _ := LinearMap.id
  have h₃ := rTensor_exact N (f := (ℓ : R) ^ m • i) h₂ h₁
  rw [LinearMap.rTensor_smul, LinearMap.rTensor_id] at h₃
  exact ⟨LinearMap.rTensor_surjective N h₁, h₃⟩

/-- If the module is flat, then an element that `ℓ` kills vanishes in the quotient before. -/
theorem adicSystem_map_eq_zero [IsDomain R] [CharZero R] [Module.Flat R N] (hℓ : ℓ ≠ 0) (m : ℕ)
    {x : ((Weil.adicSystem ℓ).obj N).obj (op (m + 1))} (hx : ℓ • x = 0) :
    ((Weil.adicSystem ℓ).obj N).map (homOfLE m.le_succ).op x = 0 := by
  let i : (adicQuotients ℓ R).obj (op (m + 1)) →ₗ[R] _ := LinearMap.id
  have h : Function.Exact ((ℓ : R) ^ m • i) ((ℓ : R) • i) := fun y ↦
    ⟨fun hy ↦ ((surjective_quotients ℓ m.le_succ).2 y).1 (Adic.map_eq_zero_of_nsmul_eq_zero hℓ m
      ((Nat.cast_smul_eq_nsmul R _ _).symm.trans hy)), by
    rintro ⟨z, rfl⟩
    exact (smul_smul ..).trans ((congrArg (· • z) (pow_succ' ..).symm).trans
      (pow_smul_eq_zero (surjective_quotients ℓ) (m + 1) z))⟩
  have h' := Module.Flat.rTensor_exact N h
  rw [LinearMap.rTensor_smul, LinearMap.rTensor_smul, LinearMap.rTensor_id] at h'
  exact ((surjective_adicSystem N m.le_succ).2 x).2
    ((h' x).1 ((Nat.cast_smul_eq_nsmul R _ _).trans hx))

end

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k}

/-- The constant sheaf with stalk `N` on a closed substack, where the geometric Frobenius
automorphism is `A`. -/
abbrev latticeSheaf (F : Type) [Field F] [Algebra k F] [Algebra.IsAlgebraic k F] (ℓ : ℕ) {R : Type}
    [CommRing R] {N : ModuleCat.{0} R} (A : Aut N) (Z : Set (SemiInvariant S)) :
    Charts.WeilSheaf S F R :=
  locallyConstantSheaf F _ ((Weil.adicSystem ℓ).mapIso A) Z

variable {F : Type} [Field F] [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} {N : ModuleCat.{0} (IntegerRing E)}
  (A : Aut N) (Z : Set (SemiInvariant S))

/-- At each level the power of `ℓ` that defines the level kills the constant sheaf. -/
theorem isModule_lattice :
    Adic.IsModule ℓ ((toSystem S F (IntegerRing E)).obj (latticeSheaf F ℓ A Z)) := fun m ↦ by
  refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun p ↦
    ModuleCat.hom_ext (LinearMap.ext fun s ↦ (Weil.hom_app_nsmul_id _ _ s).trans ?_)))
  let s' : LocallyConstant ((p.unop.toChart m).locus Z)
    (((Weil.adicSystem ℓ).obj N).obj (op m)) := s
  exact LocallyConstant.ext (f := ((ℓ ^ m : ℕ) : IntegerRing E) • s') (g := 0) fun P ↦
    (congrArg (· • s' P) (Nat.cast_pow ..)).trans (pow_smul_eq_zero (surjective_adicSystem N) m _)

variable (F) in
/-- The constant sheaf as a module over the system of the rings `O / ℓ ^ m`. -/
abbrev latticeSystem : Adic.ModuleSystem S F E :=
  ⟨_, isModule_lattice (F := F) A Z⟩

/-- The constant sheaf has no torsion, if its stalk is flat. -/
theorem isTorsionFree_lattice [Module.Flat (IntegerRing E) N] :
    Adic.IsTorsionFree (latticeSystem F A Z) := fun m p s hs ↦ by
  let M := (Weil.adicSystem ℓ).obj N
  let θ : Aut M := (Weil.adicSystem ℓ).mapIso A
  let f := LisseEtale.chartMap (𝟙 p.unop) m.le_succ
  let s' : LocallyConstant ((p.unop.toChart (m + 1)).locus Z) (M.obj (op (m + 1))) := s
  refine LocallyConstant.ext (g := (0 : LocallyConstant ((p.unop.toChart m).locus Z)
    (M.obj (op m)))) fun P ↦ ?_
  have h : ℓ • s' (Chart.locusMap Z f P) = 0 := DFunLike.congr_fun (F := LocallyConstant
    ((p.unop.toChart (m + 1)).locus Z) (M.obj (op (m + 1)))) hs _
  exact (congrArg ((θ ^ f.power).hom.app _)
    (adicSystem_map_eq_zero N (Fact.out : ℓ.Prime).ne_zero m h)).trans (map_zero _)

variable [S.IsAlgebraic] [NeZero (ℓ : k)] [FiniteDimensional ℚ_[ℓ] E]

/-- **Constant sheaves with finite free stalks are constructible.** -/
theorem constructibleComplex_lattice [Module.Flat (IntegerRing E) N]
    [Module.Finite (IntegerRing E) N] : Adic.constructibleComplex S F E
      ((Plus.singleFunctor _ 0).obj (latticeSystem F A Z)) := by
  have (m : ℕ) : Finite (((Weil.adicSystem ℓ).obj N).obj (op m)) := by
    have := finite_quotient_span_pow ℓ (IntegerRing E) m
    exact Module.finite_of_finite (IntegerRing E ⧸ Ideal.span {(ℓ : IntegerRing E)} ^ m)
      (M := (IntegerRing E ⧸ Ideal.span {(ℓ : IntegerRing E)} ^ m) ⊗[IntegerRing E] N)
  exact ObjectProperty.le_triangEnvelope _ _ (ObjectProperty.prop_map_obj _ _
    ⟨isConstructible_locallyConstantSheaf _ Z (surjective_adicSystem N), isTorsionFree_lattice A Z⟩)

end FurtherNotions.WebsterWilliamson
