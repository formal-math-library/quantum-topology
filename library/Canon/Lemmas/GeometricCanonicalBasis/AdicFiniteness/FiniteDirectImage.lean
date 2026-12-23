import Canon.Lemmas.GeometricCanonicalBasis.AdicFiniteness.FreeDirectImage
import Canon.Lemmas.GeometricCanonicalBasis.AdicFiniteness.ResolutionSequence
import Canon.Lemmas.GeometricCanonicalBasis.AdicFiniteness.Tower
import Canon.Lemmas.GeometricCanonicalBasis.SheafOfModules
import Mathlib.CategoryTheory.Abelian.Injective.Resolution

/-!
# Direct images of lattices are free of finite rank

Let `c : X ⟶ Spec V` be an affine morphism to the spectrum of a domain with separably closed field
of fractions, and `L` a sheaf of `ℚ̄_ℓ`-modules on `X` with a lattice. If the cohomology of the
reduction of the lattice over the base changes of `X` is finite and locally constant, then the
direct images of `L` are free of finite rank.

## Main results

* `AdicLattice.exists_iso_free`: the direct images of `L` are free of finite rank.
* `AdicLattice.isZero_of_subsingleton`: they vanish if the cohomology of the reduction does.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry DerivedCategory

noncomputable section

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

variable {ℓ : ℕ} [Fact ℓ.Prime] {E : IntermediateField ℚ_[ℓ] (PadicAlgCl ℓ)}
  [FiniteDimensional ℚ_[ℓ] E] {ϖ : integerRing ℓ E} (hϖ₀ : ϖ ≠ 0)
  (hϖ : ∀ x ∈ E, ‖x‖ < 1 ↔ ‖x‖ ≤ ‖ϖ.1‖) {V : Type u} [CommRing V] [IsDomain V]
  [IsSepClosed (FractionRing V)] {X : Scheme.{u}} (c : X ⟶ Spec (.of V)) [IsAffineHom c]
  {L : AdicSheaf ℓ X} {L₀ : AdicLattice (integerRing ℓ E) (ϖ : PadicAlgCl ℓ) L}
  {G : Sheaf (Scheme.ProEt.topology X) AddCommGrpCat.{u + 1}}
  {π : ∀ U : X.ProEt, L₀.obj U →+ G.obj.obj (op U)} (hπ : L₀.IsReduction π)
  (h : ∀ n, IsLocallyConstantPresheaf (fractionPoint V)
    ((proEtBaseChange c).op ⋙ (sheafCohomology X n).obj G)) (n : ℤ)

include hϖ₀ hϖ hπ h

/-- The direct images of a sheaf with a lattice are free if the cohomology of the reduction is
locally constant. They vanish if the cohomology of the reduction does. -/
theorem AdicLattice.exists_nat_iso_free : ∃ r : ℕ,
    (Subsingleton (((proEtBaseChange c).op ⋙ (sheafCohomology X n).obj G).obj
      (op (fractionPoint V))) → r = 0) ∧
    Nonempty ((Plus.homologyFunctor _ n).obj ((AdicComplex.pushforward ℓ c).obj
      ((Plus.singleFunctor _ 0).obj L)) ≅ SheafOfModules.free (ULift.{u + 1} (Fin r))) := by
  have := isGrothendieckAbelian_sheafOfModules (subringSheaf (integerRing ℓ E) X)
  let R : InjectiveResolution L₀.sheaf := .of L₀.sheaf
  obtain ⟨ι₀, δ₀, h₀⟩ := hπ.exists_exact hϖ₀ (sub_add_cancel n 1)
  obtain ⟨ι₁, δ₁, h₁⟩ := hπ.exists_exact hϖ₀ (rfl : n + 1 = n + 1)
  obtain ⟨ι₂, δ₂, h₂⟩ := hπ.exists_exact hϖ₀ (rfl : n + 1 + 1 = n + 1 + 1)
  let B := (Functor.whiskeringLeft _ _ AddCommGrpCat.{u + 1}).obj (proEtBaseChange c).op
  let D := reductionSequence c R ϖ (δ := B.map δ₀) (ι := B.map ι₁) (fun T ↦ (h₀ _).2.2)
    (fun T ↦ (h₁ _).1)
  let D' := reductionSequence c R ϖ (δ := B.map δ₁) (ι := B.map ι₂) (fun T ↦ (h₁ _).2.2)
    (fun T ↦ (h₂ _).1)
  obtain ⟨m, r, v, hr, hv⟩ := ReductionSequence.exists_isBasisUpTo hϖ₀ hϖ D D'
    (fun _ ↦ exact_reductionSequence c R ϖ _ _ _ _ (h₁ _).2.1) (h _) (h _) (h _)
    fun _ _ ↦ hasAdicSums_sectionCohomology c
      (homotopyEquivalences_towerMap R L₀.isIso_towerMap) _ _
  exact ⟨r, hr, nonempty_iso_free_of_isBasisUpTo c L₀ R hϖ₀ hv⟩

/-- The direct images of a sheaf with a lattice are free of finite rank if the cohomology of the
reduction is locally constant. -/
theorem AdicLattice.exists_iso_free : ∃ (I : Type (u + 1)) (_ : Finite I),
    Nonempty ((Plus.homologyFunctor _ n).obj ((AdicComplex.pushforward ℓ c).obj
      ((Plus.singleFunctor _ 0).obj L)) ≅ SheafOfModules.free I) :=
  have ⟨_, _, h⟩ := exists_nat_iso_free hϖ₀ hϖ c hπ h n
  ⟨_, inferInstance, h⟩

/-- The direct images of a sheaf with a lattice vanish in the degrees in which the cohomology of the
reduction vanishes. -/
theorem AdicLattice.isZero_of_subsingleton
    (hn : Subsingleton (((proEtBaseChange c).op ⋙ (sheafCohomology X n).obj G).obj
      (op (fractionPoint V)))) :
    IsZero ((Plus.homologyFunctor _ n).obj ((AdicComplex.pushforward ℓ c).obj
      ((Plus.singleFunctor _ 0).obj L))) := by
  obtain ⟨r, hr, ⟨e⟩⟩ := exists_nat_iso_free hϖ₀ hϖ c hπ h n
  obtain rfl := hr hn
  exact .of_iso ((IsZero.iff_id_eq_zero _).2 (Sigma.hom_ext _ _ fun i ↦ i.down.elim0)) e

end ComparisonTheorems.GeometricCanonicalBasis
