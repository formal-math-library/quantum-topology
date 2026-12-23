import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.ForgetfulBounds
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.SmoothStacks
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.StackWeights
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.VarietyCovers

/-!
# Weights and duality on smooth varieties

The dual of a complex on a smooth variety is `RHom(K, Λ)` for the constant sheaf `Λ`, up to a shift
and a twist that leave the weights alone. The complex has weights at least `v` if and only if its
dual has weights at most `-v`: the weights of the dual are those on the affine open parts. On the
quotient of the variety by a group, this is the condition for the underlying complex.

## Main results

* `WebsterWilliamson.Weil.hasChartWeights_iff_of_subsingleton`: complexes on a smooth variety.
* `WebsterWilliamson.Adic.hasWeightGE_ofLattice_iff_forgetGroup`: complexes on a quotient.
-/

open CategoryTheory DerivedCategory Opposite
open FurtherNotions.WebsterWilliamson StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson

open QuotientStack

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} [S.IsAlgebraic] {F : Type} [Field F]
  [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)] {v : ℤ}

/-- **Weights and duality**: a complex on a smooth variety has weights at least `v` exactly if its
dual has weights at most `-v`. -/
theorem Weil.hasChartWeights_iff_of_subsingleton
    [∀ (A : Type) [CommRing A] [Algebra k A], Subsingleton (S.Group A)] (hS : S.HasSmoothSpace)
    {O : Type} [CommRing O] [IsDomain O] [CharZero O] [Algebra ℤ_[ℓ] O] [Module.Finite ℤ_[ℓ] O]
    [Module.Projective ℤ_[ℓ] O] [HasFrobeniusForm ℤ_[ℓ] O] {K : Plus (WeilSystem S F O)}
    (hK : cohomologyProperty (cartesianSystem S F O) K) : HasChartWeights ℓ v K ↔ ∀ j,
      HasPointwiseWeights ((dualHomology S F O ℓ j).obj (op K)) (Set.Iic (-v + j)) :=
  ⟨fun h j ↦ RefinedNotions.hasPointwiseWeights_of_points Set.nonempty_Iic fun _ _ _ _ _ hx ↦
    hasPointwiseWeights_inverseImage_dualHomology hS hK h hx j,
      hasChartWeights_of_dualHomology hS hK⟩

namespace Adic

variable {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]

/-- The dual of a constructible complex has the same weights over the rings `O / ℓ ^ m` and over
`O`. -/
theorem hasPointwiseWeights_extSystem_iff {L : Plus (ModuleSystem S F E)}
    (hL : constructibleComplex S F E L) {U : Set ℤ} (hU : U.Nonempty) (j : ℤ) :
    HasPointwiseWeights (((extSystem S F E j).obj (op L)).obj
      ((Plus.singleFunctor _ 0).obj (constantSheaf S F E))) U ↔
    HasPointwiseWeights ((Weil.dualHomology S F (IntegerRing E) ℓ j).obj
      (op ((adicι S F E).mapDerivedPlus.obj L))) U := by
  obtain ⟨r, hr⟩ := exists_pow_smul_of_constructibleComplex (𝟭 _) hL
    (isConstructible_constantSheaf (S := S))
  let e := (Functor.mapDerivedPlusId (ModuleSystem S F E)).app L
  exact hasPointwiseWeights_iff_of_isogenies (Fact.out : ℓ.Prime).ne_zero
    (exists_isogenies_of_iso (exists_isogenies_extSystem fun X ↦ hr X j)
      (((extSystem S F E j).mapIso e.symm.op).app _)
        (((Weil.extSystem S F (IntegerRing E) j).mapIso
          ((adicι S F E).mapDerivedPlus.mapIso e.symm).op).app _ ≪≫
          ((Weil.extSystem S F (IntegerRing E) j).obj _).mapIso
            ((singlePlusIso (adicι S F E)).app (constantSheaf S F E)))).choose_spec hU

/-- **Weights and duality**: a complex on the quotient of a smooth variety by a group has weights at
least `v` exactly if the dual of the underlying complex on the variety has weights at most `-v`. -/
theorem hasWeightGE_ofLattice_iff_forgetGroup (hS : S.HasSmoothSpace)
    {L : (constructibleComplex S F E).FullSubcategory} :
    HasWeightGE v ((ofLattice S F E).obj L) ↔ ∀ j, HasPointwiseWeights
      (((extSystem S.spaceStack F E j).obj (op ((forgetGroup S F E).obj L).obj)).obj
        ((Plus.singleFunctor _ 0).obj (constantSheaf _ F E))) (Set.Iic (-v + j)) := by
  obtain ⟨_, _⟩ := hasFrobeniusForm_padicInt ℓ (IntegerRing E)
  let L' := (forgetGroup S F E).obj L
  have h := cohomologyProperty_cartesianSystem (latticeComplex_mapDerivedPlus S.spaceStack F E L')
  rw [← hasWeightGE_forgetGroup_iff, hasWeightGE_ofLattice_iff_hasChartWeights,
    Weil.hasChartWeights_iff_of_subsingleton (S := S.spaceStack) hS h]
  exact forall_congr' fun j ↦
    (hasPointwiseWeights_extSystem_iff L'.property Set.nonempty_Iic j).symm

end Adic

end WebsterWilliamson
