import Canon.Lemmas.FurtherTheory.ProductTensor.PairSplitting
import Canon.Lemmas.FurtherTheory.ProductTensor.TwoFactors

/-!
# Products of infinity-categories with initial objects

A product of two infinity-categories with initial objects splits into its factors, and each object
is the sum of its pieces.

## Main definitions and results

* `FurtherTheory.LowerSection.prodSplitting`: the splitting.
* `FurtherTheory.LowerSection.isAdditive_prodSplitting`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat

noncomputable section

namespace FurtherTheory.LowerSection

variable {S T : SSet.{u}} (σ : LowerSection (stdSimplex.isTerminalObj₀.from S))
  (τ : LowerSection (stdSimplex.isTerminalObj₀.from T))

/-- A product as a fibre product over the point. -/
theorem isPullback_prod (S T : SSet.{u}) : IsPullback (fst S T) (snd S T)
    (stdSimplex.isTerminalObj₀.from S) (stdSimplex.isTerminalObj₀.from T) :=
  IsPullback.of_is_product' (tensorProductIsBinaryProduct S T) stdSimplex.isTerminalObj₀

/-- The splitting of a product of two infinity-categories with initial objects. -/
def prodSplitting : Splitting (S ⊗ T) (pieces S T) :=
  σ.splitting τ (isPullback_prod S T)

variable {σ τ} (hσ : ∀ k, IsHomInitial S (σ.sec.app _ k)) (hτ : ∀ k, IsHomInitial T (τ.sec.app _ k))

include hσ in
/-- The inclusion of the second factor has initial values in the first. -/
theorem isHomInitial_incl_fst (y : T _⦋0⦌) :
    IsHomInitial S ((σ.incl (isPullback_prod S T).flip ≫ fst S T).app _ y) := by
  rw [σ.incl_comp']
  exact hσ _

include hτ in
/-- The inclusion of the first factor has initial values in the second. -/
theorem isHomInitial_incl_snd (x : S _⦋0⦌) :
    IsHomInitial T ((τ.incl (isPullback_prod S T) ≫ snd S T).app _ x) := by
  rw [τ.incl_comp']
  exact hτ _

variable [Quasicategory S] [Quasicategory T]

/-- A product is equivalent to itself by the pair of its projections. -/
theorem isEquivalence_lift_fst_snd : IsEquivalence (lift (fst S T) (snd S T)) := by
  have := quasicategory_tensorObj S T
  exact lift_fst_snd (X := S) (Y := T) ▸ isEquivalence_of_isIso (𝟙 _)

include hσ hτ in
/-- **Each object of a product is the sum of its pieces.** -/
theorem isAdditive_prodSplitting
    (hS : HasColimitsOfShape (DiscreteDiagram.sset (ULift.{u} Bool)) S)
    (hT : HasColimitsOfShape (DiscreteDiagram.sset (ULift.{u} Bool)) T) :
    (σ.prodSplitting τ).IsAdditive (𝟙 _) := by
  refine Splitting.isAdditive_id_of_lift isEquivalence_lift_fst_snd ?_ ?_
  · refine Splitting.isAdditive_of_piece hS (i := ⟨false⟩) (τ.fill_comp _) ?_
    rintro ⟨_ | _⟩ hj x
    · exact absurd rfl hj
    · exact isHomInitial_incl_fst hσ x.2
  · refine Splitting.isAdditive_of_piece hT (i := ⟨true⟩) (σ.fill_comp _) ?_
    rintro ⟨_ | _⟩ hj x
    · exact isHomInitial_incl_snd hτ x.1
    · exact absurd rfl hj

include hσ in
/-- The inclusion of the second factor preserves colimits. -/
theorem preservesSmallColimits_incl_fst :
    SSet.PreservesSmallColimits.{w} (σ.incl (isPullback_prod S T).flip) := by
  refine FurtherTheory.preservesSmallColimits_of_lift isEquivalence_lift_fst_snd
    (preservesSmallColimits_of_isHomInitial (isHomInitial_incl_fst hσ)) ?_
  rw [σ.incl_comp]
  exact fun _ _ _ _ hc => SSet.mapsToColimit_of_isIso _ hc

include hτ in
/-- The inclusion of the first factor preserves colimits. -/
theorem preservesSmallColimits_incl_snd :
    SSet.PreservesSmallColimits.{w} (τ.incl (isPullback_prod S T)) := by
  refine FurtherTheory.preservesSmallColimits_of_lift isEquivalence_lift_fst_snd ?_
    (preservesSmallColimits_of_isHomInitial (isHomInitial_incl_snd hτ))
  rw [τ.incl_comp]
  exact fun _ _ _ _ hc => SSet.mapsToColimit_of_isIso _ hc

end FurtherTheory.LowerSection
